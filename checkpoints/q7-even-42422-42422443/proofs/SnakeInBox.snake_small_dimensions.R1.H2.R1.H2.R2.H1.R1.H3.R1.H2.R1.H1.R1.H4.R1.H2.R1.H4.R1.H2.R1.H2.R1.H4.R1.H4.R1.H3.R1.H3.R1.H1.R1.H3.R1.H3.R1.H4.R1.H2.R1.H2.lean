import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s37129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1144016568860000314) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940561512800755716) (lf 9372026949020989390894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153043564894748832) (lf 1153049057351761932) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 1253521) (lf 3457359) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 139647037456484) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1144016568389943354) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1153043560330412052) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 1080977167783411740) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 9298276023513268551766) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 7010555471708161441828) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707987) (lf 963864887183458348) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 9298086849239174463532) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885001) (lf 140754334236734) (lf 16711885001) (lf 16711885001)) (node (lf 69826438225983) (lf 140751448539216) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 1433767) (lf 963883578881130574) (lf 1433767) (lf 1433767)) (node (lf 14430036163) (lf 9371864822732938641460) (lf 14430036163) (lf 14430036163)) (node (lf 15973810342) (lf 1153022669206519822) (lf 15973810342) (lf 15973810342))) (node (node (lf 10403045515) (lf 3359067) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994347) (lf 963864884028997660) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523139599) (lf 963882477154910284) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 8191075029336124031002) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 9059926021) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 136347495727132) (lf 12550824099) (lf 12550824099)) (node (lf 16443449541) (lf 1144052852273938532) (lf 16443449541) (lf 16443449541)) (node (lf 2072821) (lf 8191210143922015158310) (lf 2072821) (lf 2072821))) (node (node (lf 51129505521685) (lf 837765192095219719) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224218816401005428890) (lf 1144008871808630828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567320846287716428) (lf 846758103201513484) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 17249067249) (lf 8191345268403510935620) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 117656670470230) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1144013269855060020) (lf 14564270279) (lf 14564270279)) (node (lf 16175145129) (lf 6789095454835348815892) (lf 16175145129) (lf 16175145129))) (node (node (lf 918828891447050372) (lf 3375461) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1135002771930857500) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 9372081008709192351820) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856716849) (lf 7674638256163890004000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429659287) (lf 113254932381703) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 8855220876281263800364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 7969849220534656024624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819062935) (lf 1144009971319816197) (lf 12819062935) (lf 12819062935)) (node (lf 1432213954964701230) (lf 837765194242801710) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17114587351) (lf 7674566187574735667212) (lf 17114587351) (lf 17114587351)) (lf 3227913))) (node (node (node (lf 598021) (lf 3547567) (lf 598021) (lf 598021)) (node (lf 12550791339) (lf 131950321729626) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 927843783860142138) (lf 13758980235) (lf 13758980235)) (node (lf 1007659) (lf 7231916391796985692180) (lf 1007659) (lf 1007659))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672361) (lf 102261292744732) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448525) (lf 9298239990318203011150) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014896) (lf 7969849211738563002400) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780631) (lf 136347495137287) (lf 10805780631) (lf 10805780631)) (node (lf 101167016493206) (lf 9150422824656682041388) (lf 101167016493206) (lf 101167016493206)) (node (lf 972895731106496662) (lf 140754334122032) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347548) (lf 1153049059767681072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214830097) (lf 1144013269854748677) (lf 2214830097) (lf 2214830097)) (node (lf 175926021586976) (lf 8855364992568851546158) (lf 175926021586976) (lf 175926021586976)) (node (lf 14966988961) (lf 8117396131735627300876) (lf 14966988961) (lf 14966988961)) (lf 3178773)))) (node (node (node (node (lf 155659) (lf 3326241) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 963882479369502796) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 7527109350565335220276) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 1153006176531857422) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3244369) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 1135039056553410672) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 9298239979323086733370) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1153018271696814102) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 117653784674332) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 136347495727194) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 7674701308757696561188) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426366930954) (lf 1080958476085460997) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11585104751532957909034) (lf 8855401020266358947884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398212635) (lf 140751447810128) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544365527102) (lf 140752253845596) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 113258758094926) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9150512901047276126260) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 8191210130727875624974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1116987273641295900) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104534031) (lf 9371909871923351961676) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449731119) (lf 1153018271965249562) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 94560953008133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 1135039055815114780) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 9372081032898448162936) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 7969822198936891752496) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164982626875817996) (lf 963865986695086126) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072797) (lf 8191020978444014092300) (lf 2072797) (lf 2072797)) (node (lf 17249018097) (lf 1153042464174211142) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1117010364258517078) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9372026952319524274228) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 6493974571253223391252) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961448974183116652550) (lf 3539301) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 927840484519739420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 9150548944137946316878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 8560081971703559094304) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1253401) (lf 117656804573212) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 6862999537914772619308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 103365099675684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180968632) (lf 7674728336952530599984) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14966841499) (lf 918833288956182580) (lf 14966841499) (lf 14966841499)) (node (lf 12819325103) (lf 9297996778346138517550) (lf 12819325103) (lf 12819325103)) (node (lf 2089183) (lf 6493992581253686394892) (lf 2089183) (lf 2089183)) (lf 3178765))) (node (node (node (lf 335897) (lf 3227973) (lf 335897) (lf 335897)) (node (lf 6862972516324592599178) (lf 138547391594586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 9298086856935755857978) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 8560081965106489327636) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3539313) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1144016568389681180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 9372081009808703979598) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818463007429755056) (lf 1153025968949411872) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416393365) (lf 138546786828295) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 7896125292435443646508) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882121) (lf 107764756799556) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675347548) (lf 7969849224932702535736) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 918836587491065914) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 963865983809404974) (lf 4765294659) (lf 4765294659)) (node (lf 14832836769) (lf 140750105968652) (lf 14832836769) (lf 14832836769)) (lf 3326229)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 1324083581831888902) (lf 1080976069681348684) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12027628456416746422278) (lf 8855274923874838855732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304280612) (lf 7674584203072756809742) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 1144050653250650119) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 9372080998813587701818) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 140750106050582) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (node (lf 11289668610479358230546) (lf 1135024762163740700) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14564352197) (lf 1135039055815114842) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 1153049058962374692) (lf 8121131109) (lf 8121131109))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 94564711612460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 7010402336126691033100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118423230) (lf 1153030369009254462) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1135020364721520718) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 8855401024664405458996) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 1153030365788028942) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000833945388945089052676) (lf 3277149) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 837765192095219740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1135019264605634636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 8191210137324945391642) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 95666571690012) (lf 12147925139) (lf 12147925139)) (node (lf 11363716797751741415444) (lf 1144052852273938460) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 990910679371776148) (lf 140754333827084) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13872496543863466164312) (lf 1153022671488221232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595739) (lf 95663551791111) (lf 14966595739) (lf 14966595739)) (node (lf 138551150198964) (lf 7896017207143898185774) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909938767) (lf 6493947545257412608012) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 1153049061915164752) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 1144031961552699397) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 7896125300132025040954) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 7305631310497920057364) (lf 1007725) (lf 1007725))) (node (node (lf 13892722831) (lf 3359083) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1080962874132037660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1080977167783510094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363561) (lf 8117396142730743578656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972893719) (lf 9060433948) (lf 5972893719) (lf 5972893719)) (node (lf 12819308711) (lf 810742497637990444) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 103365233893414) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 8117504237917893689392) (lf 1024123) (lf 1024123))) (node (node (lf 855771900466610318) (lf 98964972716084) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325167) (lf 918829987535618094) (lf 17114325167) (lf 17114325167)) (node (lf 14967087321) (lf 7010555458514021908492) (lf 14967087321) (lf 14967087321)) (lf 3293453))) (node (node (node (lf 1187975) (lf 3162439) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 139646903238746) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140421) (lf 8855401027962940342330) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958091) (lf 855787293226024980) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 3539315) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849705) (lf 112156897542172) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432137) (lf 1135024762163773526) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 7969930276531855818784) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 139646432673799) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 9150503889449974857772) (lf 8120639513) (lf 8120639513)) (node (lf 1549304248486395928) (lf 120958896332892) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 139104127525053) (lf 1153042463234687032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 801734203301724323) (lf 102263507681338) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624729795) (lf 9371909855430677545006) (lf 13624729795) (lf 13624729795)) (node (lf 17248755921) (lf 1153025967607234572) (lf 17248755921) (lf 17248755921)) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 1384615) (lf 1144026463994478597) (lf 1384615) (lf 1384615)) (node (lf 13893181639) (lf 7896125296833490157620) (lf 13893181639) (lf 13893181639)) (node (lf 16040927431) (lf 846773496498749454) (lf 16040927431) (lf 16040927431))) (node (node (lf 9597722763) (lf 3227993) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 810742494416699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9150512914241415659596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 6493974574551758274586) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 136347495645212) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 1144052852273938522) (lf 14161584277) (lf 14161584277)) (node (lf 7852564533) (lf 1153018272770555942) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 1144008872412823596) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 1144008871808548908) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 5903624713299868942348) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304359002353) (lf 8191327250706466537534) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 1144027563506122759) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 98962758123572) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757233557544) (lf 1153043559927758862) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 95663551791132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 9150666036628746534988) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718415) (lf 6789194540624220913696) (lf 17114718415) (lf 17114718415))) (node (node (lf 1252013892092182534) (lf 112155286536197) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916265447589) (lf 7600842279266732589100) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854576788) (lf 103364025933844) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303956283625) (lf 936852088397889584) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12819112079) (lf 1116988374025961518) (lf 12819112079) (lf 12819112079)) (node (lf 4228341807) (lf 9371756733043346669614) (lf 4228341807) (lf 4228341807)) (node (lf 1576312102422495310) (lf 6493974566855176880140) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3547567) (lf 1153049062720471132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3408193) (lf 335879) (lf 335879)) (node (lf 11611234467) (lf 6711623685) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 9150503897146556252218) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 1153009475469443092) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3539307) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 918836583665713180) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1080977167783592014) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314353) (lf 990895282852692000) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825475609) (lf 131948911755271) (lf 3825475609) (lf 3825475609)) (node (lf 12013854871) (lf 7600896322462261133356) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631495) (lf 936845486160740400) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 8191345257408394657840) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619536014) (lf 1080962875541815348) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228259873) (lf 9298077843139431333934) (lf 4228259873) (lf 4228259873)) (node (lf 14967054545) (lf 8117360102938608271372) (lf 14967054545) (lf 14967054545)) (lf 3244303))) (node (node (node (lf 1187973) (lf 3375437) (lf 1187973) (lf 1187973)) (node (lf 11068532857727317475340) (lf 136348368306276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59929625468941) (lf 102261293006906) (lf 59929625468941) (lf 59929625468941)) (node (lf 1126030764565676202) (lf 8117423157731438084116) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 1144026463994478620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948553) (lf 1144031961552814166) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 1153043561135718432) (lf 811091) (lf 811091))) (node (node (lf 50029725442067) (lf 810742499852582956) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 927836087278747692) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 17181409403) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 140750643232836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88253503491431971867082756) (lf 1135009369605242938) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1135002771931217966) (lf 1613893) (lf 1613893)) (node (lf 1153043565163249872) (lf 8191345237617185357836) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3195163))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 1144016568389681159) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931139) (lf 9298276001523035996206) (lf 13758931139) (lf 13758931139)) (node (lf 1153042465383121056) (lf 5903624714399380570126) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 1384593) (lf 3490127) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 1117024657909678192) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1135009369001066554) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1153049057888632852) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1117005965339246620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839151171) (lf 9372062999808240975958) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 8560081973902582349860) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 94566926204972) (lf 50031738707979) (lf 50031738707979)) (node (lf 1116994424494424216) (lf 9371873825534146887724) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885001) (lf 140754334285892) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 999917877149286488) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 963883575726948359) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 7896134304032744914996) (lf 14430101703) (lf 14430101703)) (node (lf 15570878630) (lf 140750105985038) (lf 15570878630) (lf 15570878630))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 94564040146972) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 8855401037858544992332) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 7010555466210603302938) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 95666437472263) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 138546787418140) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 9298276037806919712880) (lf 14564237461) (lf 14564237461)) (node (lf 16980549813) (lf 1153025969352065062) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 837765197262700590) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 9150666019036560490540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567303803656044572) (lf 7010429357724455305228) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 141304224751857) (lf 1153043563551637572) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1613957) (lf 3309881) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 1080981567239487574) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1116991671688265780) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 846761402273316884) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105904783) (lf 1144009971319816220) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 963883575995449422) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 7969786161343779700768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237139) (lf 113258757996572) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 9150368781461153497132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 792721501991600160) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956054201) (lf 8117423173124600873008) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966546583) (lf 1144009971790233646) (lf 14966546583) (lf 14966546583)) (node (lf 12819325103) (lf 837765194913890350) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 8117288045344570212364) (lf 1827031) (lf 1827031)) (lf 3260681))) (node (node (node (lf 204817) (lf 3391811) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 131950455947354) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 927843784531230778) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 7674638249566820237332) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 1080966172666970140) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595533) (lf 9372026966613175435342) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 8117423164328507850784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 136348502523932) (lf 12416393367) (lf 12416393367)) (node (lf 104465954029718) (lf 9297996777246626889772) (lf 104465954029718) (lf 104465954029718)) (node (lf 999917878962077846) (lf 103366441852984) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1711436586065756268) (lf 855787295641944120) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297054836503805968) (lf 1144013270325116980) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1441185969377509408) (lf 9150512897748741242926) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17248805025) (lf 855787292689154060) (lf 17248805025) (lf 17248805025)) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3178789) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 112159112249420) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7600896326860307644468) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 6493974567954688507918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3260753) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 1144046255673950320) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 9372026955618059157562) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 891816090379272214) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 117654455762972) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 138546787418202) (lf 14430134467) (lf 14430134467)) (node (lf 137455329755314) (lf 8191210142822503530532) (lf 137455329755314) (lf 137455329755314))) (node (node (lf 10404369013426299748362) (lf 1080958477495304236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11585104751532957909018) (lf 9150548925446248644652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 999920070199853148) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457101795695841518534718) (lf 140752388063326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3408175) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 113258623959118) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 9298086853637220974644) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1153025967741452302) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770743823) (lf 1135001672419213340) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104501263) (lf 112156897656908) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974511) (lf 8117396139432208695322) (lf 1974511) (lf 1974511))) (node (node (lf 10182728842672787832836) (lf 94560953008135) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11363716797751741530148) (lf 1144046255204073500) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482261) (lf 16845865059) (lf 16443482261) (lf 16443482261)) (node (lf 8523800663) (lf 8117396151526836600880) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797015) (lf 963865986829303854) (lf 10805797015) (lf 10805797015)) (node (lf 139100905971885) (lf 9372080991117006307372) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 8559955859918876213260) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124410608) (lf 1153043563685855302) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 1117010363385823239) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 9372062981116543303732) (lf 14564335817) (lf 14564335817)) (node (lf 1117024664621220008) (lf 6789122476433113088020) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 963869282075574300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 9298122896727891165262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 1153018272367902752) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 6040027141) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 7600869300864496861228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 936838889090973732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410180837560) (lf 8117450194722365145136) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12819030159) (lf 927840488210939956) (lf 12819030159) (lf 12819030159)) (node (lf 140200551866543) (lf 9371783754641110941742) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967038159) (lf 846766899294666764) (lf 14967038159) (lf 14967038159)) (lf 3195149))) (node (node (node (lf 598041) (lf 3260741) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 138546787336199) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9371873833230728282170) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 1153018271562596372) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 927853678659469340) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948559) (lf 117654455795798) (lf 16174948559) (lf 16174948559)) (node (lf 974965) (lf 7674737335355692335136) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 138547525812252) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 918828888023990316) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882073) (lf 108864268427334) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719037) (lf 8117423177522647384120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2885984291) (lf 918836583665713159) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 8855401021365870575662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17248788689) (lf 7674701295563557027852) (lf 17248788689) (lf 17248788689)) (lf 3162391)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 1117004866700378188) (lf 11342766243) (lf 11342766243)) (node (lf 12027664485213765386246) (lf 9297996781644673400884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598382910851810972958756) (lf 1153011674090078222) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1812045835) (lf 3473751) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 1144052852743716988) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 927853679464792140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 8560145016600784257046) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 1144031961552699420) (lf 1482931) (lf 1482931)) (node (lf 14564352149) (lf 1144046255204073562) (lf 14564352149) (lf 14564352149)) (node (lf 8121131061) (lf 6789194543922755797030) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 1116987273641295879) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 1080958476085837868) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584816600607743361050) (lf 7674485122781442850828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099197104318) (lf 8117504245614475083838) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 3825606697) (lf 1135020364855738446) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 9150548929844295155764) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 1153035863346249742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3342685) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 918829986595848220) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100949364644899552838074382) (lf 1144026463994593356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089199) (lf 1153025968546758682) (lf 2089199) (lf 2089199))) (node (node (lf 12147957909) (lf 98964972404764) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691476) (lf 103363623280654) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13872496543863466164280) (lf 855787295105073200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764239) (lf 95666572050478) (lf 10805764239) (lf 10805764239)) (node (lf 138551150198956) (lf 810743596478529582) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451415) (lf 846761401736445964) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 1153042465382170712) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3244351) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 1144031962022789206) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 918836584605384762) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 7674566191972782178324) (lf 893003) (lf 893003))) (node (node (lf 11745222795) (lf 3391851) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 1116991671687872540) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1117005965339344974) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 8191183119025716002848) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797333) (lf 8926298140) (lf 2214797333) (lf 2214797333)) (node (lf 12819308695) (lf 8855247897879028072492) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881991) (lf 936839988602601510) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 8560226095687728234544) (lf 1040507) (lf 1040507))) (node (node (lf 999887088542466190) (lf 98965106933812) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 2089151) (lf 918829988206706734) (lf 2089151) (lf 2089151)) (node (lf 14967087313) (lf 7231916387398939181068) (lf 14967087313) (lf 14967087313)) (lf 3326221))) (node (node (node (lf 1253511) (lf 3227975) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292772) (lf 139646433181703) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 9150548933142830039098) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 990895282047385620) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 1080976068271767580) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579145) (lf 1144031961552732246) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 8191291205416773091360) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 139647037456412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289616048152) (lf 9298077842039919706156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777879) (lf 122058407960670) (lf 1777879) (lf 1777879)) (node (lf 9445872513900345131228) (lf 990896384243367998) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 1080966174076698682) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 95664223240238) (lf 14161600707) (lf 14161600707)) (node (lf 14564335777) (lf 8191237151226128269324) (lf 14564335777) (lf 14564335777)) (lf 3293463)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1144026464464650316) (lf 11745419427) (lf 11745419427)) (node (lf 14430052551) (lf 918833286070501428) (lf 14430052551) (lf 14430052551)) (node (lf 15637995687) (lf 7674638246268285353998) (lf 15637995687) (lf 15637995687))) (node (node (lf 10403029131) (lf 3277145) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 837764092583575580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9298086866831360507980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 6789122479731647971354) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 138546787336220) (lf 1532083) (lf 1532083)) (node (lf 14832836805) (lf 1117024657037197412) (lf 14832836805) (lf 14832836805)) (node (lf 16980582645) (lf 8560118003799113007142) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069845) (lf 810743599364210734) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 1080958476085919788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398229021) (lf 6051198665889813790732) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249067261) (lf 8191345265104976052286) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 565253) (lf 3473717) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 1144027564110495822) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1080962874132348980) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 1153049057485979662) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3318163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 95664222879772) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 846773497706709024) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 112159112134684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 7895990184446622285868) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 936830092997951508) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 990895283926433840) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14966595727) (lf 1116988373152940039) (lf 14966595727) (lf 14966595727)) (node (lf 8523341883) (lf 7527109347266800336942) (lf 8523341883) (lf 8523341883)) (node (lf 1576329145188302926) (lf 6789122472035066576908) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3383707) (lf 1153049062854688862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3440961) (lf 598023) (lf 598023)) (node (lf 12550774955) (lf 8926298202) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 9298077849736501100602) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 6789194534027151147028) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 927843783054671900) (lf 3288719401) (lf 3288719401)) (node (lf 12396576851988690042896) (lf 1135020364117344334) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506789224625) (lf 999902482107449376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 131950455947292) (lf 5972959257) (lf 5972959257)) (node (lf 12819161239) (lf 7896044227642150830124) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 990888681689284656) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8560280138883256778800) (lf 2089211) (lf 2089211))) (node (node (lf 999903581216882830) (lf 1116991672560844852) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 3825606689) (lf 9371864819434403758126) (lf 3825606689) (lf 3825606689)) (node (lf 17248805081) (lf 8191147079233580695564) (lf 17248805081) (lf 17248805081)) (lf 3260687))) (node (node (node (lf 1253509) (lf 3457357) (lf 1253509) (lf 1253509)) (node (lf 11068532859376786243596) (lf 136347495727111) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 1080966172667232314) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 8191210134026410508308) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 963883575726948380) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948497) (lf 9150666042126304673878) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 1153049058693939232) (lf 811059) (lf 811059))) (node (node (lf 32437539397643) (lf 918828890909671468) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622825) (lf 927836087949836332) (lf 16711622825) (lf 16711622825)) (node (lf 1777865) (lf 17181925564) (lf 1777865) (lf 1777865)) (node (lf 9335178535360133824700) (lf 972886383780364358) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722439) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 1144009971320176686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 999920078052524192) (lf 8560280119092047478796) (lf 999920078052524192) (lf 999920078052524192)) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 155655) (lf 155655)) (node (lf 774711505958748292) (lf 1144016568994218042) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13758963909) (lf 9372062977818008420398) (lf 13758963909) (lf 13758963909)) (node (lf 827491) (lf 1153002877996924942) (lf 827491) (lf 827491))) (node (node (lf 1646737) (lf 3178833) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 1117024658043895920) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1144016568390025274) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 6493974572352735019030) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1135020364117164060) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 9372081014206750490710) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 1153018272636338212) (lf 2007219) (lf 2007219))) (node (node (lf 10404368996933625331722) (lf 94566926286892) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1531963) (lf 963864884297777196) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 140754334302278) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529086) (lf 140751985410136) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 963883579015348302) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 927840485325258804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15973531814) (lf 7231979438893234110478) (lf 15973531814) (lf 15973531814))) (node (node (lf 13624369291) (lf 3440987) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 94564711235612) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 9150548943038434689100) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 8117360110635189665818) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 98964972404743) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 139646433263644) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 9372063014101892137072) (lf 16443449493) (lf 16443449493)) (node (lf 2007221) (lf 1153043561538371622) (lf 2007221) (lf 2007221))) (node (node (lf 51129237020685) (lf 918829990421299246) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665325) (lf 9298239971626505338924) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567320846287601692) (lf 7231790286609372577804) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17249050873) (lf 1153049061109858372) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3326265) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 1080981567373705302) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1144013269855141940) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 8117261028144852451348) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3424613) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 837768490630152220) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 963883576666538062) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 8117360113933724549152) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429642899) (lf 117656670355484) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9297942734051098345516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 103364831240224) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 8191210149419573297200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819062927) (lf 1144009971319816199) (lf 12819062927) (lf 12819062927)) (node (lf 1564859) (lf 8855274920576303972398) (lf 1564859) (lf 1564859)) (node (lf 17114587343) (lf 8191075021639542636556) (lf 17114587343) (lf 17114587343)) (lf 3293449))) (node (node (node (lf 335889) (lf 3178821) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 136348368306266) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 8855364999165921312826) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 8117360107336654782484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1116994970222805020) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858316945) (lf 9298276019115222040654) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107209818288) (lf 8191210140623480274976) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563877015) (lf 138546786828293) (lf 14563877015) (lf 14563877015)) (node (lf 104465551376534) (lf 9371783753541599313964) (lf 104465551376534) (lf 104465551376534)) (node (lf 999917328870719638) (lf 936849884207251512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065756252) (lf 140750106329144) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1319065) (lf 1144013269854748679) (lf 1319065) (lf 1319065)) (node (lf 175925618933792) (lf 9298086850338686091310) (lf 175925618933792) (lf 175925618933792)) (node (lf 14832836817) (lf 990895281510514700) (lf 14832836817) (lf 14832836817)) (lf 3227925)))) (node (node (node (node (lf 548875) (lf 3195173) (lf 548875) (lf 548875)) (node (lf 10846892702916925472774) (lf 112159112331340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 47834057990211) (lf 7896044232040197341236) (lf 47834057990211) (lf 47834057990211)) (node (lf 59930162274341) (lf 7674566188674247294990) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1135043454465704056) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9298276008120105762874) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 972880883672088598) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1080981565829988380) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 139646433263706) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1153042461892509732) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 1080958476085460999) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 9298122878036193493036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 1130525567025397852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118554334) (lf 140753059151976) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1080977169192976462) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 9371873829932193398836) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 7674728318260832927758) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42334217805837) (lf 3178845) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 1144008871808172060) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 1080976068271882316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 999902481704796186) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 94567060045852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716797751741530132) (lf 1135043453861691420) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443285653) (lf 103363489062924) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 8191183127821809025072) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 95663551791109) (lf 10805797007) (lf 10805797007)) (node (lf 103916332548268) (lf 6862999539014284247086) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353229) (lf 1153002877862707212) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8191345275000580702288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3473723) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 9372080995515052818484) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 846764700808249364) (lf 909421) (lf 909421))) (node (node (lf 9961593105863934074886) (lf 3309929) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 98962086723612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 9371909873022863589454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488242360368) (lf 7674674284960909033504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797335) (lf 8926216220) (lf 2214797335) (lf 2214797335)) (node (lf 12819308723) (lf 7896017206044386557996) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038389123694614) (lf 936838890701586468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121530463204868280) (lf 1153029268558086192) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14966513807) (lf 963869285229969460) (lf 14966513807) (lf 14966513807)) (node (lf 17114325179) (lf 7600977388355065577518) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 6789194529629104635916) (lf 17114587351) (lf 17114587351)) (lf 3244301))) (node (node (node (lf 598057) (lf 3293509) (lf 598057) (lf 598057)) (node (lf 26941055131661) (lf 138547525812314) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 963872580879171642) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 7010591491709087449108) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 963882476215304220) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448465) (lf 1080981565830021206) (lf 14027448465) (lf 14027448465)) (node (lf 958563) (lf 7969885240535582031904) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 139646432673797) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 918828888695078956) (lf 8120639541) (lf 8120639541)) (node (lf 1549287205854838808) (lf 114361826566224) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304224653501) (lf 8191210153817619808312) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3422855203) (lf 963872583764852794) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 9150548926545760272430) (lf 13356277955) (lf 13356277955)) (node (lf 14832771233) (lf 8117423153333391573004) (lf 14832771233) (lf 14832771233)) (lf 3211543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1117004865827602439) (lf 11745435815) (lf 11745435815)) (node (lf 13490512067) (lf 9371783757939645825076) (lf 13490512067) (lf 13490512067)) (node (lf 107598678058756990325784612) (lf 8191102044336818536462) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812062219) (lf 3178841) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1144052852877934716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 927853680135880780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 8117540252421261557782) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 6711623708) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 1135043453861691482) (lf 14832787653) (lf 14832787653)) (node (lf 8389566565) (lf 8191147093527231856678) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 1135001673023848492) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1116987273641672748) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 1152999579327774732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555359906676926) (lf 8191291221909447508030) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 106501) (lf 3375413) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 1144027563506122757) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 9298122882434240004148) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 1153040261392826382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098436) (lf 3162463) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 927837185984806940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 1117004865827799116) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958095) (lf 8191345245313766752282) (lf 1958095) (lf 1958095))) (node (node (lf 810731505810817156) (lf 98965106622492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 6862972516317008347180) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070428668052) (lf 936826794463068174) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466033208) (lf 882808892869345328) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112087) (lf 95666437914670) (lf 12819112087) (lf 12819112087)) (node (lf 138551150149804) (lf 8855247898978539700270) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451407) (lf 8117261023746805940236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 1153043564893814872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 1144031961552699399) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 918836585276473402) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 8117288049742616723476) (lf 892971) (lf 892971))) (node (node (lf 13892706443) (lf 3457387) (lf 13892706443) (lf 13892706443)) (node (lf 26941189365801) (lf 1135006070465789980) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 1135020364117262414) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 1153022670414479392) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410069) (lf 131948911755269) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 9371756731943835041836) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 140754334040102) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 1153035865627951152) (lf 1007707) (lf 1007707))) (node (node (lf 999903581619568790) (lf 98964972798004) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228325425) (lf 8855355985369596788782) (lf 4228325425) (lf 4228325425)) (node (lf 17248805085) (lf 7674638245168773726220) (lf 17248805085) (lf 17248805085)) (lf 3162383))) (node (node (node (lf 1384583) (lf 3260743) (lf 1384583) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 139647037456474) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132727140365) (lf 9298122885732774887482) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 140750106034196) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 3375481) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833321) (lf 1117004865827602460) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 1080981565830103126) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 8117540257918819696672) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 783720902088310828) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 9371864818334892130348) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 127555966140515) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131196) (lf 999903583498125374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894308389) (lf 1116994971095728186) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 1080959575597465646) (lf 14161633475) (lf 14161633475)) (node (lf 17248755873) (lf 8191291194421656813580) (lf 17248755873) (lf 17248755873)) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1144026463994478599) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 8855355988668131672116) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040648871) (lf 8191147080333092323342) (lf 16040648871) (lf 16040648871))) (node (node (lf 11476770955) (lf 3293529) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 918828887084204060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9371873843126332932172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 846764701210902554) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 139646433181724) (lf 1466531) (lf 1466531)) (node (lf 16443482329) (lf 1144046255204073572) (lf 16443482329) (lf 16443482329)) (node (lf 2040053) (lf 1153022670817132582) (lf 2040053) (lf 2040053))) (node (node (lf 51129237069837) (lf 837765192095219717) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 1116987273641754668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 6493920523659648335884) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358969585) (lf 1153043563148984382) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1155205) (lf 3522869) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 117656670388310) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1116991671688183860) (lf 13490512069) (lf 13490512069)) (node (lf 16712081641) (lf 5903651739295679725588) (lf 16712081641) (lf 16712081641))) (node (node (lf 918813498284261508) (lf 3342687) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 1080959575597105180) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 9298276018015710412876) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040714415) (lf 7010555469509138186272) (lf 16040714415) (lf 16040714415))) (node (node (lf 1252047977019793414) (lf 112155286536199) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 101716973625493) (lf 783720899202629676) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 103364160151574) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905641238713) (lf 140750106263600) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14966841505) (lf 1135002772535476270) (lf 14966841505) (lf 14966841505)) (node (lf 8523341871) (lf 7600896323561772761134) (lf 8523341871) (lf 8523341871)) (node (lf 1576329145188270158) (lf 846764700271378444) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3178761))) (node (node (node (lf 139269) (lf 3473729) (lf 139269) (lf 139269)) (node (lf 11611234443) (lf 6711623687) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 846773496901402644) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3375473) (lf 1140973581) (lf 1140973581)) (node (lf 3288719377) (lf 963872580610506780) (lf 3288719377) (lf 3288719377)) (node (lf 12396716465226540187664) (lf 1144027563506303054) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419117745) (lf 140750106132512) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5973155865) (lf 136347495137285) (lf 5973155865) (lf 5973155865)) (node (lf 104465954128038) (lf 837764095402262572) (lf 104465954128038) (lf 104465954128038)) (node (lf 999917878962176198) (lf 999895880944042032) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056379) (lf 1153042462697816112) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 1116991671687872519) (lf 1318945) (lf 1318945)) (node (lf 175926021652528) (lf 7896134300734210031662) (lf 175926021652528) (lf 175926021652528)) (node (lf 14967054497) (lf 8560081960708442816524) (lf 14967054497) (lf 14967054497)) (lf 3293455))) (node (node (node (lf 1384581) (lf 3490125) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 138547391594596) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 1116994970223067194) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 1153025968144105492) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3473785) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 113255738097692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 9298239994716249522262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 6789194542823244169252) (lf 679987) (lf 679987))) (node (node (lf 50029725442059) (lf 918828891043889196) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622809) (lf 8855364991469339918380) (lf 16711622809) (lf 16711622809)) (node (lf 2040025) (lf 936853182742134846) (lf 2040025) (lf 2040025)) (node (lf 2089087) (lf 999907981544636486) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 1135009369739460666) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9150666020136072118318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153043565163249824) (lf 1153042460281896972) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3277083))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 927853682350473292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 9372080992216517935150) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 1153003977508569102) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3211601) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 1135039056419192944) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 9150666026733141884986) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 8117288050842128351254) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1144027563506122780) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 131948912345178) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 140750106165284) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426366930962) (lf 94567060504620) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 32439015923739) (lf 963864884968865836) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189211) (lf 990906273875329104) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902398014) (lf 999920076172542044) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3522861) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 113258623877198) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674701296663068655630) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1080958476085461020) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 9298122895628379537484) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 8191147086930162090010) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 138547391594503) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 1117024657037197340) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482309) (lf 9372081028500401651824) (lf 16443482309) (lf 16443482309)) (node (lf 8523817079) (lf 7674674293757002055728) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875818004) (lf 927837189676056622) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100906021045) (lf 9372026947921477763116) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810637) (lf 8117234002149041668108) (lf 1810637) (lf 1810637)) (node (lf 17249050865) (lf 1153035867104346182) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 122887) (lf 3359035) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1117010363385823237) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 9150666023434607001652) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 8191048004439824875540) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 3457381) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 918833285130780700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 8191147090228696973344) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1761431) (lf 117653515763719) (lf 1761431) (lf 1761431)) (node (lf 9002839869819446395028) (lf 9371729710346070769708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1130525562998865952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410180968664) (lf 1153025970023153712) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14966546575) (lf 837768495663366196) (lf 14966546575) (lf 14966546575)) (node (lf 17114325179) (lf 9150422825756193669166) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 1153009474932572172) (lf 1827023) (lf 1827023)) (lf 3326217))) (node (node (node (lf 598033) (lf 3195205) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 138546787336197) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 9150512904345811009594) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958125) (lf 8191147083631627206676) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 7583703081) (lf 1135009369000722460) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 8560145022098342395936) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805780629) (lf 138547391594524) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 7600977387255553949740) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 104466221916222) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 7674701319752812838968) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1319057) (lf 918836583665713157) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 9371873826633658515502) (lf 1597507) (lf 1597507)) (node (lf 17248788697) (lf 999902480765272076) (lf 17248788697) (lf 17248788697)) (lf 3277077)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 1324080283297005574) (lf 112156897542151) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 98530627489893313900199942) (lf 837768492777685044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1153009475066789902) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1144050653720461432) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 9372062984415078187066) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 999902481436360726) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 3506557) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 1117010363385823260) (lf 3959840787) (lf 3959840787)) (node (lf 14832836819) (lf 1117024657037197402) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 1153043561404153892) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627467) (lf 1116987273641295877) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 9371909854331165917228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 140754334580840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118554302) (lf 8191237178713918963774) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 1117005966212005966) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 963869282344288308) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 1153029266276384782) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 3244381) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91276186993368266130636814) (lf 810743593928343580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364581849158054887438) (lf 1117004865827717196) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194319) (lf 140750106083354) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931263069331460) (lf 95666437472284) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11363716796102272647188) (lf 1144050653250650140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269854691524) (lf 138001326899212) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66527500640313) (lf 8560118009296671146032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112091) (lf 95666437832750) (lf 12819112091) (lf 12819112091)) (node (lf 1135011022429913260) (lf 7600869301964008489006) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 5903651734897633214476) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1153043564356943952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171591) (lf 3506491) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 1135024762902249558) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 7600977394952135344186) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 7010483405318030360596) (lf 893027) (lf 893027))) (node (node (lf 11745239183) (lf 3342697) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 98962757812252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 113256409284686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312604388730732592) (lf 7969822190140798730272) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410071) (lf 6040027143) (lf 3825410071) (lf 3825410071)) (node (lf 12416606359) (lf 810742496966901804) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748167) (lf 140754334023716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058409375531192) (lf 1153030368069730352) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14966841495) (lf 963869285364187188) (lf 14966841495) (lf 14966841495)) (node (lf 1564847) (lf 7896125293534955274286) (lf 1564847) (lf 1564847)) (node (lf 17114587343) (lf 846773496364531724) (lf 17114587343) (lf 17114587343)) (lf 3260685))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 139646433181701) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 963872581550260282) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056431) (lf 8117396136133673811988) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 112156226453532) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 1117010363385856086) (lf 132505178595473) (lf 132505178595473)) (node (lf 958547) (lf 8117459193125526880288) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 139646903238684) (lf 14563942553) (lf 14563942553)) (node (lf 8120639529) (lf 8855355984270085161004) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601495359512) (lf 118759873077336) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224522429) (lf 1153025970560024632) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11208532131) (lf 102263507599418) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9298122879135705120814) (lf 14161584323) (lf 14161584323)) (node (lf 17248788641) (lf 8191210129628363997196) (lf 17248788641) (lf 17248788641)) (lf 3227927)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 1135019265209892940) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 7600977391653600460852) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 1153012773601722382) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5033287691) (lf 3211609) (lf 5033287691) (lf 5033287691)) (node (lf 8707709976289488486564) (lf 783720896249823260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 8855365009061525962828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 1153042460952985622) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 131948912263196) (lf 12148170915) (lf 12148170915)) (node (lf 14832787605) (lf 1144050653250650202) (lf 14832787605) (lf 14832787605)) (node (lf 8389566517) (lf 8560081975002093977638) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 1144008872278605868) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399648923) (lf 1135001672419590188) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 5682263784414951669772) (lf 1810525) (lf 1810525)) (node (lf 141304359002361) (lf 1153035866567475262) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 172037) (lf 3391797) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 1144027563976278094) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 9371909858729212428340) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960214593576) (lf 1153042460416114702) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552835723) (lf 3244383) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 963865983540641820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 1144026463994675276) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958063) (lf 1153042461221421082) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 102263641554972) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269451923604) (lf 140754333843470) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496542763149099064) (lf 891816092124102704) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14966595735) (lf 1080959577006932014) (lf 14966595735) (lf 14966595735)) (node (lf 1564735) (lf 9297969756748374245422) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 8191048000041778364428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 8560289170271767347292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204807) (lf 3375425) (lf 204807) (lf 204807)) (node (lf 11745468587) (lf 1144031962157006934) (lf 11745468587) (lf 11745468587)) (node (lf 5302214723) (lf 8855355991966666555450) (lf 5302214723) (lf 5302214723)) (node (lf 909411) (lf 8191075026037589147668) (lf 909411) (lf 909411))) (node (node (lf 13892968591) (lf 3506539) (lf 13892968591) (lf 13892968591)) (node (lf 3288719405) (lf 1144013269854748700) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434569) (lf 1144027563506221134) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347121) (lf 855787294031331360) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893717) (lf 131950321729564) (lf 5972893717) (lf 5972893717)) (node (lf 12819259543) (lf 7527109346167288709164) (lf 12819259543) (lf 12819259543)) (node (lf 119311441649815) (lf 103365904982064) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 1153040263674527792) (lf 1007675) (lf 1007675))) (node (node (lf 999903581619568782) (lf 98962757812231) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4228325409) (lf 9150503890549486485550) (lf 4228325409) (lf 4228325409)) (node (lf 14967087265) (lf 7969786150348663422988) (lf 14967087265) (lf 14967087265)) (lf 3211535))) (node (node (node (lf 1646727) (lf 3342663) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292748) (lf 131950321729636) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132458639373) (lf 9371909862027747311674) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 7674701299961603538964) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3408249) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833297) (lf 1135019264605519900) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 1135024762163855446) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 8191345248612301635616) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 783720902222528556) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 7896134299634698403884) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 17181409379) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 140750240579646) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528894341157) (lf 1135009369000722437) (lf 55528894341157) (lf 55528894341157)) (node (lf 945866985711370435) (lf 1116988373153300526) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17248690337) (lf 1153035863212032012) (lf 17248690337) (lf 17248690337)) (lf 3162395)))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 963883575726948357) (lf 1368227) (lf 1368227)) (node (lf 13893165251) (lf 9150503893848021368884) (lf 13893165251) (lf 13893165251)) (node (lf 15973810374) (lf 1153018271159943182) (lf 15973810374) (lf 15973810374))) (node (node (lf 13624254603) (lf 3342681) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 927836086473162780) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 963882476483821644) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 8117288053041151606810) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 131948912345116) (lf 1466515) (lf 1466515)) (node (lf 14832836757) (lf 1144050653250650212) (lf 14832836757) (lf 14832836757)) (node (lf 16712114357) (lf 140750106181670) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888187405) (lf 837765197128482862) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 1135001672419672108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718491165) (lf 6789068428839538032652) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249067257) (lf 8191291225207982391364) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1220741) (lf 3227961) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 117656804606038) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1135006070466101300) (lf 14027399367) (lf 14027399367)) (node (lf 16175145161) (lf 6493947549655459119124) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 1116988373152940060) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 9372062994310682837068) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 7305703374689027883040) (lf 1974385) (lf 1974385))) (node (node (lf 1253527) (lf 113254932381701) (lf 1253527) (lf 1253527)) (node (lf 103915996881045) (lf 783720899873718316) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 103364428587034) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185305) (lf 7674701315354766327856) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403111055) (lf 1135002772669693998) (lf 10403111055) (lf 10403111055)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967038159) (lf 7010483400919983849484) (lf 14967038159) (lf 14967038159)) (lf 3211529))) (node (node (node (lf 335877) (lf 3522881) (lf 335877) (lf 335877)) (node (lf 11745452195) (lf 9060515930) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 7896134307331279798330) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7010555462912068419604) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3408241) (lf 2214731791) (lf 2214731791)) (node (lf 7583703087) (lf 102260621656092) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226405969936) (lf 9150666037728258162766) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107210014928) (lf 7674701306558673305632) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893333) (lf 136348368306204) (lf 10268893333) (lf 10268893333)) (node (lf 104465954128022) (lf 8855274919476792344620) (lf 104465954128022) (lf 104465954128022)) (node (lf 999917878962176150) (lf 140749300326448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072701) (lf 1153043562209460272) (lf 2072701) (lf 2072701))) (node (node (lf 2214830105) (lf 1135006071070359604) (lf 2214830105) (lf 2214830105)) (node (lf 175926021652512) (lf 927837186790375470) (lf 175926021652512) (lf 175926021652512)) (node (lf 17248805073) (lf 1153018271025725452) (lf 17248805073) (lf 17248805073)) (lf 3326223))) (node (node (node (lf 1646725) (lf 3359055) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 139646903238756) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1135009369000984634) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 8191345242015231868948) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 3539321) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 113256409186332) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 846773497975144484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 927836090164428844) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 9150512896649229615148) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777817) (lf 1130525565012131902) (lf 1777817) (lf 1777817)) (node (lf 69826975227999) (lf 140750777450566) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 95119098552483) (lf 1144016568389681157) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940559313576148996) (lf 9298239972726016966702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153043565163184288) (lf 1153043559793541132) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p37129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc39686e10dbe1d1c1238103089605c488e8d8f223e09ac1778289050a34c46a780350462361431d88cb120620340fd81e91aaa0d448138d8122430ef44da4d85885e10d46c28d8300aa010c046511f8eba0eca88eca7f1502023288dcfcb07b944662ba855e91531cac2d985010b1e22a445f884f123a0e3432d878aa22f16d4665511585de1ac41665113829e05742a45111871a44242ca4539845a07e2298c5310e0614e2887c3f307da14ba886c68d0ecd442e19183212115427e3ad86bb213d44264288861115541be3ad86b30f1d41263ac9048912323ec44848d18cca1b1483788d0a20f22fc44151059f46182c78751038d3e16cc395909aa203040c04650118eae05fc2cd9010a1ff218442850fd85ae0ad287dc4230c3d244e48988470f0b1d4c3c286f7071143e68028904a1ef1b1c16982c8a1eb1d743ba8705073521fe482891510fd42068099080a1e73efc878c247070543be17d8dd8a1db0b5c1f050eb88ba124a874c4490119439e40087f792021fda872d03d00dd20fe1b9880511e620fa871c9170f05210e45d8842a1c314042a450df8ae6405a3ddc7bb103d437634986dea1b741343c150d98d3e1e0a86bc6b10dc9235646a8664a1ab1ab43c649078ea21cac3c347b58f6a241a869c4d50d95434618d905ea09b16743aa8913122e1eec3da8905114641343298766a107098484150cf82ea42e2835c75508aa1a2c83550cd84c219e2865d08b0cf1432606b84cc91431d5480988a12101431e12d904ea02f14142af48a191421e0c3dd86eb202d431648a88a0a1031d542c8858f0cb242023c4c7530f11430e2118fc0a1831a943c450bf920e242442c50138ea2244c48b87bb0f6a241445190129fc31d747f050bd84ce063c83fc3c520fd42ee3908532a09f1d7418d904ea1731d7418d83c5073942de2838509006142d60a381d4a167410441450b181a20be217fc24905f10bee17f808305f542be3ae83c70f2942b60a38364a15722843dd88dd0d9542a60a38562a14f1abc33c50a588ca118c01850a38d6a108c31250a188ba41b284fc3cb0f1d42761e8878ea1373f4c3c150998f76234433250978ed242563328905122a23423dbc7b71151424e2ce8760a1070c6c0ba875d2105424634585990ec316d43a9908f0ec224143dd88a112263fca847c5b508b21a943a986eb0dde1e0c800858ca11b2424451508b88c2117c0185001a002228a844c0a507ea0484018508787521a6414b42bd857a0c02842c2e30d8d420e1e483a2a1031bd43c1507f8eba0c6c1d1507d8e5616dc3c1487b91ca21ea3bcc5ab0d2e1de283dc68309aa114c056847ca0f3134c26650778d8e41d6483890911bd1ebe3d787d5019541ce7e488dca0e31a0c82a86c7105241be48a88dca0db1a6c815506b922e1ed445189130f7624142cc87610dde1632834c69f20cf1d4c3c2506585c61b2a831cee91cfa067c6f8506181ae09841e482cca0bf051c1af505da082244a82dc7bb120a1d8a82cc7090ac9414e3a99052a0af094c1585055849e0b6415848d391a61992829c24f077a0b5c3c5903f0561414633288a711ca2352827c3c507353fe67fc878aa09b1d542ce858d0dde1d92825c2a309611e0e3a98782a09316a43908772a08f163423e887990f22282822c91310f3245443c50439142410648a8904905b239441642b98ea6094c1df82b90f1640fe41688e5123540f646d87c2a0770c7c385811d06bd0d2e020823903de081a1a0c3410e0a0d2a05dc03d051202ea81cc7e30313240c4014187831200240c341198232045c3855037862a0e6a81ac6b1018602ec349809f04c619e2778c31306bd3bb601f8313063e04d2775ceeb1dda10ac7784eeb885a10dc7755033807e05a4046503183de08121a2c725068940be02a83f108ba1092260c4c107e21092816c43d087e124a815c75d04b619e2814c6b508ba19e2813c053047a0232812c1150269408e08a8169026915662ac870aa0430154221808ca03f0a3c80d501d8d360a5a80dc03d01754066481880c90e3240443844f189e2023280bc9050ed140563a88847109e1eec3db89051152404e2c785910dde194c3b45011871e1bf42c9500f889a0232806d0090ed2402e48287bb108e23ac1c4865f0dfd402632786550dfe0e2447788fb1095401e35e84d0a00b24544235003837e0d92800c7b5122d3ffe0a381da9ffb107401842798d1e09e27fdc753077e1a9c12987891ff33fa41c64fdf8c0a1c643448fde9fef051c2af4ff5862a0d227f9c7530d4a11643c186f50b193fc6128838c90bf247c1f087b98f72217a7f7c31b0e153fb63b3865507113fae38b868d0ec53f963ae831b073521263a98fe50f7624147ee88490f6a245c3c387890dd619343b14fdd87161bc47ee4fe9922e3f9e48488489fcb1d4c423891307161bdc3c34279815a09e27f1c30707113f8618d826107353f7e0fb86169fbb0e3432a87629fb71d4c45088a30f761ed448289170ec219343c14fd98faa24044424fd78ea61e1c48b87b5114611543478fd50df216327eac7530d4e093c3c28fd38cca245c469c90911a53f46387868b0ec53f3e389836d0e693f3616b86a7077a0f743c28fcb90ae3f2648a89129f8f1c843bd4fc58f6e24727e1c0ad03513f0635b82210c493efe040808706053ef612982511685) (ReplayFast.packedGroup 6 0xff21fdc03b07f50ffe01d83fe816700d405940af806a02ba058c035016102d601a80b48277012409d413d809204f209cc049027104b601b812c8193011c06440cd808e0332107c04b041d0836025820c8423012c108412f806e04ba200c03b080104ae01b812a882301342084413809a104a207c04d081d1e1e3a9878687d724241f5482192122082447c909118520c648a883091172454447486b91b621aa40cc8db10311f3e46d87ce8fb7236c3ed487591b6222a439c8db10e91f1647987c4802b23cc00a486991e621a240bc8f3102d1fbe47987ee8fcb23cc3f2486191e621ca41ec8611079209e430882690fb22fc43e47ff917e1ffa466c8e511a9231647288e2917b23ec47c483991f620e245dc8fb1189215642a88bc91672154459486f90aa21ba45ac855119d227e42a889e911b2154446487790aa21da433c8bb119920be45d882e903722ec40d480f9176203a3d8c9030f61218e48188668ff3240c3fc431192020c423d6c9010f5920ce48088b49027240440946ff91e21bfa418c8eb0dfd199646c86648f8f235c33243eb90c60faa188c83106211f16419831080df1f1c03747bf8f8a01ba3dec7bf00dd1ece3de806e802b1ecc00a47b18f6200528cec1f30c2d3fe61df86a70ea605fc1298ff890a32144430891f0f15228e48b890911461652860c75321810e263ab838887231d5c1c8438b8eae0e2a1c7c757071d1da63a887688ecf1d443b34fd18ea23f423c5c7530f1516463aa85908b2b1d542ca458d8eaa16322c7c7550b1d164e3aa85928c23181430846158c0a1852309c6050c25185e3028616a2fb1a548be51498eb645228c2c4e3230945fe349917ea2db1a4c8b6466f8eb219ba88ac257222943563ad90d4817703ec05d4fc78eb23f1a843c25b210d418635e90608ef31d643bc507d8d4a41f281bc75d206d130602a84c0a06308e48185023807e408a812c03f2049466e04d901e884b015421247918eb61e423c7c75b0f1d1e4e3ad87928f1b1d6c3c647958eb61e52102c04104090e8e3ae83a28eef1d643bb40c1807a030205ec03d017904d601f813481b3013c06c40bf807a02fa061c03d0185080e02082028413010410442078082081a203c043080d0e6e3ae839a873b1d741ce439f8eba0e7a1d0c75d07413fae3a88fea8ef71d643bd47758eb21dd23b9c7590ee5464e3a89192a2b71a548ad47ad8f5a00525d2cba505be0b8c5a24ba597fe0b5c5d24fc584ce0994385850b8a1614340184d839b060d72441c7530d4a12c43c58fc5110546661109166a32f1a240fb8272a32b0c6c1e290aca3271d543a98d18a3231abc31e90faa31f01542b1517d85ee45f27fbc5c31fed3c8e71582a71e45394e1be8e52a31b1c742ba874aa317141429a4d318e3a34c28c4d1310c0539e66f68e79033e3b8a898c583226136d60c9819f1b69461e2c28600a30b1abc22e84cc9ca70dec0464e519ca206840d18da89ca339fc0cf8df89c07394c70184a51ca1460e6df8e4f034a3b8a8c0c603036217e28bfc6af09c61b922c0c71d0b021d1a8bec6af09de1b928bdc37d027e0d7a274c6af0c8e13a436f505b8ea2416a460cfc9118145e6129916f877e45ba8bbc597108d45be35389138ea2244a423c03f008645ba3ddc7bb108d45d638a86850ec71d443b1517384b60a628b8c3bb1eed20964728824a2df15f4298516d807a010c27a849ca2d71abc27584cea2d33f2c1ef47658ea21d927f1c2531fc5459e31e914684fb09f433c516584160b4c15851638d5e13ac37251618c7a1aac37050418a0216cc2c749138ec64104489488191ca22028afc3bd0776267a74ec5b30f0536ce6d98dbd03323a726d9c193033e36ca82dd05b108d457648887b907b9153e2a7870a904707dc41148c7860e0caa41dc32b118e239441d515b807a010417782570531208e38c86050d120b5c127861104e6231447d8822a2b3277c8a9c71f22a5450616b9140a2af1d5c1298389056a20b442651558c7a45428a9c03f00820c4c8a94829922a20a28a9c379068d454638e913ca29f1ac48a6c26107860b428a5c07900fa0be28a4c6ad0f1d36ae01e80410dc219cc14c4da5807e00f40218dab0c1636928a3c6ab0c4145168028856a2871abc27586dea283093c158513f8aee1d1a89ec57d0e8d44ee2ba855ca27323944634d318afa14d23d7c0470f5d032e02380ca8f8323cc3e0806e901322340f188551011137626e8d3100dd44de46288fb121544d60b1808ca26722543f5c9010fd544c62c2808c8e0305b438048ed921223b437f480583c620143f7512f912e1f8e48187e2a25b10cc2b847cb821204ea0c4c1890f9544ae2c29124a25301440298364a24f1c64477c8fb11de1bfa892c4fb011920de4848836913323cc44c512390021f5648087d4a22f2264402c8f3100940f681e911719e140f62d985b719a919be31e866e9b1f240c3e54d83839e0d826a7c14706c120360b7870181fe0232337c80d224619bc38086e10dbe1d2481e81031a9e409c3104d4f8082010c6c78d4f0c16360a891c66f0e02191c36f844b0e8d447e080808c901b20346bd503d8e021d1c0b88748901b2034380857d0e953616037903d1135203631e880c9b03169c24c4d319a621f026aac8991a6323cc44447c380de1f0c46d889b0ae120363ad866f0e02)) (q (ReplayFast.packedGroup 6 0x1a8498291d0a6230b8c363869d0d3e48c4561530f86da0c1c47688f70e6546a60f391a8a61b0914104432f8f4a40d43ac85a90afa412433d8699152e2aec90d8aaf03ee0cbc41ec52f0a6214248d2874a865f2aec98583f92612185c29988c9024620f419783050e154c2e3868abb0e2a1c4438c8ac1157e2abc2be87a524354c2628387470892101a983c53106761d2a982c5c515694c0e34f83bb250d4c061dd825125054bfe2828ff6a5fb1edc4878766a5f745141ee48e78eb64a8243ec87d11cd4be61288388a5ef094454b52f58c4e0b4c36352f38f364122924c69f0e4e18a49249066a1d7138487552f1a2ea4bc28d7c91b123244e445e86110e6607cc8d752e1a5c2246a978d2ef0b3a2fca977c67f0ecd223e44788dea4ff49fc48c52ed8c524bae30892e70e654ba6314860ea5cf223c47b5223a272488a972cfc920cd4b8e41388e8a5c3231436352df86f23bc296ecfc90f05484e3ae9212a49341cc3624745884a40bc924411d8e8a0d54310411b823a046c38552db88ba1af496152d98022002425280cb081e21dc3ef52d78d6e0b2296ac109025912763338671092d125624e866b09294b4e24884850cf12026076880909b5121e2438406a5a319b433b8498a59f1d041c152cd8216064c09544cf90ee1fd2265c4cb099d20be359879485d31efc41782e8a5970fec43787d2a47b021c91e52c98272003c10652c78602091c124874ea58b199c3388498a5871a6c90b52c190ae0f7a3d7c0950f5d4afe33f92bd8e2e1d8a95dc31306b94ae63cd8790a0b3051c82c90aca56f1adc1108620a56b1a64391877aa56712042468678a56308bc01c8049029e4392957c54102754ab628885210e154aae25d80d8823f047c04d839703214aa608f870aa54f15cc8df52a5821204aa951c12b24961f2a950c3130e154a7e19b8134a53b0d3c385529b86b21c2a91fd23f02554a663ed88b8a52f026c05e52958fd604ea949c091019602c4948cd8f0fad4a3e094924b02754a3618f8030a4d749ac3ec47fb821a061409d87ef0ff54a2e0c287f70f911e167e490050f094a2642c88571fce3f243c252878eae4a14466884d12361e12942c6f30df64a0e8338ffd9fd20e220a2c50b24c615740a28ffca503429492450e9808643a293fc8bd0e6549f62d991e0a4f71c9485b8534a4f319348335277906223d289bd1370c1d49d637b8388a4e7043409c527181c2037c760526f812a032a936c0ed01c6382a935c7ef027149a62d98ff8a4cf1a9c1298912a4cb07a410752638a16157a930c7090abd497e12982b4a4bb22f448c41f983d207e292dc4090a993fbe3ae8feea4b341743b35257863648ea92ad05d0ec9494e07c80c2a4a31ad4927c21f0c494936094924b8fc61fb2924c6b50cf1491e353878aa48b1c8c1d383150eea19b41d0524384624392920c70f0ec948be18d83c7245e48c291fc7cf0fcd48f60408300a4770f0c13083a28adf43942b752398e4e1e1a2b7c89b0add48de34c83a90ee948d61108364a4671a2c3b35231878e1e3a917c673074548b61298fcca4570e9c3ba52298d321dd2913c72524354836393920ca44b1c94385522383e6184287dc6b521f548860fb87190c21487e3538788a43b1c8c3ba48db8d76236a90dc3790e95486612b82cca42f095c33c521583ee0caa909c3151f8a40da908c4590d5212ca907d0a50cf148363b4920ba0ba1e1a904c4e108ba474e35a91d2a40f1c5c902c68d0ed1480e0bf88a8a4031c5c3b451ff8d1a09ca829c68b20a53f6e38b8fdb210147f618a839ca027404c3c34fdd8d523f728fdc6270c4147e622c8455192d47de38b8764a3eb22f439a51f3906224128f8c7c10fb147be2038530a3db100c29751eb852219e28f4c3a70ef5479e35e8678a3cb096c1cd51e3862a1c2a8f0c7270e1e472a8efc6850e2a1da28eec25b206d476e1328267216d476604e901aa3af080414b51d582da02328e9c42309914746359878ca39f05d41d151cd8d1a1d8a8e5cfdb0b1a194c32c876920ba1e0a8e4cfc90b1a19643c151c78ace10242a351c58c4e102430f51c3a0ba1d8a8e0c6b70c3d46fe1f68424a37b1d8c87c838aa377160c3218746a373141429751b782320ccc09a51b5a11a16328d9c3fb10de01ba8d8c7110c1d46be1b38342a35b1ed447b4ff188a63fc28d5c4e10b4e17e28d4c4ed0c01469e2d48532a34b05a409a51a384c20e6a8d0c3070715467e08c8134a257169c30151118f621f5a886c13b0fd61eca881c4e108ba132284ec68b0ed1425e8218764a08f094c82350718e1e415634585992022414e8218768a08f1da4820d0f9071940d634b85ad0ee540462808599201b11542c650098d723fce2e2878c9fe31d4412990969fdb11642c6439184a60e427f1c8910a8d3f7612788cc899719c42654fcd8eae44426dac753220524563aa904692131d4480649038ea23fb2480c4f9225523ee22a901091531d5c45448f985b241c2479c03d20691946328900891e31d447ee48eb8ea63f32472c6a720a50ae635382b891c716d47f948db8eb6427246cc1a11b69235e3ab8fe28f9701243e54701848e1c0246ac7532081233e3ab8ff08a7300e429c48c38ea2443245fc6a320a90e363ab838c8c1f18143074129806e04a20fdc03903f507f601c81fc83f300e40fc43fd8076) (q (ReplayFast.packedGroup 6 0x81c1a582450c4148ae19082650735486e0b38134a3eb05ac8124ab58e224ba239dc73b0e151ba6028804f03b5154e99b8ac3065e2b043748ab70e56154c98c8abd261624bc498831b078a2ae428085b320aa472c55985970d2613d48fa8ab50746096c13392d12036079c07881d6956b4c6455e930b0dd22adc2d9905515661a4c39585010eba05d41cc921b08a211742ca93491569486e98586790d3a4c828fac39d073606340c7867704ca00c42018492a32305d454bc5010b2921fe8fa89188dd31ba4559887f15711ba654b8ab50aa64c643748abc90ff4cdc5619319157a2a5c55a832f1582154c985868b0b321da448588bd0a0a21fa557c24b02da4b3a54bc505266e2b0c1978ac126724d143528fef265e1e0a43fd30b232243ec99d8abf0c4e159c39387308dd3117427191d28ab34b7447a4209848608222a9d319157a4d6c2a987250ab22b04348922a8ab31ba42ac8aba8dd31ba455b9359158621fc9ae8abe8ab31a149ac8ac310fe2afc3748ab70aa61c94393831526322af4985875d122e1ed454b91af0c4e1aac2ac487f8aa64d6c38f887f24352a5e2a983a726362b0243fc6e90aea2ada2a9caaf26b64d6456186e9156e4c6455e935f157e2aec43f8a970aa62b0434892f7a2ce45849b0823b25ed154e34481f70b5e4c2c7f5890d121644e441c86110c4e1aac8c8861f156a154c352874f266a0d9c37b832a90ff1ba455b935f157e4d6c9ac8ac30b5e4c6455e930b0d2a48dc56086850d56464431e93610c3e40ac55a84d30812114435284ad10fe1d8a9b1c9170f6a45d291bc71b246d4d86355863d0dbd4d7e1978ac1268a4d6456186e9156e4d7639385af0f061a942e58ab48ab3156430f535ba6322af43d486e9156e4d64197935a8ffb1f6c3fe535b957e2b0c39385af26162b042df8ab50d4a4c869909334a6b31ba42e08ab6a6af469429a5355874e4872912c50524491ba637485c915854d4e34887210ee94d460ba934d8b2a4d263db891d20f94d1648b87b526891ba639586e90b5e1e0c48b87b5065e2b049a2d17515751ba698c8abd268a1e843748ac2a68b1ba45619343879a41ba374c6a50b8e2ad2373c6e90cce1b9a99bd319263a2af2998c69309ea1b7a98ccab926624d1498c933715861ae455a85b126854d1e8218592a6634d142d79330a68b4cdc561934d26a2241486293190e1213fc99b8ac3125e24c422c859502ea476c9a353438a0a2ada99fc8c521094cc699b90af15854c669a48abf266e2b0c99f931926614cfe35985af215d4cc699b8ac30d6648c49859345156e2ae41978ac126922afc82a8ab32686169c394867f0bb64d44486890b227222f499f87330a5e0db49985351865e2b0433f930b0ec54d3e8e6907521094d3655a934b8d7217148574ff38d721e7c7f9534986361d7438e870aa68f0f1c1d15345a66e2b0c2e09343a66e4cac5614ecd9d823b7c1ea8ecca683243446286c4a66f2ae41978ac10cfe4c2c3b1869f065e2b044828fc91d3a2adc9a08931125e143499b890d0b7e231433f842321f6189c36284d323a6494485253418d3e24147e48e9d156e15cc34f8e9d1fee2ada74ec72b1d394cde1978ac10cfe4c2c55a93370a0a2adc8e1907ca67f0fe4985860f15754cde7f793370b5e1c0c99c8ab5157216cc55b933d8ae64cee211855ca67316d455c5337865e2b0433f869f26164cbc99ad1c30f054cce3148730a6631c94557532f8e4e1c7455f532d8d2e16b47e3532b878e20ba994c71d264f14147f7532587f2183a991d0ff123e419a990c68515754c7e55b85b315710d0e3928342a63b1ab43d09230a5d71a241b681f725d54b9e9738610a6374c2c1d291cd152d4c5e1978ac0a153172c8545305a5ce1cc2197c721065d4bde08182f8a427419c32d8388865f0cbc55c4fb78e6622f447046c385c609ca2c4c36d118d0cbe2c4832f157e4c143d39319157916261978abf260a1e6c56187a7157a162455886c30d3e3edc8428a9707524bda842c68321093ede393930b125e24c447088dd117a3f24399878320ce0db42d983b7155e2adc1d392128d871a7c393930b0cda19ec34c876d152e2aec17186290d8e238446e88bb1f92184483381f7076e40dc5574589a60a1e9c55e879b15861a7c1978abf0e4e0eec833891b118a162433d8699152e2aec17186290d8d1626982879b15860cbc55f87270f4e2af434f83bb20ce245c7f38919117a246c462930b0b12189c399836d155e1b0c7db92f78b521dea7dbd31707564bda361d3050f4e2af43cd8ac30d3e194c22a86c715660b8c2d58a9707561dea2c4d3050f362b0c1978abf0e4e1e9c55e869f0776419c48b8fe72636198c22c8455156a2acc27085ab0ef60e241c683070b1616242e38aaf1f5a3edc1d586c305f63d6298dd3050f362b0c1978abf0e4e1e9c55e869f0776419c48b8fe7123222f498585a90ef64c5c1288a9707562abc1b68733263318a455d531787764c0c1c48683060e2a5c1d58aae870f197c1c388eca60b4c1455e93118d224122982d3050b521dda982d03515661a0419790490d321dc454b8abb26222ac43ab8251157e2aec3148605152e1a0435f82fb05c63d7498286c711be2084469846f04ed4c4655f862926160e9c9888aaf11c207dc45d8610a62b426440f5313a4ba419a982c69f1586) (ReplayFast.packedGroup 6 0xde495d527181c649c2936c0ef24d91f2e0a587ca9563154c55854038f4a500a988c7a726214e2e04c938a80af011c02b536981e24da28dfc3d30c3919be21e91be8cd319a43375031808240c2a21c6bd01ae0b42a20c2df25f5504616f915d257d0c6618c9410a87f13fc7f745898e26162297dc3b925f64e22a1ed005071148761d5921ca77b0f1c9de543b8b6a1642991c3bb02fe4c8c1c65439a0021e2aa1bc64d0caa4a0aa1ac241050e0c0aa19c44d0db609243255431886e03bc3d9542f81fa030a296c6970ef5146628c852d0e1550b60458085060150ae02481510f8150a6115860b284f07a40fd40cd894e0332a12c66b0999508e2bb8562a843042c0ab941f833604aaa0ec6950dc54f6e0ae93da800f00ec43487c1000e0feaa0dc0fb27e53f6606e8091094e4e547ec84daa83319cc33b84d0891703f42459296a52711dc94954178fce04b205fc0fd017d403e124900ea82b02940518678a827029423352cb81fa4b2aa08c3170061503e357845d0d2619e223dc68b08aa166423d511f82c2447a99cd33907f550363ce90d4a3c71d748f1540b88a611eaa04c2e3239a501e83a86caa80b0b7c36354038e3640d2a00c7030e954ffe298852f0e4a4092935d26f021a49aa167c7d50fd6032c0048138858f0b3c33982c6a7fb1a8c15a53fba06e1c8c9fcc66d0ef54fde48f8788a7df4fbc24953f581f24fce04d901aa7e31c3c99a40a7816e097405353ef8d36406c24a53ed8d56187a9f5c1f71dfd4fa60c287f70fc14dc60849370a76b10c41f484a32769210e0a592a4817f122405f437386e6210c09c52a9a73a1092090c12125514f9e23a81a527cb024406e80b08b73161c2dc53e3807610c487253e1893e49ba0c4c18901614f7e2e38424a7bb110404653db8e5e15c29ecc43f097610929ebc46909b521de43b806ea597122405e429d88e64b2c9e34295852a19b414e527b9006078a00cc02500420064015927aa7ab064c9c253d382de12fa9e8c31f0e154ce699c856ca65f4cbc0f153cf913e15b29e6c19927894f2e07c80bca79303e480d529981c6129c2c380cb253216ea9e3c0e908e602c29e2c09301614ee60a993b8a7870534402813aa6ff092c046484390861fca9b8c14b26fe4dc29e0c0dd08e6129c94953bf81220374065435786ae1c2a9dec79d22914eee2208424a77304249bd53b7813203c405e53b58a8a103a1a6c34d0e154ece1229020a757363c43193aaa763136c444888510d21f541fd800d01954ebe289852525391e4e35c8792a75b092c1c153ab88ee068c1fd800d01614ea600c802101194e9e00b801f01194e9621584a309b54e8e00480b0a74304d438e8118a73f01341f491b2a73b1ad4310539b86764692966c15325994e660908190a72f0cec811409d813a027c33c5395894e032a98dc2ad019108e611c931aa7270a9c064536d806e4db29c8c09108e602ca69bc6951a6d4e3e2d4938d8e421dda9c5c0f1203512fe01e80f9011912de25b84bf0cf14e261dc88d6a56b1c3c3b144c7877609443c242c187564ad215dc4c3098e19e213dc2bb058219e2138c2710caa09ea88bc1e3222e15b29c3c81b041d490e01c8151009210ec9215385829a04344028138a25f055c095912f0ad94e0e28285750e3a14d29c0c14b0212066c951537fa49604aa9bec0f709764adc06c537b834240e60f190390255131621e84c5237d403e081900ea6f300ec21990e4a6ef02540645375809e01c41688300a6e7052c9b8c10902714dbe46288a6a6db43943f3812aa6d7010401e829a908343944208372a6d3026406c5367a1ca201c0f153658fe204ea9afc08301020e0a9aec08901160e0a924c67d24914d6e0a8811aa26704ec899856ca6b30374872405982be01620c4c18903c54d2634c9048a66f401441a5321804a04d28a2c0d1099938ae12282069b0b091414c4d3785ee1b92499c933126a0232548c92f1262023253dc445080d2776037886f0801275e48b8fe7071526ee32386de86170bbc3704125824a0c2c196461d8d72173c3ca455ba28a0f8208ec69f0e4e419a02bc04900ae381a08dcd850ad9016e333866d0599015e026804b1c62385c30d861d00b6015c3a3811d0e91015e02b804b1c2e0d547108d37009a38c402d811b0c3638ec1a58e130ab638d439789dd2642211619481351c09156e0258e1700ae0d2c7098d37009a38c402d861b1c760d6438592ad0a26156a02dc04d1c62012c70b861b1c76015c69b870506aa0d2c7108e1300b638d495685250ab738bc4eb8e0480b71c7453d872f1c5e277429683291c090166089813480af012c70b804d1c6234dc392855b0096385c0268e3100b2015c0b181651c4238d430d872f1c75015e02c80570e4a012c70b804d1c62014469b835b06b20d5481d870b1c42186c30e8219043e141c71d84250e5e38d428983470b8e010404690a509da133202cc0590096385c1ad8e2b044241bc4dd40598e4a012c70b804d266e38c202bc04b1c2e2a440268e31088638ec2208e35064a015c02d80590e5e0dcc422889f0ae129ee397860b14f54ce6435889a93af0ca430589d6a66f0d5430d874895230d5471049bb95220ef44dd455b8ab64a6a997c8030fc604a2990c15f02c638141948e20a63707bc10153198e4240d2974c0fb20354b7618d835ea59f)))) (q (q (ReplayFast.packedGroup 6 0x28406c50cb80a61d7434986b124ae098410d818d2195553639392558d4e0ef492a9066a19b1ac486640b38122037405954518d625142aa5c4430ac555263ad86bb2199551e17d8f3c8b9b17343c8554582fe3f323c7c3d30f1d45261e99148aa4354841d1547f89c651faa58c69309c652c2aa1c4e308ba125aaa0c3d30f2954fe1d49452a49b04240a5924caa7b5054a64553b87524792a9cd1bf1601209e41388aa90770db441d55378d66187a90bc699242d54d616f949487a31aec1e8553185be54c2a99c36d28810f462e683d0aa631a8c36550ab85be1a8c855532f83264cbaa63c68d239a0b5c12794c7121954be0b190f0aa5b093c16b8ed8aa5703ac11a9366aa534014a8d5527887615baa92c4e10bf5548e83f90b92a43096c1da551f879e43daa57d4af071d526e2e3949aaa3b1ad430f551b8cbe1bec1c455198c4e1c7a97ac21d25e91c7e38f83790e990e7e1d1839f062a0ed2a8bd4df1e555456381874c9b8706646e1549b89c2526aa89c5c9296d544622988cc9fe31a2c3548ff0aa1f1aa446654f1a4de0564a7848199032201aa31c25105c6233ca319480aa1b189c95b550b80a6015431255098cee0a62a83c20d10321fc2a82c1752169540e5c982d717e9540622a847ca9ff093c76c54dfa9be3d0aa7ed4b7157d53ee2b38734a9f3448c0f14189812603940ca8188a9ef03a431991829dc70f541ed8ee2a49b493409c532f8216054c99754f5977a43ec5df54a38636528aa79c31d03e6517aa78c43923e153be0bf8d16a9db0c74a3454eb89aa502aa74c21b2575539e0bf94dca9cb0f3c91a54e383260f7aa70c3cf20bd537e1eb8ec4a9bb0ee4129838ca9b71a2489c882529b609dc1fc80a90929536e344860ea16b170c85a54d9a11a3f9ca6bc59329ab198c1c654d38d425312a68c3cf03a9533e04d8190a99b08841b048c98c522322a3bd2b728ee3f02971d2e30d95532e37b832ca99304840c848c98d06184446488bb104e2384139865b0d8d531e412827690771a0c0fb862925da184437b883aa98b135436254c384a2233c171884d200a209442b948103460f82a60c23d058d3aae0c98eaaa97f164c32e88eea3f720b446282b10d8e082c8fd4201862e0802a5ec6b30c411ae635c94a484030964100429b8cd619dc14d54a588ba5292a5dc4591f9952e6020803d052952de35d83d187a21e52a5ac4cd08a22332235c46b0d9552ce27094b188ba1262a57c6fb11993b66056868f04ed39ce7398de5033e3b62a56c68f1199091e12382f8a957069476c54a984b60c541d283a0a3bb0e948ee54a788b21652869c6a121a5529627084cca9470f1c1d18673215d5286241848f0cf13a8e7a285871d454bb633e92eca93f11542c9549d8752431a447c67d0c522ad444786c6a9371174864549981f6030aa4bc6670ce2124aa42c69721d54fe67f08bfa9cf34fe41d04e3fa90a38fc0d08e78a92b1a8c3634fe187863f82a49c3c928e152462288678a30701bc44684da9cf338fc0cd8e989b4739e48c181a10346368a71fce3f032e3922a42cec51cca064c7524ecf9d9e52145d3548f80aa1084018548da47a43c2a45c0fd27e53ca611092d69d9f0b8c16b8c009d873b3c1ea83d71d850296052809b09313b3e79483d91d9d5226028804f03b1521e68b8ce70b62340aa42c2df168d520e0569314a9031a0c13b50c98d7a4322a3fc45d0d2646149c584988ccb115433288cd21fe229c47d51b59d3a14042d991b5122d51f66f48eaf28f7026c0605479a10a426446e452d8b5614b2911c6290cfa44e441288c5156a09dc23986ce852f18a4388867d25c20474169891b24460a5aa3bc24b0886192aa3ac6950dc9459635586e322ca451a8ebc25923ad51ce11092b706ba189c1b38732a5eb1adc16492f50c4151c61309036a8df0b7c970546d81a2132aa35c62927e151a612f821b03e146f68ba8905200a3f2438a8685237a0e3437b865b20cd519e34287150c21519634482d704ee518e0ca83e090b31c9c387885910ae1ed47e492790ec5518620f84c8a7e31a8c9f8545f843e07c2100c20103e113de0ee85fa89e313dc278545d8c52516e93f811ca66f092c32552e18d3e19f408e862925c116260fb92f9266e1622a2cc2d7049e465aa2bc79f0f1d43de35b92b70442189c87b54558d62095c177869505920d2c14b543d920a196ca1e545384b63f92a28c2570d2a19e2a27cfc1256e5136221842490bf1a9c16f885f0f114c5616c824f262a09da7dbcfb70d8d372e0568dcaa1eb1a6412d90f4a897497408e5449849e0b647f59447a32e51164138910a387470c833512589f24492a04d2bd21f2235a97cc30725f149961129264828b172c0a2533988664ce281cc15320714e7e214939e86e7053c1b9537580ea4dd29bdc15326f54c262889308a5d71c6497553078e3e4c1a7e2c75d1f89245622a8914a527037494954058cfe50229f8c67f28094f0e08693c2a533025494c53ab8e4e4fc29c9c0e527554b6604a93928cc3038c96c43878cc20e1a953c445254d4a1632b928491f31a8c47c53db88764f6a88fc051223d4e560719394a55f0544957539181c64e428d4c5c7235144f63cf913c87d7181c1f5543581f650d2243c44d090d4fee1d393fa814f11840534019826200620fcc22503f12ad633e8ab4a577) (ReplayFast.packedGroup 6 0x59fe2e294b6acfb1bf42ca50bfa39a42fc87654c58d425312b34c6052cd14d563ab9354acf703843de56498d4647c40239648acf319dc24956779e9a182c7825675843e08022a5c1370a95512e393944aace70eec8e156718442130aa25d44b266559be5f485b717bd59b634f8727121a242c48288c5117a3f24363873307aa0472a62c62929893bce77985f10be63be2779cfaf0bea3bcab35c70d0e0a556a8e4d0c52391482e39383bb241559a63448fdcaccf1a943538bbca417482c8ba566589a6180ab31c4532ba14976393959124ba4cca90fc3bd243d59863958b0eacbf41743c452758f121e1c32d9274898719dc26182d0acbb0b4c166565b84a6543ab2cc7a12291595e12d83a5209d595640d9264aca716d47fc56518b8e132ab27c5b521815936105939c917f0ef445f564b8d3e1e22b24c25305be45d485982b4ac6f58dc84e4ff18b3e3fc2a16d42d2c8f040c27e51f185be1a8c3a8867d0c0a0ee41299175121a2414488882d118a233480287b920ae497ca98953529ba0f741f0822b01c61284315926f02b247c287cd4dd21f24ad2aa0c6b32a8159163818ff6ac871a4c866485990b20f7a2adc8cf05ae156ab20c6a50b6a1e0aa1cc5b328722352b15c4592c5549fe393927f2b2158fe35086a317cd58f648688c527e158ee2be871d0e9558e616f90d2ac6f41d4a98563586da0f72b19c68b0b3e1d9ab18c4f509294dfe226937eac4f166cb13562f8b3646d2b16c36d0e261ccab15c6a5236958a634f91b4ac4f1a3c0568914ac4b0b8c86956238e56436242fc3bd10bd58861b3874cab0f1674b0152638b924742854c5b320a93ffe3938782883b0b7c1f044178c4e0d9ca8a40a3828e172c35e80d7079e3ffc0ec9587083a086c10a962124c642a42af80a3082e1c24166870106bd58860b7808d0882112c265441d879e172c82c90ad28861074131928cab0f035c35e810101fe561ab0fc57325fd446628291188057009c0158190a5931fbc40b92c8ac3b0244064561b8512506ab0cc71b0ee5585e1d495f2ac2b059c812561387b23dba929c0c1018651eca4c9253004a020409a8e3eac231a4c27a86e29b7736ec0d28e4aac1f11742718492ac1b0304a3d826707411b4e369809cac171a4c91d910b219958261309028ac0f09848f3560587e2119ab01c5010b623fb2b00c17524750b2e358825705de0b2aa71d4e30659564e899800102350b2eac982caabff16c482a55f18d2657c2afec10926d957ee22a88cca19b1d7486654ab833e52aaa37c3bd28dd033607180cca5b3038496c466188561982afcc5bf2b7156ae39595aaaa871a4caa152178eb2485aa2fc31d28bd48863449220a1eb0ea487a513d8e3a44f2afbd021011a013c26551af8e2246baafac0830c9557ce34c8fc69ca3054c9b64dc59ca23bdc72b81a51b8957c627a86e48cbf229445588ef21fe197c1c755ef89c61322af6c4d30931193e32792bcabcf0224af347238e4640d2af5c0ad1bd157a606b9006abcf020427e55e58c522c923fdc0950ff557863d095e0abc716fca9252778c0a49dc99955e18b824352947c109251d577e1298388a1a71a04869440787da101aaeec62706171a54358830aabb7034408255d98d3e1b12aebc68b0d0a2bc2992c6e30926189c992527991ee23d43da8fc924f1483e357920ea267054489955d582fe0e2aae9c627283954463459510aba3181434395cf8eae1a9c12988ccab9b1c8c3bb55cb8eae094434188ccab932ad499983f90ace14ba999c7112665571e45e884aab3b1d64ace547d82ea51f2ae2c4eb0b8e17faaa8d5ad0b6a5542ae1c7110d0e1842ae0c5730b7e17e290ec699243956fe12b86b105de0b22aded0ff123e213c3db85010b661e2caddc6590b2956e6282933cab6f1a443d39162ab6b2e4c0bf8aa6ab6705fca4fc59b293d52fe0bf94beab630e141d655af8d4a309aad6c6a50b6a1e2aad5c6a50b6e1e2aad3c6a72b4d56a635b8620ab4f1a945f255a589ea17fa904c5bf2411568e12782d91db152b6a56891aab431eeca40559fa86e470aacec6bd242d09d612782d904e9566e1c490f90ed1566633f8768ab2f014402781d0a38b114c36291c50959565684e905d20f94bd612f92f4ab274edc14c535584a65612982c629260a2ad281bc3a7206e19b49aa54ad88a652b2ac8c72721b1563e46a958da0023a72ac5c69f1d3952be1288683295d56267f4811ca797026c9e55283877e1a9c1299282864f18441938732ab0f432433b82ccab0b1aa42299098aa1f1164a874fe39fc62462ac1c4d30961560635393aaaaff1a5414c5279a4f21da2909cfc9200a484a8b7c2510d1a45baabec90f23ed41068208764aaf7093487b51f3860e47cc95e55798cfa2332946c31d251921261dd8848aaef3e147c6872f1ec955d6263881e8f331a443cc8772aae70db439388eaaae31a3cab34f699d863da2ab7cfe711a7546c469556d9f92207aab5c7272ac555a6020803f0691559e3528453250d5596351888eaac70ef4aae4fff879e3ffaa2ac3cf28a9558635784e30dc51bfe3a986fea0cb1a0c832555f917a51caaaec6a720cd556e1e79472aab31a9c92f55578d3e19fc8e15555849e5192aa9c76f1cc955468008fec9097212caa846ffa50a1bfc47790ff2aa3246490952858cbe4a12aa7c1d903aa)) (q (ReplayFast.packedGroup 6 0x437a513d6ed200e02342d794b71443288451356eda00e02342d794b72c3e288453856198f465862ab4d11d0b6e28aa513ca3d0b6e289a510ca210b6616c451b4a2194a616d45105419807e010c2b98530a0b31c941899568a00f16bca5b804f00aa506482c8a3b200e0f3cb74505980aa16bca5b941900a60f3c82c8a570b6229d2b75c05300a21c241b256e980a6013c33b867105a15066a0c96e92dd628942d98a28add716dc2da8a3eadd3015402980510b5e159438483cf06c9506602a8053009e16bc35e9419079e0b42203c43d080d54a60c6832324754d6615f823b2a514c8601a804726b1020e04180872642406a9f1c0e327c55b9e28985250e155b960108134adc714fcb6a538783d201949c35507aa0e04e2b70c10b207110be21790e4adbf1ef46c7819527895b7612590e89aab10dc26d8d550ad95b6e23a93e4adb353e49bb56d795da329c2ce8c9eadab04348995033849640ca947c14b251d57f60a595fc8fbb206c3ee56d38b322bf23d7c4db0f5e221264dd6d31936167464956d38b36167c66a5291a52202bab68c7fd03095b3e2b688950fd604f2b66c43722655b2e0d1814d03c502d623a80b4ad9303b40f156c784520832b62c7190e2e2e7ab61c04f00a60b4283ac6c720ea5a5ab60d68313c55afe33f86851a395af60e483a0ad774e9c80d56b986da4bea370c7a70dc15ade3d49154ad6b456c4cb56b3a44222ec4858feaad5721c4207515da2ba45d2a22d1cd288a51628d3d02524ad444635891109cb314142b98721234d371e6e38e59034636b26e3c1a11b8d091e07f82469b8f06946e356a98d1a4ad2b53c7ab0c0159b61da904eaa4354841ce54258cce50922e6c3c50f3e17328cac3b51fc143461e2919521a208f403d831b0eba59b49128382ad4b067c1f2566d807e010c9c155d585ae0b8c4db55bd8f4a412293ec50124f9192632386490119560e27084ca9f4f38cc2558fa6a9b33ebc7d584a51c713ffe3528ffea9471acca8553dd88b246d2858d0c921614ece33f870f2cda4ad290bc6b704420fc490b52098c7a187a888c69505de445437280c52b0543f602093b2a1d704b400781fca16b093c87e4f438d1a0ef4aae82d7049e4b9448d8917104a1ed413b81a30ecd3a8e38d8fee9a4b138424a4d23a222032a68dc69b21d5343e1ec8f7699f701549ee4cdf8d321dea65cc3072ba9321e18d9257038648d2593c6b7044248d40df82d08f774e243dd9458856f1bd42ca42af856e196c1574145828a2c9a623c25117fb0efc5d1c6a712252a1639595bc828b05146438d0f02fe2a141dd8bfd1a462e8c42790ff0f6e247ca6a8cfb188e166c65c96a70b6a482466f4c479a1e05fca1d95f919bd2e8e1dd838d23420e2c467865b188e1bf437b8ba30582165c83394d9122d2ff61dd817f0b3a567cb548905218a4014a6b4a859a4a0f4ca514145878a528cb558b271a4a343c0a28cdf0b6a2ff435383bd150a2e8ca9f8d23209a1e22542d6ab17fa0f14a518d25077a343c0a28cdf0b6a11643aa826b05ae0bec7a285c319f656ac48d96691a352a0e16b8f46828b2c9cb52907f04b62e8c13383c50642171cb558bfd294634946878a8515060bec1de82d71e8a3a8c2d98f4319f642d42f48144ad4b171c1e294a31a4a5aac5fe86a71a1e05d4b598d230b3a563cb5256b3ad562ff41e294a31a4a0ef4687953f17460bec16b8f450b665a92b55d257164e05d41e294a31a4a343c5428a832d56348ca9f96b319be05d41e294a31a4a343c2da96b50f6e2474352961f1d3a33eab5acd0f08b2165428096a4ad67495c0c68261078a41842e3944304360854852830302064322b55ca8515061674b5588d5287633ec0518cdead630e9ca3856af8b324272b56c35d03820d82b51c5c9105d528e2e4877d29461edc48792b92d46348ab55c7b7121e5aa6b5487649bc7067c6f156a98e2a346ab53c7890f0e4304353872b19be2ff48618cfa8f17196c3c554a39a4a528c64385c91a4a187466f87910f2a1e6c35d8d2317fa0ee4b518905200a577c3788d0f1a361a1484a56a3a2ea346aa51cd250c3a337ca5181752d461e443cd8d231a1e2c9c2ce96032d4b587c67d54a38b92528ab51c5af0b82187467d8d0f19be5a8628094a6a5c71a0435182d925c63b62b4fc8391095566e18387172b355a76378876289670314259569ba5f23fa4ad5569984a24c8aa6ac3bb0b661cac280817f0b2a56f4a6a55798c0a55e23ccc7210f3154a607a8300a8f31a0ca3c50958eae1d8c48689052a52596a82dc6050d0a42548ba4909a0b60e3a37dc6f90dda1bcc37d8908aa031a2c2cc95009ffb0eec489c9132d321bc47fe5699a0ce1bac48956978cfe1d8ab4ac68d04a2213c487859d02fe1da4b49c6f1071d5a4634387150b321da2b47c7b7123a22ac87f968d877649d21f8c6250c420fc4a264321864209941d152e58d4e43b485f88570dd64b92993c721264d5a2e1109442ab773f2486285010b6656ec74e56898a0216cc39591caa8771164a1d56878b3e1a2c90048518d4e0ef43c543918dfa1bd41df88510721567e37e86f50dde50f61dd9437a86e567ca1e8762ad0b075405081d8ad071c94020803f068d1396272914491cf1c9447350d58f424352af7c45d2bdd407612d83a52039437635690dcad0318149aa88dd2989) (q (ReplayFast.packedGroup 6 0x499c4f44ba384a62e8a8b7cbfd106201e403e8a1113160c040208a770e2a5be441889b7203a45e44f94bfd906251145fe89b714ee1c548b789f3062a5a0c16b83bd23952ff64188bfd062a5a0c1b396fd134a283416b83bd22b92ff65fe96fd13d12ff6346825117fa20c401e8043134a457caa189130d4a269aa22d447288a5bf44e4544590625114b7e89a4a88b1c5cb7e94451419511e41889b713b2093c7f582d7288e29da6d2c70f0e2e276a6cdc6271b4a366a97cc3bf11ad4886349869512f5472e1b3915ca2db446c3c4515b8d3e1b1a7dcc6912c313cd613083c31e5139560218f4b0ede3cd24f7cf4d08e6377a492c69f210920c64188e55007e010c7dc9383124a2934395915b122e1ed44f7892514f9456e03e807b00f201fc51388311caa1e0c34f9199150d24968e58043106200fc9c1915b124a19fc8b69177a2ee1d9a8e5d15b1062010c01f93830d0a27bc8b6c07d00f601e403f8a271caa243448288c51f9245b434f96232c9626041db825721ed45b600e944f1062466403e807b00f201fc5138e5514861cac3c383b707765c0c4f9515b9062010c01f93831062454c03e807b00f201fc5138e5523324adc313915b122e1ed47f5917513a9456e8ad96b313b2588c4e6515b94ee588c5204fb990623ec62d488469d070b4c8304e01809257f26e5c63d0e8d27be4188e55007e010c9c188470b2e169c2d491df14d2293450b8455236a1a7cb5b8a8693071c742be87a90e8d2496b7d8984906324944c189ef2e0a55a453e81f70e4a09ac418803d0082259c1da8dca93df380472a916d13061c943868703106224943478763120a40144f78e831f4b15cc7fb49ef93de274477dc3bb25f138064c187250e0a24941359569076a0f248d149839caa45b4393883112fe5434700870f13061664b57927d121622f4741873306ce0db418d968313993a0e72a870f0e4e01ec03c807d00fe289c7414983a2da3804387892513064732741c59920aa472cacf89ec9c0325fcab488311caa29a452685b30a0238044fc968f2b66259a700d56914d225fc418845522da29342808e550b66495c0ba85950f6e247483e959114622a1c52dc5c72ce1260ea8689251caa45b4393803f008624344859139117a1cc4399856706ce14d4384968313a2488452d497f807e010c28285730a692496ab4916d106239543be807d00fe260cb80915b0f56192c4928e012d6a42442cc927d12fd380601f803d00863ec47d28e011d0611dc7dc85d30bca17b47dd85351df616cc282819f1289249603e807f1caa45b4ab4883113065c048ad864b0efa1eac3868925150e5c14b5a836d2dfd24963868e550e4e42442cc96af24fa242c45e892512ff5c243148a4321f625fab84ca2b2bf22902492c7250e1a00fc01e80330082010c7d88fa51c023c447418fb90e621ccc2f68433045e0ca40ab8efb124a039408d5701932a166493e961f1301260eab4916d1caa260c8ad970114c24ecc53456b594fa18a4543556980fa01fc98896b4a2db20c472a916d0b2e16a45328a8d212228bcab495f9149155a639585010b66472c38a8a78a2db29e4a0c8a49106239548b68a8d26220514532869f08aa46d42cd895ea2db20c4a0c8a491caa1c548548a64a20b11542cc91b49063395401f803d0082010c03e807f1062284c2d3910514f120c672a8831141a1df403d8079007e00f4019801d008601f403f85a70a6212548b6941909a617c42ec84e10c9629dc52084252ad237fc7798fbb1d023e8c7d5815301ca18d49cf48319caa00fc01e8041008601f403f88310b4e4416298849522da50642f885d909c2192c51091051f7528863be8a2090631c443028e550e4e281c2b38573106223d448293330e6a28441b3915b262225ec50b86890ed23fac2cb8e9f139120c65048e550ea63f244458a0b2dda14048708787106204dc1db83052469281e01f80430a62165c2d48a0b142e49f43428a090ec257e4503570786ce5bc2886c04922193ec601e80431c023e942398fb0ae0b1c9439089deae070984b45497f945a456c4bf570194c218a452d56ff9caa01ec03c807d00fe289c93f56018a6217c424a4e559caa580403e807f2d6b192c95b569180f601e403e807f0c52447272ace552d221c9439089e315265ad4b7f8a1b0b3229c2b7fc59722d95a4672a969114365bf62d3916cad233954b48931115255a4672a8a7f14e21154b008a8f0e2201ec03c803f008601f403f85992d6a289cb6083672d224154485890514a622f486285050b1a14d437a94faad6b395453f96b5240e243489c950d2441580672a960114e1449e3029126ac033954021803f2706294c28088471a62165c2d385a90e1225bc50d8a932c021edc4879232ac033954ad9949f2c022802b7dd15b14ed5be6342867f14ed5bde3cd88daadeb17442f3878c9cab3954a5b85d511b5395672a94b69d3f00fc02187252d061c2429b4e55807e010c29885db11b5370e72a8dc31d3d390e6d08e4d032a390ab60c9e306265b02b79c3b320b15bc61899682a00f024406e92912c39289e803808d144e16bc9d393a92ce2035c35e83cf256e3f04110864b2886130c4238261219217b40c881d6addf29042d98a5aace3035c35e83cf09d645acb3890c8addb28242d98a0aa133181484c881f232d289e2d78a27028e) (ReplayFast.packedGroup 6 0x1c9c04b89df2e0e23aa04bc94d077a1a9c14d801b0e4e558c48d882d216a247c3dc89171fce0e4c135883122960b5c01f803d012e275482c83a712a627c41f08269119e037c9978d9c812f25341de86a70536006c3939563123620b485a86050d123f5404b8691049e0b5c158891f0f7220941c9826b1062452c03d8079007e01f403f83e104ee09cc06f846d1cba416424dc19f126511b601f804304d211bc7a6846d016259543e8446f88a200f4021876f093624ec237846d1ca909a60cf81a32aa639aa00dc3930a3a006c8ac8a8c80370a6c13588310d221b843488759072625341de829b049e09ac3538831002e006c53c89db0d121aac82c83a713ea09a4a48928687270a6c13588312296253416b83bd049e1a9c28e8753008255cc36e87590d221e8c53c86890f7607dc355909913ea3bfc7808451072619e23d1c69104d620c4370c7a325ed1b765468a7d22ce5164105881f1052450214dc94d0a3a26a45038a090d22416414d86dd29724dac169825b13ea271c39383bd06da446cab146dd935214744a68a07141241643488831130a25e44c887110e4e452c370429b935225345039059053625e44c883070e4e4a0a14dc51d129a26a45038a090d2252e401e8041053641640218a0b13aa276c39395631236288436e84971392574422a89d0944326a44a6851d140e4d4c5044a0b85a625341df89a9140e1a9c18392fb27120db4941884d21fe1cac416891f1492497c82b87890416451c85186d9286628bc2538f809413265454694b90d2a0b4c9b5905904b6277cb5c89f8940f26a428e89e9132a52e434a915526d61b6436e8a0704b627e2503c9e90a3a45644a68253077e1a9c9c4884d105a45924f4c6910e3627a24d4c51d262226544d496b7151926a634a894d0a3a00f40208727135227e412d83a50532277c1de956305a627b61b6911a93531c9c4a686a70a3a00fc01e8041077e094c9418785251255743788305060e23d448b89df1fce5a0c1c68a7d12ce0d9c1ee83df0e660b740ca932f1b351b861b69563123222f439986270d561b824a6c51d106226f44a69059075626a44ba49e98f461dd24d4c831135209ac8a589e90a3a20c44de86a52b6e269a4f4c831129a454c4dc87270a3a26f41d3899f04a201e403f807d00f62a4499189ae93532534418851d137a26d44db898112ea26a41d3899f077657549709153137126a682c894c930320c403c807d07560c04a5c494d906225344db851d10624c444de494d9062266c28e89bd136a1d4c03d8079007a010403e807f0d7e1a7c33e9121135e25340fb89750d322a444d483a9060226024d4c83100f201fc03e807b15221a644d789b50c0a4cb49b589a5049a096c332899e929b20c435f807900fa0c04418851d137a26bc890869f00f601e401e804100fa01fc4a689750d32421c54889818532267c1269322929b20c44da871900820b8c41d8f050f4a26e24a2c67d007e010c363860b1cc10a5634d867f007a0104021829505360b4c24d84970b2e134ca039598925f20c403c803d008201f434d825b06020a62386c3bf1745147649786bf007e00f4019801d0082010c03e807f128a14744bf870d0a62211c4c0894d092a192c26984e10be2176477984251f763c3c6ff8e811f46054c7d5823101ca4e7a4a6c03f00861c342988567128a14744bf8981108e24bc509925d14191c3628e897f128a24bc34f85a71276282c50496ed0e56436a28ec9450e3a1c342d3851d1426281c506470d8e3a1c34497803f008614c4a0c8567129a5a5a4c0c03d00865bb46928a20929b24bc4858905117a3f244a6872726665bbcac8494d925e1a7c5248e9d14c92516497894513021c34acc96af129926064a2892f0cfe1a7c4c09105135256644a6c59f129926a6387917714c926064bf8a3d0b321d9a4a2c945130224bc34f910513d21c0c41889ed1f4a26a24f6c92f0d3e44144a2890d118a587c524946b148127a64a289051f9224bc34f883112fe260488289a92ad629224c0c9051f9220c44d7956b14c925164828fc9106200fc02193831a62211c27f8597128a26bc51e872b2ac5251648290c5121a2094497869f106211548828593135225140ba817f2b4627b44c0897b84b641fa497c92f17fa20c449789b70d4e25ec392897f14864414530492fa1a224bc4f4875f2de527a64bd883122be26d438a89e8a2bf0c54b41836712f6457c4c2895311d602b437594c6a2bf0ef435383152d060d9c3ae897b0d161c548ae91c305ae1cac9128980925f00fc02090d10e4a24bc1d28ff4925f43444bd868b106224bc4cf89f10d4e0ef438a91c30e4e454c4fa492f92f61a2c418915f174626d449791bd02fe26ba868d20922de1a9c868897b0d16470c393872b2c3e5adc52452098e2a1c5c4ea516fa1a225ec418899b0e2e26d48ba89051f92448483386a5134e26bc85495f913514486418803f00861c9c39589b9270626a2868c97b22421c5441883bd13d3587c4d490a9135d25ee418897b22de5bf44d289c9077a2834342871710622694353940913d2470c39590d1141144864189120a2f31aac904516f92f62ff601f804313b229dc342916f17fa1c9c39581452706290a8b7c831077a26da5fec717106226dc35391c292f72ff4418916f2dfa2694506897b077a1c543429059074a))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc543868b0e7e1c5c3a886a900f201fc3ce846909fa1e8c00b883101b201f41558d35108e427448689052a224d5418089f31c360f1c1508e26855712bc1d78393150e1a2c39f87170ea201e403f879d08d213f449382a9055624ccac289052d5e2982499c3af106201e403e83011ab1249e1d78393150e1a2c03c807f0f3a11a427e87a30e7e00fc01e940913e60f344ab8deb1f2e39dc2cf819f1f2617bc76f44af80f201fc1d7879d08d213f43d180171062036402084d5095e249c6a58d4d1c2224cc1e98f0892671a0415482ab21a6561446e4927875e249c4188079007e01f418082df1cc5249e39f83af106201e403e8329124e0c0416f8f26924f249c1d78393106201ec03c807d06020e0c16f8f5514fa1d043058f52924f0ebc4188079008601f418082df1e9112be340873f0ea21c5c2578762908f00f40218e2d08ee364a257c4d50d021aa4229807900fe0ebc3ce846909fa1e8c39f890d120a220446286cb0d8a189c42384af081254da423c4d50d0200fc02082a905460a9cac28d531afa34ec6a58351065235923d1c01b075e2a2c3ce8a370e7e249c4858905117a43141c9801b15261c5c423859714e2580c3d14847803600fc0218847283214c45478a530ace5a443948730924f006c1d78a8b07262a4c95f873e8f3b006c1d791bf15160e4c549883113861cfc95f8905200a4e2450083c5237e006c3ce8a1b075e2a2c39f8a7f003620c44e1839315264afc48290052712280448688c527e24314412803f008618a4a2c8a8f132e096c698896f09fe1c2453891cf293d1e7600d873f1062270c1c98a93075e2a2c95f8905200a4e24500890d104a01ec03c807d00fe24bc88e9459132d1cfe00d89e3237e006c4f185c923a20e4c4ef801b13c600fc01e80430f3e369439f85a72c011cfe4e583af13b220c44cd82df00f201f4180839313be19fc01e804300fe272427e84d51e92375423b9636875f1e7439f83af0c7a276a1d7c79d075e1b6439f801b2292278a1d7c92707260ebc24dc3b129710ebe39f88311336249c4e383b90726277c387807b00f200fc03e807f229625e41d782d7298e42fc24d8e5c924f1cfc00d931d13c51e761c9873f13be1e744ed801b13c61ab43d095e121aa4cc44e685af13a241c44e4479d8e7e006c37089e28e7f0e4c00d883100f601e403e807f2d6e0e0cb2c89c315262a3c1b6911d0e7e45d44cb89050d561a5486290052712280412d902b0f3a1144169915d12de0edc96e814720fe5bf4529817514e2286c2cd87d18a02164a3d1d61f14a51e7601e804122e51cfe418804104d60b5c0fb914b1df91b863ce91488dbb41bca5e83512de119963b986990759183633e96808adf0c6c1b2446f8e324852236c83104a609444ba43939f624c442368953106226d400d807d00f601e403f911d072600f453b846f141a412434c900905fa261451584fd05b202b426a8dd488df0e4c98c446d872620c403d807900fa01fc23689b915224c44325846f26322692237c831262226dc31489af007a166c82485a90d3237ec056897488db4c442368605028a19f43518a650eaa257c1c993192092284c34c845529062642236c83100f201f42369311060111b623682df05ae4c44237451d8eaa1992237c3932692262a236c3932622006c00e807d00fe192c2368a8b2a6e40248e885c1084911b63148f608727006c4188079007e00f403e807f0f361e9c4e18a7f151e25bc54583010c960b7c3148ddd1cd216a40d28f5a85371a2484c4033877e094caa2401b80363ec4019401b8066006c4a683930e4e11bc48d8917123e20947f387b9077a147453b846d053627cc4c082531316233ca32895688db14741c9883100f201f400d8301006625340209087131655cc23689d88a3b0e4c418807900fa006c1808033129a0104a37851d13e2421c4c2957308da275228ec94d072651bc1de872708de247c3dc89171fce246c4128033003654cc4ea8981130a518c4a9446faac625321c9c07d003601fc325894d028a0ef41c995632c961cac52490fb145e16d45324393806629e4418807900fa006c180894d0082246c412839313ea421c4c8945913b611b61d390588727006c0a2894d05be00cc53c883100f201f41808041008619f448d88c52a6a59dc48f87b9122e3f9c4128605077a094c9c495cf13b6260482c89910eda09dca31846e85371c9c00d894d13e6025c4ec40338066006c4188079007a010403e839306023c1414d8dc88727147400d8a8705be2532019c51d00362a1c4a682df0066147400d8a87129a20c403c803f0082010c03e839306020ef4735915313be0ca41ee885d14fa231433e967722b50e4e28e8a8d0a3a006c543894d28de29f2019c0330537147400d8a87129a1df44188079007e010c03e83010f560b7c14d9383108e293453485d50b66399a14dc51d00362a1c4a682df077a1df43d5803f00860a6c0cf83e110ae3f24834872b2706293214dc51d12cd09a623a8f48806714744b382690a3a006c5438927129a1df44188079007a00cc021807d06021eac1de82df0e5a374c53e860d0c1654d46ee88dd11d21d0439f8fc90f7237346eb906907c208bc0aa84330e5607842b742698a3a006c543894d106201e401f803d00fa0c0416f8d9c812f0c1c941401b8536253428e83930036) (ReplayFast.packedGroup 6 0x581a4e6c04727c50fc633883f087231a9c1c844e588ba1392261c6bd0985262e388898a800f052c00349cb87865c0a4e4c0df26ed271e2d5948493871a7cb1f49bd81ba58724dcc72523c50d2639283489267141449949b78e4a38aa3a7c16902d61d3a4dac693264926be39291ae93531d5ca5749a78d064c52464c711119126963a89510933f1c44982499b8eaa543a41dc71310751b0e34186c2932f1c4497649959dc6537a4c8c72728b5262e393945c930b00ec9cf498180a64dd24bfc703261125e634094ea901b005c22782491019006ea7c9394800f0424094400388e6001c3e680b10006003400d49758e4a0d2a143c287283525be0a581090a8a103c9b249679dba0f5c7b2495f8f6a3f9c18392bd0caa0e22449c72b28791536280854d242222044494957874e3f824a9ceed2dcd2306ac888c11569253628285750e6d251638185609277167c84e493380aa01442ba8560925f056c0ac8734924f0a4414082ba8083005c02a8425214a01021a3c725068d248e0ad819703c521ce1899224908f005c9bf4831806a5b7a411c0df2db11eee5918b31165251bc56047a3807a2cb468a859b197900f601e859f0b322c62207c7db10e6032c006840e8f3b141489d4795802e1d1ca00824b23a91b6e00b900f0db63efa39fc0d70d7a453239bc71d0a651b7635088c5110213548e245cd88a61a8425644f389fa1114298449d8e3a44fa24dc683049e0b6413944978442510c90b446d9cea067c6f443af805200b40c84295852a3ba41ea8ed4852b0f6cb0940b781ee4aaa03fc43307f501f634d825d016e0a6203dc151027501e642790ff0f6e24442c986530ecd010e884949e808310949548619099900fe00b8051226900f657a859d195d007634986ab09e618fc36f401b807611cc21891b2802f01ec00e803f1062010c4cf801b002e0c4c8a9968313720d9c38789b522ea242c48288bd200a01f401e846d07121bdc39986270f421b7201ec07d003a00fc4188043133e005c189968306ce454c4dc807b136a4574169803d00821a5403c824d053101f600e88310086005c189968306ce454c4dc807b136a45748ba89110f720f7c075890b117a243489c870f1246006c03e807f136e192c1738629156a52f4399873706a20d54394815b0866564c749407b80360edcb514079802e0c4cb418367003a1c3c00d869522ea4574485890505a622f480283890dee1ccc31387a11b55010e02196590035010e00e80172df2454c03c8043028a43e44ab817f14c1010e0218079802e454c00e96f9007e27cc4fa92b513e22434462946a80870b7c1dc801d04a6005cb7c80430ece1d8c2cb86f12bbe401442b83dd06ce3a7a021c017120a244480287b907120f7418283672d05006e00e80430d16006c41889c3007e28041dc807b00f201f403f911d0e2a25bc2cf904702fe29c2021c01b1062270c03d8079007a0104021807d00fe286c88e83af05a60b7c16b8a8b132e488414a43af803620c44e1803f14020ee400e8017064a472cb60403f803a1d4400b8725003620c403d8079007e00f4020804300fa01fc18a8ff52d060e941b3914b0556270c4cb896f0d1a0b5c1278a710b3a0ebc50d911d0c0a1c543b4890d12222094462950f0f7209dc1398a372a862a2c35196a512890ebe00b8725007e01047fa801b055625bc00e8a710b3a0e944cb8831138654b4412890d24650e4e412890d0ecd0aae2e4932a803b0e4c00d8a93003a2a1c3d0839300362a4c00e9149150d0a5614c867709ea125a00ec393106226f416f839314fa19f441889bd0d461afc00b8725003a2a3438896b506265a0c1b3897f1f6e1ca4526401da2a6005e1c98831003a01fc1d7873f0f3a1e8c00b82950c4e126c4de8a17055629f4b5a89950f762a344fc95370b9a109224dc0170936283400b849b075e284441889a505be0a5403c807d06021e8c02080430c5259dc3cf8a1289370a54418807900fa0ebc18087a30082010c155849b131625d44c282df0c5259dc3cf899089370a54418807900fa0ebc18087a30082010c24d89b7136a575431496770f3e26e224dc73f09361a8c38b87a3007a010c95f9405120a51242699005093a4e244f884af879a17243ca449b855620c403c807d075e0c0439f8393008229dcaea83b527d50a561d780170e7e0a5424d8a110556262c4118a7689370a5400b873f07260a8450b82ab132a208c53e42ab906201e403e83af06020e4c497849a854358f495f429590620ebc00b879d0e7e0e4c4de89b7134e269438b86a1269e25d449783b10529005e150879d1062005c4d383af145a0e4c51887a30e7e4afc48688c50f3e28bca358a2a85430ebc4188079007a010c03e82a105560c044f742ab8f3a005c1d78a2d10620b7c4d342a18f3a005c1d78a2d1062269c16f8079075e20c403e83010f3a0ebc03c807f08d213f47aa401790620ebc00b89b709aa1a841c989bd0d16114c3d1873f055616bc150890d1102231425686c50812189ca9b42abaa821e8a150c68b2579005e3d1873f075e0e4c2578a870e2e005c1db82a10b82290caff8a60854320bc3d14017895e0ebc1508393150e1a2c3d1873f007a010ca0489f3002e129c2e483cd1bde11cc7c74017802e01e4418879d01b20aac1e687a2855700f40218e2508e63642150c3af0726)) (q (ReplayFast.packedGroup 6 0x12947a75009a9b2129c2518e309ffb100c01843338666408a7fac2510d1a5a741c44fe58e4a4a827eaca1720d93f162fe85f9188f05b40808846915b1a34623400d8b4622bc45688690fee0fec00681849f771c14384852e9f63055419490ea9f571224965802914f53e960ad91169f4703dc0278171108d3e4e3a891f291270c1c38b88929f1f1c948f44dfba39224146fd4f63ad1e53522a4d11307be05340ad85489eb71354b134f53847e07c27a8c197032639fa41ec71b0b5215f441e4f4ba8da29c2784c0f501193c06b4281909b6f1a7cad74da99e0237e46d4819b1b6d3c067808eb5034a391a780c199033a39fa77fc05100a60d8a73cc6e903b60754079808c8d83229c455887b104a43fc23e8ed90d8226a2738c053047e02325d0c69f0d4e2d025cfc4ed09ce0232268c66b0cce013c02a84d0973b16cc2da8afa9737181428e4b9183221ba25c3c69f1a492deeaa5874696db19b433396c296bb05fcac74b5182fe50ea347d3a72752064228ec2510d1e1472530c4f52255261e3928315074e39e21cec98716ba0f141ce4987930e2e7c79b8a6117412cfe393962c954b0de4b1d4a61967e2a921cec39d16ba2a9479b8ba114c22e7c59fcf09172129861ce8b5d130f3cdc77f8ba0873b261c5308b9d0e1e1c4c5cf8b51074e0e72530cb9114c22a9479b8ba128064c445b68b9b0b36115434f91b51e0129864c386eb173e5b145a88b9125760de45528f37174215f4b1d871f0f52186c5cd869f21b616bc2d9879d170d261e5308b9d154a3cdc5d08e711e961c6c1de8b3f130e495c7f7891702ea2e4427f908d293e3d424c3cf371742261cb0f8b8720fa0ef45bd8dd3167d3d2e5528f4b173d39c65308b9d1ce23f847a983b504424aea7a9c71b17222a9479b8ba11fde13fcb0f8b870e5616cc7a987869ce329845ce8e71173e2e4459f871b1e6e2e843538aa526523fbc5c384ff0b663a747a9c917211a36ac7a8d40316d939c65308b9d154a3cdc5d08b910b3a5a249948b8694c32a9479b8ba114c239c45cf4f4b9e6e2e84738d61f170e3d245c84a619e6e2e84393839d074e2d445308b3f24ae05d4b0f8b87172256ec47a8de3aa1a58b2530c39d074e2d441b68f3717421c9c1de9563123e1ee41ee82df26222e6a1cecf3717421c9c18d89871fc23f941ce8b3f02ea1a9c1de9563123e1ee46f1872527f629845c38b910b2e563a6f1c72d154a2d441b68f6307be4d7c81193f31bc639c27a4c59d2d113ce6313962c9dc74da40e84317a57640c47714205862e081279bc3d32d451d2639283790e913c2678485b31e013c3e12983bf07193c262ce8f090f6e243c6fd4f0982fe167446a8f009dff3c045c8931117361a7c77f8e9c9e03587c5c34eff922e4234a6a8aa49dfb0b4c8b64ef38f364c62771c31306f20d1a76fc323031a0e7276ac711117622f430887331d3f07cc1b383429d27093c971446b8d3e094417183bb098e364c94388dd08d539de1288ffc9cd310cc1ff4e679436086ca214e63a3922412730c307224d374e1108dd29cbb0eec8338fe92341395619c82029ca703a49e64e2da0e6276a713c10d0309389612895cb109a0e3270cc2e305ae2f52708ca3d20fd37ee3b387650c9a1bac86d4deb824614ca064c3130685002e11392c90fb20324004800b2a0d37761e687909baf0374a7c89bc9ba71ad4312841f01ae0f3c168826304be2994018814329c937261df92469b5711542cd858c8b03190c2c04da58dfa0e2a6cdd1790c7a10243a385670a8d364e128869f05c655d4a404d91877242526bec17f0b3a41026b2c4552d5e16649a34d598b5e55026a9c17f0b3a1902324c2530d460b7c33f91fb109a2434aef86f12d2d1906a6e90ff00f2244432444ef89de45121c9c2190c82451a13cc68b0b3e0e4c13c49c993921f741064d4d8df6094c3a8867f0d460b7c3b3890d120a244441688c5119a40143dc93fd056254c4a9a94dd07c20f7407184a1045653c26a5c2d9292934ee3aa95fa87ef117c1fb4d3594260fda13ac68304e9349622a91b488ff1a2c23f4cfb8b62436a65ec59d0ecd2ff638e857d0f3e1d2a481c3bb20ce245c7f387b50eca1bc44814ba389aa27ba549c6950f5245f400b91429523170c3ce4a8fac8a44fa546c1e503ce0232545c79f24c511fe01a803b08aa166423f4a87918a249253fc5a9058129f62ce87672086580a324c6ef0ec909d601a803904e9005e00b864894f3005c67d4a77802e582a538c0172bed29a600b920e94cb005c9464a61802e3f12529c0172195293600b948e89e3005c2784a49802e4492521c017223d0c6600b83189483005c8074a3d802e476a51bc0172501142e00b850a9463005c8444a2f802e4622516c0171ca528ae00b91308e03005c3804901802e2402510c0172215286e00b90a4942f005c8454a13802e42da508c017204d283600b90208063005c018408d802e0232505c6a713b128262be87a9244d09a650482691ea211cc7a5426988ee09a2504cdd91baa11c46e94a079e723cdc2528e188147005c0514a0183ca461a4fcd65f2d2d27d600b844b220127ce0a88541094a35524f8c3b92c9127be3459636934f1a8c4d349e381ca5b2a4efc75120b5276e33e94c493b31caca1c455b8772156a4eac7552cb50b2e34a82ca8b9b13542e649d18eba) (q (ReplayFast.packedGroup 6 0x569c393887f0f053bd622a859b2c513bbe34f958d0b293a1e7438eef0a823bd2964d56317814af664f846b170939863ab8e60a55b1a7cac7527188aa49c273bc67f0d3e39da7fac68d1ced0e067f387b51fe90dfe1c0837ea5571c0c3a352a9802e1d1a94fc25900614a4638a9334a51b1164940c8a32b5949dea5481c923b949c6302867d1b6949b61e78f769edb1c4c18383bb0dfd3c2e73d8f6d06523c2a935cc03077e3232853c695214d499e33586710dc901f603e82a29d034e2c060942f013e13326ffce811bfe067c77c5169877a45a4ab14e45932a39147685247879e0d8a914c72707760c1cae38fce82e305c48784e45932a3914a8b4d9784ae0c2c3588d96a44343fc9fb5219809e01542655215843e00c2908d2090769483e17882f30119482617a82f7011947ee1d58b5ea3e74e2c8f5c1d9072a074a8f4c6b123c7033c90c51db8d265582847c3b92bbd0dfe1bf808c91c7423c3b28905218a3f2447151d5881251b28e7c3bb077a2f128e5c4512cd147167f48dc8a37b1a141ce50778cfe41dc97745658aca1c24b5681d2a3673efcace923ca35f17cc0ec51898cfe501c9774f239e460a941548e168037025400d518787d210a4209512ba25639aa8bed38b27e6076a8bbc7cb081e1fc28b9c80110061fac6c793a3027545be38791c2a2bf037c0f1401b81da006a4fcc69f13f102d607480b4857b08ec15e505b8d0a416a277c6af09dd352e3418d4a88d71a042354c878786321a7d6c3bd25c93e860a592d48d73171435c4f9f844a509a7a8c6af2bdd39561218e549e5b1a8c8fd4f0380924d6a77bc1512b253b4e3889276906303944184df9813a37e2721c3ab2715365e73882c8852b0a546cb8f469c4f025471342399c8608e47814ec781da40e26fcce0d203537ce6f98fad1bf211cc7d04eb5879e016a756c3bd07762eea750cec71e5a3db41ec8ed29cff39fc5ce8afd0b6e2c2273fcb13163a16c45834e57a90e395c2da85b31991395e66985b719dd391e834907322b537d69db8d1b271537ce7238df308e237d2723c47508ee3e7a71ec6670cda0b226d7ca6506b9369e0a9812a9b0b0b7c1718b3a820b04146c242eb85da0bac0464d9980a2074a6c6cedb1d5a065c7c34d479a8e3634750819b1cad36367a881a11c8d351e75a8e7f03263bda6a0cd471b1a065c6a048d99b4e23646cc8daf034a38f26ccc19d03363662708ce111fdd402633e8683073939ce04d8e729d773aec7654fa7a0123e9ca6c515d9cea068476e515981c603bc70f5153a52e074a8a6c69925e5452e2d385fea29315ecb23514581ce03a47aa446d88da3b7289dc6650e420ec2332c665076144de33f868115ed44d633f94072d2d36166c2808ca227172488991d0a263037c0728d94a257067c6ef512583263aba706c69b050619e26cbcecb07ae3cc246cc8d91b4e065c0d18d968d9f1b3c706400b81c2002a88ec71b2451442e38d8776822f04d408b911ca1d714948854293817a0a4c04e50e7851252627fed0e70309370e16f93fc9b4f369c6e14f678c8a0232793c39f07653aee73581931d510afe15f8362840b0ecc1024dcf9e763aec0d18dce9d9b1174732c6970931002e0a7800a9b3b3b347b38f26868b0c54b064341a1d60d040d181a11b390d066ec819f1cc9081610283448547285c7fe82a2840b08141a04f6b86260d12722c3d91ed509f6145827c9b4f236472281951b4d448633f8a7ca2175b9c19a910aa23f092478450eb9d8a43ac724511da04a54841d8428d84fe0a3433c411982d6046494f96e69ce704540c84e4da7de02f26dec4751fb136866de8e730342068c6d04dbd9b7a52ac7265117879a0762889c5db2a810a0614091eaa21705ac8cf5101a55a124a7b3c3db07b23d9a4c2c471130943e634d849898871c3c38a8717188543ae0d28db89dcb3c4c3f04ec79d8e0f541ed8ee49d8f3d141eb8ec6a1ab19f438892e726652d0e1718b42a00f0b8c16f8b329a6b19aca8442a39a6a00c2136c26d0546401a736c15526d9397e7368e5e9bab19fc9a092be9b8337546e050d1943613226eac0eb1ba937066ea80ef01ce3702865c66d2cf11b3e07586cea17f19fc314905a9c1b38343674e6d87b60f647364e5f9cbe0f5c72d4e0d81de3832781c22f046e3c0a4eec0390c1610d44ee50b7880e0fb43a250a580a608ec046509983863aa2001c473278e000c3e6862d10d21002845c0e901ba38ca70dc0ed1c350a76218829c9e7f10c41ff4f09809e3c22760c1e92d8d0dce08683729bab3b0407280ed1ba93b066dc80e91d813c9e79383d71e7d168e2c385a2a11305346eb4e1b81be38ca367d27124da386a05fc445017d1b36367864d0d9941d633f870f20e9421e17182df167902fe07e80bea0b745d438a913696870b7c5a1505985c60b7c59c50478d6e542a706c0e11c194106171839ca063015421e808ca04f4a449df49778cde10941f98536885f0b8c16f8976817f4e9c05f404d809a10ba810c09503093cbe349960e9e3b1f2c78dd24b10853c5e01d91b29e271fac9b94e439c863c4c11a82271e353c4e7218f1304563cba721c229046e08cc78b4db39e3a089c798496f9b66390a005c2a700151e3621584a312dd1d2e0a8926a878f16a43cb871b0ee61ddc333869928ae1e342ee874b06f20f1c1d6500f9c3e) (ReplayFast.packedGroup 6 0x54c4a8d935511b914d629a8c6b191619fc53e8c808a6b14d467d8fdb1a2605142d8870f212d3f6e33f8a7d1a2e1ca438792b5121a242c46288bd290e32cc2d3948f0e6258b49f88567188251945fd4cfb99c6339c66b867f0e521c3c2ce817f0c8232f4a428be71913242c18283cf2abd14d629a8c891a261674ac387b7121e477c68e4c898cfe29f45398a6f0d423224659859f246613546a6890d17f62314a8686c4991315f438e8a7314de169c68691f1279a2fea29accd70b3a05fc3208be707e30f3c11092bb0a6901f63958cfb00fa0fc46348c89191a16dcac88919122e224445e908d18fe140422c960327d6165c42f8bc90c273f04b3591c727990fc603e87ab0e560eec942903d0f0e5a3c48d891929aa44e445e8d1519aa34441f88cb10c261c942d38d0b28de57245fc8507289d184e1d8926d29550fc6340912680fb1c742be903d00fa31a46448c7f0d4a140422c8e9d236a245c2cb908d27d6217c9e68bc880fb40f403e8ce11a220baeb4794ae80fb40f42be871d0e561a7c3c1891b122e247c89c8825211a3f9c3dc94d50776518c66a8a6d2a362e5c7ed943d224e12846588bf90b4e1adc68583f10e0e1cdc297813102660fe4337840505d6187c3128627043a184c0f9807c87e31adc38e92c308c2117c1f88319043a284c385543d8cfa342a250c3bb118a20b412982df2a62573c25093fca24f114c36e95cf224d3f6e81e872b0d3e1e0c48b908d29aa14d4a554cfb9fb633ec34f9357122e1ed486b53579d3a41f46304cfb98ca33ec63d50d7a2ea4bbc2ce8c789fb73f6c1dd90d69e931c3c7a450d78e56404c86b814519a216dc9058d06a1af19fc34f91c30e2a1c3c6844fdb9fb60eec2be87250e56404c86b907d122e1ed48ba8d07292a50f497750d799a219fc34f96730e2a333a809c72b0b3a05fc2d990129fb71cac7ed90d7297214d62be871d0a6a513c7e0963b005a0fcc3379356a973224c5d954af8b624f8aa55d03d187e235c5fc54a1987e025c5fc54998d02559aa4ac67f20d21c3448b87b525e152462db88d6a91f18a4686548793b63432a42c905218a242c3a885010b3a52faa41c50102fe16c432f93e2a24f1adc5fc4327917a1c4c33e8629064e449a771c0591dc5435e04b870d0cfe30ea7edc72b0b3a05fc86b85b31fb636da8f1c6b723c533ee39586a519f519261dc8648a8cb1c949e6530f8e264c3aa2ec5ad0581516e2d894baa8af4fac1f25445863644a470887252a41425e2ce9097288936966d294d6a88b05fc2ce94450ca61642a24c59d285f14042d8942f1fd937ae27f8deb0659511e10f81c306c951163b18905218a05fc2ce85910b1e198c37e89088a07181c28188ee9a9b0ee46a6543d8b2e4f32a1cc3bf1fd150ce1da90b8a85f1edcabe5419a8325a1aa13c2fb1abe269aa0cc905218a50269f7949e90fb589443e907a94ef0f24b2196e914ed414622c90512c0547b628391eca80f54a41e4964324565ba450b5401922e42349fbc59527df05d483f525b826e496a3d7c0e30f5d4c561e2831b22524c527ebc3bd0b66166c7eb53ed9f0a3a4429f8f8a91d3237c4748fe710421ee4a3146dd8d021b729f5c58d032e1652901c59b2405197e18387130cbd32e60bf8a851971197e3ab865ea7c705fcb5053cd9f824adc8238dd308864ea68878424a3d31404ad94d97879e0bbc8f48d96a74f19948854e67879e095c733959ca747485c1d64535879e4adc7e08221208e1d041ae8dd325ce1c243378534a73f1aac31f941d087e4fb29adc17f0b664d6a9cac70f044251ccadf88f726ff1ed48ba87630d1a0e72969c4d30d993c3e1df95891e1d14d602c85349f271c5c7c950d782fe435a7d4c3f920b5030e20c951c813f030c80d8fa925a65284349809f09254dd61898364a1cf11644514ff18d221d6487382890da64c6237dc6fb1fe14716319863523053f361dc8fcca24b43fca6e496f9cea449476e48d7877e471446b48d991b21dbc4b7536d8b36349296bc21725ad4dae1d48cde93af0eec4eb8788a6cb2144ab6952ca6b71cac86d95bb0c9a241465e4d8d9b1a56aa9a9c5ad1d994d363db890f25dd3c263da92ee94f737a453d8f889b330bd49048f091b3143ae1de8a0a9fd355746c6cfe91e1d351e6c690eb1a8d4d1e8958ecaa2bb45747c442bf9d5e3b7489281971cea147c7c440a1814203d40df82bf01b13c5680094d485530aa41568f14a68308649ce532f94263fba338c66b0ce21b7a86bc59d2b1d016e02d90d689231c54b44429389220a4c0614491892237e2992c22904663c62898d13101ba383a736c23301c239b298ac71d1fde4c2618d8f68a60b05a47df8e26a177284c85d4f69947a0e8a7a0d6eb14593b861b1861b0e993b0e2248e709c4f3da47618ee107b63d0239ec73d0e1504a60ab81289a1f343c79e47fd9c4e1ff493741ff83fe07c2813c091204d3e1e50991ed00613b6eadd88f49bcf3e1c76d81a31bcd4bee0849132a247448c9374a7b83463b721f7c3ef14f53ea607e8fa9285d3ece146938a9f5347649594e979f663a5c2a08fa8a5ef140422c934ca2ef15048bb47398e721c2a94bc0fd252d4bb604295f4a5cf08841b152e5859e2002971cfe10aa51b4e36992e89e273c4c40051bd8d1a46f2906c70f2419156639385590e654b56388873290ff)))) (q (q (ReplayFast.packedGroup 6 0xbcc6bd88f31bd11eb622c86a518ea140439587a920fa46d464689190b2e224445e86128c8f16840bf903d0c8e332c35284590e935a3cb3e89d68c8f40f47b145a1a07a31fc6788cd5077656ac48b8fe7079e01fc5cb83b3119e3dd47bb85d50bc63dcc0cb8ed680ff095c320403d807a3d0403f8bcd0b3a49f48cc91f118cd01fe6368c61145641f201ec07f02fe167401e83cf0b42333422c91991a06490448290c5200a164c37e838f049a09445c7864185de3ca22d0c3cf0b3a19042d095870f6e243cb4a91df0c8e490468f4647954a0ec4a2a839c8b430f3c2ce91990b411906280817f0b3a01e432085b114fa1954b4990968c831ea42ce85a199ce1ca438792411216521445e830528e501fe01e807f19e50bc62be87a90d621a4c27a95f114c226ec1788a8c80ff0f3c8cc8d170e52168403f8c408c2b243474545a19d161ca4205c90b117a378a01ec03d07231674188c17f2b3e0eec03c88f12086369201ec3110d4a0f3c01e839108162824677440b8e1e1c9c4d2967287230eecacf8c2f07621c5c1838f770dfe1ea43938cee807b0f3c18886b107220c4c2058aa5007a57c417783b322e1102e39587a920fa245c3da9175272a342201ed20f0e564e5401e4391862241f448b87b522ea224c61c431199861cac4498c2507760f3c189807f19a61ea43a4917b1eee191c6cb83b280ff0c4c9ca401380fa464c2058391192231d44fb89fb13fa31a463f8bc9207a1cac28084590b4232341de88512aa2246c48c8917123e165c2cd9139112222f484687b918b616549f584f502ea05e41ef83e10a920db41b782d305ae0b746098b631906181438888ed0d560e4c9cf95f12c222a346a086270f6601bc398831110de004c0f6807f0c29183e22c85010e5656acaa88917211a16549f58175033606747278ee31b7d168663f8c750a021cac1de95510b360df462d439188160e446038d0519d2346422bd4af115643fca73439180fa115c0bf903d0b42332c5f78459072200ca2d0c72b0b4252bc3db891d077656aa2d0cff917c9115e81e95a719e233545fc872b2956115c189872b1b92247c3dc891b104a0efc5368d8d1a161684aaa9663172e32c400ec6ab07260074af88a8d241215fc53045a1877e1cac6e489171fce577c37e891f0f7224644488d150a921bc46c688bd123620b4412825314ce29b45358d0b2aaa2e5c1c986952cc632c427a85a722ca189c31f86d925aa1cc41b785670ad22a3430785a1032e22bc1f082dd0f81183e1b389950bf6073c6c1820b0c36415c1ed8e8688af1ea43958dc9122e3f9c48c88910e4a0efcaef86fd1b35102e03e904d0816115c6408c7718d63dec647445788ae16743078c5f18e616d482e460f8b3a599c93e93dd18cd115eb338c6d18c21cac2db8a2b0f05102e20584570b3a05fc307864117e1183e0bf859d0c1e580c2d887b7202a243c92086fba9ce3012307c64117cd115e2058d1719ae2fec38783b90df632cc27a8e8b19ae1c3c1dc86fb04a633cc486890b120a44e441688bd200a5374847817b02ee0c346868cb30d261aa4387872914e629bc34289df08ae45943d6862710ca183c03f87308817102c8f88d4719922f743878253077e35f26a3c59d0e5616cc93e8ff917c5102e8dd840b17d21c344d2c68519d5102e2db840b17ee482c5f9440ba41e1a942db872b1b92246c12983bf122e3f9ca8d89a50f6a1c348ba86530e5616dc1df8d8d02f605dc6e489171232224448f87b91fce577c37e830d032e342452c8a5d07be0f842a4836f05ba0fac20585690a8d350621387251a824ea477543eb8f6601bc3d6886f081a10041f54d418bb635046a3520f8e56516a8ddcbdf0e1a459e3428ccea09b5adc03e4f41990231dc635859d2b0e1edc48791df19092f368f88c5e9457245c3da917518f1240682689068e9f477c66e437d8f5258ec1be89830c8e15f4913871d0cd2169c27a8a610bf2079c0de93a11e8214ca10bc72b192649a45e640cf8f520e4c31e9361149224041be813f03ca1d3c0b9405ba2ce085c8dd8dcb0b0a28ac480920f019e016aa32c3bd22df1a2c8b7545b8d4a240a82ecfff20ba49029e6c7272ab936361df8d8ca4db213484746fb8b3e1bea916c50102fe516a893c50102fe16c491650939fb623748694f7d99da354c5f5407d9e6e01f27bdc59d2b0e1edc48792409d1745d46864b519efa3dec29f8e8a85935634a5740a184360b2405082d080fb01f48c98b5119fe341463b8ccd19e619fc350859d02fe11648498d032482243448288c5218a40142c98da50df20edc4ea88cd2af62fc2849cb5119e6341467f859d14aa294463b8d0507e2449a5a8d09319e2332c67e8c75207a05fc22c926d1a021c9cac8891b1232245c89c88bd211a2d442ca859709fe0e445f7966b2b9233da936cc7502fe0fc47fd8beea127424c67691f1198d424e33f926d18da424c62f526da4da19fc38691c7256e189c9e691f1276633ba9e6c67f0e1a471c95b862727663322936c67f0e1a0fc48e351f18b3a238a8e3c67f17ba424c5f451279a9a2fc229ac67f0e1a1a7c08e891317da12ce126951e80fb01f429a8ce91922349c3508d1902fe16c422c94af114e22ac44090ff29ce26a46038bab0d6e0f3c7e0822104ae102425982d09fb740141dc951b26a933ee26a86810772) (ReplayFast.packedGroup 6 0x32746599483184105ce65f8ba91a3e2e6c68b403d842e41f448b908d1fce52bc5e892f91835004e00991bf002601f401e81731922004c5e48c7518fe16cc28086a70e56171c35a83bd10a2246c48c8917105a22448468dab18b6117427085a709ca529488180c5081242d42a38b630ace1a6c87c85fb037235fc6fc8f7482e7004c8df81729203186c1ae4173802600f40b948ed835e06ac1af47698d6a542c26e8a8d0c8b1064321951c89bb19149a0417380fa05ca13cd0a5288505ce13c817301ab171c35a9103083e1064a5280d509c248642d3831114ca1eac2ff81b903662a3410c836484f305cc2d384e10b8e15f438e85fb03ce171c27092190d6a529488181b9036610645168ee082e709e40b9876911da0ee412994e709ba34143538727264523b635a950b0772094c2e38d1919621a9c39387852942558c40f891b122e54b44168fe7172e53740ba84651a2213ac1c980c30d2a2a348b2899514e215fc476446585be1a04796427984f21da435a84648ed3301c5f78bf917b20eec901446584a60ee43b494e7109a13746828cfd194e1a9c942846489bb213c3db817f150a13723b4cd191a2233c43959069287a0b7c796891a89bb47a466044658d0234ea0b9cd011a52300c3d18d1524d605fc505403d802646fc01e407983ba1802020c2530772370a01ec173007a004c03c804114b62f2a020c173007a004c03c8279191e32042ce9241121622f4486882518ee1ca438785010b8e13ac90c86af093e0c4462e8d652a5a05d45b289090082034426e941d08ca0edc32e80c32411197609f81e503a9137639484eb0b8e189cb168c1511da0e4c0618a70808313ac35785c7243209e46478c770e5232042ce9241121622f4486882506223174a968b6512121c3c2808d6502ea127c8b584cd08c6010417a8465076e075c20c8a8c88cb0b4c0ba859d248224443dc890d10f6280c4ff86bf07ba0f841b8836f06da07740f08195182a04cc6cc9501084e1372020cc770e5250742038627088658b430d8c1504020064020403d802601e40b98a5b04f21194188803c88cb2fc46a98cf2807b0d4401e859f0d161ca438785c709d648643578769121a242c4828825117a431480291e917f64e24a968c4117322424476846509de132420c865c91db0794099465d87260232232c67508ca3f94b3a8a12807b2f6c1dc803c86a332fc68b8c0529ce140432e4173802601e40b98a5b04f20c440ec8351177e314463986a728c90d461a883bd1d5a2f045e3859f24f90d461a88bc118a631f4353916e82e701e400985c709d648641888dd302e50c462e384eb24321abc3498f5108ba169c272902d07262a34046857f0bf505ce13c81730622167cb6b431191da0c445f448ed84a60efc353870d0f0a1a2c4829241194909e62e384eb24321ea4500857d0e3a46a495441738e561abc2e3817307663a0413c859d0b3e2f447a18b6a84f323b4345870d120249f459e94b904a202b413c83131bca34bc0f98fe50a2e0d220b9c1730b3a167c5e8870d0d0a32aa0b9c72b0b8e13ac90c86af11da1a2c919870d1216241445e900512021c3c93e94b9077659cc32d838d072605d448480c3151a2654099808c818718fc0614133827e04cc1bb8172932b13bc068867508ca075c0e98fe506b6080450949098ace15ec2bf88f32412574a480d35b17ed23ce387873091db23b45eb927d17a123b639586a71205197688495b2807b2f6c659825300790d462d9890083b31c9c3958c7280f301e400981d906a2322c647870f0cfe32042ce8769121a231403e8bcb28d632121a8c3510cba31cc636870f0e4e167492a807d177d197634f90d7120a3f2403e853486a305146388f4918f5076638e857d0cba322c86b890d118a28142e386b500fa2f2c9f88627273a187c3a6821906a210641aa8a2d151a03440ec465d8cba31c463d88938e5616742d985011bf519762be865c8f5b14d4ab18bbe8cbb1a7c38e807d21ae24344828911118a3f243dc8535177e0ef416f93f107ba189cb1045358e563a7496442f389c2452a03cc01300fa1ad4449807905e619743d6870f0a6a051232eca510cb91eb635a85c70f5a2fec2ce817f0a0235945ed84e10b4e52942ff81ad1d6d14d63248c0485e701f429a8f7d239e0bca29ac67f0e1a4bc44868905118a3f2447683bb0a6923b633f870d25e224147e4869f0e560eec833489380f21eaa3d9c6b52a3a132431384d31ba9197667f8bf113e233e21c8c6b52a1615f4b1d8581235228b203cc01300f21ad403e8f7d0c922fc41c88be880f301e400945a184164aea03cc6b500fa01e437586f70e561eb46008bfb0cfe5a5c2ce817f1212241433190c50fa101e603e86b50b8e16842be87ad18022fec33f859d0a0205fc65e8079120a4314ad987d11b4a2f6c32e83b709c252942d38f930bf62ee40d992de8f5b094c32483b9007a344a2d0c3bb292a0bce8098bf50e1a1a14683407da08e374a01ec59d0a0205fc03c838c802701f4b2c807d002600f41798d0519d2346464885b127c622ac87f817f0a020f3c8cc8d290e52197c626831300fe2eac128838f0de21682323cfc124b648d22d0c7290b624f8caaf88a485e740f42d0864718d231d422c86a50a021ac41e787ad20fa46d448d89170b3622048468c5b22221654af883b3033a)) (q (ReplayFast.packedGroup 6 0x31ec22c850127d6184c5e291cf22d20f841b682d723f6304210bd31118e2322c3528c5708a658bc63d417d802600cc2d48217121227ec0be93190a6905f60098033042e27ec48485a90eb214d44fb817c83d718a4642417da65a11643aa931102fa323c63b8bcb0e5216c428082df03d630541d582fb16ca267445396030b2a4fac0ce89a71aba178c6a1499dacd232120f5c75506da0fac45d81ea87d7216c452945683d70c9c642417d8d4207643d6891b1232245c48f9139104a23143dc817d177e31cca378c6e82fb42342da846908b21d543508501236a16549f5817d02f206744dd89fd10be26744d08b350d060b8c13b8271124a1b2c1f281eb046218cc31484d906e20faa501c68305b2093c13b49fda65a0eac42f8bad064e2f0a4ddc85f178d14d629a89bb191e317463b859b2c06229c46289db190926ee35085b503b21e0c48d89bb118a314463989db18dd26ee0ec85b50d421e0c48b908d123222f444885011b56184c62c453588b21a844dd85b10a0214d462e8bcb0d0213548558daa8a6b140429a91b5122e166c8468bbb27d6217a4fdc909042e1a843ac8c8118da31f49ab85b7123627c45e086b70dba314c4fbc2eb27464cb24f8d46f18f126ee63b8bbf18a2076416f956320e6434a4d8c57d244e05da10bc5a90e421d6463589b10f4a500c10b81769363317c395869f0ea6319c63093570b66140448d8919122e44e4462908d1b56313c99689b1177a26ec60583ab16b2543449249bb864e318a4d8d46f18c500ce0098033135b1e6c93149a984a2094c5a0484f8d221e9c3b947498c52435212ac3cf29d105ce38d93a68067004c019875902e60bac988825519fe338c6248177028a1ca4a418d1284ab00cc3ac82eb262205dc0a2872704aa1a941dd90671232245c48f8839211a1ee40bd8c3b295e30c212accd1198e309c1dd8cb882ef16a439087a5274d05ce009817700661d240b94217909e442a0b9c5a90e42095401987a5242e0eb499688830d4205cc4548217171e269661b883b19f1085e2d88216915331045cc883b1a19220e6168ce7170620ec66e4217a7c61ca410b88a72906166c43d907b16a905de00981770e9200ca427c57d260e25fc29983350a311d263ac82ea8ccb1a7c5c292bd0776094417186831b261a5c4748503a6061b2c05484512bd90bae7e0944f07e63f920bbc0130b521c840bb82558cca4e3a0bbc0130f4a00cc34f9217075a4cb40bb850304aa4af20bbc69f05d616dc83e891b1232245c48f8825107242347f387b927c605dc1dd817b28c62d3a0bbc3bb02ed0bae34f8749109e05fc175484f992611ac5bc4749993211ac5bf451d88b216d43a4450399863324611817f1349115e78a8e9c85d71cac175958f2b76166c41a885702f6305a175ce5d184905de6778cd3172a5a6c61e403d970654b464e40338b524c4401e8033280605140bb8ce3180233fc22b8d1282ef473c393817717c22fd4164c6a504ab11642da817f0e9105de12986a71fd2025c9448785264630ec40f82c12b6a555468340338b524c4401e8909028a00cc6718c0119fe344c65d84530772449a019d1cf00660b040bb8beb17aa480c5fa41778e4e1d5c12986a72646558c9428cd1195a52b45c9403d8b52270c01e940302ee09545f38bf1180a2fec22c8729290652bc0bf8bb9114e22ac16090ff13522d1a12ad40308d216a43ab825304aa54cc1dc82c905820baca73884d109e1edc2818459295e55e467c450387720b7ca73884d105a010442787b7118a20940bf8253199a2e0c2808683210a5204a6195310c663f642c742eba91e2e6447490848593094c4f88c41245a30da12ac2531cae339c6818d1729de0ee428094ba82ef270c0bb82eb04aa0b041dd811d1236245c48f88251fce1ee4a318b3d16760b2459c42558776047448c8917123e20e484687b902f62ec4a6a8bb282f70eec39383070e260db4a718e5c82ef270c12983bf25121e1440f81770e4e3c3c08e809702fe245c7f3817b210e4b84a31839c82f70b04a378c3882ef0efc72b89f72c963fec160891702fe3f9ca318b94807b16a4484803d02ee05ec5f38bf117b62fec26a87290a0216c4a41962717720b045a3417ba62216a412a8681138605ec16082fb1d9e424c66b8b830b36356c28e425584a632746598ca902fe140422c85b11f9905ee4eb89f10d0213544dd417786a2340a01ec9c30b5227ec1758727007a0b040bb83bb08d62cf49018b3a82ef2cdcb4c8bd0807b1c9c3ab803d0d0222a40bf817b02ee2fa45ef89ad13622ecc1dd85b720fa135422983070e260db4914956711062464281899122da15ac2b482550f6218d4b3d48a9877639745d98bb10b3622a201ec03d179d0bae72b8be317da0bac5fb49fb84a60efc4fd89fd1e1e04740bf92890f0a245c40f8fe713fe1a04ab395a316f127fea318b6a93fb395c1df964b1ff6245c0bf8fe719a633ec65749fb877e094c2d482c113ee1c9c787809702fe3094a4c8c1a93ef0efc72b964b1ff6245c0bf8fe7271230f24f8d5331859275ea998c2093773f6c46e9530934b1c9c72e499584a60efc94349098b521c843d2857d244e4e9a019c7270066331c5f5965319d900ce3938909132a05fc28085b308aa47a4019865f176926566688bf5292230ea484cc97183a520c65642178e52) (q (ReplayFast.packedGroup 6 0x86c1429003058d184e39591c28ab72474ac842cd8d6e0b321a8c5012b1e3a742d990e7193507ae280859d14fa5a246b28c9c82fb016481280812a9d05ee5128a4f23e2295a021c033237e004e0218033002605f41a880130066010c0bd817d03d64c445ad866518a202b43a98c6d08aa01f46388b5b05c6509c5df4351990205ec5b285c70b524c648248c5d0cce02b42cd8e811bf907ae0be80130066010c0bd86650b8e16a498890490cce3a0403e81ea842f18a41ce41eb8e5607ac10b8bc516be3f5c63d42178d3e4db410b41eb85f6314c5ab8e190b663d7a0bec0130066010c0bd87a702fa31dc5ad87530b8e16a44ce8c6d18a211542cd80ad00fa31c45ad82e303d62efa0bec0130f4e00cc021817b0b8e05f45b285a9133a320462e875508aa166c056807d19162d941718bcb03d70bec6ad89a682fb004c019804302f6004c3d287a7008600cc2e3899d00fa1cac24f817d0a0216cc0f58bc518ae4d945af41eb8d3e1eb448d8917104a20b4462908d1b563ab44f389eb18b22eec5ab8e19228223ac341824f124a1b2c114837129ee52020becc7d18f627c45e0417b8d3205ec63b817d2091076645e8f3882fb05f40ec8c730f4e31c42d482c1181a0db403e869f177e1eb41de82df223505ee34c904902fa05ec03e87a70b8e0d446478c8b17961ca435182df0b520b0460a871306da156c62e868103d63eda2adc9c707f2223c64243518a0216cc0ec85a905820d440a28bc51822558c1b68919122e45a445e908d03ba3f3c6d585672a4a315a1a8c5a92be60b040ec86990eb21a7c3d68917211a36ac309869f18b230245dd8ead06da0b7c8b6417b80fa05f43d385a9190231f463d8bc105820764ab183bd05be27b46074043806646fc00993110086004c019817b06a233fc2ad93490cca2e3c65482e30d81156e3d28d030b52156c61b82c1171e0b8c3608ca92936271c5f883f92aca33e2360c2511db2207c862900511f5156ea99807d17e10d46021801300660d440bd849f269219944d8855b0d810d4602180330b8e004c3ac83510df61a5c22e85ab138e52cc9c59583294a40b41f686730e891bee009803302f6010c3d283510d82127c2adc07d0ab632ec6008ba723d2197e413952c8ab705fc2ad91e90cbe22ac8928b468ab72dd450e8a1917b61a0c1dc855b11d207840ef9535238a54c2360cba9028a16a412882e30cbe32fca4d869729661bec05495a08cbf1a0c128817f23d2166c22a80ad0d810d460bd835114fe197c13cc5ab0d3252cc22e875904f1197e32f8c2123d222ac87f94e700fa2ee232fc7290a0205fc32f91e91976275c03e8bda86a31a643ac85a92be60d44309c45d106a52ca1a8c7a500fa0d42021c0132622004c01986130085199639183ad0ef1184e0bd85c70c262424332899d8d2e16aca59938b0d6a5292332c72702fe50e433283bb0e4e05fc34f811d2646245c128908d1fce2da42cd8da49213115c0bd461382f6115c30985ab05821a64a59845d29361c9c0bd817f0eb257cc70694390d3a39745d8461382f6115c393817b02fe16a416094390c26199603e8bea8c270eec393817f0d3e397408e8c19122e166c8468fe71b49115e2d98f628087004c019817b0086184c332814508ae2e2c98c846b1949115e34f84568ccb004c019817b008626c4309c49f0f4a051434f84571716292c52383bb04a21a0c171846b1b2623a4492928907ba0f8436580e5046e10e41c5c1592305010e0bd869920921a643ac87a5028a1a7c2d482c100861174a598279906a57ca021c17f04f2329461983bb1cba468437a804284f305fc3958b5d0b36397460f417b82f614d41c5817b0b8e1d642d49311077624240a2861304f21a5c99689c7296610144dd4279972632b413c86a72aea54b2309cb93187616246834535a622344a1c5c5a926220b046768c3b0e56025c13cc07d17e905f634c95bc82f705f42d48cf30cca1a6416095bd185e33bc183872702f505f62e385a902fa4c6482486670d323a0410b866b0d7e171caf490c9087e13b406b866d0cd63ad41e791b304f1085e35f908705f63d747af8ddf033a068c7548ecb035e06ac0d68e89284a14fc8d78f5682fb16a435f85c70f4a26840be821705820e2c6598b9904a20b8c0569481103e20a480286b500fa3a045fd82fb1bb60ee474994dd25324ff21c5c5351339085e4d0817d0f4a085c1c586131a2d0e2e37e86f50d3e0eec94190672426245c40f88571fce518c1c4838b049a065c1f082d313a6035c35e83cf0599274e37e86f50f4a2fdc0bd8b3c934316a42e387590d2e4cb44e394b3080a26844ddce432b06529433990b6934311741d688358d6a38320bec7a50b52268416082170dea1bf40be861302f716a416085c70d3e4a0c1dd811d2426245c41a88571fce05ec1c589d3176605d473383cf01ae050c0ed49a18b8e267435f853519662e6435a807d05c602b474090ee8a6b0eec08e891b122e247c4128fe70f72518c4ff807d0d6a14d459e499d995e345c2358b94842f05f439482170c273104a99807d17f5085e10b8f6d077601f435a811d1766246c29ac25308c9085e7b68c1a82fb345c61e872b012e01f45fb4033802626b401980130b524c440be8c65191631c4352872b0b6e24240a287831232245c48f8891117a42343dc8217265a) (ReplayFast.packedGroup 6 0x47dc48290c523e21c5cb448a1f1446413c85c8fe10cda05d45ee90812ae60da472b80cf198d045e02181a906620d446828c4d19d2045c3d584f79a521ca434a8ce908b216c42808a9504b61d7485e907f02ea06342ca88a5117a58b4313861f0d56451c10f8fd4822f1ea4693857d08b216c42808a95189a096c1e2831b217a413c83f86c10df645ec0ba8c07022e165416f88a7227223148698cc10b4e14c41fc8d210e3219f4a79861686a30cc412d903d06a230d426b8c2a86a30cc481e825b06a2116427b817b078a41fc2c781750f563404393836d0e263ffc48c8917107242342ca943b0dfa166c1968ca7034245a44748bee8b1f096c83f817508b21c7437d8fef17de13fc1de85952002430227bc45904b61404a00907c86a30cc481e8ccb09ee1eac67287130e56140412d83c5063641fc0ba95bb11ea199474e8351122e42342ca84510b1d1996a3995a689ef1ea4670958b1236245c89c908d09b31404519825b078a0c6c85e904f20fe45ec0ba811711aa16542cb86530afa1b042988cdb07f2517c38c919c89af1404195d07d08b250020d4c043066219940d48c2d186e29f43428c448353167412d871723ee242c482890f122220e445e90c50ffe1ee427b84592b0e05ec52a8a5109ae340c093d3ef02370db42c986f50dfa58b47e7832b065a10ec1188127023607840d480e707c9135e12d87a919fe049437d8bf0824b19fc2be871d0e5a294452a91f712221ee44858839121a231438b8ba305be54c4a9a8ca909a6135c26c86270b4e33e4316874d06ce04941f281dd03be44342fd87c320fe070c74a44f78b3a47dc48290c504b6333427b87ab20fe333428081750fa2527c2288c9d0b1f1aac83644f79476096c3d48ce303d61bec5f341eb8cfe16748fb890d118a0b7ca98953509a6189c2be871d0a0216748fb89110f722414862871720fe1d340ba836703d6163c1f285a70b5e13da332c043066216748f8866518461cac2d9927d21b630a43d48db68ccb010c19891f10b3a1c5c8fb9689121624140bd88bd1f9219943d58cc90d2a1c9cb1695630c4e2f741e486b105de4454adf90cd2c2220d2332c59d23e21c5cb448a1f1446096c3d48cc720fe05d41b486fb238d0da633f859d23ee24443dc890d118a1c5c8f883bd24aa0b7ca98953528220f8437a843901da05641b48d6523050cc619883b50cca2e5c61f8d1913d61ea468a95731fc22fe24f5cb971a220b8c1e28fe117f2279e17d83bd1e6519963328c4117324fe44ebcfeb121a2094a2c8d0c8ccb0fc43528665169e30bc346872b0b6e4cd44e9c7151871199633289091fc226c2484c71726fe245a332c7a90cca3f844ce46658e2e473495f8b9287e3330c5bc872b1e863f845ef4331866230fc68c8cd519e240f483e872b1232247c45e87b907e232c433287ab1a2a58b431386ab2c220b4c1779635077a2fe2332c6a514da096c3d48d1112122fe4a9483c906363f8483f86650d6e3f5237dc3c904b61bea484cc3f04b60ef416f885f22da07741b383c50636413c83f835f00b2070c78582851d410fc668c919307e21eac68a86950d0e2fe4391c3c900fd1a1e395907d123222f47e785690ad658b4313836d0d7e114c48f87b9123622043528a6714d60ef48b4963503c20b4c11a87bf10ce18dc35586050d0e1b8c46684d320950fc683e891b118a22043d48d110d0213542e695312bb210245fc862723810cc61f887230662310467989090f56345c3948d0d22ea268668b8a751882096c4858911117a1ee4b1686270d5641b4b088a2105a658d41db952107360634142945f1fa9242653a825b0f52344c350867f257e243448888c50f7224245fd952907921adc97a8fd4921319fc2be871d0b4e29d415082df2a62189c269874d06ce50441f283b703ba17ec18d90bd20fe511c360433193421eac48483099362246448b891f107222f43da87b922ea274c61c871719d609ac5f983bd0e56342452e8a5906da3f3cb1a91690ad615a416e82db03421ef4196833120320c240fd49d3a48247dc61e49b1a0fa33bcab58be893431ea44d889a107921a9412d890d120a23147e4907d137733b433f90f6936326744d0d1751a0e4afc61c499d921a241441688c51f9241f46178ced17d21c5c33f83bd05be54c44fc9411094e0f1418d8367055e082c1ae472387e2335c6128cc30e461eac3bc8bdf12130f24474ca532b7d1de638b86a7077a459c30947238e561c5c514825b0f523344aab83b7077a2f7c37dc31b217a3f8437d907e87e3096c83f872304b61d740c7877919e623a45fd83c907e21eac47dc2ef222a5144adf8835a76e20d2474cc4119665a1c48588bd0e2e167c5d18d130f521a54447cd170e5258b4313861f8d5619e4b02861e8ef31c8c3bc87ab0f5a0f24adf82ef222a4edc3ae9451106b0d2c69a4827a35a58b23d6c7ad185e327c6778be90e2e167caa647ada0fa245c3da963322ea32aa3bcc6a504b61ea43bc890d120a23147e4907d185e327c67687170b3e1a2c26a89ef238e0f1487b47798ef258cc6564779a5de4afc2cf8c1a8e47326c66b8c2519861c5c395925517be495c66b872b1936309438b925517be0f2412d87230f560bbc34a91152b7e4edc1a582988e47063c395871724aa2f7c1e48a2906363f8437dc6650d831c749974665a9da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe2343d1dd05f63d1a30ac851123e1ee41de83c5217a47745cb82d711ca082c4758f9d07c23d1c1b392e906c637c40e181951d65095668c903d19aa095461f8d190d4a3f841da86151a2a0db4389950d0ab1185653686fa84ab3464678872b207a2fe4428891f0f720ef461f8cd5078a0c6ca9082550c2a34541b687132c6a21fc7ce82df0ace06c45308d108c2b29b41f8d17b06f7169c2be963b23020dec27842559a321cac428891b118a30fc8c98cb126ca2e5c12a86950c2a0fc468a46158e564d945cb86950d0d0fc653680ce84ab58e4688417b808609540bd88e917f6595c5cc861507e23432309c4f50d2612621f8c715118a335c45f8d130c2651ac68b43099d9e300465d94ff174d05ee021811704aa05ecb2b8309122e1ed48ba8aa510690c264748aa5136105ee661872b02f62de47a188e917bd05ee8ee83b7079205ea12ac255022e010c679830914ea33cc62083f117f63f841da83f50df6344c68b92bf291e1eb6394882687e331041f88d170e521eb46898d0d22ea275c4d08b988f5b523c15043f186fa15f438e87471a26189c1504309988232ccb43890b117a24344628a7519ae0c245fd8fe1076a1bec68b8729290e58b4aee8d12861342f46599687121622f4486882519ae167c38b875d2a5a2e8c5cc8d1304b61a544478a75019d095608b825500850a661fa83b5280d09561e2825505320fc418483b51eee3f841de8be8861330bc3d692bf19da0fd41be83088f5b2434462825b0d4a1eb41fa89ba8f5b24147e489b106fa26721f8c29904aa41f448b87b522ea0fc44848c3887e3096c83e89170f6a45d485e945320fe30e483e89170f6a45d42db92bf23ee02ec1de8bf307ea341a05dcf9d03623ba40d181a11be239f405d939705290a6612a8299193e42f41f880c1076a57ac5c243f184aa0a646178c9f2d0e242c45e8717147e0c6c1f88be90df633bc3bcc72728e50fc66178c9f2d0e24344628a3f053e58e43d68ced0d2a033a14cd07d122e1ed414c963318350a6683e89170f6a45d4b438caa84ab09541da83f084ab309466182550ef22f7c1fa83c9053233421fac2ef0d6257c214cc25b0cfe1a7c95f890d118a43da12ac72b184a1c5c12d875d193649545ef83c904aa33441858695222a514417780d3276e119c14c802f07ea26dc7f742558e56309438b8c9b24aa2f7c1e48765121a2314649868b04b61a7c87b411780861d7408b825513d627dc6829657175627fc1758c0693ff33a422c875513fe229c502d6691a4127fe2808ce90b6211644ff465f8cbe36aa4fbc75d207a595c4fb8a05171a285c1758bee942f1a9422c8755077a1e24505c91b2cd233da502c4590a0241f448b908d13ff16540ba89fa93fb0ef487649fb878a51124fbd03d0eba332c5c082eb13db1404ad38be51d3a0ef412782d71236245c48f8825211a1ee41f093eb0ca609dc0d181952b1d27ae12a87550086045c18a859d13d6595c4f6845913ee2e3c461890d120a43144fd8bf1247605d42c984ff137127eeb348cf893ef1674ac38a7d0f6e1a3433f890f174e49043d48ba893db167418a8725170628ec66688c30a0224344828825218a27b4a94923b02ea063c3e8949f0cc6114464e96430b4e1eac671857d0d863e1c0f9946893db16745c188c3120a431448688250d1a2f9c12782d7007a09dc05485a713da1eac34984f509324b4422889f1a0fe05d43e849ed878a0c543d4931506f20bec476951693d70954021811711ab47c4449965716ee1674461890d105a16844748bdc8b433d0c35383bd0e4e33248a083c50b41095608b804304aa346418a965719aa33c446a88e98eba0baa46ad07d123620b45cb872b0d4a2fe41de914111d6082c1b3861f878a0d7212ac043022e0c5412a965719ae33cc5cc861f0f56345cb54870f121a22fc5fd83c92d52242c45e870f0e5251ca45fc8250ea2531ca9680a919661a4c27a85a70932472c686461f8f52344c745890d0c270b8c66b86a10afa1a3446295190d8d095602181170eba184c30f8255170a23543758727239a33bc48683c525760bac3d4882d04162fa445f8cec91ab184c02181170c3e09545c2875d1e860bac5f440a18d620c5491d9493079254a4130964314a6285c0f883390141095683e89170f6a45d412a8835873a5aa468442558e5641f448b87b522ea1ea441a8a5f04a920d61ce8f4325e22fd230fccc3062a1cac30f8b7919a63d0cb54870f17be242c1e488bd17be1caca39461f94522de47a18bdf04ab0c5491d818f04aa1b02309c1170663595c021417b99862f7c66786a70d0a1c54309411780860cc43aa8117076a05ec30f8ce908b219965d58c4d209e3f841268c070d520b5c14d8d208c3f0ed481e8665186a187c6154665a07a0ed4332861f171a0f147f08bef077a0b5cab98f331a021ea417d41a9835241f2332c3b5170228cc1e290bd1fc248ac5f295730d82339230fc50120fa11640d4c917211a433c2ca417b822e0ed40218331035205ec5aa8c2d186e1a3453e417b8352167438b91f7121624144878911107222f486287ff0f72187c22c958702f6294452a83c5217a42e491581750d82046c681461f970616748fb890d104a3f845f38351a8b233720d4c59d23e206a45a58c231186140439585b31cc506a68f8859d0e2e5a240bd8b770b3a) (ReplayFast.packedGroup 6 0x1a1a05dc5010e5602ec22c81a9174a0bec0ef8bff168a1a0c83e8f3d1abe245c48f8db5211a1ee4126859527d605d41f083b71e4d077e280872b017606a45d28459077a214448b891f211a1ee49f583e0835311648ee94a9076e05d494040bb93da2e0493b83a51f15016e9ee95a7024e4774a5483b702ea276200ec03d02f61d5408b804300b634146748c0708b202ec0d4859b198200741da8664803b2a5400e41a999d211643aa9603114e06a45028baa835331348aa84f6817733a460386a91a0a16c422c85010eaa349c16f80bb17560ed417d8683049e355c46681df20a102ee6038d2705be313468285b108b214043aa80bb0b3633040d48d290e520db41f588bb064e34820d4c25b152a04961e2831b024902ee6038d052c06229c46280bb1982301c69382df0d522a542d381a90e3a15f4690867d0b0258ec3a3824b0c4e2a34b3286c88353301c69382df189a34a41b68f71291a3d7205dd6391a4d016e01e817b0eaa045c021903d2b4e016c61a8ccb17de11640d4825505360ef412d83c50175095622c8c350eaa095414dcb8d049e0b5c14d8cf684ab0ef412d8695019e1bd4ad68917211a4fbca1d40cf949e554439380cf1a0106a66658c352b4e40f467e8bef149e217c1de82df22da07741b3836d078a0a54680858f05f5028612784590eaa028437a86f91fa656b2050c4590eaa3fb4aa888a70de63f7202dc03d02f640f408b80430a02028402d85970b3609545f28bb708b20bac1da81a885d72f6427a825b20fe0df48c08c030ace1c4c1b6887e84ab40f4175825485e31edc48e885085d71164395850110a2245c846859502ea50cc28084590e56214448b908d0b2a05d44bd42559856326c1de83c506fa095467295731701095612d80bba17a514c05d907e80b705ec01e95a70086016c1da93dd17ca433c875405bab4e016a050c17b007a045c02180a1174a15aa0efc8a7134e06742ca412793da2e02050c501207a096c19580a0824b45ec1bd907e81431cac2808755185633840508ce52b16246c48c913900f102866708be52b4e40f41de82df22da0d9cb1d4079864e336a02dd3dd04b62f949f790ea807b05ec08b80430b3a00f4092812700b61b9c2ce8315247633341e491dd171e077c67f817508b2295c486890b120a243c43d88bd218a1ffc2c985910dde1bd42d780791a0602845c781750b3a32a4a3d80ad2a023f0c6f884d303ba0f5ca7d860080f3295c2ce857d05e232a405695011f86134c03c41df82ea116435092ef05c624148c490c509a613542c88ca90b5e129c2d38e37035a17fa02dc315247605d41e491dd0e4a16740ef95870f6e243c8ef82eb00b60954902870f1a3d016e1e48a8100b50bae2ce83c923ba078697788c3174d077e2ce8a3514722e0c0d38ce303be1edc487874e83bf14043e8949f08a2590c64e41a78d1a14042ce82e311862434482890f1222209446290c50ffe1ee43e8949f0cc619643618277210a1b2c11880ab0872460c0ef81a702aa0f92093c8d500850496021803d232a010c08b817b007a04942ce8127186e333452a8a510e2e11640f08d032482242c482890f122220e445e90c50ffe1ee4841811a83c3295c37d4127879216743ae81272b0e1edc48781e103d61ac41fa82ef222a514406993b708ce34d401792ce83d747dc6248c4b0e1e56620f0c1e10c7a0c2a0f0d5870f6e243c2ce81eb2d7e4802093c59d185a049c673872908164902093ca3b0df50496021803d02f646548f88043079216744498c230e2e47dc4858905117a431418d925702ea420409287791cad04960218a250df500f60bd811700860494093803d08b20cc40f08bf1171e1aa412789df19f109569208ba883c300f4ac387b7121e16740f088c3168d078601e95870f6e243c2d8859d03c2477c1ce403d8b3a595c5c188c317ce3334b2b8b83049e0b5c346859d121a241441288c5218a09dc01e80a9154a339c12a8ce309ea1a4c6c084510cee27c212ad46b19b9049e44991f1024d078622c859d0eaa1a3490282550dde229c7f641278b3a2f74b2b8b77118642cc2d0412582f61d5408b804305d604940f08c37199a2fc422c86a9024e2e3c16b824f053633e2093c4590e2e294452a859d04b60d446819241121624144878911107222f486287ff0f72049a1a8c25b0b3a0d44373d1df19f10d4622c8905218a1c74a1f93ef0b2507862ce804303c230b4ac387b7121e477c62241e1a89216745f381e11706481c486882506a10786280859d04b61a540f08ce70e5247dc48588bd2c5a189ca0c8c9d09ea169c33886e71f120a2424c41e18b3a1d3c12d837d120a4314280940919390496021811702f60bac0f08c37199a2fc467f867f257e2434092824d04b6266c1da8d76824b4afc48688c50b3a0494681946b19f107860f08c2d03d7448462441e18b3a50bc38b8a3514722f9c67189c305420b7c89a81e119ce07ac2b5c3b52a8d078695f89110f722414862890b117a134c21c872906da3f3c31a83e50ace15ac0ee81e10c02460c2d7901083d7096c0f542eb82f6167402182eb112647c46118a2517ba1c5c92a87271992033c30ac66d0d2a59b2175c17b23e2010c0bd88931846288c50f8bdd198e0da40ba952284ab48143768fdc82f7045c021875d02f6095417582551a3233c4395903d0c2a)) (q (ReplayFast.packedGroup 6 0x286c86440398b8e0f148ee8751064a127c1c28ecf05f61a1c6af8f5f028616740f0890d1216209401c8c0117e230144e089c5168e0f0428081a70e1e1ca4429817502f223bc83f87c5049a07b48ff4039893e0bec2e38ecf1ebe050c2ce81e1121a23144128f5d1abe05ec01c85a7061100e63468825049e09dc05591ff007254b4462882d0ea21a8c9f89531119a10e42c584db110a1f5441993bf0b7a0acc02581a682f742f41e285c7174e26649f886270176033c0c6865c82873b3c5fd8d131732345c2dd86a30e1e22e483a9405298e21d431980ad0156136a092c1250721046e7a192550e1e2e2a082c11b003a171c021812703be0f140828d01186a1c9c1b6817b13962fbc0a183bd22d213ac30a8f6f03ba458c0b88600828733f461a8d0106da07ac5f7410586360f14a90818d0b8e041412a84eb0d5e185490c814284ab1cac18d83c52a4206340ba90bd04aa16ccadd8f9d11ea0ef44e589bf18062edc14c962c84ab0f144e58c3f1a2a0db46888bf903d70ef416f8f6f291a3d1a0efc127023600742e38043152a0f1418d9521031a04140ef84eb0d5e18540a1c6df02861b920efc043003a046c093831b078a54840c690bd152a06a405d935d266d049e00e8391003a0494021411b84ce05ec00e85c70086046c09384eb0d5e48641e2831b0c2a54848a19163031a050e12482550cee286c82783b5050a517a093c043003a049c4498143078a0c6c85e952102ea06340ef8c311866273c14c93b283bf16743b2890b117a42f40ef81450e4e07acb1641df8b3a42f40ef93b30e4e07ae313925500fa26ac05d41df948e292c1b489cb17d906a60c690bd06360f1405d92dd06ba186c09f81bf04322e7cb2841278b8e049c27586af24320e4c06183c5063642f430a8a8d2a42458c12a8601031a118c50d8171043e36ba093c3c5063654840ef872b024e30ec0d489cb1765077e6778ced0e4e272c0ef41278e56049c0a281eb22ea341a0f5c90b120a22f47e4962d2ac6189c95b8bf4824f1cac0c683c5217a1d7495f890b117a06a409393b31f9e189c2b391a903d60984830873f0d7a3f844c0823b0606086c50d827c83d726cc05d412793962fda08dc26702f600742e38043024e16740f584eb0d5e046c6258c372482241486283c506361854a90914322c605d412487d108a2095208dc01d03d61abc275804302f6099c093859d0b8e1c5c8fb890b120a243c4888839117a43143ff87b9078a0c6c30a95212286458c0ba824904aa11443e88d0314aa294408d4255899a40ac85841eb808600740bd8267024e16742e381eb121622f412a8cff1892051428087170e523f3c2b383c5063654840ba8d65235632ea12ac267008600740bd8127093e0f1418d952102ea095462589e513c230dc38781a70a022d546b28c2105031ad4850425580860f1418d952102ea099c00e817b024e16740f589110f72243c3ff8905218a242c45e88390b8e1c5c1408d0314aa294412a811a85030f1418d952102ea16740f58905218a171c3e882558cb211441e2831b2a42063485e875d0d6a01f43d982552a16107c12d945300620a04a2f41278536344c30a914319e6189c093429b98820f1418d90bd00fa44a4a908bfb031a0a8414cc6270175099e00e817b072109561da82fb1d9e3cf20efcbe903530ef4aab871713a505ee021801d024a041608287aa82871c3c38b8c32820b171c27592190d6a0f1418d90bd0c2a0e4c0619521151a063405d86d9020a0ed4827922b0cee5184018410581860c6c35a875d04b6514c534945f043e493c147892706ba0d940b18104824f343468b8c410f5a45d2092c6b52a1619142e383c5063645ec26e80cf173e1d044808f4a822f2e7c86840cfa17a54749ce80bb083208640c681431cf102eea8e939d083e485203fd32b008501e69b78daa807b0aac021401d80860aac021811702f600f400e807911d20f2405d8d2705320984660807f17560ed41cf80ad28f902ee6828ce9019e330454a83c90636495c05d83f11a51033e2d885011b56229c44085cd08123f0205dc7290b621164280925702ea165445280a19122016a03cc01d008623a4021801d0792045c3ae8079232a0fd447d4079807a05ec81e8043003a098408b8079186a293c6658cfd0d4a02842cd8ca7024a3404389836d0ab218a467b40a188b2293c02192571fc205d41da85910b1e1edc2ad8d0080f300f40bd8043003a4654280903d00f211649a8925680f31cac280875518563384ac5891b123244e4050807919c90286670958b122e423448d913909b230aa02dc31b0c8d007601e817b022e010c00e805b1a0a301cb2b89ff1755016e3aa903d0176016c2cb859b0142332c5f78ca7077a116427a80cf171a27ec09386f514162142093c175230216542be87b71a02247491c40cfa3ba49dca5481af2b4902862cb859b207a028409380cf17b206a426b40cfa07a165c2cd80a1024e1164395850110a2245c48f908d0f7216549f5817503be033a0d4c4f50ce6099c0d441df89ea42f483f867303534b4497495f0819f27f45b940a18e5614042cb91dd24ee52a40d481af2b4a326a02dc0bb2b4e40f402d8ccb17de0ef40678b8d01421a2467b40cf877a1164a54869502ea033c2c886f505e1016ead3903d00b502ee81e80bb17de33f41de82df078a) (q (ReplayFast.packedGroup 6 0x37dc11c8103229213ca0caccaf183620ec6554143999e334c612883b19a104165a78b9516f22e141ce8b9306da1c6431485b724fd01e60ca80790352041428085b1028607440a28cbb0e52197c6d58c01114a02861e480a083a33d6c65f883b184106a64418ce280f32e0c5c78ba9073a2e9c5ba85010b6201e44ed41959a2e22a429a417d8b3621f20bccb7d16ee3bd45b34143996e3d6c68e413f9992308c41d8cc4820b33fc4d28d0280b70f2402d40d5a63220f44bf8ea2810b16a400e4025803a010c0f5801d0f4a010c0608105010a079c0f28025072a0e5c10a40258bc607743b787a50f4e5274012814302f2395c393813f24ae03520bccda904723a9c6ed819d1eb10096a4e8025028742f49e440258bc607940f387a50f4e52740128da90112495c14c402580b204d4012952901b20f140ed4085820a010c00e80c1293a021413083c924ae050c9c5941b0599050e021801d018252743d38105010a050c92b817904723cd20bcc76f06820f243d387a521e63bfc0bc86db256d05e63b783970ed605e40e185fb0af609f20bcc3c90f4e1e94879835e8287010c00e80c1293a041404282d31e69022604485b50b66331a044ccd10b6e33b2042c01d0ede1db43d287a700860bec0bc8195072a02249c5947b29164fcc042808126be409472282551b3a050c7058ebd1d7e0ef42528be306da2eba044c043072a00743d382fb0ede1dac1a08059272e40948fa817d04ce391404493050bbe071c6e08d9d049236e47428e0b08ea27cc9d48ebe832b05e400e87a705f61dbc02181951c7e4e2c02c83c503a105e600e87a50f4e010c0bc8175072a0a6c0d483bd05ae2e4c5be8b890b6a183a0d4c0d50352077c97b8be085370b7c82c8d85210e2d0c06a84591ffe14044514179803a1e9c17d876f0ed61e940218299028a0a6c9c583c5217a07440eb901b00b2176c9af92ed02f2389c1ed83d50e5e3b9a14dc75d11b201641e290bd03a20364040919e8533401c16f8b430e2603541b6927f0c52410212ac2551e55099e6e68eb903463caa042c66f092611848178085203508e617d8fbf234d065611c81950346065c6d841959d4a06546ec42399d323b140ce8db882f305e411c81a1032e390211cceab1cdd05e674d8ed10336392a082c043003a03043d283c5063605e408281e703ca08560d58276820b010c00e80c102f2063485e83c5293a1e9c3d2876b0ede04149c5941b28f6522c9f984690d9e0214038808126be40947228d9d042a099c0a192ed04723b3c163897704360a8a11cc2391c1639247648047006e10e40379183113e129c9ed8ea10bb6389a10ac7a526be1e9c10a82559d72068472d4105808600740608179078a52740828059272e4b72124c3d703463742082c3c50ede368c12a810507aa0d043d382fb0ede1dac124808504fb25dc7e0426786d60dc4625424985f60c0c12492b684ab1e943d390f30682085679a8ece82f342f41e2876f24ae0c840bc81e70bc617d406c86e903b6016485d41798f4e527492b8ecf05f642f418d83c50ed61dbc3ae95971c7e01640e880d9010204d47b493d08287068472f4105820a39bc768819f1bc104166dd81a10346367a06ad66f0b6616d45ee40c1803a010c06083c50b524fea060c043003a04140bc85c7078a4c4412a8143217a0f1410a818d04ce08540ba931105f61d742e380d5217a03041e2829520464d1c6ff8dc720c60ef43c081a92b1e077a12ac3c5020a171c0a190bd078a05e410a818d04aa099e0f281ab0ed2099a13bc36506be4d74508426786364b7489493ad017509560bc85c7042a09548fa85a90bf909562e38179020a1d7406a82fb1d9e42f40609346842b41fc336904883db0bfc36f410582f204120f5d04f0cda16a47e341e1967a2fd45d98bf710762fca0efcd8517d506a68438bf482f352742e3875d0d6a035474083c5217a542c0bc904f21723b7c9158677035202ec0189023155e107c6d085eb099105e635a950b0ed61db47f78a3d02f1069e0d984cc82f31ad4a8590bd0eba41fc33c818d146202ec986945e827f558c48f87b9077a45a41f089fd05be05141b68b52824b16a4af9410587524e3a06ac6b50d2e16ac27094a520524e2c96840aba37e00e200ec039237e007201cc01d0086041401c813f078a47742e380ab024a1eac0a191dd174a1a1c17d83bd1ebe2fbc2d98bf8819f0ef4aae903f228102ae1e2919323ba171c54a8d271756346417181250f5602ac8308d5f180e033c06a8cc081570beca94873f042a086c05540cf815a11544d34039820a00740218039019e010c00e813f8b8e0f148ee811b0eba04fc0bc411b8d5e4e2c8c28e80819f04941e291dd0b8e1eac0a183c523ba171c17d811b02f6069c44989ab17da2fac9d98627019d069e1e291dd17ea2fdc4d980cf0d3e421c313907482f70ef4541411b82f616744498b8b16761c9c08d417b972a2cf45c9870f0e4e0ef4aab403980860074082812500721d740bd81798b8e13ac90c839301863f94546817882f7010c00e8105024a00e41e291dd217a0c44060813f8b8e13ac90c83c50726030c0678a8d0db2576c0468377027e3bc20bcd5c50a1e1802067d0bd078a1c943ae80bb019e0ddc81d4039878a47742e387ab0072050e130952920c21cfc35e821504362604055cfbf173e) (ReplayFast.packedGroup 6 0x2c4426c85350a0211542d9962b0d4e16345828ac10f6e24743c383bb13962b9a100c07f08fe18043d485910b2e0874100855389b2081473f86150e1e196484e89051f92558c32e85b30b9d081610286770cc9081632c868b241a0814279c3bb15bd08168f0959f0c8908062cb8b2f163a13dc5898ae92482140473f890509e640140ba807d15864e2456b8725003204cc0618393011a034427781d303ae19d450d835306b60d5c10085170409087630087a90b26087473f86630cc9087626c821d0c2a1c3c32c909d120a3f24ab18dd30aa5185630a8b18843b136433b870f0cb242744828fc90f061a9c2a990c90e7e54a410e8a1a8cef136457a8b1920d6558c03e8abe8b272c74589850109e605d43ae952320fe28f47f2447f8b86165c03f85910baa11fc2d7859316622bdc58d8b2d1622136428084550b1a1edc48e923910a20eec5608c8715cd198e387860f1ffe245c3da909d0cb3196457745938b2e01fc2c885d508fe16bc2e386630b25199657a8b1921222c0a331d5d70ece24148628fc90b023ffc307cafd15f641c457545cd9396154a2c9c5af165e2be458e90711625160657a8b1920222c3a23fc71d1b95105e2c0938280ff105c23f81450b2601fc58b8af31652587c3878b0d2bfe54e22c9c41708fe05142cb8591162e2ca4595927d0b2511fe79b847f0b2e1644598869f2c3e14d223fc4170b2e1734307961f08fd197e49c893d15b23534559447f8b9211fc3599513215e2ae43248ade88ff172432f870f2b322414862932b08fe2bb4b0191bf15d511fe3879599121a21ec23f8663128e2b746a69513156d198e6ac90708cbf17244ae896126562b946a694fc8c1f173420b85970c1e2c6458e870f2b3224147e495910b5e5a9a32ec07d1571183eb0f84170b9a165c30796a68cb32be493e8aec8c8b2b7493e8ae88a9b2cbc2a686158b662c3a307c67f0b5e171c2a6859b0e1e2be482a8b128b9b164403fc5c92c3e01fa2c5cab91a9a2b7a2a6caf508ce2cba20bc4170a9a2c5c5798b290b1618043cf8b2b0b1e164eb0f8b0c8b1f16cc82a8715163d162e59485c70b922c048488b2a8a9b587c0934417882e164cb0f85170b1e1c742cb85cd0d3e14d42a68b090e56240c2c5454d8d3e14d489b8fef0ac2153473f85b30e1a173e03e8ab68b9b163c589896d16622c744b884f70a0239fc2798175262a2ba46a685a180fa2b0a2cdc76108ce2baa2c9c4170a2e163c2c8d61f0071163e38e875b227a16045fe458b9fde15822c0c169236e1cf220bc4170f3e156e2e48600882f1c748c581271a6213fc2cb855b1cfe162c0ba84f3082e1602279cb3115f22c742798d64882f1a7c29a8dd30aa64bbc1de82df121a244446287b927e2105c1ee458b824e4c542c0896d166225c45748d4d1ba62b0a2c0d1370d3e14d42b089030e1a1cac6e98ab68ab744dc27b869f0a6a15342b0855b02ea228458496230ad73c2448b454d89ee0eec2a6456195be2b646928adc8ab74c241db854d89ee1a7c3c489170f6a4bbc29acb1b15ee349458844f796622be45898b1d20aa13ce38a8b2489bb229c46294d289b31c9cb304345a9520d1226bc69f0d4a2c02264cd4d15b50d8e1b1918c84fb138413e41058b66041224bc6a71329035635380d4819f1a9c0674419879e1062176c2ed23c511be054913088db037481344678b3241ac86c86eb08aa1bd4829858c800710c400144618a7e3c0a20fc5b10a99106612b849688173bfc6d743f5845e3ec21f8d52f06c90fae03996e4879b0a3c72a43c18b86010a1cbc2390ef50e469258fa086f74c946d943778da21b5404e436b804e080a1b4c4230ac1099e2bb81e7028e158c133855f00aa2dec3ca4363a23212743ce8443007d0d7e39393130e690d469db915286834e0c203879c866308bc11b8f1086575af41cd4321835e0d8a188c25b23b10c267578e7503363e2217fc48b08d90bc67358ecb03423d72175c4e1276d0b367918f471e320ab470f42bd8d5657c20b8c74302e10ace203852e846308c44ee42a38a0a1c2a14dc4731aa90a665a1814484fb1254a4b8df52949099e381855e84ab129c937421980aa106c10c8a8c8493012477b42398d321a5ca3d42158e5e549a012d61f00490826a1a82bd03e107ae3218f6683c3051c930905e805748ac01541df8e1209da0e8cf830a823a3a0d4d22f0085069e0b3919e832b0db4393916882f71c9c1b683070776484c960417980ea01cc1c18efe82870ef44fe8fcb2ab904fe17d817a807b44ec9c64025807a009206ac3bf2442577a00ec5cf008600741e6879b0f2503063a986a7049e426a056c0d7079e4452042c53d0a8a3a3203cc1b7034d0096021801d004a0304a4e808526224c64824866d01aa01e40568143027e05148fc808902f23ffc48c8917107242340ca8ca3186233d46d5836d0dfa11ba0cac50127ed05e664b8cd9184e166c0fb836d1ee20824786413f85c6494c09f84590b6a05e40be8ca5194220ec60c41798d3e46d4082819b033a36b411c8dde827f04fc34f87530e561404ac5936d1236246464a8c99182e44e41934143873a05e422c86a50b6a41fc0ba814316de4db45c44143820a2e2c3148b4d0e320db42ac41058a023bba056c105015a05146838c3b0e4e55cc975950d03c102b60a182e324a6065405684d51bbe)))) (q (q (ReplayFast.packedGroup 6 0x56ec082958b255a2374228845508b6116448c85a5112222bc2a3886108120f2492e8aa9124a18ac20843c995e21a5c996849915fe390c26543af8ace15cc2be85a9262217c42ed879b00f205d404485f50ebe0f245978ad71656154c1c29533075e4c5c2adc07d289d154e2be80790f362cbc2d4931116562ba4b0b8aad0a2b20ec59243c989b20f2456981450c2a2c3c34f8783020a397448c845508b22b944488af51606585c870932d1d9a04dc8f943c987922b445868edb1f9d0f2628a83bb07911456a25811d08fb246445e8fcf159d0f261de8ab1072e564448c88bd1f9e2b2c082807d08b22b221cbc07d1739022658b8b1d16321a7c26c8089159a48a4389836d1f9e0d7c47a83bd1f922ac4ac8823980fa39fa044c2c1154602241d38adf07765624467408985822a8c9968aef162a11aca258adf076e4fea03cc79b0bea1c8498885a90ae601e4012801301560b041d3839729260bec23e8dce80f31e6c2d48573015601e43cd85f50bb64c442d48573004a004c1608f8f074e08e4a4982fb1b9e3b3c2d98de680f31e6c39085a90ae601e40448397004a0e9c00940898f3616a42b980aa80f31e6c2fa85db0be24c442d4857d0ae6022403c80ab804a261c00940898ace371429184951be632946518ca924ba328203cc79b0bea176c2f893110b5215cc012801305823e3c1d393fb0792199c33581c505f613346e78d8501123b3a00ec4e10b4e0074ae0931900f202ac558401dac3e01e422e801d0d5e4c443d085150aa62f248368b448aa701e42ad8bc11796154c5df455b8d5e11748368b3d16762d1c2a9c8931561145613585a70b16007600e85530a2a01e45e4934b0f55154e03c9403138e1e6c1fc855b178a154c5e5455b8d2e169c7c78025065d154e5e08bbf0b662f0c4608bc6803b1d7c00e85159fe601e401c8ab0803b1d7c03c87ab003a2ac203cc5a708ba154c309807909c2171c22e85150d5e1a4c3ad87a11f66458a03cc553070a156c03c8043156e4c5c5618abb0b660eec9b1890680f313842e3845d0b4e1abc28285732bc601e42af458b8b8e51fa2a9c3850aa6158419745538b16138435c85a70aa5162e2ad83852c3e010c5608abb157a2b0c55b930b0d0a1a7c2c0c72b0b664cd22adc3850ab51586b0f80428ab7587c0218ab88aa7171c30e81b9222617ea12ec25d253d153628285c30ae61572207c0e3094a103a29ac15102124a8a293c5d100fd145635784cc8a171a5481544f788763e92277c62729a5139e35a91d32676108c927850d1435127628589b888fb421ca814341a44e009203fc5a900fd0bfe88d811c83a30bfc4b7407f80fe17ac9318204810b2d4404281d0840b08141a0859116350d06b0f847d00fe0d0427a84eb040a165c01c8b09163a2bf473f872b0d4a1604871447d80fe0d042f585148683587c2d3820500fe17ac269803908fa165c58b8b0915de1a7c395890315be0d043228b191cfe1c3c4f789cb15710d0638e9227159a0d043a3447d8072081458e43418c4e3752102c07f0ba617ac26985970b220814598834109f613ac27a8b0508b216d4352847d0a760d8c5968fff1df23ed448d8881096212b406f842d1f4911f65988b050d4a14d21a0c591040a2cc42d3859700fe2ca434f849d0a76174c2f584d315ee44dc22a95f9160a0d042da8b2d2b22246c43d940b09ce11f224ecb110a6a58ac2708b04840b164403f85eb0b2e127427d84f909d613d4b0f820489cf3be47da80e508663e92102c4e70a4e081433244e79cfe13da24ed61f09cd0d8e24e918d04960d8a1a0d1190682489c02c44e78b2201fc2f585970b4e139c2a984ef0c8a173c2a685b3276618a458545538266154a273c4d315f22cac27b8e7f09ce13b4102854d0e1e27bc2d045539cfe166a293ce7f0cb24244307451589f613e410244ef89ce13b4102447f8cfe5762102ca2d2c7501fe2d3807e840303b48c1407f80fe156c2ea9540826719fc3458af280ff587c23f820100fe14542c68597040a1804099855315ee2c6c5888b2d15ce16cc28083bb201a400491c413396622be45978ae90b261c3c73f909d120a40143d5807d15864e2456b81330726030c7f2808d0cea13ba102c5970b5e149c1028af716362c4457385012d1e4032102c5af040a149e2d7859288ff587c100807f0b1a165c32e847f15ee2c6c5888ae70b66140480688ab0f6e43fc48e85270c021ea4ac58b288a4f2c6c2d9872b0baa489c56a830707761e2c1c4447f80fe1634100865d0b2e149c30087a908fe39fc2b0807d0cbe1a2c386931e8ac32b8c34f856088ff0fe423f807d0cbe163c4a7894b0b162c5a32fc65f15e5163e233858e8a4f01fc2c68527040217546e585af0cba0fe42cb85c708fd19761fc8597166225b457c897115d2197430087a916564bbc6a6890d158621ec4bc807d160d19765988af90d162c7458985970b5e4bf4808464589b2173c2c0891721b111fe3228aef162e2c2457e847f2c45191626b859b0ca619fc8da8b0c8b371d842cd8b008b1f163c58645cf962e0514594927d161916063da908d0b021964387909c8b272c4c5988af9163a41c4597458d8b2201fc28a88e7004911fe8228978843b170c01c420180fe149c28a8fee80ff01fc10087a10ab50806b0f807f08fe18043d485910b2e08045988af71636) (ReplayFast.packedGroup 6 0x45647988e890cc63c14772836b9f420c9479e901f051e0daa331c10925620ca4a0b463182960424700812b04461f9c3f48a0d206221ac44f8f611e9a1004318912c8cbf045432ec09b27ea47740c842559cd6197c754810b033619747ae8f5f0bda17a47aa8f57004a055c21b8325025a5b8c3f08e890faa06cc70f915904a9197e07c93cb27ea026c6b08f3d23360094392901d299119760cd85d71eb90b6612782d91e5911ee23d8879202104fe3be829f0f5604fa32cc4fb1a6d105e2bb87a9151e0df43d486692c76105c2038a90882f141438e8416851b1a4c22e86af22fe027414692e88c8b1ea4b1d4633877a0ee457441a9835202aa30ec07f0bf91856497837107bd0e461c887ca8c2701448c7460f8772455a2c8c46b0b21176e8028fc90b6a5a322e7c2531b221bb4378899b24d9168638a969688af1adc11086210c4a4b9c12584430e0205b450680f3058d028e16f82e3166e028ca898b7481470b8c54e82e30b422d5c22b854705be2cdc4be8b6b0592028c5b345a188ae151c17182df166e16848ca875d10e5168622b93270a8d115e1718a9d05c62dac280845716ce16dc83e8917211a11642ca81752c56165c29d859b8efa02ae055803888af0b8c5b582e3153a0b7c59b82d308ae41845ab40bbaa3a015405d45918d3e1a0c1288d9305c6233c36183dd0d960f84117843902b220c22c7d2290ace0c1c42588390e260db46f586fe8a8f2bb42c58ca70a8e1e9c65187a5194a3cdc654802500860e9ca498bcf28de32822a3c5470b1e162c653859112ae30622c9c32500491646192802515d9163e576858f004a328c5e7858b194e48745b482d915da0bec79e83a70085163e2c59311194d163638787272aad162e3af8f3700722bb22afc07f0bf5154eb7a807e8a8f010c57645158e3a0a8a139c9110f72243441282731d3e0f72249c6050c52234223ec47d262e2ac49858f3715861cacacf83bb0dfe2ae423e8ab10dee4c5c79b8ac30b660eec9a2878688fb587c55b445ba0de073c8e843c9804a004c1898d4e875f1f744de42058ede179c102439795b22bd4563922915f101e63958e9d0b6614047f1405b807a1c842d480790eee016c052c3a70049016e01e8573008500f62d4872100f21dcc333878f0b521c8403c87730d3219ec336877726324c443af857d0ae6159c04480a5007a0e9c02d8b1715e62a9c571845504a20eec24b9287262e135c1e7968a80b7016c0448397075e16cc56e847d15410ebe5518adf08d62bba1cbd25d073a2bc42358ae080b705145878aa915ea2c8458c8ae504a249c201ec57d2622159c03c93190e4216a43b986990ae60224052866d0ebe00f402d8145161e2bd458c845503ef4fbc082405b83ee2c5c5868aa715a214042d98fcf2ae623d498b888b00b507de34f839703ee3a742d983c883ef2a8456581f716150e5e5518acd162a07de0fb8748814b2cbc5958aad15f22c9431482e32666029447e865b267d0cbe389836d06bd09a622c8104811313645898729165d01e603c879b262216a43af857d0ace02241348b17163a2c641978adf2c2e261c5518acd2ae6116a197c3bb28962c52134c08900f217d42ed93110b521d7c2be85730ace09a426c83af072e2c340a2832f15c6261c568836d11d6116e92b9316865f16cc1dd878712362464416889121c204dc0ea81d3079e031419782d72ab10e5e1d7857d0ae601e413484d9011217d42ed875f0ace1a7c1cb8615161e1e0c48d8919105a2244870813703aa074c1db80c5216a116a1cbc3af0afa15cc03c826909b202242d4856708fa124c1cb891b150e246445e8fcf0c522b3a1cbd5912ac60e5c55844938ace261c56e85b324ba2b8223ec2e30d061a7c1dd84c704a211ac723885711ba4a1c31983dd07c21b2c22c837110110ebe2be857300f209a426c80890bea176c98885a90ebe159c1d78aa715522a842d9958b123624644168891117a43847e78137153207540e98987018a2a6c020845b879e4c5a1d7c26900f24c442d4857d0ace0b04b0b83af15a205149148ae2875f16a42b385730afa176c2fa807904d20b04b0b84d901121d7c34f83af15a618545878ae511ae1e0c98b89191122438409b94d0875f16a4b0b82c10afa15cc03c84d90ace0ebc2d9958b0793497423e43af959648a456e4269811201e43cd93110b521d7c2be8573165e2cac1348ad7075e2ab4b0b8ae92a66106498b43af8a2a2b5a134c57d00f21e6c597857316261ca49888b2b0be216a42b382c1130e2ab457482e304a22c9438886292666029447e94db15f10296999922311f9022603c879b0bb617c498885a90afa15cc2b3817501121d541d782c107922c4c5978b2b155a140439482e3014a51ec57c845b0eda2c943a4899f1da607cc1fc8305068609a4a3b82fa88b7159c5978b2b16261ca40528af9058251ec39087591f1e3f94288953d1be61ad473f40a58e421a5c0528f8f03224e64098853707f2267c59243c982ea1d642b384d907922c3418985010b66116c2ca845108aa2bcc34b910088b716cc28088a50f6e224448e87872ac60edc1dd864715610f2626c82c102ea0f245878aa108b6124c576846b15ba12661e293fa89270b04550869f0d2e3e3c56e83bb250a389222dc45108aa2bb434b849316160fe44cf43c9858205d43af85010b66)) (q (ReplayFast.packedGroup 6 0x1504330913280d701ac001851f0585022e027806b00060b0c28f807e80d7000c76580ed029a39ac035912b1e26078a035ce6b00063b2c076806b1eae4f5400182c30116169c9db408b80060b0c2e88f5f1d523b2c076814d1c3e129c04592e503c5022e00182c30ba2022c29d813701333cf48f580428117000c16185d11ebe3b2c076814d026e35843e587f10fea1fac43a87db10aa20040f18f3d01163d3c04c8e1f094e03342de83bd1e8e047c1ca802500861c942a74099a7164edc078869b05060714242829305761adcaa7408b8f1a103c9d2406b9cd6000c76580ed09a60b0c2b384370c0201ac75481c700fe387c02a866480d739ac08480ed032640e2001c18b1eaa0a8c754810d0006175c2f48f5f1eae14fcb66400383160a8c7ae806b1eae17e41b58e6b00063d5421b82c480073d5421b81511d5214ec2a08f4f0116377c8a2819d012611d405887c90fa61f5444683ed09b6137c7a6849f053a000c1f3944d1ec1022e2a08f4f1d5203e40dd8e1f22b2022c23484710685022e2a08f4f0a8614ec21b815102ce01243d7849f0cde3d340458a0d1ec208c47828099046e08ac7988f19067a0d2a04cc04902a208c401d8437285601bc3e1888910de1cbc26f89970801022e0458223084a0f9c78b406b86d639ac0b38f5d05463aa4086818b1eaa17747af85870cd6377c07c83991e9e29e409d806b0a7606e404c93b683733d7475485871c3e456494c859b0ff90266220902f0132148c726413b9eaa127c2538e1f27164da40dc825725ad01ae08685b9116e22e43f788750fb604ec035806324de136c207ce1f08d24eda1ccc10d0856128c2a285b9116e22e43f78875081e04ec70f806327ae4eda1b5c2a31d523d740cd814b021a062c7aa812b0fc21f9c3ea87cf07323d5c2fc8437225e14ec2a08f4f07da3d342388e531bbe03e40dd915906d618c21f6c4c50cde387c8ac93e08733052c1518ea9021a066c09587e91166062c7aa85dd1ebe4e042d1854508d211c47a78343880e3d32151c18b1eaa0a8c7a681ad1c3e45641a1839907da39ac0d88f5f0bf21e347a785730cdd0fb61a182a31e9a062c1f643998686062c1518f4d073239ac1f6c52323010e661a18f5d03163d540d68e1f05463d346b0814b02120ccc6ef93cb0906123c0d884cd2b0617e4339843d07da15cc3a2434385463d340c58f550bae17a42948f5f1eae39ac19ac53f086e4bea199c1a5247e4f9a151c2a303623d7a151c18b1eaa0a8c21881ad1c3e456425393b0854711a423982a2831717842f985ed1ebe3d5c7ae81510a7e062c7a684332dc63aa48998011267211a423b82a3a796377a0c5c5e11ebe17cc7ab853f0bda3d740c58e6b27023aa42558ddf034a14d20c5c33307da178409b818b21be4f620c5c5e11ebe17cc7ab853f02a217b47ae8d611c3e0d0c754810d0b0e025403d87fb0fda00943fc8f3d0e4a062c19a83850546010a1a1c3330202059c818822307da01542f685f31eae17847af8d61022a58542558ddf006a0374230843b1ec23f1424390fd1d861864a0a8031063207c41a18399032112ae24493ca866717847af85f31eae14fc0a88f4f085a0ccc0d68e1f226615b425580112d562252199c5e11ebe17cc7ab8f4f085a14fc162d6d51d510b0e76582c3058a17641998f571e9a170c292433385863b2c33a85d91eae10cc1998e1f01be0b3c9c28ea886670b0c2ec8f571d9635840e384bd1d520cccb6a8ddf0a7615049b48f4f087e1adc26093b725864e2a161cecb0bfa17fc16782c2858b3b2c1a68ecb0cea3d54076938485873aa40868ecb0cea3d742ec8f5f0b0e0b0c6ef89e301263ff2161c5d9026e358433b84e103aa074c9b482c3058a4aca33bcecb0cea3aa49c28ecb01be4edc70f466ba28a06740498475251602c2292c2cf1d520e6c7a7842d0a825b521a6c2cf1d510cce7ae815b0cea03940f1880306663d343f188010fd650840498e6b069a3a2408693c3255e14ec7a7839b897219ba1a6c15b03c620043ea8d61039e3d1c0e68e1f26363c641ac8518866710cc9c942cf8d0e19ac16786751eba0d340e181c90bb2071c7448f551c3e0534b6488031b1e1f8cb6d80071bbe39ac2918e73272e0ccc8f2839b219658321a6c2cf0d0e358433b8e6b0a4a4e5c289834d1a1d19de0ee8675059e17fc7af86c30cee1ae474446c382a6048c343844b059e19ac33a87250d861ae4744928f000e15143f18f4f1006457c70f84bb12ed1b0e3928d610a764a3c744855125411a1e0ee85fd0d0e3a247ab815b0cd60b3c33a81c9038e387c06f81e310061f8c0038e6b272e343a35cc35306aa06fc35c8f468cd70c9416786750cd63d1c33b8e8906aa06fc35ccf191c3e0b1c358c2ad08f91a1e0ee81c30bf919de16790230ced19ae1678325204639ac33a83531d123c6c19282cf06a63a24811866a8cef39ac33a93708cd74dcc73542cf8cd63cc40ac8675038a07040e48e1f1d12037c8af880123a21fac7af82cf027a127c29d8e7e8ceb07741788f5d032e3aa479e93970346377c33583951ce519ae0ee82948cc7037c1c8c1cd1c3d0dae0b68f3102c23a240b78f5702ce39ac04380f90cc63d542f08f5f0a7e0e443e583290fda3c143f1836a8cc7021c0b0816f02ce05b40a480f90cc519967a7900f22ed198e7ab8e6b086e) (q (ReplayFast.packedGroup 6 0x1d403b82bb126e0eec3868931079e491c51382c706ce3bf215dd4a312e61d7c1e292572a46565c8ee847d03ba3eb449642a38ae6184a14ec05500a61aac31240f18d7e01c403a829f05be03c214ac6a51fe90a4e346870d08f90a3e29884070ab9045e87d90a3047e1ad4a859251267a14342bc811685130b5c55341d59e020752141c2df08f9095616f867f0eae1a8c12983b904aa1d8c37686f10c1e423c062884d118a2334a98845120f1095612986a30eae2434482882d118a40149fe95312a36031426994b48283268c29d849f29ea108c0f581410ac5080e4ba870a83f3175c29341d7909a246c93a41cb804a2b4a0e2c69f0d060b8c12884c71b26237428141b985ae3d120ccc8db08f9062e11982370d8d061e16b8002829f0bec001413b8e4e163a096c4a71c45047e34f83bb0b22421202bc4550209013619b85188047065c9e140079c46001c71080511c0e00849cd8e0526e2014c70b8023009a001c71083cd1c2607a40288e0700424e6c702814b021201cc03b807500e25aec144800304d6007c05e8025064a407429c8043101614ec94a404d9b2a01cc0108057064a04d4702804d00a24dc47034057800e388401080571c0a469419d8e2280af0134028924d1c0d013602a8e3100a2381c0d2819f1c6e383c2eb8e390bda59442f485451f4e158c512400780a601447038367025a013402b8e050f961fb43f18007023e36540cf81991c1e0c84704411f809a015c70280511c0e04b402987cb1c2e1fcc407807300e2007c03a80772d7609ac0fc8e13203e388a02bc12d00a2381c0a780570fe604f202bc3eb00e2015c039807700ea5aec135804d00a6385c40781f91c260cfc7114057825a014c0288e170452381c02a8e3100ae365401a811f030e04ec845812d00a2381c0a785f32d9e38d209dc14f0275061e01a812d00a6014470b82291c0e053c02b846f027743943f8813c823f10a42168e2f0a4638d2026c02300ea0c9408f8e13040601341478e22809b01d41928023023e384c101812d00a6014470b82291c0e053c02a8e311b2a00d409d8e050f961fc471182850006039c0268e2b1c75047e192811e82770c941f5412d80a2381c02a8e310a8a38e42a08e3500a6385c114814f00ae04b4719842b0ba2177471b8e0f1c3604ec7028523130a38ba09dc10903423942096c0511c0e015471885451c7215042ec8e34823f01cc010884481e30c0400140cd829a49ca035c02508f9006e0ad843b26cd003e09585930259000e0018e890036003c03580cd1eae056c0ae8ecb1e620d4c7a380f106aa06cc9318f191c3e0b1c05586b0819b003c0668ecb02b23cc40018e8902a639ac6b093ae819b01ac754800f00c6006c7ae80031d1217cc2ee8f551ebe161c0d981b51c3e3d1c94c84a724de1df43eb87df0ff221542dc853b015602c61dd818680d7000c744801b03560b3c765400f803602c4765834d003602c4765867500063a240358f571eba03342ec8f5f0b0e047c09b8e1f03963d1c007813b03c620043fb8833030e0eec2dd413b9d9603941758dde826f037c891915e823f127c007c00f00063a240358f570162033408f816501ee072c028813706aa211c311413781620a5208fc1cb0aae4eec014937d1f460a52007c01b1eba01ac7ab80cd0bb23d7c2c3817501623b2c33a80031d12387c0eb809522be20043fb8813030a0d6c1a9800f1e320dec10740cd803602c4765867500d63d5c7ae80031d123d542ff80ed2d9215544008803100e1f544318875019a127c0e781cd1e8e387c8079377277619bc15683e71e9a3c6423889cd08620ff430d84df0c5a3d82066c01b01623b2c33a8f552d9220043ea80ed0bfe000c744926f072102c60358f570bba3d7c2f98f5500063a2400d8f5d03563aa42c380b11cd6066c08581b31c3e456404a84a72da2032a058c06b1eae000c74481651ac2254a035c01b1eba000c744806b1cd6057c05881ab1d5203347af858701e247440da80ab1e8e3bb458e83bb077a2b7c91d847c81e3000c0a38e88819b000c74481b701633b2c00d867500063a242b385fd0386073c0e68ea91e8e387c41182ad1e320d5414a408b889a39c2035c5670036000c744812300d63b2c2fe82f10cc640e4085909880d7022c7af801b1eba000c74481ab1d52066ca10810b0b0e1f843fb81b300d5022e00181b71d1101ae8108e1e803701ac7ab857300d63d5c2f485d10bca3d540018e890a3e39ac00d8e1f037e3aec76580ed2dc23aa200dcecb1ebe000c744801b1d5207048e8808b0133010c01c90370049022e0018e8903821ae414a401b82a6064c00d406b80063a240288d610ace01fc2f685d71ebe022c29e8f4f00d6000c74481ab1d523d5421b8f5f1cd6055c08580991bbe06cc70f9159094e49bc3ec87e504aa04aa04cc03700063a240d58ea91ebe3d540b091450332079c0d980571c3e129c93793c10fb23d343e082232061022e0018e8900a2159c03f81ab1d52000c74480510ace01fc2f68f55086e175c7af81b31c3e4564253809501961f6444c808b1cd6055c2b6408b80063a246b0806b8a56016428b92a0800704dc00182c300d63d542e985e5011601fc02786130131022e00182c300d63d542f28f570ba63d7c29f807f0c262522035c06b1eae10dc0458e1f00060b0c03f80551e9e) (ReplayFast.packedGroup 6 0x3fdc0a381e503ce077a05ac5f50bee1dac1d485ab14fe11a41cb8279016a0ef423e92b7077a11f455781e1242d02d6234826b0ebe1d647ca8f9b1f3202d40d38e7a816b055c2d288af11621f943e79421025602d47588107299e37ba1cbc279072e500c99683ab07520facb0f9216872f5174012427984f20e5a1fec1cb27122b921f6c91f0f7210721f5cac315d22cbca998ad6872f0e5c53f8025158d0e5ea4e83eb0d320e5c2c995bd15e90e5e39683250b262b641cb817b0776159c0ee807f0e4204ea1f5caf914fe0092136c681122a434c1368d3a87a71c1413b43958f4a48da174c5770631006e34f801a83eb1c4439383bb060e0db40bd92290b12025c909839502b6215c47a81f507ba58b4075862f05d10f360a394e487331ed4b4b4395860e0eecb4f88c687231bc4375930086ff430c23e437b8c4e0dae95b847c86c31c9c38788f311ee23d493c8fe70f6a3f2447885870f0d04f60a688050279045e211811686bf0ea47f0434d876e54ea1a1c5d5067f17ac2f785e7063107e616f8002800f001c0fc433b800e149a19bc0070c390c8600384568633001c2af4205800e081212ec00704b90c46003849c8607001c2734301800e154a03fc00700fd0bf60038c4683d7001c0f542f9800e1b02178c00715190bae0038f8685bb001c1bf42db800e4822167c00724210b160038e108587001c7e242bb800e2e7a151c0072db90a760038a92843b001c4fa41d1800e4f4a0e4c007101905e60039032802f001c00b40f1800e29a2055c00714c9023600384f0810b001c5244077800e0c6203ac007097d01ce0038a4080e3001c51e4055800e43a2029c007146d01460038a2e809f001c5164045800e1c0201ec007143500ce0038a128063001c0184021800e023200fc31125a1001e02880072c3e00940278055004200f42658a25053a2914022807100ea00cc1d394930602007c5034051800e0094022804f00aa008401e84cb2c3e01440198053074e0212029c05b008b001c012961f008a00e201ec007007a00940e883c103924fec2ea9036807b587c003802503a20f042e480ab0baa4912010c03d004203c4039807700a617943094077807a03c4010829d00e2015402880770bb216fc4a2903509f901ce01e85e10be6184a01ec02102f2001c0128043206e17ac9fd4021807a05e414e800700e601c402a805100ea01dc01281d129121ba42f985f70ac61a3c01c91dd00420bf42178002807b001c01e81d18b92087201ec29d000e2a240bc805500a252242f985ed0bee158c5318a450b3a00f20dcc1d122b905e616182bb053a001c039807100ea01dc01281c90e4a1a3c0bc8395054613f429681b88547001c012872500aa014426882c50bd617943ba82a2858b001c26880250e4a1dec0dc42c3835e0aee003805500a20aec2f085f30bda17dc2b181a885770f14003804f00a20f040e942a38ac600e20dcc2a3007105e60398071009e014403a8077222e1a3a078c5f10bbe184a06ac6970389014e02d85fc808b014c02883d326e900861e58020807b01540288e9680435ba45b69548803f0b7c4d5401b898e2374492400780aa013c02880f112d6001c00d81dd037a007c2fb85f50f4e1e6cb28856312b625cc4a189490b6e0f3c42f847c803f001c00d8071037a03c44b58077003e4c649889049007a134427e85f8803f03c42d4896a8037007c00d80f112d600843d2911c804303c44b589e912b601c403a892d06060b8c3d280028037001c00d83c5126d006e003801b07a625ca00dc963000e0edc49080450e4e00841b380d508fa1a9c129928322d24a243c286f107ba23d4399835f05b60b7400d40d5879e001a010c00700420f3c49840218e4e014c0289283060a0d8200fc007076e03c44b58071008a01d400f893707a60f3c4b9847d0d4e094c01089630e4e4a243c280972ac6207c46e8935122e0eac7f3892d05f20b5c08f80030f4e256a010c055004245e44ad4021803e24dc00383cf08fa094c1e989730d4e0edc02a8053009e014416f928907ba0d9c1b083052506035439585af0aca252200fc3c5000f05e4010801f000e0644acb4007837205e449b8055009e0b0c2f085e30b8e25cc4a183bb1f223e5c2528006837305e4010801f172105e615d81b90bae05e20dcc2bb00e203c44b58053009e01d40dc8b6d058e5ba4866830302f217bc87a41b992a20aec03882c312e603c44b58055009e01d423e83bd058a1e9c8b590f5128624b417c85b503710b1603882c312e611f41de8055009e01d44ad830105be3d1c7a285f70b6a0b12161c0f112d6172495c42bba912565c0ba895102f2165c15d85c912e50aee2d782bb12861a94a1d87b7123a1e0c395961f12910aee029873f0b9611f4875894882f303c44b5817912c61c6cb758fee82f303c44b593fb0e5a05e2078d4a312e60a744ad875f00aa01444a882c308fa03c43d582bb0b5e16cca11894885770a74a51875f12b625cc161847d01e21eac1de82df057605d44a8869f0cfe0154027964b1236245c49988c5211a25243658a9709a61164162d65112850b0e15d8175058624dc4a8829d12b6528c4b9805500a61cfc4a18459020a15344a442c3853a256c33f94a312e601cc038807500ee1c344248a2712610aeea518973053a256c34f867f00e601c4029804f00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c34182e322b64ecc47088dd118a22f47e4962d2b2204fc5738ad52c3e2c6c2d98120827f1a0c171915b0e4e238445e962d0eb204fc56282ab86260aaa09fc68305c61c9c72383b72d621a0c171872722b623747e4959111c222f4b168acd2c3e16cc09f42ab9fca4adc7e083cd00fa0fcca2640d585562b8423580d515e10aae155836d09322b3a1a0c66d209d0aae393868305c61a7c1558acf0e2655cc1bd8fb685571c9c34f8f8f072e4fec34b8175076e2bc472390670c4e246c46290d315fe43ec58580571629044608887a50f361e9c1c78b2b05562ab43418b2f06da2b5c1a38ae912ae2c9423e86290682103a1a3c79b0f4a1e9c1558aad165e2cac59282510eae1d641b68ad706260d9c17186050c5223240f9834706be2be428c8b1d138e2c1c350845928f10d7e314860504a21d5c58e845528f21a84351849d160d04463cd87a50f4e2cac1558aad05c61a0c1c7835f02210e3e02d92ff01110d7e3d2879b165e1c4459242ab9656049453f83a9055504465978b2b02222c94314835f1f6d04465978b2b0eb2044456b8fe510e6141c2ad847d0d4657947db4111965e2ba43ab8b2b064a0c1c1f5950d2c5a3edc47e88f711fe196c32b88c51fce20dc3dc838f261e1b3419683e502223b1a1afc6a10d46173458342ab87d60eb4b0f8418834b0694421417782ee2c4c155965916190aae0bb8b1315ba0d7c58783cb055611cc55043cb82ee123a1afc17715162c4a165c6a708f905de04b8b0d262205dc5888097161a1df456e837d161e0b2c255920b16150b2e56e8b1108fa1c343428b0a82ef2c442a38b0b0e2a2b741658aa1239a24148028fc9121609440bb847d0d16025c58683b307763fd477d968d07122b2c3bf830523324adc58786271da90b2e2a3817708fa2c2c04b8b0d22ea24348cc92b7044244e45878627059607ccae141778d161c3456e4097889a2b2c56e817708fa0d7c58886bf090a2bec18383bf04a6025caef84d9109a500c35a84650a8d0d7e0bb847d15ba19fc3864177889a2b2c56e835f161e0f2c0bb8b10896716a40b943cb87761a7c33f895f1226237c259435f86be2b74a8683cb159612be38983bb06da26421e5c44d06bf1cb41af83cb154112aea4d8e7e89470eec1289570893b01f423e44878b5a1abc271845d26a63fc44da4485961a12145898b0908b21d548a68aa1161659a42434485961a12143d28b0f28de2c2a242c77d077a0a7c58682df00060bec24f81ff0a8e50b434090d309aa362446e8f9726aa0f1456e42ab96260aac56e8485091f544c5894487921a121c58891751615121e55086b3090e12bc56e4487adee11ca242c6b308fa54cc3248acb16221e6c90e447388fa09ac0a086b30c921e6c588413f8e5a0aac58983cb027e558c23e43cb961e1a7c26c84731622543400d908515ba23844ab88bd2c5a2b2a1afcb0f06be2c441e58b1308e754349d943cb8796321c417413f922e1ed423e82df077a04fc56592bf162211bc58792e1161511be1ca87a502822a8209fc47d0d7e115c5508141019e0d0c10583c527f64aec09f42398efa1e0cab1823908f904864dc890d0eba115c55086830e4a11841e1895724ae2c4409092b5161e4aec283821b031e00c2230c91b121a2a8423e81412ac61bac26c91cd0f4a2c4222bd657089b1134588867f15ba0eec73b870d154211f422b85470b1a2c3c12b869f0afa2c2438f84670b322e7431386bd01ae41dc1e7965c88af1134588867f15ba1c3423e83bb16122c2c38a89f929362e72226cadd14fe2a8423585470d2e16ac0e2428f8a0a405c02c828e885f17b403f44238d2a15fc2bd85f105b61b8a0f6c4e30d5e1a4c0f6917e881f23846a5440187860884856944e87fb18a483a43ed959a2a8cab98b1887571c841624397a48a0d0c4c3438788ba27421a0c3a7062a3b5213cc4550181084e46d83d10f3e09e4109804315c909e646d83d10f3e1e6c6468c7511b61e6c1098ae70a76010a109d4b70e1e236c3d086bb0b5e17142e0827918e2084c62f86dd121909e62e288db0b5e1e6c3d086bb20e2318463d82790dba243492042c38a6625fc298427998fe167c56f421392762b720a7d61f008611f20a0c6bf05c6053a009cbc70426004c5e3814117921e942bb834108f905060a08bbd178e084c5e5847d23e22f020a0cbc70b8e09e45df85770586079c0a042c3978e09e45df85770b8e0c64276814084f32f1c109853b0027004c23e421384263fcc5de42138dc21e7c10985c123a1084e89e8bfd22261e7c1098bbb0b4e1724161421397822efc2d88bc5135a2f2433f913d0c4e137480841ff83fe170c05a41ff816a16bc2d58a7f280611a41cb8279004a022434f8783123222f4b0b81ff04262b1457086292c59084e34f8783122e423448d875304262b345648acf1596116438895790a020e1c2ca4213812e485c23e41ff95a62c645908b0f15ca140473040b5816a4cb20f0c21303fd02d653f80b51cb2016486f40b5816a078402d831883c3134c1d48a7f280611a41cb869f04f2009473f80890f06245c7f3921708fa0ef41fe9249159e54cc57041df85be0bfa05ad32d14fe00940ee940308d20e5c13c80b5076e077cb25811d163216d458141df876e0fb41e7847c820f2b341b68b18816b4c6453f940308d209e42fa80b51cfe) (ReplayFast.packedGroup 6 0x246c46286dd0d6e08e2180c2131cfd0bb606a81e921222c2483e891b118a11fc31386a108a622042568409238208e6b1c847c84272a2c0b9c5c901aa0494995817305d21acc41783b705be094c3ab84530d421a048698f2d11be2134469417395ce2b94109870f08fa2e8c2cc8ade824b04940f5879b271d04960f5817304722cbc09282b7812e2aa211cc1eb01aa07a42d4823905da1c8404b80d31c5a0ada176c72119be025c1dd9249073908e6088938e83d71c842d4819982e603540f4819905da2cbc08892628333035435081e90d0207ac11c84530d421a0408887730d320c04556839d0c1a0662180c7570282094424988db164907ae06a81e905da04443b9869906022ba40f58a9a860304443b986990cce0e9c18081410606427c5924303907648c456b43018ee61a64333923115590bb6350868101a6246c462963906f61b1215bcae126d60e720b9c5a9056e1c6c3d284690afa0b0c301816702e50ade35f84692bce1c6c2be87a508d20b0c0b9c71b0eee0adc9138172856f0e9c81283aa8567179421742759546045e04b8b1c81ab045c58280d516061c6c13a8b070f2e0acc3b986670f1d0ace08b8b0501aa2c0c13a8b070f2e11a435f82b3053e0b7c001942d056d0ace06a8b03022e2c1413a8b07078e11f435d830084eb07a4340869f0473034c112c219123503561128b0701aa089408b8b05160e29fc13a8ac8844b045c4d68b04822f045c581822505662c1c11c86a305d352dc23e4239822e2c0c11c81e9022e2c0c34086c511be1ed47e84219918a0862159c2392765045e08b857705d22c1c11281e908d2034c168891b15922314392847f0c4e44fc282879d06860aca08bc2e9160e1a7c08b8afa85d30894147c79f23a108962d78afd08ce2c1c11285c115f5089682a871515fd07a626a8225160e1724174828f09aa07a426986810ece165c95a85f90afa2c0a174c28f09aa089458381e90f3e0ba2147c4d515fa13541478afb044a241486281e920223564583428f89aa089458381e9128224fc23484d30b8215cc57e859905da0cfc1e88505051e11f44dc84c885db170418c8791036a437a174cb030e1e5abc57e42d1816a4afa112c4d503d21a0406989170f6a5b4c3b341e989aa134c58281e916060adc1128b06856f1e941e39113056b01fc301422589aa2c140f48b030f4a025c9a48a9e83d3135458281e91592089413ac72701a6246445e962d047318a457f422589aa0444583914d044907a626a8b0503d20444583921d044b2a7c0f5c8db028107a626a8b0514fe035606a8a9e822f441457e40b5920a1ed47e480b481a7045c23e807d022e11f4b0f80b5211a07a415b83bb0efa2b6c09080d283d31a7c833872b03d1045eb0f95630e560ef408e80b50f6a025c0bb8b0f1542115c1ca8acb257e2c4205ac1eb00fa02d43be961f022e237c23e95632a621cac044867f056907ae05a80d30efa0486b0f8e7e81a70c6c90f964b08fa0edc1308b2724ad02d634f812103d6034c1dd87890b5e045c46f80970efa0864340867f044a593c5518aef016a2c6a112ca9f15d602d458242198d8a54c41bd40d3812e2a6c56d8219076e0ef423e825701571adc1108fc1079a0b4421080d301550866b278ade83d7048434f82190f1216bcadc41218d3e07aa08bc82b0d3e048408b81eb82ee1cac1c7411789a61a7c0f582190f1216bc08b4219877a0dfa0f5c4d3012e07ac10c9591243e592c23e83b707764adc54d8ae50c860bb40a3804f25cd08662d785b515b60eec0a3811d160615dc17494231fee079c10c841b0e12013c6a741eb89a61a7c56f8afd077604743c485c31632129c0a382e90aee01042b181e503ce086423e81eb2b51045e08b830282431d7446f80970d3e1df40908e9d078a587c550825b2a7e41fc11c8b1102ea1bd4375867f1aca43dc2c5847d0d36487c8148e7e82431a7cb0f835f1611025e04b891704e9025e04b872b2c3e048411242758d3e025c395961f047104fe03e8afc82430b8c06a813f02421ed495f891f0f721a7c48d88c520ca189c13a83bd06d509d61ee83e1046e056441f96c8812f587c06a8b0f012e04843af813f0c4e0b8c13586bf078a09d41da83478afa1c7a13acfe113ce11f2090d61f04d609d41a388df11ba04848468fc903d30adc0f44347ac3e09d458880d5161e025c34f9065280611bc2a384d500fa2bea13ac3472c3e04fc06a826b0d3e0e5c23e81410242419413a8b190f4a2c6a13ac69f077a1cacab1891b105a42d4071882504ea10e4067822b009614042d9872b2ac6246444883bd10be15249b34397aa1a04fa1c7d58b09e6419a1a3d61f0d3e215c7e4834706bf1cac11c43478d3e2174462961f01aa1a0c04b8b0f162211bc130951e856b11bc588413f8d060b8c8ad88df211a23747e4813f056a587c15bd07d093e1a7c3be809724ae05d473f8b090f06116415b42b5827e1a0c171915b11ba3f24b0f807d15f6562c57e42258d3e08e20f4c09713962bea09fc68305c6456c46e8fc91052237c410869f0ea611f41de9563049e487c47c82b50de651e4254849b140607a411293bf0fba083a090c8dd1f9211f4ab1872b118a118206ac68305c61c9c06a801b1c8e0ef4090847c81ab09aca868141027e18a41a180d4827f09ac35f877d0e5a1eaca8681408243)) (q (ReplayFast.packedGroup 6 0x2060028d3d10ca21c40b18d6b007621bc0268d45020634fc4368867101e0124031812f010205a46b181551aea0584037822902e3186c6a841638a82461a0b0c6090c0a019407580e51aae34b49f9828704d607ec6a4412f90ca01340818d3f10c6225c1fc812f1a5a058404d8567000a34f40318fbb27fe00cc9cc856d04ca14fc1958d7282c3159c03f412f809a35142b388631006018c097814980fe35c2097c0e50346078a081c7eb000a34f40319272809b21b440d8069009902fe437886d000a34f40248063088229e4111806f01de355c85282411aa24e1c6a44069886610c421a84291ade35b46ba8d6b02de040404590fd1aa249946a4404d809a01a46b7404d809a01566b985e31aed01364318897000a34f4031853f0ad9012e0cf8193034234b469f848b1ae10016031812f1aa201340b183531ace05246b481611a720014111822b044e35d46ab805501fe03d407d8d451a6634b40cf82ad1bad00160b08d39006e05246b4804d025e354402580051ade018c304820f103602fc12181711aae040c6b684370f7e03b40718d45036634ca081c445020600fa0b8c04d017e090c304812f1aa2083c40981611a7200dc0a48d6906a6359c02580051ade018ca188d6d088a290c1ec8d44817f18240978d51041e205480c81491ad201340b180051ade18146a48f9f04d605c421b843b1ada35d4039824b1aae02fc1378d2c82e318240978d51041e205480c86051a923e7c026834f02c20d2440e88b5103634e401b81491ad2058c02580630f7e036c1518d750c7218dc39682e52a5e355a0b0c1491ad201341a78d2b0a31052602683531ace058c0978d51000a35bc30486070c0a10cc0a4822b044e35d46ab83ff10da219440d887104220ab4699911f088635ac209853d039a35ca026cd63025e35441148609041e20543f180051ade207445a81551aea013469c8f6b2032057c6a48e2b005e009c03180250256102c085821882bf1824302832903f901366b1812f1aa208a4695811302be05246b48135009a03220a4c609025e3544107881510c600146b786070c0a39a2097c0051ade34ac303860506aa0d646b1812f0a3235a421983ff10da2194431886710e2200c0aa8d75029225d438585170c3635c46b584130a7a35cc0db81c3039a351469f8d3301be248a0a4c355025e057c08980c9026904be1ad8d6706aa358c0028d6f1ed60524465812f1ad205546ba823f08920f541eb8d571a8a058407f802082ab18143978237087618e2097c00506aa3dac69c8d631ade181c302843307fe21b4437880f0fd204ba0a4cd391ac618143f19019025f0fd41a58d4880d317d46bb40059a5605246a280050a42144494e83570406358a002cd6902aa35a400281491a8a01a469c86091ac604bc0b88705042635441ae820f102a1f8c9668219838234fa109c35b04070f5c6b341719ad2001409780691a56182429b82130c0e181440a88631e7e17946b6412f9a5608a41178d511a920d641014005825e05246a2816500c6181c302802502aa358c002822300da08cc1ff8d5710c6087440196c91ad900162a88155025e00942838709029235140348d39006e059403186070c0a05c41ff886310de1fa49668da71a7e00140df87bd01be34ca0b8c609086210d42148d6d1aea35ac03993d91aae186c6998d512d5a0a9c4e48d3e82ab04bc01281491a8a01a469c86090c0e18141a983551ace35440aa820f102a205c3f188630fb24b346d383ff1a7e002403381bf263634ca0aac2271aae05c46bb412f829235140348d3900c634ac30486070c0a0c943928f6b06aa4a746a8850f1ae2068409787e10fce204c435820f00da0ffa0a4cd2b02aa35d40e48d57043221bc0a48d690a42144494e83571ac60f546b3421980d2089469c415582aa01a469c82191ad2052443782258fd208940d58d3e844b018c085812b033617a46b842199a5618242908511253a358c11b8213841e4a6c6a8415580d234e403188150fc6218c0a48d690a3635c40d58d3f0216507a0a4c6070c0a3cfc2f98d6c80d3059410940639a56018c6a2815302b605640a68d391ade358c9d78d3c80c701a4304860500c635bc0ab815102ba34e469e8d6306aa3544107881520320164192833d02a9018e0318d3d029634e40a482139a56254a0aac1fd1a91018e03180690c1206ac0da81b31a7e359c699809502aa354410787dd263505560a48d2b06aa358c0aa89531a7107a61078d50824b14142ba894d137201641b440d58d0207a406a86a1024a084c11c822504ce2cbc58e870f2d5e08644864267a1222c649d9862916290896350868116622cb458d8727044a590211cc21303d208e42be807f0686001c0f383631cfe0c0211cc125042608e4598857d0e3a035422986a103d209b417691b90a5e2c4c58e8e7f09fe16648088d8b04cd0bb659883f92c3e2c4c58e8e7f08f509b60928213047203540f4826d0b5e2cc42be871d0d02170c58e8b130b324044453887b118a502c1fc852f09de4aaa136c5af024a084c11c8b3101aa114c35081e90bbe170c5898b1d0b3240442808d8704cf229c44088c504da12c211cc1e90472099c18085c305d90c06159800706863eba133c2390afa16bc176834304ce01fa176c2390f3a11a42be871d080e46e211cc12501aa0c041768b1120fa) (q (ReplayFast.packedGroup 6 0x35ec03681e300c2200c3f188010faa00ec02f805d1dba40e496680091d5e032c0df8e2280db059402e8edd1af6054c030c9531ce900ee030805d00760afc0e08069a3a2026201bc0e5006e37a2030c05d007615cc19b405f828e017402f849f00763e2c03081bf1c46129c7c081b908b639fa030c05d1dba017c73a849f1d5e25bc085806900c240e2034c05f1cea3abc085805d12de3b747638f8080bf017c031c05d00760cda030cd7b01d6039406f8f3d1bd2388c9db93690902123413d405d828e06ac02e803b1f1606cc0da80611f0a3abc711809500d217b403140699d5e39d40858f89061250842c393e880c73abc73a810b1f0a055c7118f8101c6129c93787d90fca018c012812a80c70c948fe8043025101860da81ab00763e2c6bd811323a201847c4921b0a2e3f92030d0b91eee3abc2c3804309e62c7202ec03b1f1617cc2f48f811f1215cc0d58eaf0b0e06cc0da81a91c463ddc04a80e3094e4a6406587d70ff202c2025c5e11f0100ee0db805d03863abc02f8e7502163b74025803b2071017e0b28d7b12a5017676e803b1f0a056c0e781c3039a3ddc7578e2310460ab478f835512cd015613581408097037c0e68e22807700ec02c81c3039e47f41e0403b838625ba01bcd7b01da03ac06f8f811e7a388c9db938b0d36120413f84b704f64da2005c489276d001601c8e7e8003012c6b7803b000a34f402a8d39021200dc000800b1ad20124304860700f61fb43d8805d011e4b2c696405d8096001469e80551a7200043f181a5085e35c2025c04b001635a428d8d710002015469c80051a7a17cc2ec8d451ae615149dc8d6b01be4a9c25d8d328097015469c8001000a34f42f98d4500963c7202ac00b1ad2148c6b7803b001635a40028d3d0a5235c402a8d2d00ba351407281a3027901760058d6900aa34b402e8d3f0076000422280630c12181408081672c2a0084192822300be35240fe880b1022204c44f856d087635d476192651aa1017e111803b006e001469e804900c6091412182411aea358c6ab80e70429017601d8037000a34f402486090c0e043404987b10fda01ea02ac00b1ad23eac000403b8a7600040058d69000a00ec69e40378002002c6b480051a7a00dc02f806100ba34e42918d6f049214ec01dc53f0a8235cc1cd8d6a8003015469c8001007635c2000c0011ade002c28d8d688077001469e8109007635146b680ed26f501560008d6f0016148c6b4403b800235bc0058d690076148c69c403b801635a40008d6f0bd235c40028d3d007634fc0868063033604ac3f488b300aa17746b985450b4635ac234840680ab00149c08d3c807700046b780551a5a15cc01d4055800235bc0058d690a3635c40028d3d0a4634e40848d6d00c60ccc0d68d32807700046b7800b1ad2148c69c8037088e35b40028d3d0092018c0e881ad2796120c1118d3301c600ec6b5842b10ee040a01dc66f0d6a1774266400180d235146b6800b1ad201b469c852900d235146b6806d1a72059c21b80051a7a018c6b880810002043469f9615064a00ec02a856c807710dc0058d69000a34f40248063112a225c44d88711b1e21d401d8d6b087a01bc03a90311a5a036c07f80f308ea43946ab8d3309be0b84059406f913a203c44f80051a7a012403186090c0a088c03781fd01de35241208d56810335b421b80051a7a44cc0348d45000a34f402ac53f00a901b60058d69000a34f402480370212020c6b980810a7615040368d6b1a6619bc071849f017e02540d88d3e817f18243038d228103001469e84370101020e00283351a7902063e587f500c64f3a036c00b1ad2001469e853b0a8213146b540699ada07742b38319086e002c6b480051a7a01a429d85411ad6171c3374069800a34f403196ce8077181c2a084128017181c302803b001639a46b7404da55e133c0b1400b8076181c30283ff009a35b4225806d1a8a05bc08080210446002c69c8435085201a46ba8d6b102a0bf487e90191ac6057c6a4406d801634e40268d6d009600149b88d3c809b00ec30386051e7d002e01d86070c0a002c6ba843507fd002e01d86070c0a0ffc227816b0c1218140368431085235b46b580731aae002c6a280690202205401090fd203235240fe81fb064a09ac13780831a59002e0b580731aae002c6998fa307b6358a005c16b00e6355c22780051a7a01340bc8e711ac6002c6a8404d8c1203f4696861b1aa20a9c1d7820c807721b4432881b0faa00ec213806d086610c421a84291ade35b46ba8d6b009a355c0978d39010203dc07e8d331a5a26f41538170810318240b58e7103d1013601d84351aea10c46b684331ade01346a2886f0fd2001469e806300e605ac69c804b254900ee0268d4510ca1fac436880f000a34f401d80db02c2033201dc1491a7200ec43780811ade001469e804900c634ac03780bf1aae089c1168d511a9225d408c40bf800a34f4024806310de00ec0378223010235bc0a48d3902d601346a288650fd621c410e8d6d017e34cc07a8a791ad64ed46b981c7019b033469f40bf810235bc0a48d3902d601346a288690f9a2194438803b020635ac05f80fb1a5a02449e3851f034635c2081c60702050526432812f8fd600149b98d3c820712942084081809a351443787e9000a34f42b380811a7204246d381a10291) (ReplayFast.packedGroup 6 0x2b5c05a959880e701cc563806915a23cdc56b80971532346c1fc80750396500c56a867f0e1a526c23e40759e6e2b5c069891b22722ad4567407380d22b445668f3715ae11543408497093901be92c80d280d301d43ac8ad500d201bc56340699e5e01d43ac806900e611f4177807680e701d43ae8ac50eb22b5479b807315ad01de1fc84e315aa1abca0e862720b62b3a03ac0690d5e3cdc56b931115aa01bc563845d21424b0c562847d00e71c343428ace80df3cdc56b8acd0b3201bc0e58417159e1244565406f959a166479b8ad70e4e1c3c93e96af159624147e4956306fd01a654c931115aa5adc0e58069122e1ed4b544069959a3cdc56b95f9159616cc74e86a700d211f2036c2f1063101a656696b7039641c4a4d8ac680cf025c0ff8a9880cb2bdc06a8b2880c71e8486e40618f4257c202fc625289a188202ec72100aa1d648cf4055809257341d3804d8eb2012e439804280930b0439287730d220114023c7590555011617d8003007711f414182888047489c0118316806f3c847a282a71c5100b64e5840080571b5c3694029879e02aa011c16b12a5007e12c81e0802322ec193400f808e39b2006d5e5165d002e8ec809e8013072403985f8800b01dc9124001800a002474880011dca39d2002c0091d22000473a81090296003a000c001001a3e040058eaf0bc2585400280090be64fb40d78f7700d205dc6ee949308fa0ef4589400b80123a440868001001a3e0400585f3000200347c080091d223e1403d85e127d9002e0058f85000200342f98f8080171fb43fc80111c46002c7bc8433001a3e0400080091d221784011400b80123a44086800d1f0200040058de90126007c7c4819d030a161c2f08f8a803f00347c085ed000100460048e91021a00347c0801100ca019c06e80e11bd23cf400f8fab1ef1007e0068f810002059c0398f8d0ace1fcc433880f103604040048e91003e3c7c0268f7f087e008402282411eca55dc7838ec10c1650a414f80550c75007e000800d1f0204040b380091d22429421f801e8023002474887f1021a00040068f810202059c0088f3d00e63e349218f0704820084222843f1ef2007e0268f7e8023002474881510fb600040068f810202059c02492d91e3e022c7c6843b046a4de49908f791f5637a2006c0050002002474880111d5e007c06d80ff01e603e40018e231bd200347c28151086e00a424f84a51efe19bc7bc802b0fda1fc46c787db26424e4416a937680570044757800d1f0a0024748815124e500a6004874b1d21007e00f800d800217a42ee8f891f160044757858700123a4408680050a463de421884710352003200fc01f1f0a10dc0048e9100223abc0038022803f3e1421b80091d2205440088eaf0002059c0248f89003e37a401a819d08ea03a49e287cd0fa622643e0888d0446137c010856d0ae2150431a8f7f08863e3200fc4d3000217e40b38009003e1c9438e81bd07a5007e00081671af6467c2698005000217e47c480091d223e140a880111d5e0124192801f0086171c0dd81771c4615040718f7f221e19bca268f791f1a11c41188f07067a3d94abb823706e5007e1a28315003e0e82008c001036200447c48f8b022a0004b0a84d3035e06b48c08e230a463de42188dbd0cba37a2008c0091d22000428f8f8502a214a47bc85d7035a169c7c593ed1c464f2c0158de8800b00040048e910a7600147bc85731f0a054400896150e4a46e40148de90bda3e0407485d7035a0a6c0968f8a80570374253829a805358540d7865e802300147bc85731f0a10cc0048e911d5e0044011d6e31f1500460028f790ae63e142198010800b148c00490171f0a0014008c53b0002002474896d503623aba002c001086e012a000c00500123a4476e814d006e0cec7c480111bd229ec00085230bb23de47c08431272649ea000cf891dba00dc2d780091d2205347c2860309a600040e38eaf0046062429d854108ee3dfc1cd8f78800300247488edd029a35e40008e23211202440f1880110061f546c780cb27ca02bc22986a908f2093c3e39107095a10b42a08fa4802300447c08f890c06148c7bc84710ae615ec0b58edd006e00140048e91029a012401483e707d24f7c7bf402988620fec78b88630446221c01084df01f60b9c00140119f123b7401b800500123a440a685d91f0a00a40118eaf01364a5c96584691ef24ce42198011226500a600285d91f0a3e2476e803700123a440a680490a7615047bf839b097210fc7bc8425086600bc1f3910f0e4a1c740148eaf252e408c812846909ea3d940438f170c96081c19840299dba00dc0048e91032e4e12002c3370ae63b7419b80091d22053428f85ff00560014016811527b24eec75782bf1c46127c09b4005866e00ac28f85ff0a463de40b58009026a00149ec93bb1c46127c17984ed06a23e246f48a7b252500162ff8f8900123a4476e8f8b029a00a40028de914f6278c23b88030312363c75793e50322388ca4980b6800b00a42ff938f01fa02f417991d1000900ae19b851f0bfe3e242918f790a263b7401b8f8b00123a447bf854500463abc08a91f500764a5c1fb809b00ee00aa01dcf8900123a4476e814d1bd229ec4f1847722e500ae2ff809b01fa522c94b80310d360974ad2802b0412475a004c06300ba3b7401b81650076)))) (q (q (ReplayFast.packedGroup 6 0x774393872d0efa0d9c00b804905a643c41f188571f92557423e804700bd01263be8017012207743938367012602ac1ef88571f92047483386a500922b8cadb8ada80931cb41b383df10ae3f243939067015e000434e817b00ce012415987710dca51da057c7a700fa135a055c1dd0e4e0d9c8b4847c81271df400b805e81231df400b81dd0e4e0d9c0488fe108fa558c48f87b907c60b5c1e2961f218e42e45518aa1036216cc7ba409181260774393872d06ce45a41ef847d10ae0f0c92b8fc9012206b408e83a7165208848a7409383ba1df41b3801710b1017e1b381dd0e4e0f7c42c916910b62c8c23e88bd0e2254343994017802e017c1de837908fa024ca3b83bd08fa095c1db86408127017c049801706f20c4c04e83bb012e2b945719311077a11f41dd809d0e4e0edc573870f2d52027eaaf890a813b0eec54d4099855611f2049c017076e47743ae809328e209841d383391e4e54a40c794ed0062141c7f2409380be02161de847c80bf005c18983b700be11f41dc8ae9217a1d747f2808503560d9410f8032810b1c94162405f82da005c1ba8085076e0bc404980991f8200a435b8221082a017a04dc3b3000102662e380d72192132c0ed83550985024e1db81ab064102460b681ad0125021604282bb011a2cac06a8af8802f024400b83b724ae0c6c0b690bd035a06ac049836504360be2049c38321e2530200bc47d077a11f404883b70126005c87a8247030e2ab200bc09303ce11f418d816d2a4206b400b838321e208f4166401788fa013c2c18017258e07e45954093ac3e2c4c58e850103ce0c6c033816d068617d40888b312a421c5c0ba9023035635942988af904ee10140274091812218cc23e4091876e024455792b6812305b404384b3070643c411e8e3d2091023e16382cd08f900a601483cd1f82097c131831f1499022e16d9474810f0ec40004083961a33b42ce8cfc81032bbc57c8aeb04d22bca03bc3ef0a61018e0128066802f018c0b68077002e260a030c417024e01844f4407783ce018e3d48063056901ce2be871d0b2e1ea4334837d00e60b0c50481a680e719142be85970f5219a41be860309f613e416e871d058605a49d0406389f613e40274061814a010a015c1471de20092005c5a700562ab40398aa700c61ab43ad963100c203ec0054063873a169c0158aad00e62a9c3cc8aab07f213d4031862720b501ce0158aad0b4e3bcc5558073153e3fcc2e2827d15520fe485f839c80e700ac556807320120e742e4828f15521c448e8879b15561acc4179513215e0edc23e9095153500ae039802b0b66587c550402b80ee2aac1ce871500562a9c04180d280ef0e7403b871128062aa203dc45d23cd01de2d3807300562a9c02d9009073a1c843af869f125224ac234940315525644460862924ba49fc48d83f902ba10cc46291b90d8a1b1c0c58aa101de4de48c188b10b4a58aa015c39d0b4e01cc03b837d005501de2d785b528fe2a7a015caa900562a6c9059311155500ae2d3807b153e3cbc20183f929621abc22e8aa90e4e1a4c3ae96430cf201dc04e847d04ca01c401586a700621e0c8ed83231236189c89c870b23621c843428aaa80f71a945549311155646f49d54077851a52c203ac689252101ce03a8b1d00e63bcc58d407380e62c5c03b8b19154601ec17183fd162901ee0398b1700ea2c7435186a108fa59fc57e407780e62c5c551811700ee4c640398001008a427c1d9407780e62c5c3cf827480eb01cc58b8097154501ce55185a70d2601dca3f94b10b5e02a458a8075163a01cc58c8fb916361c548e694c7120a11f47e49005070e5a3456f40738e5a2a8c03b85a7162a1a24a3f85af0d2601ec0398adf07da0e1c23e4073962a1a4c03d8adf1f1e01cc9d58b1a80f71c4490583bb1636075c9969139090d01de03b9311163501de551868d15fa01d458e86a506fa2c6409093aa80eb1a4c3d092f300024c741d940738eba1a7c35386a5162e11f457e86932c1101a63958501239224143b3864d0ca646d2033c06900e64c4456880d500ce2b1a039c073158a01a45648acd1e6e2b5c56a85db120a01da033cf3700ce2b5a039c07500e6072c03d940315a901ee18d8acd01022b4479b8ad700e6072c3ae85151596562c48b87b500f5020603981cb06fa01d2039c07308fa01a45648acd1e6e2b5c3939641122e1ed40408ad5010e2b44b5487231531021e0348ac91e6e2b5c3938acd01022b54387964101070e6448b408181024c9c5654081959a3cdc56b872700d22b24b208917211a01cc23e85b508b2420c54b40759e6e2b5c566806915922b1c06a8ad1212201d203dc5a1159d01ce0348ac9159a3cdc56b83bd00e62b54b2789170f6a01de8ba8ace80e73cdc56b8acd00d22b2422c8753077a593c039891b0b2e585c54c9669159d01ce79b8ad7077a01a45648acd2c9e245c846943b02ea0eaa034c07315a201a403ad31115a901a6034961f159501a60348597159a3cdc56b80772d1101ce03485970b522b542b58f3701a62b5a034cf3715ae01a45688073158a01d456a809715321a6412d839507524dac56781cb0e0a0d3414b407580d22b4479b8ad70d3e2b3433f807700ea16045654075959a01dc03a8599158e13843af8073158a01a479b81250f56570203bc715159d01d60348ad11e6e) (q (ReplayFast.packedGroup 6 0xeec020876d0f4e1e9400881450d3e0d0c023801304a2364c00d84c708d607149448035103e285465a83e107ba465c315862d02b203944204013805600443d280131729011e009802b0f4e1e94008814505c62e52009c0130f4e004401587a5053205141718047016e02ac5bf949b0145011e00887a70f4a0514015804a802700443d387a5028a0104015900907761db434f8343008e004c22a92871f7a012c055c057016e2e2c8618b7e809705fc15b4013873a264c4c79009070a012c00982c9056d012e1dd869f25121e1498183e107ba237422c818b02b21b1c365862b0401011e1dd869f04a2364c00d84c708d607149449303006a237450a8cb507c20f7422c90650c5618b4072838a80831e9400887a7028a00ac15b804100561e9c3d28011068600942e387250a5a1dec3338e8101da011c0124041a65a0102023d49301560bec14c8dce80831d64020838500960092020c02b0f4e1e9400881450686164c0e587250ef619b48278b6118ce31640be8c7c80570d0c160802500560ea479b87a70f4a00440a281ff01a62c6457a8ae512361a040f5845507764a14ae7849c80570d0caf9401186860044af9802b00821e9c1a18011008e2d7c1a08fc6808f1e9c0158041131a26241a18011073a1e943ac83bb03ea2d4c392852d16de0aac392877b0cf60c4c1ce86050e4e2e844d49067123626bc69d80cc80830d0c008802b00820eec08e891b2272011c1ce90090e2251bc314898b0c2212bc1b381f3017a032459940bd8776047448d9139073a2ad41fc944b0ace1c4448c88bd0e4e3eecaad404786860044af9404186860044af9834300561d641ce946f008212640714041804a0044015839d28de4b8c0234011802229fc01583430eda3e3c020804d1535010600887a706861db47c78a7f00561d64020804b154d01061dd811d123e1ee448b8fe7123620b434f80110f4e0d0c3b68f8f14fe1d6405e804b08fa00ec20e83dd02b211f401d95df0082107482b83dd061a037c0f1836f1032083a05ec011068629fc3b5802b017a002c54e807d033102f61a1876d00223e3c02640118ed60d0c00883bb019e04ec05e40cfab620046012876b00561e9c1a1801115c64dac5534011804a1dac1a18f370022011c0ff80bd15b20db40cc807d08fa0ef40ef404780561c9c5a4836d0e26011cb16899111ea0ef47e4814f00fa00a45ac907d16b5011e067829f077a011a008c0250ed600ac393875306864dacb0f8a9901a62a8c55089190a0200441ce40cf8c4e0372023c36d05fe0b7c0a7402b84d61c9c3d38f370056038402380e7135203a40779323019e2fd2077c6a70d4a2f84076d5f9008503a602382cb01c21e9c0158047239e039c13589a908fa02563939067122e3f9c1c4830d119e043c77d891b105a4a2426388f50722185440f928505ae497c4758143012a0dbc06f81e31002200c3ea87f7203249bc0c284a31336062434481fd04e1039e07087a70056011c3938f37029e2b8c067c0cf041623ac1b383c8808f011c070802b0f4e0094031895915c625540fa8b1e81c300ac3d3834301ce255c92b81752a1a0382073c49900d61264ab9806281c31c9c01280632c3e58b458b8edb1619036e1d380da81bb4adc0a7402b85c61c9c06d831301ba00aca3787110c524b8449283b711c2557c0a7402b81ba036c34182e30d3e1c9c3a983430eb20384015811d1c8e246c48b891f104a23147f387b920ca134c0738d9304a255bc08f80a908a2399450740e7904a1a0c1a18c552a1a053c16c8a0301524b12015c26b06861d641db83bb18aa025c02183c11fca143401540e181c20ef4071c2ab029d0386235868305c61c9c08e8e471236189ca8688c5029e5894067964d18c5037606d82e306864fec1db82ff0d3e1e9c1a180db27f60edc08e891b118a419441282e325c209ac4ab82fb0e4a0e9c2968367019207cc79d849b04e211d45e940db804a025a00ed49b003900ae0a381d5005617d42fb81e503ce0dd42b1917d2062125206bd11b0f0d03365c982171729032e79b87aa80ab16a402a40bf874a000205eca7f00c502de352851c816b1c3c3ab865120164ad202fc685163d00de02f803681632bdcafc80d48127587c04980b116622c6c0bb80b51652562c48d8ae715ee115408281830302019424f913712ca25a424e88c5105a0104a9895cf01c602fa05ac09301622cc458d81770b6602dc57b8ae700e61e8c1dd9239123602f405a8b04817b165c275839300fa030c178847d0bf61a9c2b3857f00f2475401040b7812602c45988af715ce171c2e18065160a05dc83e891b016b128c55580b308fa598c59140b385de0f3c12b8f288163024c3d091bf00c9024e04980b10f4204cc2cc8ad9237e172457585cf05d102c6049859915f202c457980d3122e1ed48ba8af08163024c2cc8af915b201cc3d1961f02ee16cc9058af081272bbc04987a10f3e46fc0b98b1681272b7c577868b163a0eec386847d012601cc3d187270e1e4ad4644943681272b7c577868b163a1c3423e807d012502be02d85a90bfa059c02e40aba7f606bc4c3407ba18605da009c24d0eb2004c5b88b6116fe1a5c03d8fbc802709343ac8251049e31640098c670d2e01ea049caef01aa2c5a048c71d0e761ce43a6405f855238541528e1c809304c4175401782da) (ReplayFast.packedGroup 6 0x152014cf37160d005eb5b800f805600a403687270776567c05a83050b1a0174387800f00760f3c03c86a500de419c8e194e1122e195400b8fe72a0a0e3203cc2570c822c02037c177001e0f3c015802900da1c9c1dd959f016a0c14ad585b712322244323406d80521c3c007804b000201dc0368313079e587c044809f01f101b646d800e80bb01f4007404b9e6e0082014cf37165e00a40a2804b01a500a601d800f015a003c0158f37165e2c0c02e802902ed01761dd95ab0097245c3da8049a2ea2c82007cf3708fa00ec0078b2f164a45d448688c52c3e51ac0bb808b1655003e23e806f00560ee49e6891b105a245c06882530d4e2414920870d0d0a19fc33d803b0096575c58f8b1509ea587c0bb91650e1a1a14b0f87272872034448292410b0e19fc58f84f5093e1c3cacf83b9279a0174033872502ea246c41686ff061e165c353862706c215642b3856923da1aac1c9863f289a0bc4312924f04160ae482b80c507b6003c05380491c05012e2cb802b0e1a575c015804b2c3e05da025c70d0d0a19fc33d86a700962c7c57f84f50d5e171c881845d081240b403c83930ace01b2037c47d00561c343428b2080971ed48ba8b1480773cdc015805b00f6032c396803b00960eec02cc0f301de016404c8b248077016c03d834300de0374015809d00763dca04ec05b00f601bc0158093013a02f45808295165502f673b80fc813b00ac2e386b5293611f412a810280771a3412888c32b362414033900507120c1413983cf007501ee037805b005603743d4802107760a541498381122e0f3c3d483431ee6024ca4d8b03005212ac91c406f8056016c0378aad2b3e02743d48aa90e1e1c9c05a830500f6242c48288bd01a203fa03dc05b0f5201ec554406f955a2a9c33f810100dd01ee7e8800a805700ac03d8f3715d21ea457180d3122e1ed408480bc80f700ac03d922700a901ee2be802b82162b9479b8ae90e4e00ac56c80bd0e1e3f444828fc92ac611f456f90a900f5042e79b8ae900562b6405e8adb21222b7a015cae51e6e2ba43938adf017a1c3c015810d15b500ae79b8ae915ca1c9c05e870f293611f401586a70216470a086c6a50b6a4cd4085c68515c104268ba8ae0820702ac59588ad15c5040655180cd0b32002a07acb0f1e6e00e2068c253077e1a9c3c240c3962e02ac2cc8af2815301040004021ac3e2c745898b2f0e5214ec06580a30e1e14041c980f9121622440548af920e235942d78e7f02ea13ac06182f10632159c2bf802128da0344204854b03a502a607c890b117a24342808b2f0e520d0c06580a30e1e1d4459286050d0a23bc18280f5155a02a407fd55b08f902a6051824f298e266c05494b1160d03d6065808b164902ce27580f48117028c59786850166022c57440b381461c3c3ae825b20fe2c740ba92b50a0235944828af9218a503c5838121294d022e29d8089165e022c059847c8117028c34292b5121622f448686050e1e1aac1c98b1d13aa2c1c27585c701860bc418c85670afe1cc40458627084503f617180a30b2e03e448688c5164a1c5407d804d0cb6421207dcb250c4e003431480f322a103e60519175164903de22a8599269a1f42002c75d00090066592801901962cac39680990063016407740198f522cbc05187150c4e0d0c8ba905b12160fe441c88bd003215cc8dc85310e4a048c033962d06da532a00ccb2f0c4e028c8ba890b117a243489c946703e6416c1fc86d9011223ccb16856700ce0064392852f0e0e141c12e957f06ee517c01840998c4e1afc065872d01de1c1c0519175121a23149f8809881e72cbc077834700b314242be87a916560d0c03380592a2a0d9c8d2853107f22c9405192bf121a44e438b85090a0e19fc30b8fdf03e62ab495b825d08fa517ca208033217a2ba202ccb2b01461c243138741054211f4592905b07f214c402c94cc81df028c59787a9165615f438e83430e6e14bc09183f901e6019c38b92bf121620e47f78ae9060e0cb41b380ef0e9903ce59783430afa1c7429783f9014603bc07940f58b8e0c62079c347165d03be313905b164902c6b0f80388023004405840938022024a041c01101050196008806481db004409340e9802244da01cc0110071039e00882ce81cb00443dd40e380221e8a070c011073d037e00889648197004406540dd80220eca06dc0111659033e0088b1a819b004455540c980222c4205ec01115cd02de0088b04815f004457b40ab80222ca2052c01112d1028e0088b3081370044693408780222c8a03bc0110761007e18e801e80bb0c1c3a88919122e23bc3da864e80b7004404d40558022021a026c8c525a6536a025cb2b07762b8a005c00b1539011e7ce8ef907b2000a013d4a9031e0c42002c02f004e001201ac0351625010600883b4803707d431484ae802300448248699271e006c1d68041002216a402d9181075501063908011206a0acc02d804100ee14ca020c0110566213c81a80af00ba171caf34035812e2a82015c3bd029d00262ff85f924ce19c40b780088037004402a401395f2025c54e4011802204442b08011022202941a1801306823e3a009c011004a0442008c0130022013401240118f4e1e94008814500560ada009c7a70f4a00440a2801301b60102009c013008200ac3d2801116c20e9c0128aa88027))) (q (ReplayFast.packedGroup 6 0xc41de82df01a6247c3dc83dd06ce0c6c48d88c50eba54d4313857d003d00b6016802180ce0b440188020805b3cdc02680a2803b023415d801c804b09147a940218076002401380a8803f545404840099e6e595c01283c504b6413c00482852c3e41fc0ba818d0522007c794847c803f595c012808900c6007c010803e803f595c012825b0eba39fc016802700ba007c04e402d80060b7c03b4021805a00845978b1d0146000c83882df01a22be2016c6a700a6194c0168c43266900b63538783123e1ee448c88bd01be036c05283bd0e260db40ca8b3f0c2a3f3c023916c8013595c012961f0112096c83f8175078a018c0178009006e00b401e803f00aa1a8c01c8783122e1ed495f80b501b50156b2b80ed08a2014c0108b2f163a028c8388a9715f222940ec809480a71a9c3c18919122e247c45e908d0f722a5c0678b191296253c08383bd1886065459f86151f9e035c023c5692a5500fe07a8b13077a1c4c1b681950d4e45b4197855901d613da01ec05b0d3a022401c8783122e1ed495f80db077a0b7c1b680d68073028c00682a0806f0884017401d81aa02042a34009ac3e595c0128e7f093a595c012961f1cfe127c2d7820b0112096c83f818d209e0f14031875d04d60024013801d0042016402e808b2ac60ef404e891b123e007c41687b905a6586c15783dd08da0db40718dec8013096c83f818d217a1d7401b8059018e013c03c80770012186cb2880c5035a01fa01bc29f05be000c03d823b01e60aec265861b017500be12d907f031a595c01283c52c3e413c18d875d03e200bc73f803d0e7e031c016802705be000c1458052805f42f412d907f031a0c6c0f89657078a1d74017803900b2026c04e802d006e015406c803f00be02ca01fcf251f3a0ab471c4037813603c49b48036807300940138039011e06b4023403987e25ab2017c25b078a41fc0e1856e803f096c83f80ed00b200bc00f8039014e013ca09401f803e00bc85e831b2cae03e40f7806b08160d949af803e81f3096ca2f40c58af615fc062402b9fc200aa026c097019900561719175121a1c54026865b269d001600a8004802f005c00240f38d7e4d62004c0090009020635f808080e701cc00240458d7e0112032c6bf00c903c6abf800481df07b400240ed8a160012073c37d0009039620b800481bb196400240d1857a0012065c11b0009031e8538004818b0b6c00240c381ce001205ed3bd000902e614e8004816b1afc07240b3a28e0012056d179000902ae1858004814f5844002409f94ee001204ec0f10009026eadf8004813352c40024095a6620012049d40d0009022ea07800481074d84002407b8d7e48f203cd143000901de8b1800480df4584002406d89d20012035c63f000901a631e800480c31ea4002405f8db2001202ec6af0009016e355800480b31a54002405585ee0012027c4eb0009010e17a800480731b8c002402da3ba01aa015cf37016211f200ec5ef0409003e18d802c800b00ac0078f37000a013cb0f80b116022c342d9872b00d2030c00e8b1f00ba1a9c948400f9e6e016a002c00524c6127c027802b2c3e00e459584d7161a3a7448b87b522ea2c7a002c00f1e6e01540658043174e2cac07680050049010e015804f0b6a1a948f888e300ba2c7c38a93350e56587c041400f809e00ac02191f1001d010eb0f8f3700862caa02ac05500b23cdc065961f01da2caa02cc05500b24d0c02dc0b116550166135805a80ab013c2da86a52c3e00ac34691f10ec200ac041872b00ea2c7a027cf3701622c5a01dc025002100aeb0f802b1e6e026a015c77d007202aa014d1dd0eba008a013c6bf019500662da8ffe802f5aa400ac015002e006200ad65900525964b0f80391542040400a401b9552006c5514019acb200640588aac8033596400c80270053587c01c8aa2804f587c01c801b9542040493e4019acb2587c01c8aa8802f1b840308aac800b001401340158b6601a2008cf370056003c008961f02ee036c06f80a3014a021c00d806706261c441dd8017105a005495b847d01ca094c35386ab228e025410580cd20ae1a5416991652c2213ac0579663016d005e39388fd1236556caae847c802b033c31380df01460294043801b00ce0c4c38886050e4e0eec3ab85010b6648e448c8917117a23bc84692d50e620c3c186836f06e2159c2b4955b08fa03941c9863f05e202cc05b9603251a060cb3185a5115e1fbc00a87c102721034063841e8023015400787a90156005c00c801102ed00660078f37014602bc0498b87019d005e0078087001e3cdc05187a90156034c48d88c5012e03341a18017016e006416f801c8033346c202869b296602e42be871d0cfa456c313804f0e99005e00787a901563cdc05180d31236231433e869f012e03340158605094211f412b951e801f00ec007872d002e00a479b801901e500a600b800f24c600a48aa8b2a8053498c0008059002e00a424f800f01aa2be42be85a7164a03ec7d4930680b301dc0078017000200c63968f370061005e00b80290056016458f9175120a176c58b40598056034c01486a5077619fc489891b118a0934386847d0d4a547a014c0170052016458080d3122e1ed48ba8afe80b3005c02c805d8cfe017a02cc02900561c3424e4029802e003c39680291fe62cac02c8055954a) (q (ReplayFast.packedGroup 5 0x2e0398008800b00040678009000601cc00080030012024c05180e500c2039c06480af0e5614042d9900d0f6e2474428847d00d202aa000c0110002000c005800d00c2039c0398005017e019c38b8013002a003c577959515f90056b0f80011612151c8488afa8027018402785c7140202e2007c0030022002c0068061000a02fc033871700e65a24000400580060012006d61f00220004004801a8017002c000961f09b200345848b192d5224147e4956320fa04fc23e400d80160004b0f84d9001a03d4b5489051f920064ab1849d15f5003600580012c3e136434685b3001a11f4353958100ea2c82006c00100160044135831b000648ec0ba95bb120a005c024400b84d60044001806101520f14001806100520042000cf37164a0044b0f80030016000405f80051e6e003c0068905218a2434597870f002601742e3807d002a2be427280ee802b004479b8001001e2cbc387961f163a2c4c28087251aca05d4162401396262c743a88003160e39fcaff84592cd22a5c57c847d02ea027a007c0110016000405f875d078a008a006c68d00063cdc95a88c300e62cba000c0010152002e00180610095000600880030012018400080030022002402c831b078a45ec056806f010610fc061400380220f140088f370006002c051869f01a6246c462800f001a03a4a9a86c71d0611f2007d61f0016032406780111e6e028c026825b016e11640fb400d80223cdc00580a305020132005c0032c3e004479b800d04c2003c01a80e102ea09d407b801300162ab42d380151649003e00891dd00ce4afc48290c505a2003413093ef2c3e004479b8b1d16261d74012400d80060044007847d008a0a848ee806680070044007801f003a003423e804505be002412d800307460a140c7945f05f1003600f80212c3e004479b875d247605d400691dd00ce4afc168890516262c74862802581ee2be425592db152e1164583400dac3e004400f923b02ea008479b875d001e00d4054827501ee002c011800c8017025c005402180220c6cb0f80111e6e028c026825b01921d741d18175019e041402b8459015e02dc34d9028803f0c6c008401d8022003c8f291a30089003e79b8343004e003c00f8011062a1c941bc90bd078a3fbc96e917b0afa00cc16280710e3e00940ba81c3003a23b42fd401f804e4ca4008400f80763cdc01080a3001e0324395801f08fa033cac585b30a02028448c400f8076008400f847d005a1d741a1802f00ca1adc961845f001d00be0928008803f1a8c01d802d001200c406982df077a246c48f882d0f720f7418d8367003e1954158820b0c3d007e01d802d0012) (ReplayFast.packedGroup 3 0x8f3701610006008961f0002032400080871e6e001c00080cf014616cc3958315000a033400186050d12002c05b85c70012032c03e8343013211f413c80ae8017000400280cd0d12181479b80a30b661cac22c907d0182245c23e908d232248ea004c3c500023cdc05185c71f3a01f4042400780023cdc0518005019a000c0338041019e587c064802b217255cc0ba80db00e643aa002c011000200240018005017a028a002c00504b600243ae80030016031c0458463096a000c02e805900c201dc00380b901ba01b4021858500a2059c8f7400b80060004067800b001202dc072962b0191)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37129 : (runProg 6 (evenMask 217) (s37129,get4 s37129 0) p37129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h115
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s37129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z4418,Z895,Z895⟩,⟨(R Z1738 u42 42),Z5309,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u112 Z2505 112),(R Z6883 u64 64),(R u112 Z2505 112),(R u112 Z2505 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3684,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R Z4692 u114 114),Z1107,Z1107⟩,⟨Z1954,(R Z5565 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z7171 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3866,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),(R Z4855 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z7503,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,⟨Z1436,Z5146,Z1436,Z1436⟩,⟨(R u106 Z2282 106),(R Z6600 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3231,(R (R Z7758 u30 30) u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 (R u91 Z961 91) 115),Z4518,(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨(R u115 Z1805 115),Z5362,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),(R Z6991 u64 64),(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3733,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1131,(R Z4759 u78 78),Z1131,Z1131⟩,⟨Z1981,(R Z5674 u114 114),Z1981,Z1981⟩,⟨(R u53 Z2809 53),Z7304,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3894 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z4891 u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2176 106),(R Z5862 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7602,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z665,Z4199,Z665,Z665⟩,⟨Z1498,(R Z5182 u114 114),Z1498,Z1498⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6738 u30 30),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u112 Z3298 112),Z7812,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4598 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5396 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u115 Z2699 115),Z7057,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R Z279 u78 78),Z3775,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1165,(R Z4782 u78 78),Z1165,Z1165⟩,⟨Z2014,Z5707,Z2014,Z2014⟩,⟨Z2869,Z7428,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z526 79),(R Z4007 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1335,Z5069,Z1335,Z1335⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨Z3096,Z7655,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z743 79),Z4249,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5227 u109 109),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u112 Z2433 112),Z6787,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),(R Z4634 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5534 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2734 53),Z7110,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3828,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1195,(R (R Z4820 u78 78) u114 114),Z1195,Z1195⟩,⟨(R u112 Z2058 112),Z5748,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2907,Z7456,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z577 68),(R Z4039 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5112,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2239 u123 123),(R Z6492 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3179 u64 64),(R Z7687 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 Z772 32),Z4309,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5264,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2489 112),Z6835,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),Z4478,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1765,Z5328,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3691,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z4716,Z1116,Z1116⟩,⟨Z1963,Z5582,Z1963,Z1963⟩,⟨(R u53 Z2760 53),(R Z7237 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5825 u109 109) u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),Z7533,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z623 u15 15),Z4173,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1469 u30 30),Z5161,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2304,(R Z6669 u64 64),Z2304,Z2304⟩,⟨(R Z3235 u64 64),(R (R Z7765 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4524 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5370,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z7006,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3739,Z228,Z228⟩,⟨Z1137,(R Z4765 u78 78),Z1137,Z1137⟩,⟨Z1992,Z5679,Z1992,Z1992⟩,⟨(R u53 Z2822 53),(R Z7342 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R Z3977 u78 78),Z461,Z461⟩,⟨Z1302,(R Z4899 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2180 106),Z5872,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3002 57),Z7638,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4218,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6745,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u112 Z3307 112),(R Z7829 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4610,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,Z7070,Z2710,Z2710⟩⟩,⟨⟨(R Z302 u15 15),Z3783,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1177,(R Z4788 u78 78),Z1177,Z1177⟩,⟨Z2024,Z5722,Z2024,Z2024⟩,⟨Z2882,Z7432,Z2882,Z2882⟩⟩,⟨⟨Z546,(R Z4016 u78 78),Z546,Z546⟩,⟨Z1339,Z5074,Z1339,Z1339⟩,⟨Z2212,(R Z6361 u30 30),Z2212,Z2212⟩,⟨(R Z3100 u123 123),Z7661,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u79 Z747 79),Z4266,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u79 Z1593 79),Z5233,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6794,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1070,(R Z4642 u109 109),Z1070,Z1070⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z7116,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3832,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1205,(R Z4825 u78 78),Z1205,Z1205⟩,⟨Z2062,Z5752,Z2062,Z2062⟩,⟨Z2911,(R Z7460 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z586 68),(R Z4043 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1405 32),Z5129,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2250,(R Z6537 u30 30),Z2250,Z2250⟩,⟨(R Z3183 u30 30),Z7700,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z814 1),Z4374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5277 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2493 112),(R (R Z6847 u30 30) u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z943 u27 27) u51 51),Z4498,(R (R Z943 u27 27) u51 51),(R (R Z943 u27 27) u51 51)⟩,⟨(R Z1788 u51 51),Z5336,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2582,Z6953,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,Z4727,Z1120,Z1120⟩,⟨Z1970,Z5586,Z1970,Z1970⟩,⟨(R u117 Z2781 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3879,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1256 u27 27),(R Z4874 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u106 Z2164 106),(R Z5833 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),(R Z7566 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4178,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1473,(R (R Z5166 u109 109) u114 114),Z1473,Z1473⟩,⟨Z2319,Z6722,Z2319,Z2319⟩,⟨(R Z3260 u123 123),(R Z7781 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z4546,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5386,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R Z7021 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z250,Z3746,Z250,Z250⟩,⟨Z1151,(R Z4770 u78 78),Z1151,Z1151⟩,⟨Z2001,(R Z5685 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2836 117),Z7367,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3984 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1314 u30 30),(R Z4903 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2184 106),(R Z6028 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3073 u64 64),(R Z7642 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4223 u109 109),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5199,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2412,Z6767,Z2412,Z2412⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z4617,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z7075,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3801,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1181,(R Z4795 u78 78),Z1181,Z1181⟩,⟨Z2029,(R Z5728 u109 109),Z2029,Z2029⟩,⟨Z2890,Z7440,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4020 u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1372 91),(R Z5082 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,(R Z6409 u30 30),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7674,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4282 u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u91 Z1597 91),(R Z5250 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2481 112),Z6820,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1097 u30 30),(R Z4646 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1935,Z5555,Z1935,Z1935⟩,⟨(R u117 Z2744 117),(R Z7128 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1215,(R (R Z4843 u78 78) u114 114),Z1215,Z1215⟩,⟨(R u112 Z2067 112),(R Z5794 u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2918 57),Z7474,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4047 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),Z5135,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6553 u30 30),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3204,(R Z7729 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z859 u113 113),(R Z4398 u114 114),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1698 65),Z5284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2497 112),(R Z6855 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 (R u91 Z952 91) 115),Z4509,(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨(R u115 Z1797 115),Z5354,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2645 115),(R Z6972 u30 30),(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z4752 u78 78),Z1125,Z1125⟩,⟨Z1974,Z5660,Z1974,Z1974⟩,⟨(R u117 Z2788 117),Z7295,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z4880 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),(R Z5837 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2955 57),(R Z7577 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,Z4188,Z657,Z657⟩,⟨Z1481,(R Z5171 u109 109),Z1481,Z1481⟩,⟨Z2356,Z6733,Z2356,Z2356⟩,⟨Z3292,Z7788,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4551,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R (R Z5391 u109 109) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u51 51),(R Z7035 u64 64),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨Z270,Z3754,Z270,Z270⟩,⟨Z1155,(R (R Z4776 u78 78) u109 109),Z1155,Z1155⟩,⟨Z2008,Z5702,Z2008,Z2008⟩,⟨(R u117 Z2846 117),Z7423,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4001 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1325,Z5062,Z1325,Z1325⟩,⟨(R u106 Z2188 106),(R Z6129 u30 30),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3089,(R Z7646 u30 30),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z739 79),Z4242,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1555 32),Z5207,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6781,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3339,(R Z7851 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3615,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R (R Z4625 u109 109) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5529,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R Z7081 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3809,Z330,Z330⟩,⟨Z1186,(R Z4814 u78 78),Z1186,Z1186⟩,⟨Z2040,(R Z5739 u114 114),Z2040,Z2040⟩,⟨Z2903,(R Z7449 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z563 4),(R Z4035 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1381 91),Z5104,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z6469,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7682,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4298,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1614 32),Z5256,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2485 112),Z6825,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R Z4682 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1944,(R (R Z5560 u109 109) u114 114),Z1944,Z1944⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7141,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z4848 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2073 112),(R Z5806 u114 114),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2926 57),(R Z7487 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z606,Z4126,Z606,Z606⟩,⟨(R u91 Z1424 91),(R Z5140 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2275 112),(R (R Z6567 u30 30) u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R (R Z7747 u30 30) u64 64),Z3208,Z3208⟩⟩,⟨⟨Z885,Z4414,Z885,Z885⟩,⟨Z1712,(R Z5290 u109 109),Z1712,Z1712⟩,⟨(R u112 Z2501 112),Z6878,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,Z4419,Z911,Z911⟩,⟨(R u106 Z1743 106),Z5310,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u112 Z2506 112),Z6886,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3686,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,Z4710,Z1110,Z1110⟩,⟨Z1957,(R Z5575 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2757 53),(R Z7172 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3868,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),(R Z4856 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2097 57),Z5815,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),Z7510,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,(R Z4158 u109 109),Z619,Z619⟩,⟨(R Z1446 u96 96),Z5147,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2285 112),(R Z6628 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3232 u64 64),(R Z7760 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z4519,Z970,Z970⟩,⟨(R u115 Z1808 115),Z5364,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R Z7000 u30 30) u64 64),(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3735,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R (R Z4760 u78 78) u109 109),Z1132,Z1132⟩,⟨Z1982,Z5676,Z1982,Z1982⟩,⟨(R u53 Z2810 53),Z7334,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z4892 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),Z5869,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2979 121),(R Z7604 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z667,Z4200,Z667,Z667⟩,⟨Z1499,Z5187,Z1499,Z1499⟩,⟨(R (R Z2370 u42 42) u48 48),Z6739,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3301,(R Z7816 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4606,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5405 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u115 Z2700 115),(R Z7058 u30 30),(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R Z280 u78 78),Z3776,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1169,(R Z4783 u78 78),Z1169,Z1169⟩,⟨Z2016,(R Z5717 u109 109),Z2016,Z2016⟩,⟨Z2878,Z7429,Z2878,Z2878⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4008 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1336,Z5070,Z1336,Z1336⟩,⟨Z2199,Z6301,Z2199,Z2199⟩,⟨Z3097,Z7656,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z744 79),Z4250,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u91 Z1590 91),(R Z5229 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6789,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3623,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z4636 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R Z5536 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z7112,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z4822 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2059,Z5749,Z2059,Z2059⟩,⟨Z2908,Z7457,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z580 68),(R Z4040 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5113,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2240 u123 123),(R Z6493 u30 30),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7688 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4310,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5265,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2490 112),(R Z6839 u30 30),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z4482 u109 109),Z917,Z917⟩,⟨Z1770,Z5329,Z1770,Z1770⟩,⟨Z2576,Z6934,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3692,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,Z4718,Z1117,Z1117⟩,⟨Z1965,Z5583,Z1965,Z1965⟩,⟨(R u53 Z2761 53),(R Z7250 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R Z4870 u78 78) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),(R (R Z5826 u109 109) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u123 123),Z7536,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩⟩,⟨⟨(R Z625 u15 15),Z4174,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1470 u30 30),Z5162,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z6689,Z2310,Z2310⟩,⟨Z3237,(R (R Z7767 u30 30) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4530 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5371,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,(R Z7008 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z242,Z3741,Z242,Z242⟩,⟨Z1143,(R Z4766 u78 78),Z1143,Z1143⟩,⟨Z1995,(R (R Z5681 u109 109) u114 114),Z1995,Z1995⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7349,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3979 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1310 u30 30),(R Z4900 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2181 106),(R Z5914 u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3011 57),Z7639,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4220,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1544,Z5192,Z1544,Z1544⟩,⟨(R u112 Z2388 112),Z6746,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3312 u96 96),(R Z7831 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z4611,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5416,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u114 114),Z7071,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z303 u15 15),Z3794,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1178,(R Z4790 u78 78),Z1178,Z1178⟩,⟨Z2025,Z5723,Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R Z7433 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4017 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5077,Z1340,Z1340⟩,⟨Z2213,Z6377,Z2213,Z2213⟩,⟨(R Z3101 u123 123),Z7663,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u79 Z748 79),Z4270,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1594,Z5234,Z1594,Z1594⟩,⟨(R u79 Z2445 79),(R Z6796 u30 30),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z4643 u109 109),Z1076,Z1076⟩,⟨Z1928,Z5541,Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R Z7117 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,(R Z4838 u78 78),Z1209,Z1209⟩,⟨(R u112 Z2064 112),(R (R Z5790 u109 109) u114 114),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2914 57),Z7468,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4044 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),(R Z5130 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2252,(R Z6541 u30 30),Z2252,Z2252⟩,⟨Z3197,Z7701,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z817 1),Z4375,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,Z5281,Z1680,Z1680⟩,⟨(R u112 Z2494 112),Z6850,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z945 91),Z4502,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1789 u51 51),Z5338,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2583,(R Z6958 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,Z4730,Z1122,Z1122⟩,⟨Z1971,(R Z5655 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z7263,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4875 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2166 106),(R Z5834 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2950 57),Z7567,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,Z4179,Z653,Z653⟩,⟨Z1475,(R Z5168 u109 109),Z1475,Z1475⟩,⟨Z2320,Z6725,Z2320,Z2320⟩,⟨Z3261,Z7783,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R u4 Z987 4),Z4548,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5387,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R Z7026 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z251,Z3749,Z251,Z251⟩,⟨Z1152,(R Z4772 u78 78),Z1152,Z1152⟩,⟨Z2003,(R Z5686 u109 109),Z2003,Z2003⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7369 u64 64),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z3986 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1317,Z5057,Z1317,Z1317⟩,⟨(R u106 Z2185 106),(R Z6061 u30 30),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3074 u64 64),(R Z7643 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4224 u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5200 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2413,(R Z6769 u30 30),Z2413,Z2413⟩,⟨Z3321,(R Z7845 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3609,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4618,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5524 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z7076,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3803,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1182,(R Z4796 u78 78),Z1182,Z1182⟩,⟨Z2030,(R Z5729 u109 109),Z2030,Z2030⟩,⟨Z2894,Z7441,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4026 u78 78) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1373 91),Z5084,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2220,Z6425,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7676,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4284 u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5252 u114 114),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2482 112),Z6821,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),(R Z4647 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,Z5556,Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R Z7133 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,(R Z4845 u78 78),Z1218,Z1218⟩,⟨Z2068,(R Z5795 u109 109),Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z7476,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,(R Z4048 u78 78),Z595,Z595⟩,⟨(R Z1418 u27 27),Z5136,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6557 u30 30),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3205,(R Z7737 u30 30),Z3205,Z3205⟩⟩,⟨⟨Z864,Z4406,Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5286 u109 109) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2498 112),Z6860,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z4510,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u115 Z1799 115),(R Z5355 u109 109),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 Z2649 115),Z6976,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R Z4754 u78 78),Z1127,Z1127⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u117 Z2789 117),Z7296,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4881 u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2173 106),(R Z5857 u114 114),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2973 121),Z7586,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z659,Z4190,Z659,Z659⟩,⟨Z1495,(R Z5179 u114 114),Z1495,Z1495⟩,⟨Z2357,Z6734,Z2357,Z2357⟩,⟨(R u112 Z3293 112),Z7791,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4552,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5393 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,(R Z7036 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R Z275 u78 78),Z3756,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,(R (R Z4778 u78 78) u114 114),Z1158,Z1158⟩,⟨Z2010,Z5704,Z2010,Z2010⟩,⟨(R u117 Z2847 117),(R Z7424 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4002 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,Z5064,Z1326,Z1326⟩,⟨Z2189,Z6145,Z2189,Z2189⟩,⟨Z3091,(R Z7648 u30 30),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z740 79),Z4243,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1557 32),Z5223,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6782,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3341,(R Z7852 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3616,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R (R Z4626 u109 109) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z5530,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z7107,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨(R u32 Z1187 32),(R Z4815 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2052 u48 48),(R Z5741 u114 114),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2904,(R Z7450 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),(R Z4036 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1384 91),Z5106,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z6477,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7683,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4302,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1623 32),Z5257,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2486 112),Z6826,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1102 u30 30),(R Z4683 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1945,(R Z5562 u109 109),Z1945,Z1945⟩,⟨Z2753,Z7142,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R Z4850 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2076 112),Z5811,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2927 57),(R Z7488 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,⟨(R u91 Z1429 91),(R Z5142 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z6568 u30 30) u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3209,(R Z7749 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z887,Z4415,Z887,Z887⟩,⟨(R Z1734 u42 42),(R Z5291 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2502 112),Z6879,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u114 114),Z4420,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u106 Z1749 106),Z5311,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3689,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z4712,Z1113,Z1113⟩,⟨Z1959,(R Z5576 u114 114),Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z7190,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,Z3873,Z384,Z384⟩,⟨Z1235,(R Z4857 u78 78),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5816,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7511 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4166 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1447,(R Z5157 u109 109),Z1447,Z1447⟩,⟨(R u112 Z2287 112),(R Z6652 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3233 u64 64),(R (R Z7762 u30 30) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4520,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R Z5365 u109 109),Z1813,Z1813⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),Z7001,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3737,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R (R Z4762 u78 78) u114 114),Z1134,Z1134⟩,⟨Z1984,Z5677,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z7339,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z446,Z3911,Z446,Z446⟩,⟨Z1288,(R (R Z4893 u78 78) u114 114),Z1288,Z1288⟩,⟨(R u106 Z2178 106),Z5870,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7631 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z670,Z4206,Z670,Z670⟩,⟨Z1531,Z5188,Z1531,Z1531⟩,⟨(R (R Z2374 u42 42) u48 48),Z6740,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u112 Z3302 112),(R Z7817 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨Z88,Z3587,Z88,Z88⟩,⟨(R u68 Z1012 68),Z4608,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5407 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u115 Z2701 115),Z7064,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨Z281,Z3778,Z281,Z281⟩,⟨Z1175,(R Z4785 u78 78),Z1175,Z1175⟩,⟨Z2021,(R Z5719 u114 114),Z2021,Z2021⟩,⟨(R Z2880 u64 64),Z7430,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4014 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1337,Z5071,Z1337,Z1337⟩,⟨Z2207,(R Z6309 u30 30),Z2207,Z2207⟩,⟨Z3098,Z7657,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z745 79),Z4251,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5231,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2435 112),Z6790,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4638 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),Z5538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z7114,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1198,(R Z4823 u78 78),Z1198,Z1198⟩,⟨Z2060,Z5750,Z2060,Z2060⟩,⟨Z2909,Z7458,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z581 68),(R Z4041 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5114,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2241 u123 123),Z6509,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7696 u30 30) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4311,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5266,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u112 Z2491 112),(R Z6844 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R Z4490 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1776,Z5331,Z1776,Z1776⟩,⟨Z2579,Z6940,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1118,Z4722,Z1118,Z1118⟩,⟨Z1966,Z5584,Z1966,Z1966⟩,⟨(R u53 Z2762 53),(R Z7252 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z4872 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R Z5827 u109 109) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z7563 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z637 79),Z4175,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1471 u30 30),Z5163,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,Z6692,Z2316,Z2316⟩,⟨(R Z3258 u123 123),(R (R Z7768 u30 30) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z4538,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5372,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z7010,Z2679,Z2679⟩⟩,⟨⟨Z248,Z3742,Z248,Z248⟩,⟨Z1146,(R Z4767 u78 78),Z1146,Z1146⟩,⟨Z1998,(R Z5683 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2834 117),(R Z7359 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3980 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1311 u30 30),(R Z4901 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2182 106),(R Z5989 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,Z7640,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),(R Z4221 u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5194,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),(R Z6747 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5417,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R Z7072 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3799,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1179,(R (R Z4791 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2027,Z5724,Z2027,Z2027⟩,⟨(R Z2884 u64 64),Z7438,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4018 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1368 91),Z5079,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2215,Z6379,Z2215,Z2215⟩,⟨(R Z3102 u123 123),(R Z7666 u64 64),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u79 Z749 79),Z4278,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1595 79),Z5247,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2446 79),Z6818,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1079,(R Z4644 u109 109),Z1079,Z1079⟩,⟨Z1931,(R Z5551 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z7119,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,(R Z4840 u78 78),Z1211,Z1211⟩,⟨(R u112 Z2065 112),(R Z5792 u109 109),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2916 57),Z7469,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4045 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),(R Z5132 u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6545 u30 30),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3199,Z7702,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z819 1),Z4386,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2495 112),Z6852,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z948 91),Z4503,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u115 Z1794 115),Z5339,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2584,Z6968,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,Z4732,Z1123,Z1123⟩,⟨Z1972,(R Z5657 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z7283,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),(R Z5835 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2951 57),Z7575,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4182,Z654,Z654⟩,⟨Z1476,(R Z5169 u109 109),Z1476,Z1476⟩,⟨Z2321,(R Z6730 u64 64),Z2321,Z2321⟩,⟨(R Z3263 u123 123),Z7784,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4549,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z5388,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,(R Z7030 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z254,Z3750,Z254,Z254⟩,⟨Z1153,(R Z4773 u78 78),Z1153,Z1153⟩,⟨Z2005,(R Z5695 u114 114),Z2005,Z2005⟩,⟨(R u117 (R u115 Z2844 115) 117),Z7392,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3988 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,Z5059,Z1320,Z1320⟩,⟨(R u106 Z2186 106),Z6077,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3075 u64 64),(R Z7644 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4230 u114 114),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5204,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2415,Z6775,Z2415,Z2415⟩,⟨Z3331,(R Z7847 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z4619,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z5526 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z7078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3806,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1183,(R Z4797 u78 78),Z1183,Z1183⟩,⟨Z2033,(R Z5730 u109 109),Z2033,Z2033⟩,⟨Z2896,(R Z7443 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z560 4),(R Z4033 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5087,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,(R Z6448 u64 64),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7677 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4290 u114 114),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1611 32),Z5254,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2483 112),Z6823,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1099,(R Z4648 u109 109),Z1099,Z1099⟩,⟨Z1939,Z5557,Z1939,Z1939⟩,⟨(R u117 Z2749 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1221,(R Z4846 u78 78),Z1221,Z1221⟩,⟨(R u112 Z2070 112),(R Z5803 u114 114),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2921 57),Z7479,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,⟨(R u91 Z1422 91),Z5137,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2271 106),(R Z6561 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3206,(R Z7738 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z879,Z4410,Z879,Z879⟩,⟨(R u65 Z1703 65),(R Z5288 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2499 112),Z6871,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z956 115),Z4511,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1802,Z5359,Z1802,Z1802⟩,⟨(R u115 Z2658 115),Z6979,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R Z4756 u78 78),Z1128,Z1128⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨Z2806,(R Z7297 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4882 u78 78) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2174 106),(R Z5859 u114 114),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7587 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z661,Z4197,Z661,Z661⟩,⟨Z1496,(R Z5180 u114 114),Z1496,Z1496⟩,⟨Z2358,Z6736,Z2358,Z2358⟩,⟨Z3295,(R Z7795 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4590 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5394 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u115 Z2697 115),Z7053,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R Z276 u78 78),Z3757,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,(R Z4780 u78 78),Z1160,Z1160⟩,⟨Z2012,Z5705,Z2012,Z2012⟩,⟨(R u117 Z2848 117),Z7425,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4003 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1328,(R Z5065 u109 109),Z1328,Z1328⟩,⟨Z2194,(R Z6193 u30 30),Z2194,Z2194⟩,⟨Z3093,(R (R Z7651 u30 30) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z741 79),Z4246,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1562 32),Z5224,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6783 u30 30),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3617,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),(R (R Z4627 u109 109) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),(R Z7108 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3826,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1190 32),(R Z4817 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2055 u48 48),(R Z5742 u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2905,(R (R Z7452 u30 30) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z566 4),(R Z4037 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5109 u114 114),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2236 u123 123),Z6481,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7684 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4303,Z758,Z758⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5259,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u112 Z2487 112),Z6827,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,(R Z4686 u114 114),Z1104,Z1104⟩,⟨Z1948,(R Z5563 u109 109),Z1948,Z1948⟩,⟨(R u53 Z2754 53),(R Z7144 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3862,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R Z4851 u78 78) u109 109),Z1231,Z1231⟩,⟨Z2079,Z5812,Z2079,Z2079⟩,⟨(R u57 Z2928 57),Z7501,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z608,Z4144,Z608,Z608⟩,⟨(R u91 Z1430 91),Z5144,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6577,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3211,(R Z7751 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z888,Z4416,Z888,Z888⟩,⟨Z1735,Z5307,Z1735,Z1735⟩,⟨(R u112 Z2503 112),(R Z6880 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z914 u114 114),Z4470,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1761 u114 114),Z5312,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3690,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1962,Z5581,Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z7198,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z4858 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5824 u109 109) u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4168 u114 114),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1464,(R Z5159 u114 114),Z1464,Z1464⟩,⟨Z2299,Z6657,Z2299,Z2299⟩,⟨(R Z3234 u64 64),(R Z7763 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4522 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5369,Z1818,Z1818⟩,⟨Z2666,Z7003,Z2666,Z2666⟩⟩,⟨⟨Z225,Z3738,Z225,Z225⟩,⟨Z1135,(R Z4764 u78 78),Z1135,Z1135⟩,⟨Z1986,Z5678,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z7340,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z452,Z3967,Z452,Z452⟩,⟨Z1290,(R Z4898 u78 78),Z1290,Z1290⟩,⟨(R u106 Z2179 106),Z5871,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3000 57),Z7637,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4210,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1533,Z5189,Z1533,Z1533⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6744,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u112 Z3304 112),(R Z7822 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4609,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5412,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2709,Z7065,Z2709,Z2709⟩⟩,⟨⟨Z291,Z3780,Z291,Z291⟩,⟨Z1176,(R Z4787 u78 78),Z1176,Z1176⟩,⟨Z2022,Z5721,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z7431,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4015 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1338,Z5072,Z1338,Z1338⟩,⟨Z2210,Z6340,Z2210,Z2210⟩,⟨(R Z3099 u123 123),(R Z7659 u64 64),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R u79 Z746 79),Z4258,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u91 Z1592 91),Z5232,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6792 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4641 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),Z5539,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2737 117),Z7115,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3831,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),(R Z4824 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2061 112),Z5751,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2910,Z7459,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z583 68),(R Z4042 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨Z2242,(R Z6533 u30 30),Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),Z7699,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4373,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨(R u112 Z2492 112),(R Z6845 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z4491 u114 114),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨Z1787,(R Z5332 u109 109),Z1787,Z1787⟩,⟨Z2581,(R Z6945 u64 64),Z2581,Z2581⟩⟩,⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1119,Z4726,Z1119,Z1119⟩,⟨Z1969,Z5585,Z1969,Z1969⟩,⟨(R u53 Z2763 53),(R Z7254 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3878,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),(R Z4873 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2163 106),(R Z5832 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),(R Z7565 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4177,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1472 u30 30),Z5164,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,(R Z6712 u64 64),Z2318,Z2318⟩,⟨(R Z3259 u123 123),Z7773,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4542,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5382 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R Z7015 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z249,Z3745,Z249,Z249⟩,⟨Z1150,(R Z4768 u78 78),Z1150,Z1150⟩,⟨Z2000,(R Z5684 u109 109),Z2000,Z2000⟩,⟨(R u117 Z2835 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3982 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1313 u30 30),(R Z4902 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2183 106),(R Z5992 u30 30),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3072,Z7641,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z734 79),(R Z4222 u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1548 u96 96),Z5197,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2401,Z6764,Z2401,Z2401⟩,⟨Z3318,(R Z7841 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z4616,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5521,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z7073,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3800,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1180,(R (R Z4793 u78 78) u114 114),Z1180,Z1180⟩,⟨Z2028,(R (R Z5726 u109 109) u114 114),Z2028,Z2028⟩,⟨(R Z2885 u64 64),Z7439,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4019 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1370 91),(R Z5080 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2217,(R Z6400 u64 64),Z2217,Z2217⟩,⟨(R Z3103 u123 123),(R Z7672 u64 64),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u79 Z750 79),Z4280,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5249,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u79 Z2447 79),(R Z6819 u30 30),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z4645 u109 109),Z1088,Z1088⟩,⟨Z1933,(R Z5553 u114 114),Z1933,Z1933⟩,⟨(R u117 Z2743 117),Z7124,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1212,(R (R Z4841 u78 78) u109 109),Z1212,Z1212⟩,⟨Z2066,(R Z5793 u109 109),Z2066,Z2066⟩,⟨(R u57 Z2917 57),Z7470,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4046 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1412 32),Z5134,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2266 u42 42),(R Z6549 u30 30),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3200,(R Z7704 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z840 65),(R Z4390 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2496 112),Z6853,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u115 Z950 115),Z4506,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1796,Z5352,Z1796,Z1796⟩,⟨Z2585,(R Z6970 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z188 1),Z3726,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1124,(R Z4751 u78 78),Z1124,Z1124⟩,⟨Z1973,Z5659,Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z7289 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z4879 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2169 106),(R Z5836 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2953 57),Z7576,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z656,Z4186,Z656,Z656⟩,⟨Z1479,(R Z5170 u109 109),Z1479,Z1479⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨Z3291,(R Z7786 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3564,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4550,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5389,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u51 51),(R Z7033 u64 64),(R Z2689 u51 51),(R Z2689 u51 51)⟩⟩,⟨⟨Z264,Z3753,Z264,Z264⟩,⟨Z1154,(R Z4775 u78 78),Z1154,Z1154⟩,⟨Z2007,(R Z5697 u114 114),Z2007,Z2007⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z7394 u64 64),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z493,(R Z3996 u78 78),Z493,Z493⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨(R u106 Z2187 106),(R Z6100 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3078 u64 64),(R Z7645 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4238,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨Z2418,Z6776,Z2418,Z2418⟩,⟨Z3337,Z7849,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3614,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),Z4620,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1883 53),Z5528,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2726 53),Z7079,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3808,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1184 32),(R Z4798 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2036,(R Z5731 u109 109),Z2036,Z2036⟩,⟨Z2900,(R Z7444 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z561 4),(R Z4034 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1379 91),Z5103,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2224,(R Z6453 u30 30),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7681 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4291 u114 114),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1612 32),Z5255,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2484 112),Z6824,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),(R Z4678 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1942,Z5558,Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z7139,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3859,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1224,(R Z4847 u78 78),Z1224,Z1224⟩,⟨(R u112 Z2071 112),(R Z5805 u114 114),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2922 57),Z7483,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,⟨(R u91 Z1423 91),Z5139,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2274 112),(R (R Z6565 u30 30) u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R (R Z7740 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z882,Z4413,Z882,Z882⟩,⟨(R Z1706 u113 113),(R Z5289 u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u112 Z2500 112),(R Z6873 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u115 (R u91 Z958 91) 115),Z4517,(R u115 (R u91 Z958 91) 115),(R u115 (R u91 Z958 91) 115)⟩,⟨(R u115 Z1803 115),Z5360,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),(R Z6981 u64 64),(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,(R Z4757 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5672 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z7303,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4890 u78 78) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2175 106),(R Z5861 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2976 121),(R (R Z7596 u30 30) u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z663,Z4198,Z663,Z663⟩,⟨Z1497,(R Z5181 u114 114),Z1497,Z1497⟩,⟨Z2368,Z6737,Z2368,Z2368⟩,⟨(R u112 Z3296 112),Z7805,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4592 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z5395 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u115 Z2698 115),Z7056,(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨Z277,Z3763,Z277,Z277⟩,⟨Z1161,(R Z4781 u78 78),Z1161,Z1161⟩,⟨Z2013,Z5706,Z2013,Z2013⟩,⟨Z2859,Z7427,Z2859,Z2859⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4005 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1331,(R Z5067 u114 114),Z1331,Z1331⟩,⟨Z2196,(R Z6253 u30 30),Z2196,Z2196⟩,⟨Z3095,Z7654,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z742 79),Z4248,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1568,Z5226,Z1568,Z1568⟩,⟨(R u112 Z2432 112),Z6784,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3619,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R (R Z4628 u109 109) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z5533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z7109,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3827,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),(R (R Z4818 u78 78) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2056 u48 48),Z5747,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2906,Z7455,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z574 68),(R Z4038 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5111,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2238 u123 123),(R Z6489 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3158,(R Z7686 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z770 32),Z4306,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5260 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2488 112),(R Z6828 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R Z4690 u114 114),Z1105,Z1105⟩,⟨Z1949,(R Z5564 u109 109),Z1949,Z1949⟩,⟨(R u53 Z2755 53),Z7167,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3864,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R (R Z4853 u78 78) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7502 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,⟨Z1435,Z5145,Z1435,Z1435⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6592,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3228,(R (R Z7753 u30 30) u64 64),Z3228,Z3228⟩⟩,⟨⟨Z891,Z4417,Z891,Z891⟩,⟨(R Z1736 u42 42),Z5308,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u112 Z2504 112),(R Z6882 u64 64),(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37129 ok37129)
