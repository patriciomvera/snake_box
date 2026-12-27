import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 936830091722686484) (lf 90117)) (node (lf 122606352326811) (lf 102263641997370) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216607263) (lf 9372080995515052818484) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608357357895706) (lf 1130507970812559392) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 2885787659) (lf 3457315) (lf 1044917583902113814) (lf 2885787659)) (node (lf 15503532199) (lf 9060614244) (lf 15503532199) (lf 15503532199)) (node (lf 118211393151171) (lf 954876378217087054) (lf 118211393151171) (lf 118211393151171)) (node (lf 6241853473) (lf 882808887701962812) (lf 6241853473) (lf 6241853473))) (node (node (lf 14027202705) (lf 3490125) (lf 8560145022098342395936) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 9371927861033094037534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 1117012562409291866) (lf 52232238784527) (lf 52232238784527)) (node (lf 109412288176133264657432618) (lf 693631312187310092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563942553) (lf 3473789) (lf 7674737344151785357360) (lf 14563942553)) (node (lf 99517816152213) (lf 837765195719196718) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 137998239498254) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 8191075022739054264334) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3227907) (lf 7010456384819777716246) (lf 1204359)) (node (lf 7010483411371519295630) (lf 1117004866700378188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866527) (lf 9371909862027747311674) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 846766896543399972) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3522861) (lf 7674638252865355120666) (lf 81000834017446539126980612)) (node (lf 7046897705) (lf 138547525812336) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1144027563506401358) (lf 5973352521) (lf 5973352521)) (node (lf 59930430971941) (lf 1022425979815510078) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 8560289137286418513952) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 7600869300864496861228) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 1144040757645934694) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 846753699786588172) (lf 1941613) (lf 1941613))) (node (node (lf 14698111115) (lf 981871589245796382) (lf 1044939574134423608) (lf 14698111115)) (node (lf 104465551376534) (lf 9371909855430677545006) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232775721043) (lf 1022435872601735188) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121131061) (lf 7674692289463813898254) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1351813) (lf 3260685) (lf 738672806019235862) (lf 1351813)) (node (lf 87650737709102135901454371) (lf 1144027563976278094) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 927853680135880780) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1022425978204897318) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370723245044522893318) (lf 3227961) (lf 738678303577374752) (lf 81605370723245044522893318)) (node (lf 12550774955) (lf 783713204097630238) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 1144030862041186388) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 1022439174492110918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230218758660702340) (lf 3506533) (lf 855774095328395300) (lf 7822230218758660702340)) (node (lf 62125695672337) (lf 9371864818334892130348) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965261) (lf 1022413881831981068) (lf 7583965261) (lf 7583965261)) (node (lf 8523751535) (lf 6936642382528994508814) (lf 8523751535) (lf 8523751535))) (node (node (lf 846764701211852940) (lf 94567060602924) (lf 8560181067388035842110) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 8043699249423435006004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 1130517865746268182) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 972855591012335630) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598041) (lf 3227927) (lf 7674692293861860409366) (lf 598041)) (node (lf 99517413499043) (lf 1035945571099918422) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699514015) (lf 124806381666352) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5435957263) (lf 3195205) (lf 855771894291824672) (lf 5435957263)) (node (lf 97318390292645) (lf 8486430102297896402974) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1117010363385938006) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487591464) (lf 5903597691702104670220) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1253401) (lf 3375473) (lf 846773490995888176) (lf 1253401)) (node (lf 12148170899) (lf 9150566939844758159404) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1022405085873045518) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 6493947546356924235790) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52231030448159) (lf 963869285229969460) (lf 999906875724759108) (lf 52231030448159)) (node (lf 139100906021045) (lf 9150548929844295155764) (lf 139100906021045) (lf 139100906021045)) (node (lf 136903762043093) (lf 1022431474957811738) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 6936696429023057936404) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548871) (lf 1148555359906676926) (lf 7674692292762348781588) (lf 548871)) (node (lf 105014166282383) (lf 1135009369605242938) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868874) (lf 1130512368859136032) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 10403029131) (lf 3309861) (lf 7010483408616565243930) (lf 10403029131)) (node (lf 15503581351) (lf 126452763590758) (lf 15503581351) (lf 15503581351)) (node (lf 963883583311200390) (lf 9371909873022863589454) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 729169) (lf 936852083230507068) (lf 729169) (lf 729169))) (node (node (lf 1812111379) (lf 3457359) (lf 8560172043696106668064) (lf 1812111379)) (node (lf 34637904994319) (lf 1134993975838277662) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 9372081016405773746266) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941707) (lf 720652909951582220) (lf 1941707) (lf 1941707))) (node (node (lf 32437673615371) (lf 3408255) (lf 8191291214212866113584) (lf 32437673615371)) (node (lf 1098981675319574676) (lf 7600977388355065577518) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 117112149942421) (lf 1022405086275698708) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007251) (lf 7674584203072756809742) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335435) (lf 3416479) (lf 693636812161368086) (lf 1335435)) (node (lf 8191210140627843072142) (lf 1144026463994478597) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551768223) (lf 1035930175722520634) (lf 140200551768223) (lf 140200551768223)) (node (lf 6376087639) (lf 1022425978070679588) (lf 6376087639) (lf 6376087639))) (node (node (lf 13758472331) (lf 3457327) (lf 846761396367982618) (lf 13758472331)) (node (lf 11879653541) (lf 139647037456496) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 8043744303011894837332) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076771388835266596) (lf 1022439173955239998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182836929063844724740) (lf 3391835) (lf 8560081973902582349860) (lf 10182836929063844724740)) (node (lf 96218744414351) (lf 9150395803058917769260) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 1135043453861691504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194605) (lf 855760901188861964) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868939) (lf 1144001175697211422) (lf 882808887232200764) (lf 120409073868939)) (node (lf 1405189058262794264) (lf 1035923578652753966) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 48934106488855) (lf 1022401787874983958) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 7969849201842958352398) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 188423) (lf 3211535) (lf 6936723451720333836310) (lf 188423)) (node (lf 11476983971) (lf 981901276059746388) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 7896161338824648720460) (lf 14161584323) (lf 14161584323)) (node (lf 52232641437727) (lf 1022439172344627238) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 96217938911371) (lf 3359035) (lf 7674584212968361459744) (lf 96217938911371)) (node (lf 11745452171) (lf 810734801861902366) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9371981933915436531796) (lf 14698504331) (lf 14698504331)) (node (lf 1071983720075411622) (lf 124808529150032) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10256524826167014998022) (lf 3457383) (lf 999889283538714660) (lf 10256524826167014998022)) (node (lf 11216124826914660876304) (lf 9150512896649229615148) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912791199888) (lf 1022421578413490188) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449927759) (lf 5903633721598635327502) (lf 7449927759) (lf 7449927759))) (node (node (lf 103364428988556) (lf 1144008872278605868) (lf 8560226103384309628990) (lf 103364428988556)) (node (lf 1548349) (lf 927840485996347444) (lf 1548349) (lf 1548349)) (node (lf 999917878962176198) (lf 1022439171270885398) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8121032793) (lf 5682272796012252938260) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1253511) (lf 3162395) (lf 8560136009401529499670) (lf 1253511)) (node (lf 810740302977712260) (lf 1135024762902249558) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747289283) (lf 112157703045196) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144036915530023070) (lf 1044959919931719728) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 3288604689) (lf 3342661) (lf 1044923081459957792) (lf 3288604689)) (node (lf 97318390243469) (lf 8043735266125826129950) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9371981935014948159574) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080093864) (lf 6051198665889813790732) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5972893719) (lf 3391859) (lf 1044931877552980016) (lf 5972893719)) (node (lf 12550824099) (lf 1116987273641754668) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1130500273023090702) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 7674539167076483022862) (lf 7584161841) (lf 7584161841))) (node (node (lf 34636696870927) (lf 98965107114036) (lf 8560262142076933308496) (lf 34636696870927)) (node (lf 1548469) (lf 1035926877187637300) (lf 1548469) (lf 1548469)) (node (lf 136354006221012) (lf 137999044804634) (lf 136354006221012) (lf 136354006221012)) (node (lf 2056411) (lf 720657310414012436) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286739) (lf 1040505) (lf 8560136008302017871892) (lf 286739)) (node (lf 105014032031895) (lf 927853682350473292) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564831) (lf 9150512904345811009594) (lf 1564831) (lf 1564831)) (node (lf 9224371956382669815962) (lf 124805307924512) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476787339) (lf 3227943) (lf 720660608948895770) (lf 11476787339)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1117005965339426894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986931216839938277408) (lf 1022435875286089788) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 10403094675) (lf 3375445) (lf 7969930276531855818784) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 9371981904228622581790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 136347495825508) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 720652912367501324) (lf 1958091) (lf 1958091))) (node (node (lf 10404368998033136959498) (lf 3539327) (lf 891816085010481208) (lf 10404368998033136959498)) (node (lf 12819259559) (lf 927837187461464110) (lf 12819259559) (lf 12819259559)) (node (lf 134704470204565) (lf 1022413882368851988) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 792711603501269006) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 3211529) (lf 6936696430122569564182) (lf 1597603)) (node (lf 1297054836638023696) (lf 963883578881130574) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685025441) (lf 9150620990736868098106) (lf 12685025441) (lf 12685025441)) (node (lf 6376054863) (lf 1022439172210409508) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046280383705464964) (lf 3260721) (lf 7969849208440028119066) (lf 7527046280383705464964)) (node (lf 1400875) (lf 1144050653854679160) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 8486484175180238897236) (lf 5302214667) (lf 5302214667)) (node (lf 65427989127239) (lf 1022431477776384068) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10182981059645284720644) (lf 3539291) (lf 999889283538419748) (lf 10182981059645284720644)) (node (lf 7010555477762724118670) (lf 9297996777246626889772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 138001326563388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501005) (lf 8191291194421656813580) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684894363) (lf 810742494416699399) (lf 936852082760745020) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 1135002771931398190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103366625961301253300994070) (lf 1022413882503069718) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114389) (lf 7305793436785970806798) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1237127) (lf 3178773) (lf 8191147084731138834454) (lf 1237127)) (node (lf 55528357404707) (lf 1135023663390621780) (lf 55528357404707) (lf 55528357404707)) (node (lf 8338874188302428700867) (lf 954875278705459276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 1022420481317765168) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 792721499105919008) (lf 7600770206283894702214)) (node (lf 1417261) (lf 837756399626174494) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 9298276022413756923988) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273498665) (lf 1044959922079203408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671562903) (lf 3342697) (lf 792724800056721446) (lf 10671562903)) (node (lf 11879686313) (lf 9150539918246993887276) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 1022435872064864268) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 7010438366023221690382) (lf 7449731119) (lf 7449731119))) (node (node (lf 18144022454287) (lf 95666438012974) (lf 999903577189875774) (lf 18144022454287)) (node (lf 68723570810925) (lf 9298086853637220974644) (lf 68723570810925) (lf 68723570810925)) (node (lf 999917328870719638) (lf 1022407285701640218) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238745) (lf 8191029990041315360788) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384581) (lf 3440927) (lf 8191210135125922136086) (lf 1384581)) (node (lf 56628003282983) (lf 119855693824090) (lf 56628003282983) (lf 56628003282983)) (node (lf 116561924366468) (lf 9150621000632472748108) (lf 116561924366468) (lf 116561924366468)) (node (lf 6376103969) (lf 124807723647032) (lf 6376103969) (lf 6376103969))) (node (node (lf 10805715087) (lf 3260743) (lf 846764697050382368) (lf 10805715087)) (node (lf 130304007577741) (lf 8043744273325080887326) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 9298276023513268551766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007725) (lf 7674512144379207122956) (lf 1007725) (lf 1007725))) (node (node (lf 3825475609) (lf 3252619) (lf 8560136023695180660784) (lf 3825475609)) (node (lf 33538930286613) (lf 1116987273641852972) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1022421578547707918) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 6051252710184853962766) (lf 958563) (lf 958563))) (node (node (lf 52228882882575) (lf 1144013269854748677) (lf 999917870841036888) (lf 52228882882575)) (node (lf 2072765) (lf 1035926877858742324) (lf 2072765) (lf 2072765)) (node (lf 136354006204568) (lf 1022407286104293408) (lf 136354006204568) (lf 136354006204568)) (node (lf 114852565098911132447113276) (lf 7674584206371291693076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 1024113) (lf 999880487445692436) (lf 1204357)) (node (lf 122608365592731) (lf 981896878013235276) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 9150539925943575281722) (lf 17114325151) (lf 17114325151)) (node (lf 51133398294605) (lf 1044959918857977888) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 738675007458410522) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 136348502524016) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 9298194954321929224270) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 1022439173821022268) (lf 811043) (lf 811043))) (node (node (lf 12013723795) (lf 3359063) (lf 972865486616985632) (lf 12013723795)) (node (lf 105015240155307) (lf 9298275992726942973982) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945487) (lf 1144050653250650212) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 8191093036038052151308) (lf 2056395) (lf 2056395))) (node (node (lf 14698143899) (lf 954849991347306526) (lf 999902477677985848) (lf 14698143899)) (node (lf 12752142502) (lf 954858786031042606) (lf 12752142502) (lf 12752142502)) (node (lf 9002984002601856041108) (lf 1022421578950361108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1126034062429536434) (lf 8191147080333092323342) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 303109) (lf 3326217) (lf 7969714098252183502870) (lf 303109)) (node (lf 1319065) (lf 113258623959118) (lf 1319065) (lf 1319065)) (node (lf 104466222547104) (lf 1144016568390123578) (lf 104466222547104) (lf 104466222547104)) (node (lf 6375989279) (lf 846767996055027750) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3473717) (lf 8560226083593100328986) (lf 43433863667727)) (node (lf 3959775267) (lf 1144052852877934716) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 1035944469373681748) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283283) (lf 3375461) (lf 7969840206738331500580) (lf 117110136283283)) (node (lf 8781505959783715618958) (lf 8043699245025388494892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465225) (lf 1022401787203895308) (lf 5436465225) (lf 5436465225)) (node (lf 16980484269) (lf 5534689832924518449166) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805747853) (lf 954857687928700972) (lf 8560262131081817030716) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 7600896326860307644468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110882003) (lf 1130506870629826582) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443416757) (lf 8560181040999756775438) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 204817) (lf 3293461) (lf 999881586957025302) (lf 204817)) (node (lf 55528894341157) (lf 981902375437156438) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9371909871923351961676) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 936845486160740400) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187857) (lf 3350935) (lf 792721501521838112) (lf 1187857)) (node (lf 33538124849165) (lf 8043699237328807100446) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 9150566962934502342742) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 124809468690524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118208171532435) (lf 3457387) (lf 855775194840023078) (lf 118208171532435)) (node (lf 3959857203) (lf 963864885774172204) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 17114718415) (lf 675618015605342222) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121431) (lf 918833288956182580) (lf 8560181070686570725444) (lf 34636831121431)) (node (lf 1548475) (lf 9150539922645040398388) (lf 1548475) (lf 1548475)) (node (lf 8120901719) (lf 1022421579353014298) (lf 8120901719) (lf 8120901719)) (node (lf 136905574121688) (lf 693635712649740308) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 756688309946728580) (lf 3211553) (lf 7674737329858134196246) (lf 756688309946728580)) (node (lf 10847144904496058220550) (lf 1144034161046044762) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 1144026463994773580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778321) (lf 15234465848) (lf 778321) (lf 778321))) (node (node (lf 11879456909) (lf 3375437) (lf 7674701306558673305632) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 9371909846634584522782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 119854284439642) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909355) (lf 6936651388628737638412) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 3375485) (lf 7674728336952530599984) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 9372062976718496792620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1022431474152505358) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 7010483402019495477262) (lf 974931) (lf 974931))) (node (node (lf 86441664369572614550765582) (lf 954865384510095418) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 1135006070466281524) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 124805307629600) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105000063164) (lf 7674638249566820237332) (lf 139105000063164) (lf 139105000063164)))))) (node (node (node (node (node (lf 286725) (lf 140204511707358) (lf 81370034929684) (lf 286725)) (node (lf 88521357582479) (lf 1116994971095728186) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432179320012783646) (lf 7600977394952135344186) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 104576584816600607743361050) (lf 1022424878290599968) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1812062219) (lf 3178789) (lf 8560289131788860375062) (lf 1812062219)) (node (lf 11745419427) (lf 136348368306276) (lf 11745419427) (lf 11745419427)) (node (lf 127007486173379) (lf 8043744299713359953998) (lf 127007486173379) (lf 127007486173379)) (node (lf 761937) (lf 1022424880169648188) (lf 761937) (lf 761937))) (node (node (lf 7674638256168252850316) (lf 3359055) (lf 7305793446681575456800) (lf 7674638256168252850316)) (node (lf 1433647) (lf 1035914782559731742) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1135026961187209306) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958125) (lf 693631314603229196) (lf 1958125) (lf 1958125))) (node (node (lf 972865490711134356) (lf 3506557) (lf 8191246178216592326704) (lf 972865490711134356)) (node (lf 103915996881045) (lf 9150422825756193669166) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 1022439170734014478) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 8560009904213916385294) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1335431) (lf 3260675) (lf 7231817313704694988822) (lf 1335431)) (node (lf 8191075032088930599054) (lf 1117004866834595916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 981886980865081402) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 1022420480512458788) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270128132100) (lf 3359023) (lf 792718202986954778) (lf 9887797121270128132100)) (node (lf 11342766245) (lf 139646433361925) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 9298276019115222040654) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1220629) (lf 3211609) (lf 7674638258362913259556) (lf 1220629)) (node (lf 105015240155279) (lf 7822230229749414133804) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 9298276032309361573990) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194661) (lf 936825693676175372) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698373275) (lf 86870344990750) (lf 114355383959608) (lf 14698373275)) (node (lf 1405154423310975000) (lf 981880383795314734) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232775721031) (lf 124804502618132) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 846754801445732366) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1613957) (lf 3293453) (lf 6936714444521079078934) (lf 1613957)) (node (lf 11208532131) (lf 1144027564110495822) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 927853680941187148) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909873183) (lf 1022431475763118118) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 96216999387275) (lf 3277113) (lf 6936714450018637217824) (lf 96216999387275)) (node (lf 11611234443) (lf 9297942726354516951070) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 1035944470044786772) (lf 14698537163) (lf 14698537163)) (node (lf 1071984270166999238) (lf 1044959921408114758) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1237015) (lf 3539301) (lf 882795693092667428) (lf 1237015)) (node (lf 11215841098488869093392) (lf 927836087949836332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 124803965452300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 7674512145478718750734) (lf 7584211023) (lf 7584211023))) (node (node (lf 87971266199692) (lf 1116987274514333740) (lf 7969930293024530235454) (lf 87971266199692)) (node (lf 9224227824150619963546) (lf 9150503893848021368884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 999877188910809102) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598057) (lf 3277079) (lf 7969840199041750106134) (lf 598057)) (node (lf 99517413531813) (lf 117656670568534) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 9298140910026889052236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144036915530088654) (lf 138000521199664) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 2214731789) (lf 3227973) (lf 936836688792453152) (lf 2214731789)) (node (lf 97318390292621) (lf 927828392173748254) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1144031961552814166) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 6493893502061884063756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1677910037) (lf 3408241) (lf 936845484885475376) (lf 1677910037)) (node (lf 1532083) (lf 9298140892434703007788) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 1022407284896333838) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 6936669404126758780942) (lf 7584210993) (lf 7584210993))) (node (node (lf 17044242358287) (lf 981883683739484212) (lf 999907975236386886) (lf 17044242358287)) (node (lf 12685107373) (lf 9371909858729212428340) (lf 12685107373) (lf 12685107373)) (node (lf 119311441764505) (lf 1130517866014703642) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 7010483405318030360596) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 155659) (lf 8523849841) (lf 7969840197942238478356) (lf 155659)) (node (lf 122606352326799) (lf 1135009369739460666) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 9371864826031473524794) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868826) (lf 1022431475360464928) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 11476770955) (lf 3326245) (lf 7231844337501482516506) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 126452897808486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 981897975981359182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 5973352481) (lf 1022431477239513148) (lf 5973352481) (lf 5973352481))) (node (node (lf 5570207763) (lf 3490127) (lf 7674737335355692335136) (lf 5570207763)) (node (lf 61027123601455) (lf 1144001175227236382) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 1117019159478976612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 6936696424625011425292) (lf 1941675) (lf 1941675))) (node (node (lf 50031738740763) (lf 3441023) (lf 999895880608481328) (lf 50031738740763)) (node (lf 1098977826827436180) (lf 918829989012013102) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 1130491477332590612) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007219) (lf 8191093037137563779086) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8191048005539336503318) (lf 1597579)) (node (lf 8191210140077751713934) (lf 1144026464464650316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341489) (lf 1116994970223149114) (lf 12819341489) (lf 12819341489)) (node (lf 6376087631) (lf 1022431475628900388) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552835723) (lf 3506479) (lf 84668569813018) (lf 112711552835723)) (node (lf 15637749925) (lf 1135043454465704056) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 963886875201421396) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455))) (node (node (lf 10182981044251920580612) (lf 3440987) (lf 846766893926121508) (lf 10182981044251920580612)) (node (lf 105015105904783) (lf 9297969755648862617644) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 1144050653250650224) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 8191237151226128269324) (lf 8389501029) (lf 8389501029))) (node (node (lf 8043618172539877081226) (lf 1144001175831429150) (lf 8191237177614407335996) (lf 8043618172539877081226)) (node (lf 11511308765289616048152) (lf 1116988373153382446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 65427317907527) (lf 1022405086409916438) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852564533) (lf 855762000700489742) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 319495) (lf 3244303) (lf 6936768487716607623190) (lf 319495)) (node (lf 12013887651) (lf 116557158842452) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8043735291414593568844) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 1044959919260631078) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113810124955787) (lf 3391803) (lf 738678305993293856) (lf 113810124955787)) (node (lf 12550758563) (lf 9150395795362336374814) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1117009263874408532) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 138002668683344) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3178857) (lf 8560289139485441769508) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 9371873825534146887724) (lf 11879702701) (lf 11879702701)) (node (lf 114912791199888) (lf 1022424876948422668) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449927727) (lf 6493929531958414721038) (lf 7449927727) (lf 7449927727))) (node (node (lf 103364831641740) (lf 1144008872412823596) (lf 972881979291402302) (lf 103364831641740)) (node (lf 33539064504365) (lf 8486430114392524308532) (lf 33539064504365) (lf 33539064504365)) (node (lf 999917878962176150) (lf 1044959918186889238) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121032761) (lf 5903633724897170210836) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1384583) (lf 3244315) (lf 7674701301061115166742) (lf 1384583)) (node (lf 810742502000967812) (lf 1144031962022789206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 1117004865827799116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1144036915261587614) (lf 103360737280056) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 5436088337) (lf 3162439) (lf 7231970441589584003104) (lf 5436088337)) (node (lf 130304007577765) (lf 954849989938020382) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1117010363386036310) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093864) (lf 6493920523659648335884) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 2214797333) (lf 3424627) (lf 7674692308155511570480) (lf 2214797333)) (node (lf 12550824083) (lf 1135001672419672108) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 124804099670030) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 693632414114856974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52228882915343) (lf 1116991672560844852) (lf 999913472794525776) (lf 52228882915343)) (node (lf 16980091061) (lf 98963563511860) (lf 16980091061) (lf 16980091061)) (node (lf 119311374647448) (lf 1022439171539320858) (lf 119311374647448) (lf 119311374647448)) (node (lf 2056379) (lf 8191075026037589147668) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548883) (lf 1040497) (lf 855765299235373076) (lf 548883)) (node (lf 122606218076311) (lf 963882479369502796) (lf 122606218076311) (lf 122606218076311)) (node (lf 2089151) (lf 9298086856935755857978) (lf 2089151) (lf 2089151)) (node (lf 6241869909) (lf 137999447457824) (lf 6241869909) (lf 6241869909))) (node (node (lf 13624270987) (lf 3260711) (lf 8191075029336124031002) (lf 13624270987)) (node (lf 3825541159) (lf 136347495825413) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1135020364117344334) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 103360737542204) (lf 827491) (lf 827491))) (node (node (lf 12013707411) (lf 3424597) (lf 936836689597956128) (lf 12013707411)) (node (lf 91277957880799342247591950) (lf 1116979577060458526) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 138546787516516) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 8191075021639542636556) (lf 1958059) (lf 1958059))) (node (node (lf 10671579283) (lf 810734803405406238) (lf 936852081955274808) (lf 10671579283)) (node (lf 12819259543) (lf 927837188266770478) (lf 12819259543) (lf 12819259543)) (node (lf 1098997070630109380) (lf 124804502323220) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859795) (lf 7010555459613533536270) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7010483406417541988374) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 963883579015348302) (lf 10805829777) (lf 10805829777)) (node (lf 104466222547104) (lf 9298194943326812946490) (lf 104466222547104) (lf 104466222547104)) (node (lf 8523604055) (lf 1044959919126413348) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171471) (lf 3309873) (lf 855768597770256410) (lf 1171471)) (node (lf 3154485291) (lf 1144052852273938437) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 981901274516242516) (lf 6107521091) (lf 6107521091)) (node (lf 65427989127207) (lf 1022435875822960708) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10268876947) (lf 3318163) (lf 7010609514903689986084) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 9371783753541599313964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 999876089399181324) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094669) (lf 810742499986800684) (lf 8191291220809935880252) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 1144009971320356910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 124804636540950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 7674728318260832927758) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1368199) (lf 3195157) (lf 8560081966206000955414) (lf 1368199)) (node (lf 55528894275619) (lf 1144030862041055237) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 1022421580829409328) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 7231916398394055458848) (lf 7600842263877932630150)) (node (lf 33538393350181) (lf 9150422816960100646942) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 9372062998708729348180) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 124809066020952) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118208171548823) (lf 3359083) (lf 8560081975002093977638) (lf 118208171548823)) (node (lf 11879686289) (lf 9298113870836938735660) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 124803965747212) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 7231799294908138962958) (lf 17114718439) (lf 17114718439))) (node (node (lf 34636831121435) (lf 95666572230702) (lf 1044939574134669374) (lf 34636831121435)) (node (lf 1423205656064065580) (lf 9371873829932193398836) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777753) (lf 1022408385213284378) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 5903651739295679725588) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1253521) (lf 3473695) (lf 8560145016600784257046) (lf 1253521)) (node (lf 56628003266595) (lf 119855828041818) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 9371981929517390020684) (lf 1630279) (lf 1630279)) (node (lf 6376071249) (lf 124807857881144) (lf 6376071249) (lf 6376071249))) (node (node (lf 11879456911) (lf 3293511) (lf 8191201133424225517600) (lf 11879456911)) (node (lf 103915460010125) (lf 963857188387471390) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9372062999808240975958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893003) (lf 8191020978444014092300) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 3449251) (lf 855780692398161968) (lf 5972959257)) (node (lf 31339638464533) (lf 1135001672419770412) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 1022424877082640398) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 52231030431767) (lf 1144013270325116980) (lf 1044953867785830488) (lf 52231030431767)) (node (lf 12685058221) (lf 9150620987438333214772) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1022408385615937568) (lf 1794139) (lf 1794139)) (node (lf 139105000128748) (lf 738671708923527188) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1335429) (lf 991345) (lf 5903651740395191353366) (lf 1335429)) (node (lf 105014031999119) (lf 112159112331340) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 9371900854828492554298) (lf 12819325103) (lf 12819325103)) (node (lf 68725718605909) (lf 1022408385884373028) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1155085) (lf 3391789) (lf 8191093043734633545754) (lf 1155085)) (node (lf 7046766629) (lf 138546787516421) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 9371981930616901648462) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 1044938474623098940) (lf 1892579) (lf 1892579))) (node (node (lf 14161207443) (lf 3408215) (lf 8191327234213792120864) (lf 14161207443)) (node (lf 97318524510351) (lf 9372080983420424912926) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1144052852273938532) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 7231916387398939181068) (lf 2056363) (lf 2056363))) (node (node (lf 12550627475) (lf 963857190602063902) (lf 1044938474622779448) (lf 12550627475)) (node (lf 12752142486) (lf 9298113871936450363438) (lf 12752142486) (lf 12752142486)) (node (lf 1098995421161226388) (lf 1022424877485293588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3178765) (lf 720658409925640214) (lf 565253)) (node (lf 1319057) (lf 1035941172919189582) (lf 1319057) (lf 1319057)) (node (lf 12752126112) (lf 9298276008120105762874) (lf 12752126112) (lf 12752126112)) (node (lf 8523603999) (lf 1022420480646676518) (lf 8523603999) (lf 8523603999))) (node (node (lf 81604190059559036492267526) (lf 3522869) (lf 999883785980575770) (lf 81604190059559036492267526)) (node (lf 3959775243) (lf 774706004037566494) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 116555749556308) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563297027211302) (lf 1022431477910601798) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147957909) (lf 3391845) (lf 846766896073637924) (lf 12147957909)) (node (lf 8781505959233624260750) (lf 918828889500385324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1022405085738827788) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 5682263785514463297550) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684894357) (lf 963864887183458348) (lf 999902477678247996) (lf 12684894357)) (node (lf 105016045559963) (lf 7822257255745224917044) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748119) (lf 1022424877619511318) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 936826793993306126) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335889) (lf 3326229) (lf 7010609507207108591638) (lf 335889)) (node (lf 88253503491431971867082756) (lf 117656670470230) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 981896875664425036) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579599) (lf 1022431476434206768) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1140973581) (lf 3547567) (lf 8191147090228696973344) (lf 1140973581)) (node (lf 90673421238059478307651620) (lf 918821192918990878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 9371927891819419615318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 138003608223836) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642899) (lf 3506539) (lf 8560181054193896308774) (lf 14429642899)) (node (lf 1482931) (lf 9371909854331165917228) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 1022398488803180558) (lf 6107586579) (lf 6107586579)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165847) (lf 927840488345157684) (lf 936856480807256132) (lf 52229017165847)) (node (lf 16980091067) (lf 9298113875234985246772) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 1130507970409906202) (lf 5973401625) (lf 5973401625)) (node (lf 16712007896) (lf 6051252713483388846100) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1138699) (lf 3244321) (lf 936831192039817238) (lf 1138699)) (node (lf 10847144907794660253702) (lf 1144034161180262490) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 9298276018015710412876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376005665) (lf 124809468690488) (lf 6376005665) (lf 6376005665))) (node (node (lf 14026940557) (lf 3391821) (lf 7969849211738563002400) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 981871586896986142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1135026961187111002) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 7231799293808627335180) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3391869) (lf 882802290162434096) (lf 14563877015)) (node (lf 93091568025196665124454420) (lf 9372080991117006307372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 936826796073680910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7231844330904412749838) (lf 974899) (lf 974899))) (node (node (lf 86441664369572064459407374) (lf 963872583764852794) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 1144013269855240244) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909840411) (lf 846764697520144416) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054703804) (lf 792714904452071444) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 90119) (lf 140204511707326) (lf 7231970434992514236436) (lf 90119)) (node (lf 105014166282391) (lf 1116994971229945914) (lf 105014166282391) (lf 105014166282391)) (node (lf 1432213954964602910) (lf 918836586081779770) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 104576584825607806998102042) (lf 1130511269347491872) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 5033385995) (lf 3195173) (lf 6493974574551758274586) (lf 5033385995)) (node (lf 127005338427555) (lf 138546787418117) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 963883576666538062) (lf 127008023044291) (lf 127008023044291)) (node (lf 6241787937) (lf 891816086956720188) (lf 6241787937) (lf 6241787937))) (node (node (lf 1204243) (lf 3408207) (lf 7674728328156437577760) (lf 1204243)) (node (lf 34637904994343) (lf 86868935606302) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 1144034160576168026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941731) (lf 8191048000041778364428) (lf 1941731) (lf 1941731))) (node (node (lf 1269787) (lf 3359103) (lf 8560181059691454447664) (lf 1269787)) (node (lf 846776247694688404) (lf 9297996778346138517550) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307530437) (lf 1044959917650018318) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 6493992582353198022670) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1597575) (lf 3293443) (lf 7674539171474529533974) (lf 1597575)) (node (lf 8191210140627843104918) (lf 1135019265209892940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 68725718556749) (lf 1022421580024102948) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887797121270329483268) (lf 3408175) (lf 8191147086930162090010) (lf 9887797121270329483268)) (node (lf 11879653543) (lf 139646903238768) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 9372062995410194464846) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 1130517868430622782) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 46732801122323) (lf 3227993) (lf 792723700545093668) (lf 46732801122323)) (node (lf 131404458762415) (lf 8043591158634331406380) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 9372063008604333998182) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389533805) (lf 999876089398886412) (lf 8389533805) (lf 8389533805))) (node (node (lf 120409073901723) (lf 86870479208478) (lf 122052099670072) (lf 120409073901723)) (node (lf 1405189058262892584) (lf 9298140893534214635566) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 65427317923927) (lf 1022439171136667668) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566549) (lf 8191201123528620867598) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1105927) (lf 3326221) (lf 738672808435154966) (lf 1105927)) (node (lf 11476967587) (lf 963886877416013908) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9150512914241415659596) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 1022435873809694758) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 96217938927759) (lf 3309881) (lf 7010501426313609642016) (lf 96217938927759)) (node (lf 11745452195) (lf 9371729702649489375262) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 9150621005030519259220) (lf 13893197963) (lf 13893197963)) (node (lf 1071984270166999206) (lf 1022435876628267088) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 47830836387863) (lf 3408231) (lf 936838888621211684) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 8486430109994477797420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858316945) (lf 846753702403866636) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584210991) (lf 8191020979543525720078) (lf 7584210991) (lf 7584210991))) (node (node (lf 103364831690900) (lf 1135001672419213317) (lf 936853182272372798) (lf 103364831690900)) (node (lf 9224218816401005428890) (lf 9298077846437966217268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118211661586583) (lf 124804636835862) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1044913185855602702) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605869320014184452) (lf 3293463) (lf 846759199492243478) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 117656804786262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 9371927886321861476428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1004422578034032798) (lf 1022439173015715888) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288473613) (lf 3260741) (lf 87967104696352) (lf 3288473613)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1035945569556414550) (lf 112713566560397) (lf 112713566560397)) (node (lf 16644907238) (lf 7674485122781442850828) (lf 16644907238) (lf 16644907238))) (node (node (lf 2214797335) (lf 3482023) (lf 96763197718576) (lf 2214797335)) (node (lf 1466531) (lf 1035922479141126188) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 1022408384407977998) (lf 14698602707) (lf 14698602707)) (node (lf 7584194609) (lf 7010456380421731205134) (lf 7584194609) (lf 7584194609))) (node (node (lf 34636696870935) (lf 98963563118597) (lf 972891874896052304) (lf 34636696870935)) (node (lf 16980091067) (lf 981883682330198068) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043033) (lf 1022435873004388378) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072827) (lf 7305631310497920057364) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 286731) (lf 1040509) (lf 846758099980615700) (lf 286731)) (node (lf 122608365609119) (lf 1144016568860000314) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 927843784531230778) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331803290) (lf 1130517866417356832) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 13624254603) (lf 3162407) (lf 7674566195271317061658) (lf 13624254603)) (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9298140911126400680014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 729121) (lf 1130517868296405052) (lf 729121) (lf 729121))) (node (node (lf 1812127763) (lf 3178833) (lf 891800693324169248) (lf 1812127763)) (node (lf 34637770711055) (lf 1035914783230836766) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1135033558256894052) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958115) (lf 7231844329804901122060) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707987) (lf 3473791) (lf 1044931877553274928) (lf 50031738707987)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 1022407285298987028) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 7305658328797149446158) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6493974572352735019030) (lf 1335443)) (node (lf 1318945) (lf 1144026463994478599) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 1144016568390025274) (lf 12819341473) (lf 12819341473)) (node (lf 8523604059) (lf 1022435873675477028) (lf 8523604059) (lf 8523604059))) (node (node (lf 13758505101) (lf 3211569) (lf 8191201130125690634266) (lf 13758505101)) (node (lf 15637815465) (lf 1135043454599921784) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 9298122900026426048596) (lf 5302214723) (lf 5302214723)) (node (lf 65428391796839) (lf 1044959920871243838) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 83418980840614172431630340) (lf 3473755) (lf 936838887815708708) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 1144052852273938544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693645) (lf 8560172032700990390284) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805797013) (lf 810742494416699397) (lf 8560172059089269456956) (lf 10805797013)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1022407285433204758) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 8191210130727875624974) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 581639) (lf 3260687) (lf 7674638250666331865110) (lf 581639)) (node (lf 8338730055520019054755) (lf 116557158940756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 954875277900152908) (lf 14161600707) (lf 14161600707)) (node (lf 69825364353055) (lf 124806381371440) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113811198828687) (lf 3440955) (lf 8191093047033168429088) (lf 113811198828687)) (node (lf 12550758539) (lf 9297969747952281223198) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 1135023662652325972) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 1022439175163199568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777027746147745798) (lf 3211625) (lf 792724797640802342) (lf 10256777027746147745798)) (node (lf 11879702697) (lf 8043735273822407524396) (lf 11879702697) (lf 11879702697)) (node (lf 14027440272) (lf 1022425976460066828) (lf 14027440272) (lf 14027440272)) (node (lf 8523735119) (lf 675618013189423118) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 810743599498428462) (lf 8191327250706466537534) (lf 1302559)) (node (lf 68723570860085) (lf 927840486801653812) (lf 68723570860085) (lf 68723570860085)) (node (lf 972895731106496662) (lf 1022405086678351898) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8120901689) (lf 675621311724306452) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1187973) (lf 3277083) (lf 7969849206241004863510) (lf 1187973)) (node (lf 810742502202318980) (lf 1144031962157006934) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112163408068740) (lf 1135019264605716556) (lf 112163408068740) (lf 112163408068740)) (node (lf 6376104025) (lf 124807186710584) (lf 6376104025) (lf 6376104025))) (node (node (lf 5436219409) (lf 3211591) (lf 7674692299359418548256) (lf 5436219409)) (node (lf 103915728511117) (lf 9298113863140357341214) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1135024762163953750) (lf 130305886822541) (lf 130305886822541)) (node (lf 16644907176) (lf 6936642381429482881036) (lf 16644907176) (lf 16644907176))) (node (node (lf 3825410069) (lf 3473779) (lf 846773493143404592) (lf 3825410069)) (node (lf 1482805) (lf 1144008871808630828) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 846754801915494414) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 8191048001141289992206) (lf 7583965233) (lf 7583965233))) (node (node (lf 52231030431771) (lf 1135006070465789957) (lf 1044949469739319376) (lf 52231030431771)) (node (lf 1548461) (lf 1116991671688265780) (lf 1548461) (lf 1548461)) (node (lf 1117012018962530456) (lf 1130525562596212762) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599345) (lf 936830092528189460) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 963882479503720524) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 9371873833230728282170) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1022439171941974048) (lf 6241869901) (lf 6241869901))) (node (node (lf 11476885643) (lf 3309863) (lf 8560009910810986151962) (lf 11476885643)) (node (lf 7046766631) (lf 136348368306288) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1144027563506303054) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 124807186972732) (lf 843875) (lf 843875))) (node (node (lf 14161191059) (lf 3473749) (lf 8191291205416773091360) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 1134993975838375966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 139646433362020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 8560009903114404757516) (lf 1859787) (lf 1859787))) (node (node (lf 10671579275) (lf 927828393583034398) (lf 972880879511109688) (lf 10671579275)) (node (lf 12013854871) (lf 9371873826633658515502) (lf 12013854871) (lf 12013854871)) (node (lf 972894631594852500) (lf 846758100450377748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 7674638246268285353998) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 3260681) (lf 7231844335302459260950) (lf 106501)) (node (lf 1319071) (lf 981897977390645326) (lf 1319071) (lf 1319071)) (node (lf 12752224432) (lf 1116994970223247418) (lf 12752224432) (lf 12752224432)) (node (lf 6376054815) (lf 1022413883576811558) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3375413) (lf 8191210137324945391642) (lf 25840603766799)) (node (lf 3959791659) (lf 1144052852743716988) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 9150566961834990714964) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 124807723843652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925139) (lf 3473761) (lf 7231970443788607258660) (lf 12147925139)) (node (lf 8781442908838841073806) (lf 7600977387255553949740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465229) (lf 1022398488668962828) (lf 5436465229) (lf 5436465229)) (node (lf 7315497005) (lf 1044912086343974924) (lf 7315497005) (lf 7315497005))) (node (node (lf 12684845205) (lf 837764092583575557) (lf 8560226102284798001212) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 9298276001523035996206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215052822) (lf 846759199962005526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549845) (lf 8191237152325639897102) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1630343) (lf 3227925) (lf 846759197344727062) (lf 1630343)) (node (lf 55528357437477) (lf 1144030862511161428) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505150531) (lf 9298113888429124780108) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 1022424879364341808) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 7600842271574581174406) (lf 3244349) (lf 7305703374689027883040) (lf 7600842271574581174406)) (node (lf 26941055082509) (lf 9297996769550045495326) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 9372081013107238862932) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243913) (lf 1022439175700070488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429659287) (lf 3391851) (lf 846767993437749286) (lf 14429659287)) (node (lf 797232803100295312) (lf 9371900847131911159852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 137998105280524) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 7305586271203111387150) (lf 16040911055) (lf 16040911055))) (node (node (lf 52229017165851) (lf 1135002772535476270) (lf 7674737355146901635140) (lf 52229017165851)) (node (lf 12685107381) (lf 8043735278220454035508) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 1022413882771505178) (lf 5973401685) (lf 5973401685)) (node (lf 16712106216) (lf 6493947549655459119124) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1384593) (lf 3490079) (lf 7674728322658879438870) (lf 1384593)) (node (lf 10846892702916925472774) (lf 1135026961791287386) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 1117004865827897420) (lf 56630687948871) (lf 56630687948871)) (node (lf 778329) (lf 124808529051704) (lf 778329) (lf 778329))) (node (node (lf 14026940559) (lf 3342663) (lf 7231979448788838760480) (lf 14026940559)) (node (lf 130304812884133) (lf 963857189192777758) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 9372081014206750490710) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 892971) (lf 5903633720499123699724) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 3187075) (lf 8560145030894435418160) (lf 5973155865)) (node (lf 33538661720085) (lf 1144008871808729132) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 1022425976594284558) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 720654009463209998) (lf 958515) (lf 958515))) (node (node (lf 52231030431759) (lf 1144013269854748679) (lf 1044957166320730204) (lf 52231030431759)) (node (lf 16980091061) (lf 9298194940028278063156) (lf 16980091061) (lf 16980091061)) (node (lf 52233044189267) (lf 1022413883174158368) (lf 52233044189267) (lf 52233044189267)) (node (lf 1139548161054703804) (lf 8191093040436098662420) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 6493947550754970746902) (lf 1597573)) (node (lf 122606218043535) (lf 1035940073541779532) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 68725718605901) (lf 1022413883442593828) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887652990688889487364) (lf 3440941) (lf 792718200571035674) (lf 9887652990688889487364)) (node (lf 3825606697) (lf 138547391594608) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1117005965339525198) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 1044959920737026108) (lf 1859779) (lf 1859779))) (node (node (lf 12013756563) (lf 3424599) (lf 999887084515459104) (lf 12013756563)) (node (lf 105015240155303) (lf 783720899873718316) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 1117019159479058534) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 7674638245168773726220) (lf 1663147) (lf 1663147))) (node (node (lf 14698111123) (lf 963857190736281630) (lf 972881979022753848) (lf 14698111123)) (node (lf 11946737814) (lf 9371900848231422787630) (lf 11946737814) (lf 11946737814)) (node (lf 1098997070629994644) (lf 1022425976996937748) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121131109) (lf 846754799298215950) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1155205) (lf 3195149) (lf 8191075027137100775446) (lf 1155205)) (node (lf 1335331) (lf 113258624057422) (lf 1335331) (lf 1335331)) (node (lf 12617908384) (lf 9372062984415078187066) (lf 12617908384) (lf 12617908384)) (node (lf 52232909938767) (lf 1022421580158320678) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81605370651179753903570950) (lf 3178809) (lf 1044919782925369370) (lf 81605370651179753903570950)) (node (lf 11745468587) (lf 9150359766565317345310) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1117009263874310228) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777095) (lf 1022435875957178438) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295441557) (lf 3424613) (lf 8191201135623248773156) (lf 14295441557)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 1022407284762116108) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 5903624714399380570126) (lf 1957999) (lf 1957999))) (node (node (lf 12684894349) (lf 94565516541957) (lf 891817185998585918) (lf 12684894349)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881991) (lf 1022425977131155478) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 8191291195521168441358) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598033) (lf 3162391) (lf 7231970436092025864214) (lf 598033)) (node (lf 88255274378863047984037892) (lf 117656804687958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 8486484170782192386124) (lf 55531042086981) (lf 55531042086981)) (node (lf 122609976598687) (lf 936845487771353136) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 2214731791) (lf 3359043) (lf 8560081971703559094304) (lf 2214731791)) (node (lf 90673421238059478307651596) (lf 9298077834343338311710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1035945568885309526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 127558583386204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14429708439) (lf 3539307) (lf 936839988132839462) (lf 14429708439)) (node (lf 12550840499) (lf 981879283478380588) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1022399588314824718) (lf 14430150867) (lf 14430150867)) (node (lf 16040714415) (lf 8559964868217642598414) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121423) (lf 954862085975212084) (lf 8191291225207982391364) (lf 34636831121423)) (node (lf 103916399665325) (lf 9371900851529957670964) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120901717) (lf 1022424877887946778) (lf 8120901717) (lf 8120901717)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1006739467) (lf 3277089) (lf 8560226081394077073430) (lf 1006739467)) (node (lf 11342766243) (lf 126452763508836) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848774) (lf 9372062994310682837068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 778273) (lf 127558583386168) (lf 778273) (lf 778273))) (node (node (lf 11879587985) (lf 3440973) (lf 855771896305139744) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 981871587702292510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 1035947768579670106) (lf 52232238784583) (lf 52232238784583)) (node (lf 811051) (lf 7674521151578461880332) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3416479) (lf 8191237171017337569328) (lf 10805780629)) (node (lf 103915996995749) (lf 9150395804158429397038) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762089264516544363790356) (lf 1022435872199081998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811091) (lf 7674566188674247294990) (lf 811091) (lf 811091))) (node (node (lf 88521357615255) (lf 102261292744709) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 9298276004821570879540) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 1022420480244023328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 8191147083631627206676) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155655) (lf 140204511576254) (lf 7305757411287486660628) (lf 155655)) (node (lf 122606352326807) (lf 1135009369000722437) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564859) (lf 9150503897146556252218) (lf 1564859) (lf 1564859)) (node (lf 122610245066907) (lf 1022425977802244128) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9597722763) (lf 3260709) (lf 6936696432321592819738) (lf 9597722763)) (node (lf 15503515811) (lf 138547391594596) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 963883577471844430) (lf 127008023109831) (lf 127008023109831)) (node (lf 761889) (lf 1022425979681292348) (lf 761889) (lf 761889))) (node (node (lf 1543675923) (lf 3440975) (lf 882793494069411872) (lf 1543675923)) (node (lf 26941189316623) (lf 1116979577060360222) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 9298276025712291807322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056429) (lf 6493974566855176880140) (lf 2056429) (lf 2056429))) (node (node (lf 32437673615379) (lf 3383707) (lf 936845485690978352) (lf 32437673615379)) (node (lf 1098981675319574692) (lf 9371783754641110941742) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311307530389) (lf 1022399588717477908) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007267) (lf 6936714440123032567822) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204363) (lf 3326211) (lf 7969687076654419230742) (lf 1204363)) (node (lf 8191210140627843104910) (lf 1135019265344110668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1022424878559035428) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 3440943) (lf 8560081968405024210970) (lf 11610988683)) (node (lf 15637749927) (lf 139646433361927) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280612) (lf 1022435875420307518) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 46732801155093) (lf 3359067) (lf 8191147092427720228900) (lf 46732801155093)) (node (lf 131403519221903) (lf 810742498443296812) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 9372081023002843512934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 8191201122429109239820) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073868947) (lf 1134993976442454046) (lf 7969876248729490063420) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 9371927869829187059758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232775720983) (lf 1044959918052671508) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 7674701296663068655630) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 122887) (lf 3162383) (lf 8191093041535610290198) (lf 122887)) (node (lf 12013838499) (lf 963886877550231636) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9371873843126332932172) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 124805710577702) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113811198713999) (lf 3326265) (lf 7231862355198526914592) (lf 113811198713999)) (node (lf 12550791339) (lf 810734801056595998) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 9298194957620464107604) (lf 14698504387) (lf 14698504387)) (node (lf 1044962122311188646) (lf 1130522267685158992) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 47830836371475) (lf 3424615) (lf 8191291207615796346916) (lf 47830836371475)) (node (lf 11216124826914795094032) (lf 927836088755142700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027440332) (lf 1022420478901846028) (lf 14027440332) (lf 14027440332)) (node (lf 8523735143) (lf 5682272792713718054926) (lf 8523735143) (lf 8523735143))) (node (node (lf 103364831690892) (lf 1135001673023848492) (lf 8191291221909447508030) (lf 103364831690892)) (node (lf 9224227823600260169882) (lf 9371864822732938641460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976533143) (lf 137998776369174) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295481) (lf 8560289127390813863950) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1187975) (lf 3326231) (lf 8191201127926667378710) (lf 1187975)) (node (lf 774711505958748292) (lf 1135024762768031830) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943860034904068) (lf 1035940071327170636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915530088606) (lf 1130525564072607792) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5435957261) (lf 3293509) (lf 999887084515164192) (lf 5435957261)) (node (lf 103915728511141) (lf 9371873817837565493278) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 9150621006130030886998) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249640) (lf 5903624713299868942348) (lf 15638249640) (lf 15638249640))) (node (node (lf 3825410071) (lf 3359091) (lf 999895880608186416) (lf 3825410071)) (node (lf 1466515) (lf 94565517000748) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 7584161873) (lf 7231817309306648477710) (lf 7584161873) (lf 7584161873))) (node (node (lf 52228882915351) (lf 98964972896308) (lf 8191327260602071187536) (lf 52228882915351)) (node (lf 12685058221) (lf 9150566944242804670516) (lf 12685058221) (lf 12685058221)) (node (lf 136903762026649) (lf 124804905271322) (lf 136903762026649) (lf 136903762026649)) (node (lf 2089211) (lf 7674566191972782178324) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548875) (lf 8523817073) (lf 8191201126827155750932) (lf 548875)) (node (lf 87421577519247) (lf 1144016568994218042) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564847) (lf 927843785336537146) (lf 1564847) (lf 1564847)) (node (lf 1126020317460381850) (lf 1022435873407041568) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 10403045515) (lf 3211559) (lf 7969714100451206758426) (lf 10403045515)) (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442438) (lf 9371927887421373104206) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 663585) (lf 972880880249536572) (lf 663585) (lf 663585))) (node (node (lf 10134659219) (lf 3244369) (lf 8560181050895361425440) (lf 10134659219)) (node (lf 61027123585063) (lf 9298194927933650157598) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 1144040757645852772) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 7674566187574735667212) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707979) (lf 3506559) (lf 8560289146082511536176) (lf 50031738707979)) (node (lf 1098981675319459988) (lf 8043708253324154880046) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704738771093) (lf 1022408384810631188) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056403) (lf 747675609643401230) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 3178761) (lf 720658407509721110) (lf 1597587)) (node (lf 2214846489) (lf 1144026464598868044) (lf 2214846489) (lf 2214846489)) (node (lf 12819243169) (lf 1035930176393625658) (lf 12819243169) (lf 12819243169)) (node (lf 6376087583) (lf 124805576359972) (lf 6376087583) (lf 6376087583))) (node (node (lf 13758734477) (lf 3244337) (lf 7674701303260138422298) (lf 13758734477)) (node (lf 1044931881915957412) (lf 1144050653720461432) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107553867) (lf 981901273710936148) (lf 6107553867) (lf 6107553867)) (node (lf 61029942616103) (lf 1022425980218163268) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981059645083369476) (lf 3490139) (lf 90166127951908) (lf 10182981059645083369476)) (node (lf 131404458745999) (lf 837764095402262572) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693613) (lf 936825694481678348) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797005) (lf 810742499852582956) (lf 7969930291925018607676) (lf 10805797005)) (node (lf 34638710399003) (lf 1116988373153480750) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 8560145012202737745934) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1171591) (lf 3293455) (lf 792716003963699222) (lf 1171591)) (node (lf 1351717) (lf 1117009264746889300) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 846773493613166640) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 6420178585566483398790) (lf 3473723) (lf 747685505248051232) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 9371756724247253647390) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688525) (lf 1144030862041284692) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500755045) (lf 1130525566220091472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777031044749778950) (lf 3309929) (lf 6936768496512700645414) (lf 10256777031044749778950)) (node (lf 11879702673) (lf 954857685714108460) (lf 11879702673) (lf 11879702673)) (node (lf 14027423888) (lf 1022431474018287628) (lf 14027423888) (lf 14027423888)) (node (lf 8523735087) (lf 6936651389728249266190) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022454295) (lf 918829990421299246) (lf 8560262132181328658494) (lf 18144022454295)) (node (lf 68723570860077) (lf 9150512901047276126260) (lf 68723570860077) (lf 68723570860077)) (node (lf 999917878962077846) (lf 1130491477735243802) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 66527500640313) (lf 6936651393026784149524) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253509) (lf 3408159) (lf 855766398747000854) (lf 1253509)) (node (lf 1368103) (lf 1035947770123173978) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 1035940071998275660) (lf 116561454579844) (lf 116561454579844)) (node (lf 778333) (lf 124807320944696) (lf 778333) (lf 778333))) (node (node (lf 9731956877) (lf 3227975) (lf 7969840204539308245024) (lf 9731956877)) (node (lf 130304812916909) (lf 9371900839435329765406) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 1144031961552912470) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893027) (lf 7231790286609372577804) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3506547) (lf 8191201142220318539824) (lf 5972893717)) (node (lf 33538930286629) (lf 1035922479812231212) (lf 33538930286629) (lf 33538930286629)) (node (lf 8043744303020015894674) (lf 1022420479036063758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225344864161882050265136) (lf 8559982882616152113166) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 34636696838159) (lf 1135006071070359604) (lf 8560289163674697580624) (lf 34636696838159)) (node (lf 16980091053) (lf 1144013269855141940) (lf 16980091053) (lf 16980091053)) (node (lf 136354006220952) (lf 1044959918455324698) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389369917) (lf 6936714443421567451156) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1138821) (lf 1024121) (lf 8191291198819703324692) (lf 1138821)) (node (lf 122606218076303) (lf 981896877879017548) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 954865383100809274) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1130525562998865952) (lf 8389369947) (lf 8389369947))) (node (node (lf 13624369291) (lf 3326247) (lf 6936714446720102334490) (lf 13624369291)) (node (lf 3288670245) (lf 136347495825415) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1035941171509903438) (lf 5973286983) (lf 5973286983)) (node (lf 811075) (lf 999902478013808700) (lf 811075) (lf 811075))) (node (node (lf 10403111059) (lf 3490133) (lf 8560226086891635212320) (lf 10403111059)) (node (lf 91277957943849737030778894) (lf 1144001175227334686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 1135043453861691492) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755))) (node (node (lf 12550660251) (lf 927828393717252126) (lf 103360267518008) (lf 12550660251)) (node (lf 12819161239) (lf 8043735274921919152174) (lf 12819161239) (lf 12819161239)) (node (lf 1098997070630109332) (lf 1022420479438716948) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1728691) (lf 792711605917188110) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3293449) (lf 7674566193072293806102) (lf 172037)) (node (lf 10805829785) (lf 981897977524863054) (lf 10805829785) (lf 10805829785)) (node (lf 12752224416) (lf 1135009369001164858) (lf 12752224416) (lf 12752224416)) (node (lf 8523604047) (lf 124805710282790) (lf 8523604047) (lf 8523604047))) (node (node (lf 25840603750411) (lf 3424565) (lf 936833391063072794) (lf 25840603750411)) (node (lf 3959808043) (lf 1144052852273938439) (lf 3959808043) (lf 3959808043)) (node (lf 99739700883462732043010058) (lf 9298140914424935563348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798918) (lf 1022439174357893188) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14295408787) (lf 3514795) (lf 7674692301558441803812) (lf 14295408787)) (node (lf 8781505959783715651726) (lf 7822338316140471222316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1022399588180606988) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 8560289126291302236172) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684845197) (lf 918828890909671468) (lf 972880879779774524) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038389123694614) (lf 1022420479572934678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 891790797719519246) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 139271) (lf 3277077) (lf 82469546557462) (lf 139271)) (node (lf 55528894308389) (lf 1144030862041055239) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 9371900864724097204300) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245034143) (lf 1022425978875985968) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 7600842271574514024582) (lf 3309887) (lf 7674638256163890004000) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 7600977379558972555294) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 981902374027870294) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546515) (lf 3441003) (lf 1044926379994841126) (lf 10671546515)) (node (lf 1466419) (lf 963864884968865836) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1022439170599796748) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 7674521152677973508110) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022421519) (lf 1144009971924451374) (lf 8191246189211708604484) (lf 18144022421519)) (node (lf 12685107373) (lf 954862083760619572) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 846761398985261082) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712106200) (lf 6936669407425293664276) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 1384601) (lf 3178785) (lf 882787996511272982) (lf 1384601)) (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1135019264605814860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376071201) (lf 124809065988152) (lf 6376071201) (lf 6376071201))) (node (node (lf 10805715085) (lf 3162443) (lf 7305766425083811184672) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 9298122870339612098590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1035947767908565082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909387) (lf 6493929530858903093260) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3219847) (lf 7305793455477668479024) (lf 10268893333)) (node (lf 64324987297813) (lf 9298276000423524368428) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 936826794463068174) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 6936696425724523053070) (lf 974947) (lf 974947))) (node (node (lf 86441664369572614550798350) (lf 918836587491065914) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 1116991671688364084) (lf 16980091053) (lf 16980091053)) (node (lf 52233044189211) (lf 1130500274231050272) (lf 52233044189211) (lf 52233044189211)) (node (lf 139105000128700) (lf 6936768486617095995412) (lf 139105000128700) (lf 139105000128700))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 6936669408524805292054) (lf 1138823)) (node (lf 122608365592719) (lf 112159112429644) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 963872582355566650) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 124805576065060) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3457325) (lf 7010555466210603302938) (lf 9887797105876965343236)) (node (lf 7046832169) (lf 138546787516423) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1135020364117442638) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747))) (node (node (lf 14161240211) (lf 3473751) (lf 1044923081460252704) (lf 14161240211)) (node (lf 97318524477583) (lf 7527082324569524437036) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1135033558256975974) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023323630321834) (lf 792710506405560332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550627467) (lf 981871589111578654) (lf 104459779162168) (lf 12550627467)) (node (lf 12752044182) (lf 8043744282121173909550) (lf 12752044182) (lf 12752044182)) (node (lf 1761367) (lf 1022431474555158548) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 999877188910514190) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1220741) (lf 3244301) (lf 8560009908611962896406) (lf 1220741)) (node (lf 2617548835) (lf 1135020364721520718) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 9372080998813587701818) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 1022424878693253158) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370723237347941498886) (lf 3211577) (lf 6493992592248802672672) (lf 81605370723237347941498886)) (node (lf 11611234467) (lf 9297933719155262193694) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1135023662652227668) (lf 13758980235) (lf 13758980235)) (node (lf 131407277777063) (lf 124807858061382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295670933) (lf 3457381) (lf 7674701308757696561188) (lf 14295670933)) (node (lf 62125695688749) (lf 9298077842039919706156) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465169) (lf 1022408384273760268) (lf 5436465169) (lf 5436465169)) (node (lf 7584211047) (lf 6493920524759159963662) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684796045) (lf 94566926385196) (lf 8191246185913173721150) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 9371783757939645825076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 8560226076996030562318) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335897) (lf 3211543) (lf 7305757412386998288406) (lf 335897)) (node (lf 88255274414891845003001860) (lf 1035945570965700694) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 981896876469731404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699579551) (lf 1022435874480783408) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 3288473615) (lf 3178821) (lf 846764694902865952) (lf 3288473615)) (node (lf 90673421238057828838834188) (lf 9371864810638310735902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 117655261184086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751456828358694338600) (lf 1044959923018727518) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 999890383050342438) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 981879284283686956) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1022401787338113038) (lf 14698586323) (lf 14698586323)) (node (lf 7584211049) (lf 5903651735997144842254) (lf 7584211049) (lf 7584211049))) (node (node (lf 52229017165839) (lf 954862086109429812) (lf 8560226106682844512324) (lf 52229017165839)) (node (lf 12685107381) (lf 963869283820683316) (lf 12685107381) (lf 12685107381)) (node (lf 103972048106303450790821912) (lf 1022425977399590938) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040507) (lf 720657307998093332) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1812045835) (lf 3359011) (lf 999881586957320214) (lf 1812045835)) (node (lf 11745435815) (lf 126452897726564) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 9372081008709192351820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 761945) (lf 855787289937690684) (lf 761945) (lf 761945))) (node (node (lf 14027071633) (lf 3457357) (lf 8191210140623480274976) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 9298140884738121613342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 9298194960918998990938) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 675616916093714444) (lf 614443) (lf 614443))) (node (node (lf 14563877013) (lf 3441021) (lf 8560172052492199690288) (lf 14563877013)) (node (lf 103915996995733) (lf 9371756733043346669614) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632852) (lf 124804099964942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 720654011879129102) (lf 811059) (lf 811059))) (node (node (lf 88521357615247) (lf 102263507779642) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 9372062981116543303732) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608357357961242) (lf 1022421579755667488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523604031) (lf 846758097833099284) (lf 8523604031) (lf 8523604031)))))))
set_option maxRecDepth 524288 in
private def p32402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bce208843aa5e349dc26d4947928e25cc48352ef92ca24fa976c3fd1d4920ce4b8883300c9243e4878064a5d70fa41c452e9927a25cc4bf52e7863a0a2a972c5bd0b8208a2971d2cf0fad21764ba885c92d325f44b48782a5a34b44430485392ee214a970cb2d079a2cca96fc83d10614b7633e8e12a5b70a7493348c192e223041d452d9820e052a65bc7e7196e3226314862b0c5a322265bc7e90fce320e6418cdb0c62323a641c6330c6e320a631cc630c26185462a4c6398c6187c65b52d7868e0ea495788aea5ab014402983a0a5a71eac4b5c97312d61e0a492c9711249211e4ba8846a5a325c443d46b78f8616bc94286b6907b25dc41e52cf830203f403c528181fe01e293fc83d12ee217a93cc04910be052a642c63f0c823212487c83312e2243a939c0f500f148ee103843aa4530ad41e783b48ff71f943fd459d876a21cc30245958b2a1e242ce491d81fe1532469c197245121ce46988db126121c643985090d121a3c2da81f9123a25cc4384873920e24244b98965123a21cc2da868d03f12ffe3f3875310092f9e3f49278977b25cc48e495992b22ef49398bff0e0e1c0c20688049787157c3044b7d8e8614dc38089550a09242e49b890a92b31c1c381895924e6200c5ff495b820201e24accbf7250225645f3862724fe2ff439c8b29056a2fb4349873717862fdc3f187210e0e48ec32c865515962f3c29a84a90e02256c49b890b0a0e02e45be4959a4fe2ff439b8bc30c2a25625f0c8db11a525665fb928124fe2ff439b8bc30956189c39c8b29056a2fb43498bf70fc61c8491d870112b2259449686010bfa062c2aa8acb0cbe2f8291dc7070e8a2df691d8b7ca59b0d2c19b494992ca2522965d22f12f14b262aa86290bf94b1e3f1818b0c5e1802962c1010a9d4aee3f592baa5870f640d183c29207261c48152878d2a4a1a960c0f301a14afe38a87930c1d4af623a86b6a5770efc3c587f4a5731fac1b18407078d4ade3f5840706c60f0295ac4bd0abe183a94cc7eb23fa0f14900836906d64a62913c7eb0fee1fe43c5922690d325d443452b390fa20d641a8064a3fb1fac38e82cb059a47f2958c87b255f25c446052a387b24a8a4aac95512fa2412462c93311894ab64ac8700a52f1fac3cb836906d64a5c308497b8fd6182c3cb83c6905320a44bd43c38fd60b1c20483c2a557033429652a3832e4a8a954c73b015e0bf2493c987124d4a9e24391f8a43f0f943f5921ea54b17542d952a38fd60d8c20e83c08ac715842b18032a5271fac0d29292a54305741d0529f898a130401946bb8d2a1aea94ec69b0eaa121c36449538d361a7c145482d905a254c380492f8e0225e44c38952905720ac497529b92fa24a294cc4c9252f131c01944bb897e12ec019522da45a24a294ac69d0d3e00ca949c5650ca6184247fc96511fd492e39d924aa523154c30c85fca51f05741cd528d8f2e1742945c973128d4a2615b8310a4134824380528788ea1aea942c94912ca247a936c80124da0c42941c701125a25944ac528190262ffa93fc81917ed49f62a885aea4f71594329815d0ba149e63da87f2a4ef249c4c388f8a31f1db43b3918ea4eb15942e8527390262fda938c927130e25e2454c965115149be3ef82b707fa0c5c400926d915225944c6526b81ae0354013807302bd49a6087814096572c9c596880b1655499e1d48065118620d64af8834a4cb111424546bf80a61afc190828a871f0104151824304d10e161c2878b071d498e2b2860a822b038c1184113822a044c3cc526186ba0efa92fc35b073549762dc8798a4b7496c86882a121b9496e14e829f21d1496608f85850c0e15ba92bc24304cd495615586e8a4a7015422584b90911494602982bd057e0a2a927c69d08d9493615282a305f1440e881849509264412881d10b0936440a884d24d221e124c884524d8932127c881451d8a3a112c244424984920b3a925c7eb05821c7a924c75509721c7a923c29d074522b60d981b71fc1000614b800d00020b4c12d88ad06854916288854ca487015403c51178ed21db488b52418d361f9c3cc4f21837206f41c648ad915a22164bb88849e033c0485481af1e413c060de81b11e0123ae4ba88eaa47f1f9c91d523d877207ec465c8cb12fa21ba464c7dd11922344416882b12f224bc2ff86010ee61bcc3f8523b8eb6105c40241f787f602e40fb5239881e10da37ec6ef0fe225e441688c912ce0ec437e87828ddf1bbc37a8783076225ac4b988cca46f01cc2f5523592021c04415895aa46715442ea85aea4631d74298522f930e232213ec36504fa0e62916c829131148ae0ae822a89bb14d425484dca3f747ec308522985820f5c1e1520d8d261eac397920ca44f1c2c1df52258fca1ce41fb87af0fe9488e4308971109548863f484bd0c1d487e39b87f8a42f1ed43fb520f9a42483c68e9217101a347c3f287af0fed48760c583b8a4371fa42b2864f0986182290cc7e90aca193c2618610a42f34841f8880d1a3d48564c4921392fa232a908c3590761483e4088d20a41b0964354520b83160adc2ff8781077148264be8954a40f1f842a9861b0bf948163f0818b076926164c38984a40704fc1c447fb8f6a1fea900c60f0f2e0f128ffc61f0af547f630791fb8ad615b401951f98d361d5c14486c8a3ef18c425484750a09) (ReplayFast.packedGroup 6 0x25ca9aec0f501a94d6e39b87f4a6b31cdc3fc53578b7a17ba9a9c7370fe54d2e2aa861d266712ac2fe530b855209b297dc7af0fa94be615686e6a5ef154c973c4af0bf94b661a9835100f14b262bd92bd922624aa1a4c83111660d22956c0f100f14a462b28608a4df1174352526d8e561fc2935c2b70771496615686eaa47b1d644014907920e2ef42d7522981e6035290ec2b3126514a63888528828f11142464145828a051c40e8826927712ac49d48718c7221c2908c03525f116763f1859c96fb12a45be520b8fbe49b2900c7e3247947ee1fd920a8dfb1f7437e51f7856a4d4a8dfc04f26951ade34a86b68de31fa48fd46ef8de21bba4c3c7c3257925f63a7926e92ef1fac90049758fc648724b9c74923ed25c63ef933292df1fa48df496d8fd64bea4b3c7e32421259602492d892bf014c973495d86c64bda4abc7df261525463f19228929f1f84964493d80a249aa49dc7e1252122b60d788ac926f16e492c43b58fc60ed2352c6930d4904a601b812884bb00e412e425f8072097a12dc03904b5119601d846488c300ec230445f8076117a231c03b08c5028601a80a0814700d4051409d806a027204fc035013d029601a80a4829b01240a6414b8092052a0a7c049029d05260248148825b00dc09640bb808e02ea05fc047017d02f602380bc8183011c0604277809609da13cc04b04f109d60258274826300dc09844678076119a13dc04b04f504be01b812e825700dc0954479809a11e223dc04d08f511de026847688ff013423f447d809a11f235cc6950d71226e4be889a91f725f447d491992fa24ea43fc98710fd110e4c38442906f261c41b48f1930e2462411c95f104523964af88e49127257c449488792be221a420c95f108122c64af88b0909b257c42648ef92be23c2410c9711041238e4b888e2912325c4448486192e2218242ac97110a9236e4b888ee9177236c45d48a191b62282490c9371241245e49b8916920324dc4804875926e21d2499c965255909064b28240916f25cc45b491392e6244a474c9731279236646c88e891ef23644a848f591b223d2470c933129d235e49988d6916724cc459489592662252444c9331111207e4bb881e91bb25dc47044b792ea12da40ec975103922364ba888c8f0725bc3c1488192da1e0a43fc9670f051c064ae87009073255c38044b791ee12da221c8dd088509064408240906f21fc120406590720192418c83700c920be4188064904f20bc0324015904e0052411c8230029209641280149043208400a481f903e00529aac991100124a632283ff03160ecc3c087df076a1bfc3bd86f9100226244be89290c090ec63f183b087731f8c1dc43b38fc60eca1dbc7e3076d1fc63ee87f090031f7c40046018fc21802302c7e10c0917f63f085fc8bff1f842ff46038fc2180a353c6930d4d1aa634986a8a67f015499f533b809e4cea960c04f2581234e3f588d28d7f0a9435f52178fca485a934c03f24d1499602a9264a4c71fa493152618fd6498228ec0550a39495e15192568517014c145448d80aa1232248c0550921122e02a848a89130154244448f80aa123a403c7e7100d20163f3880490071f9c40148098fce2022133c04104cd18363f4860c8c171fa430543c78fd60f1a308c7e90c2118263f486088c1f1fa43074bc38fd22f0a3fbc7e50fed093634f824c88a31a7422840d3809e034a06bc04f01ad1b2634d86c882bf01440af40d5809e0352067c04f019d034602780d0816300f40584141807e0502363c69b0d8d1b1634d86c48d871a6c361426580820992136c04104d909a6020826884d70104135446d808611b2235c04308d511be021846e88e3010c23843bf8fd60efa1e0c7eb07810f163f583c48ff31f943fc47f58fca1fd23f9c7e50fe54d060279340984f1f7461353358fba4cd295ac7e92569008e0208022a57f1fa495f495380a6254a927c043249d4d4e1e7935092ab2554380535183162324902481d903a00529a7c7db269b1f543d885eaa697033c04880930e3d4d26246869d089a1e629a3c79902424d0a9a2c717059a0b2c3cc85698ace15a401951afa35e43b434490eea35f1a3c34691aea6871c5c38a809925294d0607a850f26754cfe225848aa67b1e1c3e9533b81260342613c7e10fc6309a99cc72f04b20b6a99bc63b0c5a2bfa99ac7e10fbe3422999c74b0f7e2002998c69f0e2e09a417d532f895214d4283532d8f62179c3eb532b82aa0e7298fc155263d4ca63c487d6a64f1ec42f087d6a64b18dc3168c8ca64713140658098a64305ec3eb531f8bca173a8dfc7b10abe1e6287bd0cd1fd60dcc8734fe59fce3cf427f8fe4804701ac0118268a1173eb48e384ff237d40d687b8f7909fe43e27bdcf7b206a078c8455091a12240ec0f18f7ea63b05441cd489f93020cf44b2889f05b54c6e0b69266a6331e242dd87d6a62f1e8c39586930fba24e445a89790d520dec2bc87f0a62b22e4989c965113d4c462579206a4230adc908530f84de0cf4188530d8542499a985c5550c7e17fa484c96512114c261bc893f927e259445c5307927a25cc44e52ff8f664bfa982d0f90d1243ea981c8a9119d4c067ba83731e794bfe01f804106b60e2a451c98711454bf61478e4aa5bf4b7c03252fb86360c8c1e352f980ca4b7c05252f7880e0e6297ac4110731)) (q (ReplayFast.packedGroup 6 0x54663c387f2aa2f06840ce8032aa2b1d643308808983b18cc60e526982ee49a2a89c24304c954463da9352a8bf1554a2f550f86d20b2c1df4b898a8214f45c4550d8e760bfaa85c0f1271508ae028804f04554a5e3cb9296859b1c7416582cd0de153d622e94f4aa1312f430453ed8aba50829a5d34b0c3a4fb24c3c695130d541e0bc815eaa0b1e5c30391fd078d540e3b38504aa03194440452978c22132494b54ff89521412924c69b249153f61f38386a9f70a2c1cc54f986c60efa440c933110153de977892ca9eb1a9426d94f392022502a78c2ab04d953be4848504a9db0ad41d854eb86c204d41c454e986020bf413082c30065539e2b2922096a753940bd815f0b760e4ca714b4da9ce2d3430b8b52a9cf184c3108b62a9cb046408d94e38fa21e62a70c1e328dd537e0308063074e5334096543f86e6096a929c48d0912494ca1f54dd823604643cc4285858a0a14a6dc757066553660bd85c102bd535e381871109e5535636486e689f313e438484f0a9a70da416583c4a9a304a4a67c3a3299b231442c54af8926110409594af08bd532e35a8276800b001404f54c990ba22340a48275039a0c0c06754c789ce11b2a62c0e3006a012408394c3a90620baa60c70b0e3a13d2297c8f510cd14a6294852ea97f1d4c4044345906222cc1a2484588be236442254bd8dd652ee03b85eea97301cc2f754b781f61532a5ac149002209d2a59c7b10fa92f0e25e8bc288531d6c2148808a9631c0c38884f4a95f236442d4ce78d9a339aa56c7110e0606f427b54ab80ea1532a54c4991065529e080854ca94b0d6c1cc528d82ba4a3495054a38eae0a2436244e389c613ac38f54a180a605dc13f8078a93f05bc08385a9029952762c2858b0f31525e0b1810703e204aca4b80bca9371454069494992922202a31c0ef28c552660f594590256525e42a884aa92b04743cc5493820e04aaa48c35b0f31523e12382689113018402e806304b6222442c8843291b04a4005809ca917167c2f55489821204aaa43c05d00c60c1c03e8277014220f4447548592ca217ca41c853025552062fb886aa8ff04c4a3ec88910b151ee11f8278a8f31114237546f80fa51baa3bc1292882052aa3ac367006551ce3c5839aa8e301f405f546f817a51b4424486b821a06440a5886110d551b641e809ea8d7021c07780d0a8d31e541ce5467855209a2a32c04300f1518e04380b0a8c3188430b8cb097b31ea43d5879d17b1517e3de85d90c5216baa2ec10d0291516e06f80dd21ad516604180bca8af03ac0708f72a8ab3af472286b51dad514e3cf87a117b951462b485caa89f08fc12d544d85d2099aa25c3d9256d50963f59424a89315442bf52ada55a0cdaa23c0f101a951163aa82870d91510e094944190a6217aa1fc7550e3d50f6200943b8e9e2002a1cc1e31ef14fbe3d293eea6f31e949bc53fb8e5a4feaa1bc09d286b210442b54338956137aa18c5d90baa332aa17c289074150b608b815ea8570acc9f04c05981e14d46025429883e2012a13c2b7240950961b18798a8471a2426d53a78ba64e9aa10c7b90f310fbe1f787f4a4171d3c905541f86c6101c1df541d8eaa121c361541b84b21eac35354198dfe0ee2a0bc40707b210daa0ac77b1001504e1e68966a6eb0d6c9ba53b587ae4ed2a08c7af0fad503e3db83eb0fe950361b2828aa4070d6c3dc83e9240525d61fd82b712e9502e37a87f0a8130d6c1c35407857a1c7aa02c18b076d500e12c8378a7cf1cc49f354018f621f5a9ffc72b0e662d9a9fec5530bfd4fee22e86a8a78f04fc9e353f990521fc29fbc4af0ea2142a9fac4ab258d4ec63aa93b08df71bec2fe53e58f4e1ccc9f253f3810e00ca9f8c34b08714fbe39887f0a7db1cc49bd53eb8f661f5a9f4c80d1a094f9e3998b3aa7cb0f443f853e3902e2034695521d8ea248729f0c0b90ea20c529efc0af0e760af41a582fca0db073c0e9906ca5674acc11853dd80ee17c29edc0b90ea24cba952c55125494f6638e82fca7af12bc05c87510a0d4f5646483b2a7a712e433253d18e0620129e7c78b100a1c4c1df53cd975e205c5d853cb849600ca9e4c7b9027e165a9e3c7b907114f162348592a78701cc2a753c186ba0e229c4c3e327110bd617a871ea77f01cc2f853bd897a4ea29ddc1a324414ee615a8359076d4ede0c085eea76b0b041df490f921e150a9d9c09101ad49861609260a763121c29353af87aa49829d6c75310054eae2049384a7531cec05784f487870f641e153a78d961f4a9d2c82b0bfd4e8e3ab86c2a743091c132529983460f6494c539f888a12229cec72d0baa1ea42a8861f273711742bd84db11fe2452490c9210f054e663a986c90d864e5e15386eca72b15742c940c38592030c19b53638f5e4d8a9c9c45f11b201929c8c7df07fe0d64400896913114e3e4158782a71b11749be538b811e033a9c4c2c107894e1e2d78bbd12554e1616383bea7074dec3005381811e035a9bfc83111660d1a937c72d24dd4df630c92c912754dee93887f0a6f31ccc3f851ff88ba17542a887a923fd4dde40f8848a6eb1ecc1c45373829a4dc642e8826a6df01dc2f286e70fb54db604780d0a6d70fc43fc5369869e0d3403c494f8c2a12ac4a75367882e1d6c404536586b20ee29b1c3f10fed4d86352935f8af6245c4a049738a6a) (ReplayFast.packedGroup 6 0x15c42f196590a26144428a850d0e3e419c7a7807d2ca641a425290630b1a3f3ca1b82ceaca70aacb2986e6acb3593493285e3088a531c02a80431b7236dc270965320d21294831949d048e00cc1b094ab291d594e222805500860aac35e871f048a008401945e3888a531c0558db91b6e00a4b29939f24ca596416182fd02020aa4aed85e320c61294b26906909c21af438f5659a956099ab29c0ab1df201746dc8db709f6144c28885150a1a1c7c8338f4f012a407c0f5965328dd595e0f580bca86f018402e82d1057e50dcb2843bdac1e16342a480ff03950b3e02a806100ba36e46db84fb0a261454286871f1e9e091403e965110a2211c05f80bd060607d40f582cf20b60ef480f40ab888a02ac830965589d211b2055c44508de01540218db91b6e1284251906320d211b41558021293a091c13380ab0065594e265964caca35224095901f020a0254019564f8062099ab26c44508d9592e168806100c60c1c82482d52086544c1b683a320a9592628c964781ea1522b22c46d0b29590e39884ab0c3a136a940c179250159060cf819b252958fe07991beac7b12a426d54fd86b653f219cc3f1242d0cc619c871306610c563a28314ac771fdc3fc87af0f6e2562b1cc60d0c1e1594335563786c6101c9da44f1a8f213c2b1ac363080e0e6a9c2c363270958ce34e846eac6303c49b6562f8aca194430446b788ea1b3435b562d88ea1b3c35b562b8ca64a42b14c659100d55c60839570abcf126c22084fd2bcd524e0b19492ac4f20f4b034cab8d4632aab12c4e90161588e479889504f558861d395fb0291587e26a961d80fa036c04f561b826e17c2b02c4fd2c095866082814cac2f08fc13a55bf810656fab0ac4cb2c0d54fe10e953eac27145424454cd8a46082ca35549591ea0192a10d4cd07550c062e085ee823f047ca4a42f785ee1c2c1804021804e008400c802d005e11bc2b1826906c25082aaac52f08f504ce0998078a93f15dc220949f2aaa118ab08c1812b69557e9f18d28a907557c11849238bbe520c491560f888a11aab06c4e90a91582e0c085eaac13039c269809eac0f01fc04f465b8cb655fab02c49508ed580e2af860eac03035420b866aabff03c428c80d5247e19aaafec167054205241d495fb918a2192afccb13102e2c52ab8c1632ae157de3ac8804abeb07f4a1655f380fa036c05e549781b6525aaf8c09f0996153aaf7c5192bdb03d42a655eba9ba057aab8c12b10a22174ab852b184624ac41d455e987261e62af3c5ad08ed5796087821b02bd578e1559242abc3157c30555df935626a403c54a9809a52a2aeec019004201e2aedc017003e01e2ae2c2132b89523641e948cabb305b41b89247299a04c2009c0130016135c422809eabaf135c04f55d58092073c95955d3a9ba568aae8c0ff0a91111e223846c8d7725a44a286baab9f14442de8488ab9b01342209392ab97076caab55c98eaa1b12ae3c16b29110236045808d0e3d57162df95b6ab8705ec2df85eaab830c3405d55138546544aadfc4ff017956f60f19458a98700dca6155bb88821ad423c55b9842a4e2aadbc17b285956d601e80f700f1143e287851b0e3d56ce249844108ee117cad8c8dd11d955fe3ac880898c714a425c852729621d74abf4c4b8cb648f2193c32718c618843118c4a864f185c631431b86360c9c38f55af821256b62bc94aeab5716a40a555a982120dcc09455a785aa0282ad2c2930745568e0bd85bf02bd56860258831118a0e8aacfc89504f15676145959b8052033aaccc28f047e097aacbc163020e079ca42409181220c6c06955958076127441a5593810602eaac8c21f237d0fbe39c878707dd563e2d48dca923324644a2558d811e4a52ac4c7172b11387e028805328d1365e6cb8e1f1cda0dd46c9558b81ba35e2ac4c2ff2aee0bf265cc6d31971561e0b19571820e0522638c6cd18e12fae34d8be917da1b4c5f5556faade3ae424d8ed0a5fb55c497e8e32ab0b0dd4a27558390ae04aaac0c0ef2aff021c067557d808200f417f557b81c655e603f809caaef1a7ca33557581da037c6bc4ce78d3633ac6738ce0aac355845f9557386ea2f5a6cbd5731b2e0dbc6c6557386e20dcc711557185360a5470d556f8946127c758556d81c603ac6a7556b906620bc41f948d90a65232ab4c04b008e3592ab3c08701a50d163b58344aacb36742d48d86aac70c1c6c24cc58bee3712627ccbd0d9a3312626cc53189e1b3c62655618d9a2fdaaafc87710ba0522aaed22f1169556e28a848aaab31a8c701555782ca052aaaac8e510c5554e0748348aaa301340248dbcaa9f37e43408e78aa9b1e4c34d869d0b9a172c288848aaa9715e45eb5549aa921f243e58e76aa9339f43e68ed6aa8f1e5434d869f051610941cd55458dfe180aaa1c69f2a830aac13453618e5a11749b0553f8a3251aaa9ec6290aaa17faa9dc69d08de544492755398d1e3b42998c06d00ea03ec0809330aa6f1a24707553591c220c2a99c69b0d3a16f42464345860e0d12762c68d0d1e3b12a98c83d0139547e01f951eaa5f38cc6d383731cf954b607d84e90a9d54ae34d806b0dcd54a6768876d1cd1549e1c78332aa4b03ec2a454c582d60a54a6255239bf237c41b98d889dab3b0476a85a91b915486152828aaa3f04440449294aa3b1a6ca8dc0770dcd))) (q (q (ReplayFast.packedGroup 6 0x384a2d545781da515a9f3c72527cd4ffe39293fea7bf0fb49ef496582c625924afc2a512bd24de2248936a0bf03bc82f548781de559aa3fc4272a29495e0209256a8cb1d74066833a812f047c04b81aa9f3f075c0ed8f9ea89f107ca7c436186c2594a9ebc64327ad50861fb87f8a73312f4306525390e60eda916d22d100141a61548264a0c70ab43765061894203b4413505f810e51ac3ae80cea0bb08749ae505b809205a44194db98cba173a471c00f017d1af6360848a8b1303d428c821726d9144e3ae852a88bf0a84125c1751065002601d88e31066002422f423d81e64e2a055c7130e3a14c2048c37302610086010905d0936418404890650a9a03fc11e40918042417424d90610926417c28880aa804b132c2a440218042417c24a9061012203fc030824b0ae2009480f849720c616347e781090256215c420805d2a5a153cb0a8ef8859f4e643724091804a092c010905f092e0244831424b8042417c24a9061093241a4012901f092e418c030805d00c636e46db824b2062060407f85f10f8a1f4482a952d0a9e3be4265807f013e20fc95781c9022605041b683aa8497008482f849520c2009480f806104960b3c77c811503aa074483395ef1e9d138628c854c859f008482f84952a5a4182125c02120be1254830824b2a5a3be2125c24b10f220f4012901f0042417c24a906100ba01fcaf8424b90f64abc43c883d10ee211c012901f0042417c24a906100ba040407d80f520963be47a7957b2c96022e0e89592804b008482f849520c200942708446804b008482f849920d21254830849720c6018403180250ae216342c28fcf0116410c12582a7055a4154824904b06e608fc1678ef901121624168947f289d092e01285710042417c24b90630b0a16347e7808b20860184031824b0f8a41541b9850da84204c2125c02120be12643769068847b1a1c818408b8042417c24c9069092a4184a9682ab1df21bb424b9063093241a4155806100ba018c6dc8db70f8a538c82a8247291e099c1b682d1291a22fc1d540258042417c24c9069092a418424b906300ba092c045952d055611bc2388ef9004a00bc01884cb04ce0b4428680a5107e4abc11e450d830203fca32424b89ce11c2045c4712086008482f849520c2132c274846f005e3be4010905f093241a424a9061092e418c030805d00c6022c41f92af047a06040d685f11f9e1f1482a8373075508f624b906300c2018c0e5817f028217c41b687c507564152045cdb91b6e0294b0e82d105aa3d3c825831b2ca10086010857128f100860458445004241a425290632b9e02ae833866f20c902462c681c48043022c05580211df203ecb0640218156499436090490d56024411e8029088a022ca6385130042410c6dc8db704961af438f84cb057e0b14b28904b05aa521c7a780f501a502ae0488029088a022ca6385130156407c010904300ba36e46db84fb0a22145428690671e9e1c7c0f58083057e0b14a2c96511092412c41e85891df21af426595a68b1303ecb124091888a022ca6385130156407c02a804300c201746dc8db701223be407d84e9011a583c019854b020a04dc27d85110a2a3f3c83394991e9d0246222808b298e144c055901f0042410c021805d00c636e46db807f04961c7c35e84cb0122027c7e7883f10762244423964d273e499435586c1209208fc13b8303294e412c929830528f23d3c82d85890b1a03d4ac885caac9b13ec288851520ce595c7a746bd8156407c03f808b00c20174b0786bd09f6144428a90671e9e07ac05e884b10aa52247e7858d20ca19b483153cb855a256a35ec5470115092e04584e10a1a151a055c0ab1f9e092cb2643bd812e025438f424b888a022c6db8db9077a418c2529069298e144c08880550086138438f80950066092ca3c85918b2216243cc43bd8b1a51e2055d06527963be41de9069094a418c35e808b0042410c030805d015640c42a784cb2cba20fc42a965aacbb587404f8f4f00f614540ff80d0acb7596c09840ab877a41a42529063088a022cae780aa8d7b111404595cf20ce03fc818867120c90ef69e58123077a3be404580212086111402a80431b7236dc28986bd298e1c7c04a8033047a0afc162965120960b54444965b86e64152b28c101055a0d52b22c0ff0a9d0ef6045844509c21434b0783bd2c891af6222808b0a264f2c77c80212086010c6dc8db7005a5934265809109c2139c38f45138d7a144c245409180aa018402e965110ae2104b0e80a51e9e0b5407a85150122412a9e5c08b01f613a40d790652062152c28880ab8ce2419a045d64d088a41842509063094641a40109043008636e46db80ab09ca13b4a3c85710b1a527404581051f9e0184031905506e6533c096525380ba018c183808304ee02fc35584fb0915022e02a925301164f2a929c71f24a61af4b2cc5e10dc902ae0559478aca70d7c01954378a02077ca3740ab80423be483084a120c6410c021858d01563f3a167c2d5111102ae2b884cb094641a4250906300c2017482a83730262215c420961d014a3d3c16a904b01e60ab492185e70dd900862228055008636e46db80ab059e418425084a320c641a423682ab08de527412380212962530413384bb0e761c7a167c2cf28f1178e0a081ca859f1114a6380ab1df201540218db91b6e) (ReplayFast.packedGroup 6 0x2644468882b0aaa18fc40086f70c095d9e2cf886a85d7121c2e842e185c20bac38f57658222597a3c1c69308ba1e0abb1c19302b20892a15c33f28555d8605484bf09e9054e0398152aebf02e43268facaebb02e49fb575b856e5d4abacc69b2d395d5e9178966aeab1a4c3968932aea70ec4ba8d2cb0fe15d3e45b8378a59b1d6c966574d8a9a52c2ba5c07306a95d262408450ae8f01440278220a7a317c42e6423787e24f420a9c153046e5bca37dc97f12f225ac49386faa817484c414940b07615d1640e9060a7c71f1440a93e2aa8b55141dc50f3895243caba1c3fb12cd5d0692b839cae7f1c8c19f941b2e7b4c1c99c573b86b20deab9cc33d08755cde12c941b127f24fc1bd555d86b20ad412c83b72aba0deab9ac3ff29d9489e2039226ae6710449475731846a104421c52bd8afe4af42fe572fa5561c7419b572d8f6e1fdab95d22f12715ca621396e4ae4f1edc1fa87f6ae4b0b2419d572387b2513a4a8c3cf12a24de2b5bc4af2d6d5c8640288070eb21992968d2d1029d5c7e38982fcad5f5abc910560185060e62af8d5f12c021822b8ec1a109921842b8dc2832c995a6e34a969a832f0f640cb51cd88024732b8cc3e9086d5c5e9c2950f05155c560d1944aae270d6415b83b6ae2312f4b174fa987f602e47d4570f857a0d2ca6d570da45e5012b85c1c5039602240d5570981e20342b83c0fd2e0b0a941aa5703a50659c2a13c3fb284d5c062b2815d0ca6172aa10c739284151d61b29474adff0664b7d56fd8e3a131c264957d00655bee329926292a34b2c4a8492f8d2a1d24497533fa67e1742b6fd62f0e225b7ab7cc041007e0e32a80c75b2a015bde32a957eac4b05dcb12522b884648aab7ac82b12754bde32092f6ade708a4112808f01a5028603e80db01415bc605781c6addf1a54257969aaddb194440356eb8caa48f2b74c4272c515b9e313923cadcb197c40356e38e6e503ab70c1a323f95b7e3288802adbb109c40256db8cb206649cc56ab897a488495f856b0ada5aac38f56d990e64ff2b6bc1852d7d43f67d5906f03ae43f2b6ac4b909e5510e083816328855b4e1f29384ada3184cb68540786b604ec1c452798ea61b0a91ac73907de501a469d2352c790f0640f816324f1065e0cb83c08843108446956d18c564bda9c6c553271916be23a85aead9f12f427a56cd8d2a1d24257893298cb189430d8c64ad971c543cc56c98eaa1b0ab63c7a50fba5b162a8968aad87207441d562180520d94b108283048a1c44261964c8b4b16944b556c18d461182b5fc61b27f9594e30d9652883b128c41941a5834a1072b5ec78b0fb15aeea3f8c9cad7302e418b56b78ea224cab5ac05300aa1b22b59c2751126218ab42c61b0c864bdaa7cc5532d090f8e1f194f8ad63090c14556af830a07eaa21d443029159c60c59670ad171a54b4556ad86ca5882b55c2c9058a00cab54c5372c795a9e26192aaad4b495ca5254098f665022b51c1230afd1e0e2bd89170f055a8692b8384ad3f21cc1da569d8aca1e62b4dc749105950ce30c9432ad33057411256978dfe0edab4ac75d09861c7ab49c46f09f15a461448398ad1f026c09181c8a4a7494cb32568da8c6070ab45c7c312d55a263a986c4ad0f04440a056658c325992b42c4af0c0544868908f8303e240fab41c041007a0bdab40d213076959fe01781aaacfb047c0d5567b84b2346ab30c6192cc159e686c96779f2e075c827567581f202c2b39d0db210a079c81650f38e6a24ca82ccf77206207c48794fa59efe40ec0f8911c9f3f3e7c83381df1e9d3e7e0ed81d71f493d367a690e7205e07c47ba4f4d9f3e41640ef8f4ca4c33f2c7f581f11e790f761ee9260ace3154c32184af0c0959be321893aacdb077c7a5566bacd6434284ed09d22ce17dc8b25297859a4a5c1e2566ba13a07548b356699a261b3c68f44ed8dae348a272c4e509da1c7ab30c7a908ba5984b32c5532cc9599e05c8f94accb12ac301566390fe24e2b30d4f70d514196381871109dd3e8e7d190f103ae41929c2c41b2709597e0bf8140acbb01542428032acb71b34693565782f6057aa6dc28929b5343e3698d0eaca7154c301497b80a2013c114456f889e15ba306c97b0e3a1832b26c33325820ceab25c0cd044d10761b1841d078d4aae3ae92aaac4b043c0af5621858a0a0c12656158e561e8c353560dabe2545c305860d0ada58062648032abe315ac2638608abcb12f4057873b09ed0d761ae9388abab0acc99c544fa8521c4ca2754f9858253e2ae6c48923f1519e39d950d28ce0bf29c1c4ab0c3a4e0a9e8d3d10ff153b61ac83cb29d932e636b8cb8828b01240a246bb8d2a1aeaadfc1652ba9025e38c8096ab77087cb00492382de248aad5c4932b9956a60b39620a9a305b4a6853458fd64d129a4c05526912df63938b7ca3f71f8c8fd445f894a117aa1bc0e3286d527e24b949e983b18b460e54e181b65382a50c03f29414df62a9937ca71b1ea49c6409182da0242940c0512501569e0b695a8ab270384adf5591893e56eaac4c1692b5556161479584aaf705ac095546f81b651baa65c295299550fe14c943ea7b718e49ed556790324f8a221c6970885090634c8240906f1a6441b505d8a324172a63c1772bc94cc63829330a9331c14ac449878e92261aa38c0db28e15136154944ca8b7)) (q (ReplayFast.packedGroup 6 0x22a44849535243a4f8418b93d70e460a4429c955290df062c25781f710de4a6c90997b98c0a1e04935568f8b5e205cb4757b7903634b2b47d68f0f6e5edc696521d8d264872b17c72d24de187cb1757b7903616babcac33f16f55e0616a9552ae331c74277563183fe58c2b81c639191d5b9e2098bfead6f205c2d756af85be039416d56a981da039c16e520b87fa482a90ec72f2439482e15b920aad1f20442d75685a3a207747e1566f882a5e52b17d4f32f0151262ea9448ac570fec1da55f7897a58aa988c643262155ae0c2968ea88b0bac24393b1288a056c94f451f8e3a147c19d5535856e5ada988d3110c364dea469c45d0e5a187c469421384260702a80c61327f94e762a8939ca82b066491053cf8f82482a9ddc55308ba18642c0539d8baa15ea978c6cb294524ce3ef874d095224cc467898d282a0ec2469c53511a51b8625586190aa61cb422e87df0d265ec449d938d125a24ac97788ff1266244c93784df09b61d1c2c0829b0946039c0b786e08f67221c46145af8b5e20342d787b30f6e204c69452cd8e46184c22e84ab1276150497848fb88224ada35bc2b3067e0c522d7c5af0d6e1ecc47d8819193923eea9a84132bee54d22d7c6b70b5e1ecc47d8819162523ee47d87b3259a30d49e79534a59b206435b51cb8d9a261a47dc6b70f661ee4bdc86b7103254d43d988fb19a348fc5d748fb91f61ecc675922d0d6e1cac3ee95350d261d4405c83fb056e104ca52826f062e229494d92092d0a129cb178d0091f71adc31095350f661ee42cf85d50bd223ec40c8baf07f6104c8e548fba47e54d235bc8fb2a6a16bc91687b30f6e1ee46688d2916324b3468384132dee328c3a18639273a540467885510baa5c6435b8d22a73b1ecc3db878916322ed49ce93bb18754e763d987b72dee328c05c87890c720fec15b925f294a050c1378317115621d4b5752cda45a1c8c3d987b716321ee466886930fc24df46518743095e48fc5da92cd081a30ec15b9702a59b1c8c34987430a7a4b329bec7591207104c40248fbaa6a16bc91687b30f6e1ee44818cd11a522c6463d872308ba23ec5da875b26fa328c29b84a9273a341c30c966f24ee5aa29cec8030ca24e74678537da6fa12acb758d06a6fb34a4625956a91f71edc3d987b9120633449168c7b08ba16bc58c95350f3623ec651923d18965bac3138cf11a0e17549be48fb9a52334463d845d0e4623ec9ed56438d9a477a47dc90511f6187cb54556b99e215049ce490392061ee43d997b892072064ab595350b5e1ecc5898c751a021894916872b0f665bac64e978111f248fc48193db175d55ae916872b2a6a16bc3d9836d0f36154c30d881916262a4c54b8c7508ba5b9c496892b10564bbc47f89131306102c9379643286616042bd87f1094a0a6c073816f05b255aab73d68512765b9c64e55358f661edc697d5671a5d4ebe312926f25d21fc22d7d22d0d261ecc3db87b90b5e34bc6688d29083254543918ca30e8614f496696291a0d4b363f084af2da218ac49689091266141c15880b3275e30ec15b82b5176a4b345bb45af8f661ee4a9a97b72f721ee43d984192a2a5eec2a98819193a18acb68892b177a5ca45ff8ceb1a3a50c43e185aeaf77206468057b99032332abdbc7b32acd5ed622e926f0ece590aa9ac7b32dd2559a916d22d0f6654d440c8d10aef71d1405c942b0a7a5deabd9c927245e47eab8cc40f2e2f1e2cb4852b7846a5c62661c3d5080e4adca52971719860a940d68432ad4312042e853cf881a0f549e75535902e48b63d987b71a2e206c6894cc387aa58dcb5049578c7e48b44ab4cbb95860cfc55f4cb98e861d145ca4c4f9976332c3678cc2986732e46274c318da61b3468b4c2f986630bc9b18c30a84724ec49688ff09561174396942327191b86a9a86e0af6324eca7b840aaf5f11a4af257ad8a2e1c7abd5c4132e415ea62f08664877b0ef4b3e57a7822e5e9604781aaaf47130cbc14c2f903630babd0c199256930ce6198819185d5a561629694ae5f057432e80cd084608a4b9797a104fe5e8c2e5879707355e8e0c08078af43108c32e928d2542519424082c928e95cbe066875d01fe03f4b97579f8a4e14ac0668666a96b218444894b4af3b01f405d579b8f5e1fca90bc3e5242d0f861f0972ca71f1f844a78555271d5b86b708976ae9f4f941e882592e9e25fa9e0c3df027e1ee49e057998aaa18f4973577f88a6048c2cd570f820e530ab77c7e12ddd5b0624f96c0ad2b1fa4b4a55ff841657fa9fdc40f2e1d102e3d493fa832f102c0cb52358fca48d2937c7a924dd5a9e32b96a6a8371cbca0d497787ca068c1e2878b2efe25daad0c0392b415e5e1f6834b08795e5611a8432a6131cbca0d825926115bceb7980f304515e4e3969780af23106440353f187da4fc2bc7c28d04ed5e3606b8fbcaf170fb45bd578985560e12bc3c3f126b15e161e58b7aaf031174bc05783819a48c2469c4a911a55e0629a963caeff1c243fa577d8c3e31fa4aac4a912a95dee284890b115551de0839476aef30adc1d857778e121feabbac62d1a055066909929b28315dce29e8c76a9ff14d4a7f4b398c2e188c59c5419a8321812bb8c7e909865a54307819d25295dbe1219540aedb1c4427b576b8fc60ad43948932988314f42a08c40aed3114c2cd46f797c2) (q (ReplayFast.packedGroup 6 0x18d431c8c1f1896303a258c5650fd21e64bac84ad8d3a122a20fc41f07c7189c40343e1863646fa1eec4d50a0251ba1dfc65d044909ce25c84692e91051654a8a9906ba34040a29299186909c60d183d9252d05161df83dd04e2332c0a283bf04e634ac3f1835d1a02486ca108c9d1a222dc43a682b511a50f7e30f9792877f0514aaf4273828a34ac1df8ceb04e2332c2a89431028a34ac3e087e31a225c9c5fb835904e60f76bc38c7484e71ea430f878284e309c419c8d2884e30514ab341f9853a4b5a0a2ccd107c205144668bbd119e242445483dd16260fec15b835d1a022a5c5498ceb2dd632743a880b927c20c5c0fc829101721d443e1847504e60f8a0a2c14503f35b9c68e414587ba2c4c1fd82b706ba3404549874b2dd6327431c80b907be09c413983e119d607e43e18475123e2424284850b0a7214fc25884ad028a21c20fcc3dd16260d7468096eb193a0adc1fd83df04e209cc0fc88ab27c202e431c874b0d2a1f8c54b8a9319d61f0c23a83e3120a16dc2ab8c7509524824390873117ce34a22dbcccb286249f22abc3dd16260fec15b835d1a024ad4a8881851a520ed41e497d487c718e4284850b0a7214fc25884ad028a16dc2da85570bb65d120fccb1306ba3404b758c9d017218e43a58a9310ea242c1f08ceb0f8611d4284850b0a7214fc25884ad028a07e434585b487c30d74b6f8d0087bf2c4c1ae8d012dd6327405c874b062e229c94592872dbe33aa1eec35d2dd234021dfc80d1a510d761ae8d112a060d741f8835d077e30d4b938bf704b20f2c16883e10f6a332c309913b04d609b4018802d00ee11bc0a085f1235240342bb91b6877f0f74695862d06ba2a5c54983e51a220efc5d782b307be2fdc3d583e10f6a332c370921e87c31fdc1ae43df87c20d721dfc35d07ca5cb41638d1105a22fdc12c840906ba0f941ee8d2b2832543c1df826b0f1645049ad861518e90f761f1835d07be30d490f8ccb1a22184c1ee942287c70d741ef921718690f7e1ae833907ba1f8466583df18ea12ac49d892d0826334440282b71a221cf4baa43dfaf0e0d721eec62b0c520f721aec35d0c5a18ac31497de87bb32746258cea86bb34a41ae8bf707be2dc4ab383dd079a0f8a1eec3dd07c730d420683e287bb1e9c30b835907ba2c4c0c593d511920feca028baf0dea4f7c9c18c7487bb0d643d386170fc208d420c972927e22ffc6758baf1a3a1554b4588cd12560f721efc35d17ee34a430b93e512f248bc493956719a20f761ee8b1308325ca4a7e8ceb10125e643ac8c9c87bb47ecb918c3486bb34a41ae8c3507be513cab3435d86ba2dc469483dd07f21e0469583ff256e2c4a3c0cd2906ba2dc41ee97db1a520d745b883dd07f20f3c15a87330c2e5f3c4bc892729fa52fc68e96ef2afe32721eec3cf056a1ccc30b91f71626559cbe78979124e48bc1d8878125ce5aea1aecd292ace0f740c2835d186a062c5898419256d53f632f866119d65e6464e43dd9a52559c69494fd07f20f7461a92b72fb733441fd8b12a9fb53f461a83dd081a559aa7ec6172fb631d42558601125a4bbc90194fd19955f6e1f997db0c2e4f7c5d78d110d265f742ff86010aaa12bc40697df99d632746258d2aafbb0adc3f0892d126254d45f08c9d076a559ca3f8c4b2fa9487e90f8c7491c7019441988f51096238c23c57cfaf9e1fc2bedc72b1a21540ea108b70a9fb16bca7e95031a215f66208931cafaf0e64108839cafab0f345fb85af06b648b4b128388afa74a84b2655b1ab6211eabe8c1d11f595f3e3d18d10a8335ef45d7840125462c4a37bc63f0aaa1bdca0c83b913121be440057cd86b21e9cba957cb8f82192c40052878f864a1ab65c7e92d961842be4c3c9079658ea3dfc7bf1001481695f87e90c1e131c264877fa8ea1e62065c4c5019614c23bec2b727c24c0c9024771815213da37ec77d0ee21ddc3bf86fcac570adcb1546e98d361ba2be3c98125de506abe2cbff0515112e364844b09110da6155826685970da416583c69f3b07447ce57c39f9e075c7a057c186c616bc1ea8386af7f3e740eb9054a50f1d2494357bd87b24e12b5bc2a7073d5a760448032ad1f1fa4b4e562d881e0ccc9b48155073d540e127840a90731d2423a86951072482494589052a06261aa8ac225011e08a2965c5af008200fc1c54cc386b65cca3dcd2cb076d1ede20988068b5f16bc2f98cc30b3e5454bd5968e8b5f16bc3db96b72f7a5a3cb7596b70f7216bc3db881b193d48b6209925e8f7316bc40b8cc32d1e1edc3dc85af245a175c40d85510c6258b420997bb97fe347ab16c7492c595456bdd85af19861ef43dc968f0f6e1064a8a97bf0c4e497c0a192a512364a6c40b881b193e5b4468157bf900e5a3abddd6e92d1d234e34988d2aaa71f8caa94cc399865eecbdf85af102e16bc3db881b19d95efeb5b968f0b5e1edcb7697bd9036340abddc4132d1d330eb4784132d1e48fc2d7881b102e48b43db878b100a2ffc54d8a9f17621d6466197bb193e30dc1178b14af775ccc67647b98b5e205c3dc57b9831650143c085feaaa7190c0c584af2a6a233c49686058c0a25d2117c639045d1ee63db87b90b5e206c66649558d261cb44aa932e845f0fec0c584af10de08bc467892d2f7118163c08604845f08bc05c8751095e0fec15b87e30d26) (ReplayFast.packedGroup 6 0x366c0b682931c4e08fc1b98275111a22f41d1575386da55dc713837306de366c0dd8e82ae8b1c54382973f89de518ab96c7c520c61f2c75c56ef84de050ca3456e1852609d2b5dc19525295a2e40487ff8ffe03124a2c70d0e2e2514665568181ba03a46b345b5807e16d29f8c03f27e159a63c38baf0fa9596e36786cd028959063b48144ab4356840e781d11ab9578e34d878725f21f52ad0cdab03c63582ac6c03f0d3e1a740478111006555fe39295638e5634529eac18b0c5e185c9ea555f856a5d4aaacc0bb108e21dc11852d7a5ae30fcbc28c00aa7336bc6e586b51b79547640c8bb6aa071a347595425a84a381aa7ec499092e3b5aa18ced10d6a390aa12cdf30d6a3862a0cc49f094a3aca9f8cc1f24d14f8e75786a31c514f866a58d510aee34d29d7cc0f1c314ab63d492ac99d733ac72f47fb9a2a1fec5fd52358e2e1e5491a5377a8365caca7652eb855a1ba2973cd4b09aa3ac2970cdf505a637f296bd2e107a20f3c5df52b79a8e3a0c2698e8aa55b1cac9d752979a7637d416a8df0a5270a9c1455285854a254a91ad6410789487e21783989ca3388c72882d51a8d485e7308e2f05aa354a8fdc299053a38728fbc7870fad478e75f86851d75392e34d869d0b821232697ce1b0d4638fa690c6210c46315a687c58d2c6531d63ca869b0d3e0e6c4af9468981f55646f845b5837206b49a140c58f0e03142da86cb181d282eb2d8d1a8b6b1a7c2da836d1a1e39f450583ef04d638cc1b783f11d39282e6878e7d0b6a0db4697879514160e641c78e331c960dbc1f68e9c941734bc68d85b5018a103c2038bb7187e31d41e48a0b2f1531d66978ab51a1e39f42da836d1c3e1e5434f869d1d3a0dc41b783cb1b4e38cc5bd838f29320e740538c749a1f16d41b68d2f018a1e546879543175e0e6420791e31b2e348493451e387920fb41f88b7b1a36282c5db45b58d3616d48f192f91c3e1e5496587170e0a1a7c3c383e9070e53ac1b49295014e0bf28f1cd2f0e0a1e1c8f145b58b6a0fc42da8d2f07d230028f1c7f31801392e68d825916f534be40c80c49a570394ad04d2986e65342692c7950f0e4baa690cd0f0d361b943ca8baf264e4bd4b1247718e2a1c143b84c0f8faa303a61ac69f0d3a30d268ec21d2b4534461f383689a1f1e541cd9469081e332a680c359079a0de2675cd910aee3952668c7050f0e06f43fa4ccb854e254a64ec69b152d31d60878032895b1a6c2564c0f8d36303a61ad517257d307e0da8137037e4d0a607cc0f0dae1b346924c0f8d36343c68c4bf78f2a0c8c18f839897cf1a7c17382a904cd25161cb83368ff709645ba474b85561b9a35cce2f0d463ad2248c00b2af5031624880c50b6b1c143c387f50faa21c2248c7fb018a1a6c97c843c818b1a6c690870d0e2a1e5434e8787018a1b94a8e85b5081e101c2088bb318722c5c5d787d7073a1b9c03a86b90e96045c0ad8cef091a12446508531257e199a3a5cb170e1a1c54a6c95a30a62328405c86391b051ae658b80d5019e56e4013815f2b464864682862f031637aa2dac0c50f2a2ebc1cc40c5818a1e1c3ec95490289031e08b958c818b2aa4552869b1a421c3438b87950d3e1a742e986b90e9609bc4a9840f0736050c0bd807926d2030c19b8033018a031c0ad8b17194233bc32487c3250e11d494285b48e971ae43fd8d1515522a9434d8d210f2a1e1c1cc839d081e10ac0bd8bb30faa01e40a286cf1c3239a454a80f52a711ae61e487fb1a2a1a6c69087950f0e01d45f3840f080e10442158bb318722c5c3ea874b056e05143dd86cf1c3239a435c839d152a56e40678def004e0754ad18ede8d730fe413783970d72372c4a281cf2d012f9e3fd879507322b46152843a8ff734545548aa50d36348438b87950f0e1fec216843107360e640bc8baf0faa05143678ead17ce01d413f8bb315a2080c9c58b17078e0fec61c4be78e1a1c5c9568952975f1a6c5b8c2a70dcd1fee38b87950d361e1ca0f87fb187205145b88baf17ce0e1c13186e697cf550c5fd94990372365a5d7c6cb1a2a1a7c5ba83690e5e50245fd87ab1b2e0d641e581232e6d2dc63fd814516271e1c3ea47fb8e0a1e1c3fa87fa95a3361475683091cd12a5e03a86e689231a6c34e84fb017211d42488d74952b558c7254a9386e20dcc89d4a0f881e10ea505c2b32e7d281655788171569242e485868f0d1a479248fc91f028a20646188d22923f205c40d966892174464344911291a7333c66986d7198122ae0b5823090e334bc3fdd3e32f6d1e0e40981448f0300c4143848a8dc30fc43fd935b08d51a2e8f58fc309fe478a2dbc5652a1114fe2b2853e8aaf155c50588191401155e0358557141e14242db87af0bb71b9c3ea45b7940a206c500455790262802284c7532d69112e246978287c71d5c144844b246909c602095e2825b04b4008825e834f18cc3168cd6834b0f8c2848271034a069c2ab863319d9155e1f281a30c4e18cc5318a65252d06960d281a79a5a2aa455296e0834b069426192930c762c5426192932432069c4d181a9134a4a542b2841f0f5e50920d2c55725261c740d245578c7618dc571453f80a201542e8427187c61424406862715522a941384539a6ee02f2285c3650f3114261f18c390c6618ec60f96ff15a1107e408814487c70f8c20c841f15a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe7463a838f1caa0be471382d306de2c7c30a8b24998f5184663861319fd247e34d891e8aaf34740018d9b0aae5894a344eb18d02380a537ca6f0c2e2a3a68ec0031b36155c17980531ae63ac40bf8d1c9d63000c6cd8eb50e2a1e4c38287870b26540c7018e9f837206ec27b87f5064d35ce0018d9b007e30d268ed6250cce1e1caa382a70faa17ba4d8c7950731155e4d885571bb926c617980031b3600fc3ca8111032a086496a92948aaf26c417980031b3600fc38a87170f2a1c143c38185136606e40dd820b041a3ad427b8e83078a1fd474f8327075e04dc2ab93429647013c9f949b3af6e380a4d8c199257d224e0bf85ee8ed7000c6cd81cf03ae377412d8d728cc7043c94a43d382ce5b841d4889311850eae0878d1c86931e4c3348663043a17321a2c7052a310bce75b8eb50006366c3828787068a0bcc3fa43458e2a1c141a484f71a963adc75a83451bba17dc3c986090006366c34f8327027e0eac1358e270ce2380c0dd8e8305b22ce45b143ab8006366c09f8eb506923adca4c82f383760bca1a4ceb71d6a000c6cd81b905e50d160018d9b1d6a3adc0d682f38ce2380a12dc04f2b19004634d869d0919000e0018e7102460a7414c8e552aee389a001c0031d6239c40b680111b76041c1a28d4b05e604a412d80ed18ea3952179ce710d3e0db41b983711c4e3a0c179826a868b00446dd81070092000c7588e7102da048c01b869f01ce096c094836d06e6389cabb954304d6395475c956f05a21dac1a4425b820e01247588e7102da00dc34d869d10a2215c42e8835092a3abc246859f029900460018eb11ce205b401b805107560f4c42b89b1002235cc023882f107a096c71383732b4e04a46ee8105068a21f634f869d007a5a7212dc0031d6226c401b83ab1ce205b40088d73008e20bc41e83d310ae014434f869d0082096c1b68129020a04240198ddd01120d166a592e72c39096e09195771caa011c738816d006e1a7c1c7954304d638fc75c82d1068900460018eb113620f4c42b83ab00a239c40b680370d3e26cc72a80111c4e01040638ddd021204a41b68371071e550c1358e831c7e3ae416882f32e5a352c41e887c80230f4c42b89b31caa000c75889b107560144738816d006e0dccad381291bba001c00880c7105e00f44428d4b05aa096a4d9ce71024655dc71395a71bba083c5fb823c9363036407680e101ce03ac72a8d731a96380c90f8087040638fc18f80ce87a7000c758888707a603b407097451caa35cc71f89af854a0c7c4a943d3806e000c75883ab1ce205b441a80471ae60134757869b0d3a122c72585231d6619cc75b43ab89421254bac8eb28007000c6ee81091ce20f4c1b683ab29a123562df85ee87a7000c6ee81091ce205b41e9812910b223141d583a2915f0b5443ec07f01ca02721e9c0031bba39c41d5816d024600dc3c987950f1a1a6c34f869d0f0e0dcc1b88e271d060104abb9543004609ac1c782f31caa3ae41688e3f1a9603940259579107e20cca5494191d5e556c9a340039ce2000c70183d306e206c474143d382461c543c987950e0a1a7c34e878707a6352c4578e27071621f4741949905b226cc4d795171d6a166c27b8b251646186458f48af8006380c1e981230e2e1c1434f9577115e09ac0d882fc915f1e540918787071221f6001978a87a7000c0d78e02800739c40b68123000603a407180dd1caa352c6b99577007a06dc0278589018e365c75b8dbb2ea6076ca3b40039ce20eac34f800306da0dcc1b88e271d060104011826b071e0bcc1688e3f1a960f4c04e807b252a045cb778dba87a720fc42188b32fb90eae34d828d05421b9c75c40039ce205b41d582312f9e3a7c0e6869b0d3e21f441f88d5115e49541e9895f1c7e000c181823d1ae6077c0eb8eb71b765714a8143d382461e543c3838b1c4e39c40b687931caa4cc44448d4b036e3ad42cd8e8305a60f4c3108b22911300dc16a809d291a26c40068889105d4cc638b870505f606dc17c525582461a7cabb8e5524aa09ac1c782d1266238fc1a18303060e4e2c6b95255824639c40b680370f2a1a7c3c383890746534446180070016041c41a81b71b7650646a58eb9013a0b441b4487d9ce205b495783a2875739c40b681230d3621ec43e92af11625f6c71395771caa0a74bee836d07561f143e592551d715f7673881232aee395414e816d006e1a6c34f869d2a8609ac1c78eb905a238fca5483431d5e0c1c24585151ae55f6e43d92af2fab05b414c837307455f3e0f081dd1d6e16246b957b78d0e3ad2bc9c4fb08ed5e2e0d88e02af0b0c8cadc578386ea04a2b9fc7150e0a0bb4b9f52e7a5ce3ad2ba2ceb10d3e03b407080e701d639546b98d4b1c0606f4a2697451d06389c1689584aeab201406257538b3e1a6c34e85ad091a3abab96c04b052a20ba90fc26f0f2a487a001c29304de012c34f9755007e5e0cb9697852f16380c07e817d2ea60e9c45e88c3111a09d4001823f106a389c154944d1a96036c6b9804f00f15e2e13797852e5a5e0c149804b0d3e0ea445e88c3111a09d4001823f106a389c071944d1a955e163ca8171243e380abc1d75504de51a401f878700a205dca0c8eb925d64f2cbc187d6aeab55dcbaa57839c963ac424a8eaea833506424c97599c963abaabbc7950f0e2f9c1c49576aeab) (ReplayFast.packedGroup 6 0x3b7c6ac8da7292e372a097c1932d7502f605980030e1a1c543c9869b0d3a1e1c237812f017a4992097c003025e02cc38a870d0a561a7423687170f2a1a7c3c3824b2752380c6ce8369035e06f46688e291e423a1c1e28bb8825f092c09780b30e1a1c543c987170f2a1a6c370852b1d863674701924f099606bc05781bd19a2183c6ef8e87078a1b442a18c99185e0f3c5a246d199262d0c1e78c0c8a8700dc25180e1008e1b343688543121e24340b1816f108e36f475e9459039a07ac6cd8ec08dc31c3438a87930d361e1c93294790a5a54cc2cb412f81661c3438a87930d361e1c75d926528f202f629695330496165a000c00317a2395400080bd025e092e0dc8e02825f000405e812f1d46367c01b8ed109321c54239870d016614ac02387171cea0a840b6824b1cb60cdcaba830911c64dfc3668b90849739d46cf8ed100861e5434d87872aee38ac1c5837317962f244ed94310d9e0a945e792cf0fb104be76887050f0e10b43fa8a94817b1c1434e87872c6611b42b884cb017a5874a37883f107621544239471025e092c37085b510c210bc7348a958faa247a430ce531b3239bcabb80911c4916d638685b4849702f434e846d0996587441d884728e251bc386824b0b6b0fe42009754849704bc1258e4d085e39ba125cd0f29fa02f434e846d0996587441d884728e20c0c41e883f01b600d4b19804700861a7c2da928112a604fc13492fd105e092c0b38dc28b6b011c059806b051a20bc12581671b86043c2da412f817a1a7423684cb2c3a20ec4239471060620fc42a883d01b600d4b198571008e02cc34d869f06120c1c0978a9505160a8c1468e7d1c66092c0488ed71a1e369a097c33d2c6615c46a5847300861e4c38b87950e0a1a743c38499053e20bc0978123109205b42cb86e110c2072417e93c71b661a7c135870d0e2a014491a95c50a62365c5908e6c90c310b4737412f9a96010c4308ccb00a24d0c087812e999758cc6a580431996343c09b934300a639140b48dae90c321840d68ccb9b0e059c6c94861835a04be6c783971b3102f6b198d4b1ab202f46a0812f10c206b469a48618ae206c46a395d91a8521260b1970e825f037cb1985711a96010c69c812f1a6e078cade884b10aa2184424412f853e037c24c8047016601449a18105021e34d4a61816d1a85030644a884e817b352cb1985710166010c0978d39010634940608059017a212c42a8861109234dc0289343021e350c0b68d348183352c0608303250a34fc1868cca818358cc2b88d4b0166010c69c8d2501060304425885510c2212469b805126860414087812b1a6934960f48ccb885e3522097cd4b1ab2354c34e96330f2a1c143c381ad03621b84abb8d47278e1f546a18d970fde1f2c5fe400188e6000406d80df1a4a352c70d8d4080031a7423684cb08e61c5c382869f025e20fc425961d1a4a352c70d8d41199602fc0418d39035a06c417e8d4706d2365c0008d3c99970c0c1838ccb1a7d349634e846d01663872424d493021a34d4ac48e36825f215434e846f0ae211cc05987170e0a1a7c70d8849001601f40418e351a9634e40d681b11a6a0bf409783691b2d212605984731a4a1a7423684cb008e02fc424883d013e38d46a588550d3a11bc2b8869b0dce0a341558d431a7a00e4048824b1a6a38de6878d509c6b1a742368e1d8e1a1c542958d4f0e2a1c5c3ca869f0f0e4ea40d78cd1037a06e41b483c5071a3a2c6cf8bb91c5534961818ccb1a4a390c183830d1cb610bc7514d258606332c6a58e1b1a4a00d469f83071a81386e34d92f89a4b38741818ccb10aa1a742378571008e38d471b829d049639146878d8f01223494aa18e1a9c3b21541838e1c8497125c1254e1d8d3a11bc2b8869b0f0e1b9c37292f90556393470e80911b22343c3eb4e558d361a747058d4b08da34ec265803500fa036c04f883f1076211c05f83031caa332c6f9830725f237d272ac0471c32126422f8e0f1a1e36246fc816d054220ca22fc04708be37e25e8c6831c221a0c5e880029c7f3b4c2d48dc49c4f0f3c3f84bd18e2a11cc38680b30a6614ac70187150e2e1e543c381af19a206f40dc83c51d2a368c92793a907121a7c1358e2f17730dd4590cbb917a20f3c5904e038e2a1c1434e84f508d9377609b85b49b771fbc6fe4d9b8b7e19922abc7930b9a3afc2ab8ed29ae71a6c3724d4b8d3a595268eced91d7e16b46e24ce787fa0312592cecd09fe3b02537ced514de168c2d38dbc94df3af42d68dc2936705e4afa487d80a2045c43e45579dba37143e485a919cd0bce28085031d75000e1798eb31d6a000c6cd85570ed635cc3c387930b2621ac758476b8f26014402a85cc85e726cc3b580531c7e01ac2ab82f31d6a54cc75780031b361c543c987050d361e1c0d681bb0c1e1fd44358a6f0bc21ad43748eb8963f2ce459f486b8e2a1c143c38e9e8ed7155c17985bf1b7635cc0018d9b007e21ac3b5813f026e4a543b88b1e8ed71c142ab82f30b7e36ec3c3886b0fea3a0c6b98eb50006366c0bf803f0e2a1a7c34e832709de1dc427b8033037203ec05785f1020a04d4701807904d61f143b5828d1c4e39c41b795a890d73ad42ab859f0006366c0dd81b5037e380c6ee8d4b02ca1dac071810d00fe0524435885f0c2a51b258fce831d6a1c5c3ca87051ce2)) (q (ReplayFast.packedGroup 6 0x7641818c9d1afa3794adc8ea68aaf1a6c14686e686930d2416a86811c5d0d26aa89211092e243a061c90d0001008e00080030f261e5434d87871006352cb1985970046030c1a480e901c634cc6a080f7135e0e645fb94c720ba17221a4c0010dc2000c02188030f261e1cb198597027a04dc01180c300a230d49e480010692254c34e869f0006010c028803300f611b426587930f0e58cc2cb8d4b00021e5434d934301ea03dc03c88e3051a155cb1285c920ba52841cc4557843a26c41c7866d0aae013475e890f8d023afa2abc82f107a027c6a886771aad0d2602880032c6604dc6a580430f261a6c1cb8557268603dca6385c90a32417421283488aaf096c6c28d7d1a6635acab484a5006a1f3c98640c38006200cb1987930f0e165c09b869d0d3e010c0118051006611b4265813d2792352c000869b01664fc4a4c826b0186155c47192650a8a01e448787870fb2104caa487830189243e000822d13620a9421945578cda0374023890d2c3a20fc370883281870144386828d25fa155c03c83970202030a011c003100658cc3c987870b2e04f49e4869d08da352c02187170d3e243c059899304d6008c60f94669327000434d80032a9a051c47181732aa2352c48680031a9619b400080dd0d3a11b4265804300fa587441f883b1066211c14692fd0aae014c1818079017604040eb91fb1b65243e00188032c661e4c3c38597026e04f4487495384b622224a2d49904d5243e00080031a961a6caa6814711c62434444800101c600d434d80032a9a051caa8869d08da132c6a580430d3e013c07a803300f201ec146890e924b03a40718d40921f05cc417883d013e24366a886811aa5238ea7e8ebd094a3b0a0b9c17302ca370a444cd7d0d0235fa430c04d0096390242ace3f1d7d200e76280008dc305cc0b88e768cdb00e401a8d3c8aaf0a344a992fc8a8703acac5424b806e00e46c6420d8e1a1c54a4380cf043e149a077ced72b1e3b0a048cdf1135e37cc11f8105010e03bc6c487930f2a36ac09081b7299237f44289782800300040018091041a384412585430aae38643c38d0f1bf21f54abb87cb2c8237d20d3c7d50ed2069a2a1c20d049638643ca87870bbe343c6fc87d52a460e2c3e585428bbf155c708424b9c22092c2abc67f1c1d0bce1c195428497352c70d824b1a7637d4072869d08da132cb1985711a1e36246fc816d014a20fc42a813106da550ca91424b8d3e0b441b49296841b382c3418e10834f1f2c0a240bd8ece54a2048c0030f0e092c04887d5017a352c07f80912a76343c02187930d3e4edc2a6820d0a2a312c28c804f0ba2031c0e483e907da09ac062891f101a2044a978bfc81ef145493240bd812254ec687924f00861c5438284f5162603dc38687150f261e5434f869d276e08340278087006602f406881af0242392c2df8526817b1e4c3ca820303fe0482048d24f2c66010c38687150f261c5c382869b012235cc05e84f50bc203dc0a3852b0a4e013c043820b019e5dc491f979e81231a6c3728d0f1c36352cb19857100861c5c3ca87050d361e1c3e285e12a561b9cb348c35051a0aac1c582fb012257fc0d382032b6e07242168398834f069c6e4866f1b89069e17981a71cf219bc73d41a78e1a200c06285571026069a2abc1671b4a355c7328e3106e6041ca6f8d2a85e7391c3378e488497092c3c3869b0fae1b92125c24b05e5150e34d956117d50bce38287870fe64cf448f8ed10d063b72125c0032a7603fc99e87930a9a083428c85150b921a6c001814701fe1534b1987930f0e165ca9d869d08da4cf438687150a622f0c125855714de0bcc66c861719e10bce386880310220312125c2032c4902466ad8d331ad6359c6b1816d01220dcc07294351111083648f8d84817b1c14927871509ea1c3438b869b25f22ebc05e946b290e082419940bd9af21a0c6bf40018006000405e80032c66000c2ef824b0f261e1c106859685371c342178804841b1a6c27d926505e62c9402187150e0a1a7423684f5035e1e4c3ca84fb0e2a183c14d81210e0a13d434f869d2ec206f401993c7041a150c334420d8f2a083496a45438f2a4b5434f806b04d2105c6cb85431399177e27d891c8b6b058ca3b45438172264a22fcd4d0a06355a14dc2071b3502f634d84fb24ca381c27f85031c16385434e846d0996352c69d961d107e2154b1985710f261e1c05e8d890b2e070ca4995c51b5502f64928d4b1a76036c01a96330ae2010c34f8d0f027e383c24b80bd1b5616a482d8169051a177c13487c51be21ba414d8e18817b04fc4488d3b01b600d4059869f00a2307ca4c826b08be37c470c8e1b128a37d46f98297060e585a000c0030d361a7400080bd1c0e499423684cb0a86352c2888e111a763854a3781f11b56392c3368e0e8a871a6c93280b30e1a1c54705852d2a6654da05fc7150e0a13d205ec0030d3a02f46a5963308da132c2a18d4d01b601f4b0e883b108e02fc41f885528de15c405986e11b7a01446ee8d9d0b6a3a842168e731d0e05b41b881308dc3587441f885529c2524c6ef81ad1b39150eb198d4b0166010c3c9869b0f0e49940a385110dc206b42a196590b2d1b8602a87930f2a1e343c39343026e165c72593468a8715c43c987050f0e06c40d687f50b2e392c2f0854300fa247c6ac4543923e) (ReplayFast.packedGroup 6 0x4229804f2a3e1e4c2cd87150b12182443e8185007a021c94a8105135e386c34f944d01ba016434d85d1029213ec0ac80c3044a361c6d28d8d1b1e367435186b50b5a3372061cdc51db2076c061422580b2017400085790256214442b88eb11ca08946578cbf0c3a119a112c00108a64f8cac88d2e82b3372c71988611b4e3a7476181db0b5a0dd4a3b41498006013c01e8087252a064c9604129809e00f40439295000626bc70d869f289a015c06c87950292089496080d306060c8c4b68403095a0564a9f8129085238c43ff8e2482b3041400087150f261a6c6d48dad1b5e36f4a9c823f0882532c617860f0922223a094c00108061a8c04380d9044a034c00192c1009e00f494a89af0f261e5434d878702e654fc0ac96cb0852004406281291b4a363c4018d9c8253021c96080d901a610a406287950f0e1e4cb6580010d460c0c0e6804f007a4a5408289af0d3604a41ba86631d3238ec7438803990a1ad467b466380021a8c027803d010e4a5408289af00b2017406c82ed0162132c33188e711b2225442d812b0af2391c75f823f2995198e000846708c215e42208ebe8253016402d812910a2215c43488872b32097c6e98e49001a32140c844038006021c06c822501a60c8c96081491c36372c756953f08521ffc76f42258292013c01e8087252a04140018e1b0d3e513406c870d09f6146428a8403044a372c33688090ffe3ab2112c69f0006513470d8087009e00f494a8105029213ec28c85150806036433181d50449198e4d780010e1a1c5c3ca869b1ba637446d48ddf2b2208fc33686b511e620241e38dd9185e225406283fd2995089634f8003289a386c043804f007a4a54082814909f6146428a84030f2a1e1c3c996cb135e016c06c800108a61c34331866d1012089406280cf0606200c69793e32b221ad4b1148038c5a2bea336c21b0646033a331c0010d3636b4a9c86a3198a33da112c087009e00f494a8519045a055c1124491800200ec34d823f0d46207c0c78cf688071e543c387932d96000c4d7805701b2000401d87170d3639247188deb1b923b0476f823f0806110435186b52b222c0c67b88ed0436207c1e3818f1851100e0e681d3019e0c8c7544149829207340e781db28d614646f541498006021c027803d252a1a7ca268105092226bc02c805d01b2000420180d309f6146428a81491c92390422085ad0047008c0a54149820a01640a4800300ba218c47786630ce23b02331c001088211dcac885ad1c363b7a2abc44108ed100e34f8003289a021c027803d252a1e4c3ca8143024226bc02d83030aae219420188951ba6585c6e84557820a01640a4440380060c8c18181bf135e1a7ca26805b10ca235c44a855708063894b0b8e3c8aaf38ecb0b8e2288070ebc2014491800626bc02c805b01b238bc7238de7047e073c06180d30606092eb5981488187050c02c805d000213ec28c85151a3a3afc0a584410047218c4778476800703a473080e92d0203ac72d80030a3219c4732400381d203ac72d80d90a99000600180010186008c4928d4b0aad069e3c381a6804719b40018023000258cc2b8924f0996092c4018d530cc6379c382871509ea12440b581150cfa3b642c495c51afe075c6e248619bde36142c48ede9007000c6a580010cda1a3c76446e18d3e0a3414b82691c5d124643c80032c6615c4125800110a6571c92784cb0922524c3708d4b100621f46df86851b89200e0008de10d0a379a370c0230002354c69c8d370ce257146ab4491907a214c248809e8aaf030c00080eb01d2396a07bcd752a66360a061c0c30006493c26596330ae20004125866d1aa6038c07b8ebf0dc2155c6f340f78006008c0618d530e0a493c38a84f509961a6c93280f72a66392c27d8d7f1db237140f8946e8dc3000400180c30cda354c071924f1c363b74125816b006e132c24c86e11afe587441f94a9054239e2370c0030186386c3368edd1aa6092cb1985710002010c02789af018e391ca628dc48cdb1a1c000466381c6155eae394352c0d092e00180231a1e00043438da28187000c0118d0f0002352c2ab824b036e000c6a580232c6615c400086630dc21a1433d8d7f1bce3b64ae3953310a2478c42380c28cc700040b5824b036e03e40018d4b004658cc2b88d0f00861e4c3ca804f010e26bc94a8105024205ec725807910c2478c14682ad0cc6530c24a84991da1198e000816b000658cc2b8804f0086021c94a810502562164462869f289a352c075866d1c560dcc73a424b8002198c0b580030046343c34f944d049658cc2b88d970262215c42c88c50cda1b84342867b1c5e39e476c82992a663afc026849510691b8600080031a961a1c764466d8006352c000805b01d60e8c73a46638006008c6878d4b0002155e6d186851b3d0d26079978486870424a61417380a2198a061c1d12b25008e00080030046352c76240238046000470d80c31cbe1a0473040c38186000401180030d3a11b470d89250f2611bc3c38597026e132c021869f0aae05cc028803300f6027c41f92af0dc20d0c34d86e50f8a08b41d4954e86871a6c73b83a90f8a1b920b9c00300461a74236879308de4f24aa187050e2a13d42ab80c30002386c49284cb0d3655340b981470692370c71682d5014a210c41e88b310f204541a181d7039e))) (q (q (ReplayFast.packedGroup 6 0x16a472b40238292015c07080df1cb6553401140579ace35d402b957482931e4c00084530f0e166423985cd0046037c6ad8107018635f2099c03d0d3e1a7459140c380ba00042bb8923102e32b2011c7930002114c3c3859919d6398465686171951005600084530f261e1c00a80e5018604ccaa6801118ea395c6d88e5f0b52164c00084530e2a1c1427b80231cc1030e0618133802a039c0728c751cb5031e31b8a30818703642a6800118ea005407280db1ace04a472b8db1018606043c984fb0a32174473285eb0b5a15c4ad984d71cc1030e00a80e50006009663a8df48047135c2b98c48802b00546a680031a76008c0129533041634cc0708d4f00af553400840258046000c69d80571a66037c6a0842f1aae1c3401240579aae000c69d870d04120096b458d48804700546a680551a6e000c69d80590002114c38a87930d361a743c38023007e06b46a9860f1a7221ac2c981372a664a546ab848d00f617dc0f39766804700546a680110f2600042298787002a35340118d572a6616649f08d351a6e167c08380031a76016400084530e2a1e5438287872926214442e814b004a34e40d884f71aa61fd4193921b0961009606c81e503c6352469981290a46353c06a80ed06463502011cd35002a353469b805900021a6c34e86270022167c245923d018a008c2bc8d52804734d4083949310a2217431d814a802b34dc000879308e6110400a8d35020e009431385ad0ba2015c06180c71a6607c42818022818f16b4000844100b2017406c936d09f611dc47a88670299030e02b85ad0c4e000422087930f2a1e1c69c96cb03ce008c3158af080af16b43138001088211cc0018d3b0e1a0734011845f1a66082440486370189009600a8d37004a353c0768d411a6a041c0018d3b00b610c4abb8d431b2e5342012cd57004a34cc06c84e0804b005469a8001088234dc02e80df1a82386c6ac8d53004a1a8cabb8d3c804b00042bc846311b2216ca4940159a6e036400084530e2a1c1400a85ad1aae009469980e11a9e13dc2a740258b3e000c69d80d90e2a1e4c12d80c30416353c076860f1a820a6c3334015802a353c3418d52802b005469980df18ea350200ac0031a7600042208d3701b2096c69c810d002a008c27d800108a61c5438284f72ba1005612d8d39009e00fc0e681e503ce35246ab851901aa105c61a86688007017406c800101c6037400180252ada34cc70d89af1ab234fc0948d4d08821ad400a8d3700ae34e408681cf018611ec2979556818704a46a685ad09c2355a02bc00102523534220825b0b1234d46ab81db0b5a55544b2401581c60094001956d1c36356406e8d33135e34fc0948d4d0d6a015c02780c70029015e000869b0082030c53e4015804a038c00180dd1a6626bc69f956d1c3635640948d4d0d6a013c00087170f2a1a6c69c8015007e05dc02b8d47078a30bc1d78d490646086c82e8d5724e607541548b0301871a8c69e4057802a00fc0b9802501c6000c06e8d33135e34fcab68e1b1ab204a46a686b500022f9c69e86a3085634e438687170f2a1a6c6a483c703a630bc581821d019220246738ba8802b038c0128d390006037469989af1a7e55b470d8d590252353435a804f01b2000434d80c317ce34f4351801514fa19b494a8d4903a6055c5814015804a038c00180dd1a6626bc69f8d3d047e0004ab68e1b1ab21a8c69a81090252353435a844100ae017401d869b00f604cc6a481d3002a208c58188f510da0874ac8847b032218f46ab41338002386c6ac8d3d0d4634d43ca87870646086c82e8d571a860e2c0ea8373158d030e11681c0804b000c075805901b20004229869f007a513401285432e7e38ac0278087135e3a2c94a8e43020a056409980c302e605246cf885906ea2314ad28e7482671a7ca268e2b0002114c38a87052a3e367cac282d109de02c2061c0eb004a000c000869f289a38ac06186a31da20ab42a1804f007a021c94a80d90f261e540998120841b0ab4043803d0f261a6c34e8323019e083410f848d248605fc2e5415981d60094000869f000651347158543135e390c11f804f007a021c94a810508a65cfc02c805b01b2220c4438857029253246df41499d1600f40b997831b3d030e01280eb0006150c4d78e430002114cb9f8e8b0d3e5134715805900b639d41b79599110a22fc1d140258d3e000ca2680dd00021a6c3c38e1b018636146b186a3029235d40ac80251afa10a4029895f1ae2119c43e8d5f0fb235ac20181d30f9e3244583847502ba3382233cd711afa35d411680010f2635742e685a9293e07646ad8af32a3e0882214c0dd018600946be81491aea00040018e1b1b0a1a7ca268d630d461a6c3c38d650d6a10a43e98d0a8853386c3e48d84880735f46c2869b0f0e1f646b587cf1a1500960018c7502b2000406e80c3029235d422080031c36361434f944d1ac600f406c805102f601e41528d650d6a089447380252d81089611f805b2b3d056600080dd018605246ba84410006386c6c2869f289a358c351803d00ba0364386871509f614c40ac8051044a570c0bd857100f2118c15288df1aca23acac8422581ba030c444415998ea000a011c05900ba008a0a4c00318ea037406184ad0a22360c72586771af9030e06181298a2a12b2061c705000604a40db87870fea) (ReplayFast.packedGroup 6 0x11de0558079092211dc0558079003a052421184ad02ba49ec1c6848a895b124405580790c6e18cc5184491815601e43139367148212443188a6a892302ac03c862726ce29040a4862b2dfe29e223bc62d0c6e28d2233c7a926c1117e0ae845e843b27cc31689e2818f031c0a4815d0846189c10e80cd08bf08d411444298736100e3c587d4843b02ac03c8149018e0574211801d071a122c10e438d85120e7a10ec15d0846189c2e88797251d031e0558079029208740638423003a189c9b3838d1456286c31f8647142e2844bd180cd091a528c14486cb0dda519419892ff05620af4163833d13b226dc1d989f6871b02ac03c8149043a031c2b8862726ce100c319838c880705240558079003a189c25c844b0bd6528c14486ed25ea0fd63c587d6878b18cc4e440c78846007431393671426296c06394a30512573436586ed28ca033497f82b1057a0b1c19889e1137627ec19e83b3a8360f2cb9e40c7803a189c06384b90895031e0638a6a875f20341d1ca9d101e2aaa1d0c62914f108760a480ab00f2189c9b3821d07420e8c319862d14b10e8e31380ab00f2052410e801d091a5e8c1d18a5b08ba297c52d8a310996010c2a586e714c614dcb2143a38c4e4d9c0558079029208741d0801d091a132c01e80430c8e154451d8a3908ba1ea451e854b0dce1b348ef8f2d23b213542d1936087430074246862714d618a453c97a3071b18c4520421d8996108c00e86270eae47e414495cd0a3e033495592c50661052605580790c4e4d9c0a4821d2bbe0e3490d863313350e3631b8994843b0524055821d00f108ae1ac87ad0c4a1cc4115433b8b5e0d6cb47429b88ba483210ec63b043908ae1e69751076508763139367043a18d490d8a6a843f0d2cb41421d8c7618e4520420d87ea086a0d3c3f70419052605580790c4e4d9c0a481a6843716bc1ad96f8829302ac03c862d0291083615e87392af9052631393670291069e53c863b133d052631789a88157189c9b3804f00aa02ac0a48a432462130c0ac8a7b084618bcaef414980aa189c9b380ab00a60524aef8423251a18c4536415980a6013c38e8711067502ae31380ab02b2069c211822b0c6e28cc31f8199146d069e0d3899d0c8e265a0d3c64b0c9a28ca0acc05500a6014431385d10f2e15941d0842302b219143268a3682b3265c32089a081570154029804f0c4e1d7491884c301560cec211863b0c5a26820a4c05500a2189c321864914f649d4536413588820194ad588f50ae2522c23b40f781e65c12061d43f28fa569a048c2a5085e0e7a02dc1cf02ca520a012d2690b0e163c3cc40238e5a53d200ac01523ba13fc8eb40158a0614048ea40118006000422987930f2a1a7c3c38015002236ac0dc81af037a37146c3859b024236dc2bc81331aba037c0118db11b9651346d68f210d4655ca011c01101be386c6d84011802a000c06c800108a61c5438b87950e0a1a7c3c38023037206cc0df8dcd1c221fd46fe83c5004a51340088e0b09de03842688d611b76302463683af275e08346ff40118006005401181b90d3e0094a2681b31b9a06fc6fe87050f0e1fd4708800108a6386c9d7805b1ac2568404180110fde3734ad0869b0d3e2c24686822112be5092008c00300b2004425685110b3e520470a405b8d3e513400084530372386c9d7879503661c5c0df83c51bfa1c143c387f50d3626bc0998129284a04d46178be9079a3432012c015004606cc00181b9037e1e4c38a860f1bea037c6b08133026e04d401295431bf2069c70c40258e0a1e1c3fa8e110e2e0be46f892e11699008e00a803d0006016402e800108a61e4c3c38023035e06dc6c48e110b36041c2bc812b10a223ac0128df501be03b46b08e0b009e04a42c4812f1c0e3854a3584410b5a5e4a012c0031bfa362400a800108a61e5434f8787289a37c41c6805a8047005400187930f2a048409980231ac2037c01240578af255c2011c7930f2a0484011801500b2000422987870302166c02b80df0bd6167c63a80011baa39846c8810d03c615e4a4240578f261c54307800108a61e1c2cd8cd1030204cc02c8d5b1afe357c0838579064e17ac265859f295e565c07b4023802a00f400084530e2a1e4c38b87950d3e1a743c385990046513402b8091024205240de8cd11e42183c1e280c31afa356c6bf8d6f1ac615dc1ba89df17762f545ed8033079e187405380a9166d030e3ca80150046015c0488149037a1e4c3c3869f289a3c84668800108a6166407081591c36030c76b8da11c5a3a4476986a306ea552a0acc7930e2a183c00084530e0a13bc1938ec881871a7c00a944d0f26000422987870b3255340088e1b0186368c6c695651b4e15cc65540c38002114c2bb80c31d863a1c71493e32ae5030e08385a90185052600180590002383c6c48d611b9a15dc08380e12b4204ac70588512a9a004442e95891c0d024634f944d0f26000422987870b32000c3ca81af036e383c6c48df11bfa0e342bb805b86ea2f5c70d93ae80af1a7c00a944d0006016402d87930f2a04cc09081af0121008e3c9800108a61e1c2cc801500061e5438280231bea383c6c480df01da041c6b08e0b025204ccaa68e07024216a40db87f50185008e00a87150f261e540d78cd10c1e04840998023029235f42d480568293167c06f8e5f0022)) (q (ReplayFast.packedGroup 6 0xb7c08494892986215c45888412c0e132c22c8471034e0fc466a814906161d8c1a341a7a26a53c48d64013834e0f2c15a8359198209643d5872f14ae3354469821b27ca0e84680837b06860a840b683b7119e4bbc989920d2d5e0b7c24f801287431cbc1e582b504b222e498982db0ed2333a1a1ccd507960d6412c87ab1a020dec150816d021204ac42c88c50f8a0ea210dc3cb056a0d6412c87ab0e5e26044bf897925de4c4c45b922f241a0b6cb578d0106f60edc24f829d02da0d0a0d3c8d30d964bea0b4c0f52935034e0d8811703fa26cca85808f01e24e14068921b035501c60b4814a80db160c3b9857c80870bdc17e824504d1010600a8079055a1f5201ec01527961f5200ec1bb036a088200dc7a50c364decb294019805612fc00bc46f09ed005631f80150032005c00d89ce802f010c00b401b84360e84297803c802f14bc00e83a104362ffc245801b00e200641458041002a005c03680d30c9a133c51f8a25151a2a1c37386cd0a86271c0d38a0906ee269cb728a6708ea456c7dc830d23810dde05c83fb1f5d086e20983a080872064020403f8f4e00fa01ec06d007a010c10d8804808314bc00a8a1f00da00f4021854d09f100fe1e6975a802b00542978a3d099e206451f4015802a00644e884cf003220644ea4015899e0f5c283803f00da006403883d706aa14bc265854b0742005c069864d003a010c15993ad091600541bb8041017210843ff91890a064602020c03d00823b947c482d51f290dde39a84a90c9a133c29b84d1153a2a243ee87a707a224bc3f8403f8a6a189c036801900e20f5c1aa8751095214bc265854b0c9a01040218409017210843f782b30ffe39748918e5921e626048bc82d9008201b429784cb0a96448c326803f1ff20ddc72e84cf09b2135c1e287f1150d1ffe1d0804106120cfc16a89a3083244fa3f7c4cf0a0f26fc40c89c6884300fc01e80411de23c5c1b98f22881301b400c807107ae0d543a884a90a5e132c2a5801701a61934267803f007a01040218fb31dca3e247a184091f2a141c26c82d506ea0ddc48293f9138d0f5e3a884a900da14bc265854b002e0064069864d099e00fc01e8041008614d42108d7b1f663b947c48f431aee102426c837506ee3e843f786270a0e241441492090fe20adc1eb8a088fdf1edc1d04421874202e421087ef2f22133c3ff47ef899e1fbc3ffc819134d1fbe1d084cf0cbe196440c8a6714ea253c496841912122ffc4b98a8c884302e41d0864d099e2a744d187a70fde189c32f865914c629c49a583cd084227fa3f7c0b913465e441d04409807a010c7d984d71dc90e86267840907411f4e19f95d48a5f10249be8aa5099e14ba33bc8190cdb205c0a2466386e642fa326c9e7099e20644f740138026530a267c4cf0c93104c11b464787224902320c7ab280516563de938e8a870064036804100e20b4419f825906aa44a2267c40926c6165220fc3df24ee5b4200ac0151f663ed427e8fb0881320344098a9d075f204c16043a3895e4a0cb6842c1a6c6107a106c4d522f1069e01e804105820f5ca86414987a21cc449c894311d220b4450897f05be133c9f2406f88ba18941094019803208340a4401980321ebc0d3857100de005c03883f10fea1c0c3859411081e1f5491c85eb0dce08d495382892c990b1e2d787d484274f94974920c841b20344098a9c834f05240d388131499069e0a48339101a2a744098148815701244244019803205243f683ae8033191c10680ab034e26dc39b8019058e10241ed92ba8033084c01f803d0032005c1f881cb039208d40d5420d829208341d142138e6e00f402184bd09ed0836055820d0c822884b7189eb04b20fc4b7189eb0a86084c1e58a0326b61e2c9d54213949e01bc01f8041008644d47f785770be244e2055c0ab0c8d08360a48811150502ae2a18649041a27740d389b92da627e41e58a4b04b201c4037806d0156052401f803d0082103c1f89133227a3fbc1ff89992ae208d410990428c9305240d3820d0c3e204402080431506270c4f5845d04b2450a323caab0c8320440a4463f86b64b2a2fbc04926e516661b196908a8705241d787b50a851656557881b1549150e037803f0086150c2ae85ef0b29150e01f80430b3514be40c8ab4843b087427b421f8d264b4a0a4c149247e0ce455a923f043d140696386ff2f7113863989382896307ac0f1903c895b3e040f38f48892343041ba90de88ef1e5c2cd445fa11250e48194149a47e0e849b1814887432ad410fc8191549087625c854c84371534a6b4149a47e05241f88a0482935ef491f8a0d029229540378043043608748d485770be246da10ec06f008615d42bc85f1234d086e52a806f007e010c802900d0ae617c480541498792086c10f89f307962722063c7332abd02ae3139367015601e40a48423018e11dc066821d14aa117c31383a109625a9a1d0c62726ce0e84535421d815601e40a480c708ee1244256821c889703343ae8423066e0cc438e828908950876066801d0c4e0874144848d089614a425c854e878b1a4c4168899267108760668423003a189c9b3946506620ac438e82bd058e0cf42258c1d2946418c36592ff043a13841d983c5137513863198a5a895b189cb5384ad09632f0c2a744ad8c662912248c14908ee0334211862708bd) (q (ReplayFast.packedGroup 6 0x2b82065c62b0c5e18b43148627019633a45888c9b0822057454897330f2e174424089c1046a54520a9c2a32d61032e06582750c5a18ac3138c890c5e2b9c6508303078a311c661841102ba20646538153046a5d8c11494872a220fc42f143c5860622246618bd32546305415b87e109561c9c28f8b4b067e0f2c1e28c948a3f147c912881b1949147e40c8ca684eb032c31686290c4e0334677827516b6206440d8cf5244a33ca13ac6270c5e18a431680cd15f209d4208833f1032206c67a8cf325f61b2c36094a512ba338c5f183b31841112e19f83b285d754544e040b1a44657ca046c08d016106560ca932284eb5b243aa86c9054e033467786ed26c6206467a40cd8eaa5ad494e8487283a0a1c15380cd0ad213149d8853101ea01e498f86ec819b507494e82a7050e121c3aa96b5138e1724175815b02f626544e88530819718ac317862d0c52189c13a89b50eaa5ad40668ba1158a4a74243815d050e032c2b485d0819b1d54b5a94a323f20a24953848315f2108c22580cd28ca147c29682c913522704bec49b58c5618bc3168c8915ce290c5ca842302ba47e41448757285e12144e080c92e4909d65d68ce915222c444e18c9a8117022c0608274935b0f241ec83e907da27144ec89ad136a1e9c4ea88b712fe1fc439289bc93b3276440c89e493b318f49f2897f116e27544fe49c587da0fa41ec83f1079200d401c8a0713da271415a89d905be227447489d3150927663948a9a93ab1e9c4ea463d8e5618f44ad49d781f20d52089c1132cbd275601c8037079a5cea49fc93f2419274e01c803b0f561aa2483d4f324191d261bd931505bd18f6974803900761e8c35445058f8611d43a4863d095e15544838504802b005460f412f802a04ba0b9c01502e5274600a9272939f005491a49cd802a30d23bfc0150efd272e00a920493930054b1649c7802a51124e1c0152e5d270600a9474937f0054af849bb802a5aaa4dcc0152cb926de00a960c936300549404361802a0d824d7c01525310b3600a82cc93570054a8b49a9802a4f2a4d3c0152a09268e00a94e893430054a284569802a15a24cfc01526d1267600a93449337005496c4999802a4b8a4cbc01523f9265600a929e8977005425d4563802a158a4c9c01525291bc600a86f092ef00549214033802a00ca03cc01500f124363a7890c841b25dc106918709a645ea106c4d7041925de78f8f1d09a23c6a4b6c4d31dfd257e3c997690001256e3d1926c92af1d6c3a9828a92a748fcbe2494f802a256a497c4e908e1249631c977a80b7043402d403f86b200fa1e9c29307a5248e1e697cc8def1f0437b477d87f61df2437c3fb10dd243e3d29310921b1f044ab48ef8fc254d2472c7a72e9d238e309942287670ad41d948d38f4e340205ec533017922ce3998e268a171a7c285475d8f524eea28fc75d0a3d20261e588088b331cb4b30445981ea11622abc4930aad03de18f80f68837106c2cc408b81ba022a458c5672e9109ce2b3827291131d0465c488781b65e72441c5af280d21f62d794ea870f16bc1c343898b5e0e22436c17f0fb51bee3f086fa90c316bc79048598f564c22424c4012ebd20263d5955c8ff31c24b7e40978e2a025a3f9c015055a4b3a3b9c5130dd71b049a445138b5e0e3a1fbc34b2cdd0d76027805506ba14a431387390dd61dcc33384c30a56144c389875510121fcc4e9920f080225c44c49213101a2a843fc8977281e0fdc50089e929da27023f9c8130dd51dce1ae86eb009e015439c87730fe50f963d783e490531ebc3fa43e587ca1fd2407c1d11eb11fce034805500a2203440887f31559202640989a48fff1ffc30b861314a11ffe524862114ed1fbe2ae85e1068d1bae1ae86eb1552013c02a87390fdd1bae554880300aa013c1ae87ff0e721d54404979b14da2a44554806900d62ac437585ef0da617648f948098d061ffc027805506ba1ce43aa979b14da2a44554806900d62ac437585ef0da617648f447ef8fde200e40c8ab88fff013c02a835d0e7214a429584c30cce203c3f7c3f10fea1ebc034805500a21fba3f9d79b0fe61fbe3c487b527a11ce638187090a550d760338053003e01ac3f789ab14861ffc1ae8a2f0a6a200c55c87af15525e6c3fb87030e161ce4404835508565932404c053009e1c0c3858739066a272c4eb833f2ccd200e3f7880886bb1ffc3f7835d097a58e4401880f9572202640c8aa890071ebc39b935b036e5b3a3ffc7ef1562206c55447ef9022204c54c8773901a204c9b18aa08d1707740f790368c9b1e242e6463f9e22444c26991068b07443427f8f7e8afb3bec26a90748a8707740ec8f5a86bb19a41ae8a7b148618ac2a186150c2e28bcbc38ab886bb2034408881315424d8c1ae8a728a971a1c34191148a870154027868a8a5f24eca7b926e818708fc061438b8b5e0e2a283d2290a4a58fa26cc01528ea4a82267c35b27d912fe31b862b1601052e0e7814a89171104249846288b31454068442188ea517a204c9470a090f5e1cf940d07350e868de8fab09fe47121a3c7b10b2d0d0e0719606861700dc01a8ee684370c241839158834f3e5c7c783051f55052639482b3067e0b6a009ccc104b21eac397869306da0b4452b87e306b20ad41e5801328360eccb9b930926ee24e44a1816d053a48bc45083b72d5e) (ReplayFast.packedGroup 6 0x75c8124a8585aa0292541c0471ea929f606f80e51dc10536083814c889b11342cd49e983be075c841487183be075c7e847e583ae0774839478f8d3e1e54133838a8f0703d42a745cb81f6153a098c16d299e04c2069c0d31505107620e883e8a4f2594a209492897f1e0c43840d381a61a0c53e42099636206458b40d39d9e034c319862d097e3b3c3f487e70e321c3c3f589f313d23074955852d173e082497644bf9d9e034c3f487190e1e1f9425f852d150d12fe3f487910fca12fc4069336897f082494740d381a63a9476785270b96104425f45cb8fd21f9c54645279d9e1fa43f387190e1e149c296820901e227cc54287e70f221e3c38d87070fd61f942e5818112ee10b41ce8e8d249a0a8c12592d681a71e4438c870f07f22a2429680d304060e6a069cecf0e321c3c544852d01a61fa43f387e516362c0430b8eca81a707cc0f68dc101a6378a544cecf0fd21f9c54484bf151b18bcb8144bf8fd21f9c25f4a899d9e32dc3c883f9251d2a1e4069324950b170433a8ec6897f12fc5734a83950a1a3c5414a859d9e19f47064a678fce1fa43334393ac4a0e4c5334a838cf2385a53ec6791db5299e01285af14cd29ee2d783810f3129e6174967494eb29d453c829f0522455a53cca75229a0a548b44a7585260a8414e915294e7204c438441d854210724cec363133929c62a9880087675ce41d94a6f9eee421c0f1903094db408484481d71ec929ae53581e903a607947a44a6b88be07440e78f50801b0c1c0064a678b7657a2258c4ad0962073c0ea8f5a895b299c25884ac94cf3d7c80d81f12125298e1c894d494bf310c62896d118bd296eb0197a894b306ec3fb4a558c262842528c61527e9276615b89d8949f11a4019475b8eb62012526c555270e5e62525c5af0d365242522c61b2d7e49c49bc49d1809e2742521c70f0e3214aa520c7150e1a14aa51fcf0d05aa431a096c16d06e604b2223c2430d7e014c92b82e10976111a51ec1072b9528eea6e95069473157c2618608896307442584a3780ee5d2a51acf61210a075c80e4a338d260d643f187c32cc6277a518c25926724c1c2054a2fa282467c1b9901292371a543e185d50aa211d44b4891b24f928ae0a19091039e075c7b54a25a20a135c7874a218a6a2d1a50fc2d50185286e0798078942f179ca72815e942703c4079843a942318bc0c596d92809283602982a700f1091e123826a941344f480783732331281e962843c920f0f7c22e8906940b0ad41dc4a038f521eb45f74a018d1e1a348f349ff8f521a9a16cc2d90d460dda4fecc0513f7150429e8c0293f327e43b68769217127e68508767214d27de3b4918880272f745aa8013183527ce4f9863b0c6a18bc66d49f393e62c043148af893e718cc3168af093df589c45f49eda6ee1b2c3ed49eb85324c6a4f4cc891905279e88086a321e9279687090c506e63f8a4f0d3050d1a1a3c8e14941892656fa48bd13102da3fd2453d02b03ae3db2452c0770bd501b622e8941122e01b2300c32b26821c7a2edc4ab0c2a1802204c4c7099200ca1bbc37716da204c5b3437786ee27845974377882620143ac8b430e1a1c0c5ff8b6516ce48fc3db87e708122da437286d306ee5ca4b148b5716ba14f42ec850486ef2d0c58e8abb07f60ddc9ae850723921db48ba44098826201438687b70fce10241378399073e1e2c3eb87d50bb6574c156923a8813104c402875916861cf45ff8b6516ce48fc58e87b70c4e229455d97292c522d5c5ae853d08ea4a1c2578408914b0adc3db83fb01720c5c45388a525164a6c9438b570ca24c9c5ae9671169d278e15b83fd076927861ed8b6b10322d9a2c9c7990b26114c00049df8d9a506a4eecef703ae3b8a4edd1b3202e0dd48a349d98e8a20b24eac62f2599272640d8c789203154c255845d08165ec44e489410ce6240426d49c988ba4d7c20549c78c2618bc2ff43db87b6489a4e2cb7510362de22edcbff0bb5065605382c3032926f640c8bfa936b0d6410f499997b22fb43d68cbc88931124237498f821234a2494c0db2af120d601a80e51069212e34a847516f92116b0484d310892006164862d27491efe164862d2de9178e5f885e310362fca2f1c70317e22064bcd8bf484970d6c1c340bb806e05ac0748826801b0a44a5a884b0176002c006824a8b9305fc2c685ea890b081cb12441b87fa50ea1f1c43505520e1a164c62d0ffa23444c783c51022204c406920f028a0b2440086f90e7a1d3cb5a83af17620f8c20d8c3687c70f8c1e494a3081e48e43719717133210d21f1c3b112520d5c58a828925e90b26316898f1022204c4068145078a1ff490788d112821dec3e082c907c64d8c3aa869b19da2ec42f1941d253a0334365865d1a2649bc58a8c7712ea12e461b924b16e6495ca0d97c117f10f8e16487c10ef62044409880d028a23443ef83af1762327c2f184af2da224b4689921d16e658dc61b977912ea0f242e442c98c5a263c409880d078a1ff49078811028a1f043df87572d6a250414491f907c6121420789c907320b244e043e3a9461b2c67683e319be2d64b93941b17bd1efe953936319d91e0e40887828bc72034666932719d9172658a851f846a104421b448187b20fc44068813186d0f163a387be84eb5a7ca7c40cb8c4e032c9d68627019618ac317923d2f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148e291808d02fe17aa332cbeb0d0e2ab2291c08d192a58942b8858d1396148cb01851d037606fc57986ed0d0e1992291c9cb011a3254b1281bb037e2bcc33293630a451996889907b00b642da291c08d037606fc64a8665139616342b8962515b22d0c54385230d0e1bb24e5c9cb2dd63254bd54c858eda08324e5c08d0b0e1ec464a96250cca2b5c0dd8c85009e272a62fc32717d7317c5f546ed95e6435c78780350dd932560468c9383764bca636c76d21b12db6730876d1d912d967bd8b6503a2073c7a94add946a3214543cadd16da2a1a62fc76d18bd02360469237114a324c91f8c6c9887310c4fc4c93811a582c644c413087532163b68a3499073e543b48fbe98eb1db47c94c6d87da0d52633c17b0bd5317e3b3918c97d7461c3b491ec979f45145f59014811b2f3c0468c49add65eaa5b6c1d1039e1db47ab4add8eda317a51aca35189207440e78f4a95b32db456e861715b131267b981e32059296e0798040811b0fb45e786650abe1ec43f38c4914b6257c0e187090e22023403389ca98bf40dc7be81e3211931265e78a5b0e2210b44024c43839e41f25fac7d5141a0e72515c799072227043ea806b29a9203e5fa8a2b101e4242602c1e51f4d2f3e2138c04960f2f3c5834c35a6064a22602cc050bce1ec411a974700824bca602cbff0f622a5c3ea421b8dc601e20d3c21b034e30148b94099ae8e026205ed529017a1da472d4aada22e2ab21bec37d274130c6310861315fd30a681d81ef1efd2fde16a90c893d327a45fb8f5c984341ec8d1915d1f7600360b3800c983f0844adb4c1d89f200ac2374c158e0a1c542774c0d8e0a1c5427b4bd98976293c5ec4c05861a4542090c7950f2604821b0c3610711300e03485ea950701245414bf783b63f1a5faca2b2051255e121895696972d2c0ed81cf21492fce10e84f88437086c0d34bf18e0a1c5c17f4b1d8e124f62369c7032e3d0bd636b86d318cd05ae0b58b1c85cb0b9417a4bef8e7613d25f6c2af066609141354bc5abba576c0d54995932a14aa5e0cbc50c2e2f02569c7ab0d4a5d5c49c4acba15e471c0f58fa6957b2b2c56983cb1579026604c89c097b300cc2b18450892312447ed8fdf06de3f825ddcbd9177640241b9913697d70dcc8d1443387da266c21942ed83860bb40e24be997923f9a331cfdd0cc643425f3d1151efa140c8854bd997760dc41b78ff097a30dcc0984bcf9ff2458c1b991229797279487b81f526023dc2276cc3109da34325e4d0e306e643225e1c17125612eee896900106ea464a5dcc04d0096011c7c64b7d80522df25d7c3ed08652ea601b803b006a3bba579caf317512a0e0268a82975b16f4a5c9244963b2c747e581671fbd1bb63769103221644148898f0f21c640dc22084d7053a059c9c946ed809a012483c441d8fca3f12167c6ed059e01dc9ab430b883a0c2a002c4d700092bce0748af297532bcc07680e51e1d2e8601b8039006a3ba25cfc02b2cfd191e3239688965f2cbc8684abba06e2aec7a44a6d9f0629b481f4b91a0fa07648e44a6d83de44024afc78712bd117e536845e88ef1e2c23b4b7d805a06aa5b6c6150c462bfa5b5c70b2e310486090899296d328dc2f74b6793d23dba456c1b7036622b25b2cf6703ae408a557c1df1e8d29ae0748aae88bf117c5358f5f03de406a004c009155d22b624888ac969740740ea90509573073c0ec81db216905ae0b58ab8951305949688230801f40dcab88fe6801303b4544400580120014007411580fa075c08a955910f20cfca98400f807620cc41f84d72bae003c9c94b2f9e0e434c81690dd21b22cbc7b9803502ce127c5a54005907e00125aecb5b22fe124c8c24b5b893e12648bb4b57848e09ac34f8798969f0b4c1bb450d85320dcc2864b4b906601f441f95d6968b221412f4b2f80922cba4f3c9e721892bee02982a500f12b865a2904106ea4152248c49106e20dcc861430b95f63fa41858f3d1f963b9c7ef8ae11fd922b64568fdf06de3f6a57dc0e101d63cf220ec53315e21074a49885710822d2c57d90e51e12587c7ba4b4ba23e3e0cb0f8f14883b14cc578841d1e912d161b8837320852d0e86b90a1039e413259bcfdd1faa074479f4a018cfa2802588c81910362ed2546cb1115192cbe0238f48964b409c0ec90b09647312c5394b2183c6414a581c8191605141e91f8807100a1c0c2834b1d82da05ac0b1902e93bb27747834b138936118a583cb071ff1286e0278a1a96232c440e881cf1e712c467e581e31e7929b65358a6d03ba07647a3438584c60e12583d44320992c0e40d8b1896031d9c8294afb89460a840554af98b5e1f62579caf301c603ac78e4af39e0e039c86b4aa5954a3dcc06d8f0695e32bc457c8af295af150429e8ad695cf2b9c7be4af981ce03847704af39e1e036c7be4af181c603ac06e8ee4883b011c01b8ef5207e40ec817961f02da1072573c68b21f12b86b0f84a30092059c15092de958f075c0ed8f98958b3fec7fc8eeb1fba3cfc7fe84d5286d2aee77a903b07ba40f255cc17102ca3f3255ac4b114692abea2d94571f292ab686b876721b92aae7b9902d03e2436a552c0e301ba3b8a54ec4cb2c392a664098b78843b08742a74a958e0e1c6427a4a91887a060411d80788a1b05b42864a8d9e763f4c0eb8fc89513037c7be4a879ed2) (ReplayFast.packedGroup 6 0x486c2db8546801300240de92f2909b01340238fb68b6b03a40759186814b029476543ab87d2044a1aac7d106a90dfe38787190a610026649800886ab538c1bf811286531c1c38c84f6844f58cc6064009846a00240e1421990265472108cbcf202a16d483d41ff844216fc1134009801207fc10a843a81635ca4539400980120ce4b948009014317845394009ae5206641f88a73036206dc004865d09f606d40e6859f26c610ec10880a1064e02c433e8aaa81633dfc7f4903b1e2202c44b240a1899613ec2cf821901422aac33e8b0681431a1c33780a08433132c27d859f16d20d52004c00903fa084421d400983622e3c2f281b5039a167c21d8219082a06dc00440a58eda398a004d363020618fc03c80090996317c1938a0d075611c4642400982d60ca43b686630012445c55d8fe705562f242da40098eda0024118884d10f20cfc41e8b4d014a3cba194c00910c62b14194823110ee21e442e883d12ca413477b961f1e952e3e2a680ff25e52da63438862909b1a1c4268aaa965f496c5974b67915608c40b8900290c73c7c8278f971ff6587493f8964909b213431b862d171d21365d3862b172902867898f811fd640f44b2885f10c620f442680a1067e221a5a5c6130c422e92563cfdd158e4354ad690d2960f3dfca378f10944b462c3b491f493ef474c3b4917290070e7c330ca0d0fa918fe409880289cb463c4fb91ee89ab20644098b1a89a7199c33584c32c050f7626a91eb1e66134c8f0432987ba436a124c32904910f7686b8f0721b20f747b942f585ea1982197c45300020cbc19584e485170a2c31f44d589aa3cac2688f3089ab135426b91dc85170a2c5124ac79fba04248424ab5a306459c852918b1ffa45f40b695ae955713e47e1918b1e66469488e907f02e20452552c3d107963022543d00d20060dbc7f94a7d8552544c9d092f488131024b014a6b806e4c6a4fdc7230e520dda4f4cb69202924de07a938a8cc331c46354655858e597c017846e8c8f1e2c1ce460188ee1da44f491208a3b18048df447788ee2aaa27cca6b154911de563966d20a10c2e0ea81d11f8d0b9625884ad156a1da45b3400f801e1eda046cb4b2ce5003e046800f0366003c0bf85eb011a003c28e858d0a42201410c8c410a3a003c2c6808d036a13e40d694a708790b3e86e905303ae3e6a145c4d509a23c3210bc2ab291d003e209800f011a06bc0db8436801f02340078217011e27eca5c923f019d003e4fd82cf13f61474172808d2b8a1f9c00793b7175a17a4a5c94bb039649e44af854d0eb21954b9083bb16fa0a2c185847707390c2e273858b0779003e28e84f9011a24dc4fd93b705ca57142f494b9297629f4a88858b24062fbc136800f150e2ab45f58647082e1a146418b0703ae2064276907c801f27ec2f4851d05ca54442b8808d276e57145ff88191606003c276868f17210a2e91f828a85cb14744fd866129725d34b6e400f86160b94007451d93f617a419c841318da147432a97208a3b32544fd8bff297a31b4a5c851d011a57149b68b0305ca1a3c343868a992b27ec9db4c6d93f652ec04695c50432279a624cbff24b210ea345d1c50d163eea621c7670eda45c2172ca6d0ece2b9a04bc09705562f1464e82e524ae5352620c6552f55308621d81b1086930161f68a3697d31a0c347852293f7104c4fd4b078dda2c1a5b4d1a30a1a45124fdc9fb011a5714580cbff2d6e272a4fdc4132966229404695c513cf2ffc59f47e595ae27ec6208b8907f61d9c4f387e51f5d198e1f681ca884f198c3b68be88467117c2158adc811b08cc91b808d0a9a51fc62443559e0e51bc7b9408d846648fc91b88a5084e0234057835519122294601961094fb12f49e94427811a109c11997ab244213e42b5846e884f08cc21388a517fe17ac0bd89ca8467023495a82332f5529ae0748a7c94c740543b68ffa85fb1cec17e42338cc2023453182330a9a29ac2c690652db929ae0468a63046a0712119c0ad0466071a531c66114c61534535858d037e13e2535c95f08321f9c40287030e2252c42779761037a527423497471381298e056823303861634b6e85218e065db2004ca6b00110eae8c38a6301be3eea046d6e7011a0eac4528b69160214825b4c3ab2c1514862908b3e96c72d0c8128f6903de42ba5a1cb43180a3d5a5a1c1e903c641aa59fc41313952c8656b87670eda2c847cd4521ab4600b408c84130a4129de7c1909503c640fa1d5c3ab011a29dc580c419086d29de11a83aa944f289c30a8a7695e72cfc30a8b62950f105c1aa4a639842461a515c0f90081026655689f9039e02643b68b0081332ab45a187691885023604688930131272e91f83d68a43254c1cc42ed80d217ba04cc08d01324edc176923f16d10f8629083e08133023404c85e88a4731b4889451da78617ba04cc0990757104c40297210e22580a04cc235083210ea046c08d02fe17ac04685230b0e1ec43f380992c064afc38884c9098e147451588048133172404c842b2e4102660df81bb027e161c3f3947f084e20145ff89cb0e261c44386848f075600942288098939706ec3d8817f2e8e296c00e4523992a023429196490a8e14442a396eb2e4205fc2f585870eb21ec42a7806700ea1f9c00a879914c61f52376c81919750f4e86c903b1efe433c872830707a5)) (q (ReplayFast.packedGroup 6 0x6400484c1046513e61f481bf0226011c19380a48983070c2079580896f10b400c866489632ab44fc809903aa16fc272443f836e2e7cb4943f787da0fa4216936300321784004859f07ee1954b6f84d487ef4d8c5f580a50a4616d43e88b5302262d9c43b885d09aa298c91f89650dda413a1f3c79707310f4e7cf90588727039454243858c2629c21bfc18509610d063f096cc8617190cbae42af87da0fda0a5c16502950a3e337854a84930a3ca3d42278c8621ba0d3c3e70709053615189568293130445840b78c5e140205ac7e91375011e1ec8a95183a0eacb3e81c28033178400c80471896025e40980c4808f151ca5b822680334d8c2f285e10012053490d8c4b012e16fc2e0804701ea27442a783e907b20fb493497a709aa02d40de842d003202dc50682ab026a428c8b981ed231504d609a814903da3f6478190ab21320b541b98b2a82933ca4517914105aa2caa09ad0bb20324694799915f143e452205bc9f7144a07b485e87692145006607a85e513a2486cbd385e124d2153c265828d0b7e4d8c00c82ab016e045633790a51ffa459c4c79126816f2d343e283410cde045405b8f0505aa426a08acff505aa3bca05bc0b705aa263c79240b7922e44c478c89ef0751006690d97a70bc249a407a854f099617944e8851b0b8216fc3ea8785016e045400c84e70cde2ad200cc0f50032092208acb4d0ed219bc8a582d51e6d02de151826b17da566a05ac4cb0a3613ec2cf8115038654b41c986871c0a362c70485792b65011e04b85c10b7e053490d936318964cd427d85330bca17843e2800907920fa41f69269061604d40de964501fe06c421689b1099612e41468531246227ec39e94ad0eaa11bc018843f04d62e840238219034e28344fb8a2503da07d47b54047969a331c53a8abb0d2a0acc0a480b5016e011c03086d50ede258c44d920905ba027c41f883b255e12dc1d4909c82933e4479f8f61131e3e12023c047016a2da40fa81eb213d04d600485e1029a486c62580970b8216fc1bf85e506160fa493483ed07b201449b187c5079210ec5a98149109a26b409a81b7173e2df427c846f04d62894157876916b63fec8b289eb22490abe88f81df1f8904d642681c301f654b403c828d026a1da45ad8ffb22ca3e5c86c80dd263505261fc926900a20c9c5a684cb0a8a12e403c9231051a29d455d82b3072e2ee4157824f04d605240188b7d113211bc59b966b11462d7401b816d062a499c06e8ac686174d8c26a4135a23e0c2c85e4097829a179404b80f50a3214542e887890f2e2fd208ac0f50876070c275851c812f025c07f842d0bca51cc401409780124d8c0a68c4b09aa0fb41ec8135101e06d40db84f902d6025c3e88b8e812f203c0da8c4b24364d8c2f287c5087605ac3ea8115066a16f428b8097047d0cd67d28b911555045627c8d811b8e384c73181151aa908fe92e840f07220ca486783d3047e432a194d6771032204cbca8218826b00242f09363029a486c62584d507da0f641f48533064e151409a952d037e06dc5b28a8d0af2204c0094135a43617849b187ff0bca01e4146832709960fb45a6800909f6312c26a83d907d20ca43e88335036a2e7c5be846f04d62ba45d4816b09f216f45418687165e28fc8848769026a443a19aca350ed21a1c53b432989f24d8c3ff843b07f201e414683ed169a1ca419384cb07b20fa43e283c90faa1b2c50686e3198e1cfc3878185036a2e7c0b5846f0a422fcc194870b023e0cd40d58a75157601ec1ce847713ba1dbc1ab8627013e258c4b0883f24262614957962b12e20ea46168859177d1c3e1f681c3146a0eac53a870f0e360cd21ddc3bb03aa07846ed43bb9d56074c6f643939db6384c0ea8de885cb29b47d281e103b641ba0a6c53326c61f14004859f0a8e57b4a5b854d2956247427c82e50fd21594b888863097a48842de85bf030a06d454183bb07d20fb40d088890fa209b40b58ba109aa05341678ad324b6434486a849924cd05360b584f90ed20e4c343925b21d23fb481f83a92bf60532569cb9510321a1c40991252cf63002444c5bd00120f249b1843b0faa0fe436584d515a6103c44489fb0ede08644b189612426228cb158b9728562e525cbc81918252cc640c8c3e95a71b2c1fc80670eca103c3bf845108a6086419f8b2b06ee2b4c40c8b30972b20644098b7a87770eec61042e5923a32241724b9183b6077c7ac4b8facf20e4e3b48fc51e6a447c08a908085cb57b448e93630bc2002433482e5169619541f68393141e29d25a5c66925ba3b6a53acb4d067e2aea1c9cdf71ad2077c73342e5801219a4af6891d26c6178421d8a75036a0eac1c987d105ca135253ac91d2bda52dca55843b001219a49b183d907da070c5be8a7507d209945a98b4b1556135433e8fa49697247433493630cde2064343881321ee300253ac0090bc24d8ca5b891d08760f640e18b9f07da19a4af684f929561f143ea85af169617041368ba108de0e5c2078a75177213545c78a25103218bc31c8c8c971f19a45a68abb067e2d743378b699ffa4c6c8b34b4b923a002433495ed26c62ba630084d494db5a1488e441d883a29b232acc3115d2185c576435586aa1952287c68f238d092628d89d10a1e46fc28e824917d92c1e0ae8228958b069c10c4abb96962e6c30b8b9690c7) (ReplayFast.packedGroup 6 0xe864068ccc803b0eac40683d907da0fa49b185e100120f2461b8bf916e60d6415a801d24360e8468182350c26284458a401da6c600241d583d907da0fa42f083c9193e18dc1da95f70b6e0074a7343b5a6c6327c31b83d907da0fa41e483a11a0608d421686130cd20dfc8e8401d86fe16f40c283b50d9600721d5c3d907da0fa49b185e100120f245fd8d2d1872333c5ba83ab0f4e0d643108185018e0fe4a7383bd046a10ea20ec74d0e6a0ad4a76893317c21ddc9aa43bd9a0a30e458b818b07550ed661b8b7306fe2c5464f82b5076a1d344678be1115226441e2920f0d8e4e8c13796b917610eae5fd8d2d1872333c5ba82b506b218843dc937887434d8c61b8bf9199a2dcc68182b506b2184c50892f316290dfe61b83ff16290df661b83fd17610c6e61c8b1707f62eca172cd2d1872333c5ba82338c422542108caa903572034550416b8c26340a058c6171965025e5d98bfb1a5a30e45ba8733007d007661b8d1317f24ddc5b9400980120074386842b100a025a050c2a906f9016e99d831a803b0fc400e4041809e296a00ec01d00820fb400480f7189610ac509804f14e617941bf4041803a312c050805b07560024218842b003a0f6462580b10b7e16f4521873924360c9c0208a7309aa117c3458767083a0ab43e886e70eaa0ef2058c041189614a42e084d524360c9c172405b801200741d584b9086210ac0208c4b00b616fc2de852b06aa08cc26a405b801200741d584b9086210ac0208c4b0a5214b42e08355026a1352020c65d01a50076004842b00820f640d58009085610c41d5859f087e16fc00e80b117fe5bb491f805b0bc22c0c22f8b7d2a42002421585bf073d016e1f683d907d210ac218832700b606d45be8b9f20d211ac97c87e50d16084202dc23315ae444c83d8fbb216e037402d40b1803a10fc2de85bf001210ac21883a0803b10fc2de85bf07da0fa4004842b0862167cb9481ff0162066400e8429036e1784193816a887f00242158431100e29cc052863f0852179429b899f043210fc26a80b91f7a3e9c0f08f7c887f00242158431160d06ae004842b0356010602087e72e52141a020ca13009e29cc2f28041133e1e2cb9980d483570024215843f100a0eac0d583558e221c0c0db84f4835700240d585b9087e1f9c1f483ed085620143888703075613bc98596ed2e5216fc218859f08be2c0c2f08655095a0d54215843108be14f410844ad90322b9221fc1ab0b7a16fc004842b08620eac21f83a186ba29cc26a84290bca267c10c80b907421a1c29e8ae687430e847ac81d91efd10fe1f683e9035616f42df8009085610c41d5801d044206dc2cf842902d614f40e68687206e3f94a218a7d179105ae578816b039a2a0c53e8ba1042214ec2c18a892566411414c9056885320644098ca6864b19e488941ab801210ac40383ab035616dc0048431085608a41ec8009086229cc26a85e1087e08ca0d5c00908560eac2dd85c12a12201c0ae80a10856201c0bd8051133e0f641f484310be206ac07c8a2b15f60cd20d5c3c9064a045c60e81aa864b135410c8813064a2e5c5e9835908510c9605c832517ce19e47c043258cfa0c92214cb97194e323c213c3fb27a90c9605c908b03a63db218cc319064a1c7a1fbc5e500790eee3d787b50be10eae00492c52f0e0024a538c4b07760eac004842b02022bec1cf43bb8bca29ca1d5c3f1001210ac0bd805102022beca538c4b14e60dfe02083358f160e620f5c1eb1ef10ca69118886859f1c1c38c84f2847f1104249847a841b062c1c2414b91d611ea09ac37f095a229c0ed8aae823f21dc08ac1650461040e086814a81a74b9429440bd8776385c6e781ed1c01006619f8b328013002434d8001068a114c00c80bd182a54ac37285e116da011e4e68326803300241a280191646007e0008453296e30342a34009803e0024023842d07e229cc40385bf1601011e00f800907e229cc2098c488013007c0048047037a06dc1f88b0314e612c462594b6808f007c02385bf07e21edc5394047803e0024069842d008e0fc40d8823b13f22c0c5398c4b247e201406a94b116422d0a023c0d3003e011c48e40d38cca007c00483f101a62c0c5398601189657b2069c3f107da007c00485bd2bde20645818a73247e49e458884ed059e0cfc40d8b76808f312c1f88a72803f00242f085e500324d8c00f80470876034c02885bf0b82201c1f483ed037a06ec0d8823b24c6283403c828d0556040c193847109aa029409a820c8207283440394b129823074631833301a22b1453a811481a7007c023843b0fa2179411d8802814b204c40c8c7e808f007c9b180190bc200245f580470b7e1704272843b037a06c411d89f924c6195462f81eb03da307463180d118ea2b2a023c429003f4d8c00c85e1001210b41f483ed07ee12dc3e8801f0fd2159490d96df2d1e2d4c1d5835d008e06dc1c880a5034215943f485e10a161dfc4db84c70b7a11c422840a5897a52c427894f10d922a5c9b6840f014a0ca429140a58d0e109c5958be91e1e2fdc86b404787da4884b468232803f12dc3e883f707b20fb42169363003217942f087c50012034c0db8047064e02945a9811f2f4a06ac0818335003e01e41558413047d034e00485e100324d8c21684b70fa213e41fb84c10b7e034c5a944c1885a))) (q (q (ReplayFast.packedGroup 6 0x43ec0f290388a97152c2c145b5857a549a2a5ca010a95160e500911b0cf244422abc0872b020a0c01945218a6e14821c4c35b071107760ee81d32fa1077685a81dd1ed914de29b8ab920560784810454b8d1219d488a453f83ce07b4819453b86da124453c82e9005241a229bc1d3039e41c2299c1d1039e3d3a298d06d164914b64388f44802f005c3c387050fea1e1c3eb84be8a533eb483881d721fd148e0d58c2921f9139e27397ac8a3f3dd406d8f08802f12e400b851f0ccd148684981e5207914767c5904703ae4332271cb3915e512b61fe926a88a31cec58e92a909ee0b0c15f8a4e887f5ddcb01431d895a10fa18cc4bd0986151a0e2c26905ed02b62af8346802f005c26040a98b5e524203bd1e523b627a42bb9014802f281c00b92210ada071c054856b006613ac05681c5097a580cb7887e9087a10dc18c8a370a3a050200bc4b90332138c0e5843d0202281c25e866b0a2e14442288031002e147421b852100ee04f423795e509ee4c2c51b870b063a0934a6a96bd097d14864d487db097d14761af813b070e0aa403c4017aa221cdc00b4451940e066433585110a2e189c21e833d034206740c284bd135e1fa42288bd909ce1c7c158852126c610dc3ed83f906320ab49f594d504de147429188190432300461f8745186a4d92291cbfb1a2a34b45d98ccf18721cac310803e8a3b20344098bb1279e33b2271c43d0332281c3f4952d0a3a12e4057866b0a2e138c16296510fb614869ac84be8a3b06644db866b08a3130c4db89ab0c0e114228dcd212efa3352287c7a50f461e9c5eb450b86360c9a283c68d1da514063f189b489f32a5c2a744f586b65d04a0444e58c1e182c261866a8983139448544b98972130433a867d223113ce15f803289e3157c269860a89df1a1c33f90fa88a3144422844e58d061a1c33f911089ab1ec49e244b98cde12e2260d1f10d1a447225cc67f0d0e446a256c67f0d0e43ba21fd1b70d1a43c2214c6851f4e075c83541ef9f0207bc81e4423884618843118c50884731dc30f8ccc8757104c5ff89cb15a20e7a192c67d06490e8663c853519410d7600084d709a2353a1aac355196a185462943558c26187c630431b8002114c0578c0c85d70574211839e850f4834bbf837a84eb07a40f79028841b2fe430b8be4835706ac0ec81d71f5506ae83781dd1eb1058e0bf858d0be10526000849f09263b0a00fc35917f100769b18149003a1c5494886510ca6193c00f835d139905261f6801d2bc6178400e96330e2a1c143c38009029248fc21f8c4b0faa13bc64e854c829300743c9878d0f0e0fa45ab81490bc258cc004859f018a07fc10685bf0b7a19a427d81ab2aa2000401d8275036a06dc0d88c0d064e39847178dc51d7e368c7088d530dc2124c0b1978084eb0044000803b04ea06ec0df8c0d064e39846e28ebf1bce3844370894084eb55440088001007604843b883271cc2371475f8da30dc2124c2ab8163292908362f0801d2c663b641938c0d037a1a1c70a41ff8c7610a20a4c01d0f2a5cca069c2870065025e2a992bc803b0f649b180d3012e1f9c00e85e100120f242e98431085612b491f8c4b0a0e201440396ed294e1c0c38885bf04ea13bc1aa845308be2bac5718afd0caa0eaa069d729012f4d8c00e85e50bc20024069809703fd034e108899e812f00242f085e5003a034c218842b041a05242de864f294e48a41758621101a2aa44cd809685d734b458a837d1762327c05c903505cb1a3c7d34149801217842f2801d01a610c4215820d0a7e266c0a48621101a025e18d833b012d0526215843124360522106c20d069e0d344cf8bc51436014422f89a4841b08344068aa918722c5c682831b1336062c172420d9a5a30dc6818b1506fa0832069c5e10012034c0ffc3a1199d034e00e80d30ca614fc2f284310856267c90d84c0829334b41be94a7193e18dc28790fe81a700240698d05101a340a069c01d0bca00241e484310856034c31385bf0cba07fc550899f029107fe2f282eb030a07fc079804115f6191a175ca45101a2aa44cd8b748293184c696837d193e0b2441592f681a7007421584310c260cf42f280090792174c4bd899b09aa052417587a501a616bc9ff87f1130225e49898927240e203437f8b7507ef1fec16d40d392f6179402083f701a50bae2f2842b086225ec4cf86130aa612e40c29698829325ec30985530c5a34b45ba87a526f225fc489857b08a605240ae82eb0735135600e85e5085610c44bd899f09830574b7944b99a5a0df440044b798ba117467b43ab8f4a0eaa258c95b0e5623bc4c043ab8aa64b24b68401d803a0eac256d23f26c61784004843f87920fa41f683d92dbe5ca4625832704ea4f9c21f84ad173232045758c172aa60fec37e44ada7ce312c3d287f1082625e440389270c4e24ec52f443f98462bf45f28ba307f600fa13ac27519990eae00e8c4b0826201421d87030e2206f448e84f484eb2ec458a8c37193e340c15b83fb0c26062c13a437fa42a106a00ec01d07561784004880d06fd10a63168afc877b2b6c29a8ae286ff0f641f683e926c60f2461b8bf9199a2dcc63b837f0f7e340c90d8c9f0c6e10721bfd36306fe0ed611a92f2875700741f683e926c617840048bfb1a5a333c5ba8c7900df01bc68a401d87564d8c2f08009003a) (ReplayFast.packedGroup 6 0x19e3438002802b000c34f81030d9604cc4af813f014e04bc00a89450bbd00560008003014e04bc69d84d7008e141c081813312be04e4449859f0ae2019c00a84fb025256cc703412f814e04e44e68003020604cc4af80010e0a1e1c338812f09ae05cc6ab87f52c920052097c0030ce2029c09c81030266257c09f8137139a1b2c28387050d3e1e1c0b087f5139e071ca4c84e3178204bc12d826b05b22a94ad18ad91ade075c6db4161808e257c449859f0ae20004033801509f6146409495b31d81029e02385070006040c099895f0272224c2cf869f0d3a04dc019813f139a15c438287872a4a06fc05384fb0fea273c27181731782058455286711bf905ce023869b0c46185468386cf19fd05863c387050fea0004ad98bc1154a3a1ca998e988273000c081813906ba0bd209cc69f0d3a000c081813312be04dc019813f139a00043828787037e029c3fa89cf09c61a1c7058dfd09a22a945e041338d360be430f86150e7e273425b410380060b4c3438e188007141c02380010076114c708800302c215c44af817f05a63b7424f813309963054606889301f6547c2cf80791bce0a3409c8dc5009205949b881028273167c00085bf1c9605cc76c8ebf010e56cc2818d7e826705844af82d30d3e1a7409992c5027204dc09f81bf006606dc053826a827304cc0b082d31dba0bec09c80750a9d04e64af87050d3e1a74134826702720e0c4d142fb8002114c35c82fa82670004283816112be0b4c76e849f0ae2114c382869f0d3a1e1c7648137027e00cc03d867b2a663afc22088451aa606fc09980a70fea3a544e78a411afe09ac27f86b90da1058670880030a0e011c2f493bf27ba167c03c80010dd23b7424f803b02c205fc0bd8da31cf2371408382a10bed1ba602386e88d9f1b3c67d44b7995e1b3c65842f980021a6c17c86130e7e273425b473f808e27341aa47178ed6011c39c805500a6014434d8edd1c8e3afc42a873e81df015402880470e721e3413a876b0efe03bc029869b1446287417c85d728a90bd6023869b05ea31a4b2d8c6e896f12dc3678c5a85f3011c34d8c4c85e71dac023873900aa0144179891f103203bc53442f38ed6011c39c805500a21a6c5328a811516596c07742d78a3256ea169c0471ae5031e023869b1866031a05fc0bf008e0004229869b256e0bcc74e82f518d1031e023869b189d031651386170c462862023ce1f008d030e1e780c6808f27343a5804723ee060416b80ff00f21c14414800108a61e543c3803d0faa0a9c155854d043a0e1c0dc81af12be365cb058c4b018a030c409820c81873a547308e791c8e38bc6d18de705a6030a16bc0470f0e47dc3b389cd0e96273c16b42d985b23a6216bc00108a630543828829008e1c5c3ca82d7070e0be43c081b90f260d745e08b1f154a1a0c74547938e2e1c1417c8795070e3a5473c8b6d1c5e485c1b78b268f031c5c38282f90f2a0e1c0008453182a257c6cb83271d2a39845b68e2f05a62c9a3b3c7f30fa90b660008edf1aae0b64718474ba3ee007402381bb12be582a17dc7170e0a0bec90b8376891b1e0400042f38002388c3518e9c808f578c02342d78d361e1c3a587d4808f011c21e41b78e2e1c1417c800108a63a547308edd1c5e1ae45a7412185a60b5c69e4047abc6011a033c54d2c8e019c00a40478f0e1f540008453008e04840df8c0c8243011c17987052f36123438b81bf05f604842718687252d04860da92be808f47dc00e895f180617ac0bd80470002114c60681b70ee20482023d1f7003a257c60187052f36011c246ce6123ee007470880010d361a742468ebf0926013400187c5007639e40b892da8bbf2fc43b380008a0f177c34385068f0315cc2bc8da08eff000450a8a4708ba297233dced91d9219ec708477785560e1a3b3cdf11bfa34ec16c8e188e7f1ad4530473980d61ba238cc0a90b86497a2b1c5630b2d19a633494e70cd51c3e38687cd23351c363e587c923291bf6bdf90de8df7407c0eb8f628def05e401646ed8f921f348d0429795ae0fec5c4415f853a0a5c89540098012003a08ccb032bf100b60af802d023253ea373cc43236a1da48b546e5803a1f5a371c7810dad18fe4bb85cc842318fc108401980322e1a2e6d3290b991b868a0917305aa3ca236bc6c125251b560b681671f9d1b2601985692d41173e2e7805513411b1e16a825c8bcb179403c45a58b4a4652132c2ab04c9169680583732271010e39d80428b4316842d2468b84b21cbc16f454b8a8e152a344c2b50fc65a6a260c54709810ece1d993768a6b14d4bb94665895e5e64526892d0d1253ba32ac5550c521bea323cb2910222cb231bc4bf07b630e440d8c3c8c5b20346764483901a2fe2069d6c92b92120c06943b387f20eca16ec729067e0acc16e430d861a4fda258c69309610e2e0a6838a89c31e9c270460b8dae506a0acc4c9098e056401946078f52008a2e8c3590ded16f63e487cb23390ff62a8894886ff0ff41bf89668b6f106c90a84ac81bf179c4cf400d81be0032226c7890fa9051e2468147089914de50694b28a43148429b90fe82d714fc84481f3203502c6058862102d5164e4d3860e8b0700dc01a8eec84eb1e1c3ca87930b2502c60588ccc83cb07947d5906f03c642ca0f2c2751ed607947ac43bd95ae0ef2298c531211e)) (q (ReplayFast.packedGroup 6 0x4e3433c82108ceb19d45ee88e3178d1b4e2a982b506b220241db88cf11a24bbc415920d0af2180a368d29d272e5072367c79f0f421e745eb44178e62243a11bc417046d13164a3897287df0fbc5c18b8110324d8c5c24149858613140a445998c5e2bbc56f859916151b26471867504211aee2b480a885ff49440a982fe8d731a3c5dd46b584c6092a34fcc510d3e206462a469fa6c6314c40d8c50870716bc3f584070706220c096925e8d3b58d4a0b817912ba101c1ec823b15f610d2056c3cb06fd014602880ac84d30144134448d80a21232271c05109c50e0e028838281df014407742cd80a20b32015c05100551a6e02889948ac701442b1421b80a2086a2f2c0510bc919ee02886c881bf014406f40a780a2029a00bc051002d1146028845088130144204436180a20d82219c051086519be0288a9089b3014426c466980a2253a32ac0510fe500f6028803c8c8f01444e1462580a22702306c0510ff1181602889be816b014405a45f780a226da2f1c0512b69177e02896108bb301444d4456980a215a22e6c051133d1486028899a8a1301444cb44bb80a212ea019c051006501e60288078862709bc18942c183b63de2108c72d0a4101ae0e1842d03910146028806b15520b04108406b80a2204c40d821126c62ac2028c50900a201ac59f45bd838e5d940e545b587d2092a2cec6170ca9164e61b8bf907962dca2c8c7ad2d89155e3a797ca8a7f2644be544c3a7b60fec482921324d502b600b81ad0159035e27d80d710910bd6289813884d3130c51c87e92bca4ef417a82688a6f18bcbd9430d856e0c32296c67717fa25649b545218aa612ac9cd4043a77a02bca5594a70085143e1c0827502e61122250c4a102ea20c2285d62524d2141e2dd80a8850b161c09c416582ca517210ac2f70da616d2047c08f0a2a05a49328459273e08540c98285137113ce288939e89cf0dac0cd938889c7266c22844d58c4a4fba267c1550b9912de398850f0fe11236bc48078888f17640a2441d879628c21fec18b0c8612bc30243ef90362e021f0d32102590e2e083857902550e0e2d7899d07aa507a1b7c36327110da600793ea86bb08d45d7430d8f860c321a2c669273107de15b83fb03ee232c9b2433b8822034e11a83ed086d0156b64805501a50c5e9168413120652941ad962507150c2e30b80b681274ecc04980d683f7190c25787510172509c15b83fb03161df411388cf11a2167407488a9121221d42ad831706164f5c0fd8291092a05942fb4325856a0d641e58a54861b11d434a87e30aaa12bc4b486bb1102241418686ee86371a543e183fd130d0c563148555254a175430994430afd09861af826085f7030444342f98e8620b217ad2b5033a5ebc16184f285e7333c61c82d917f50bb61f4838881df267c50740a18a4203bc050426184c20e1a173c3cb08390b8605c88a912124f5c3b6831485b3062c3d28359079a1fc400d89790dfe5c32049c09302910b4e393873516e90b3616692b8852b03d49b6400180021c6213ac00114f509a600084e684b70004b4a40a9800202a210ec00107c107b60008a3a83d7000422341e98002285a089c0010225077600084ce83ab00041704025800200920dfc001067506de000968e82e700042c8416b8002574a0b0c00129c5052e000896e8293000438f413980021e62099c7410e8e347a097cd2308ea33c2015c02b0062131c378412d800257aa094c6ed0b7a473a090c70d0e1e46e2081c52d24c1016e914800101e6016a050c521014205ac55c902081df07840b540c7818e03bc0f681e103ea3d7a077c0c703ba424c0f48f80818f031c07781eb211103be0ea81df1ec9031e0ee90fe818b2b7c5778b0b255a2c6a05fd32d0a6d013e0278556814f164c30640458c260112050c1d50a7d01a62b084d480cf19bc192405385ce0282023c7ab146501163d48900802b06bc4564011853204b2001c7530bc500063c387050e2a000422980470006005403480450be2257c00881bb035a06e43fa92bf09ee0312022c0150006000422987150f1a1c143c382750e2e01143fa8cd1037606c427b848d257e03bc30a8a48808b0bcc00ac015068a011200ac003002a0604023800108a61c1407f821d0be206e44af4045939a011400880030002114c34f8c15064e257c09f81bb037252644e7835d163e09ac5e08aa5017d01160018015030200440238001193a4bac37485f10bde0aac4af813f037606e4a4c804509ae0d746a18d3d1a82351c2a6812106de312c32340458002114c38a8705008e005400181810be2257c0dc84f70376273c3c387f5027e52644e686e905564bac0088bc1163e2a947284015808a00543c6827500221234063867f1dad01164e6878d04ea0044001800108a621aa00ac345002212344e6878d04ea000c00084530f2a1a7c193850b181a0da40de88611b2e2f6c30b8bd480230b4c76e8047068a247a001c0470002114c34d869f000601ac02980550e72004470894251c3229fc607826707de2a3c311831b143900463438003008e1c5c008859f05d90046023873900aa0524028801100a60114000803b1b8a391c75f8edd02ca0a5422086b50296209a001c0470002114c34f85070006005418d87711326029c4af806727ba362437482670af238643c78c0f2a462f5a053c17f2c35) (q (ReplayFast.packedGroup 6 0x5b446538195021607040919269289216042bf8cf508a6174c32e96d51b7205a4111410b832a50841f68185032654f4aa285ff19ea0fe431380cd02ba19ec018827d05fe136201fc9bd008a186c3958023013a01540578a030d260d641e687f1130225fc4bc8913245e02940c2881927be0fb411a8bb3038223bc01f812324d232841fc9449077e33ba052d69700350276a1083ad008a008c05293df0139032630d82d8814b0114696872b0c360bca04ec18b2842154c40c8c01176e0d644ba88d11056271a02ad42104110116135869d18362f740098023008a01549ef8b9c80ab0f341ac8426808b2bbc34e833b0025008e0118045013a306a011c0c9083e029408584e72842032430c855300461b2c1088363271206140cf966502de329c02a8a0b1a59042e05294210192011461f810b122a4bbc47f97b51871042e06482110aa618640529421008a30fc0b7893b08ba1eac2c0857b032e23f447f88e91302042c20541978c32117439684ab0ce6136a0b7c45d0f5624b4495882b25de244c4c1840b0b02042e1ba84b681930114605809dac6e0292040c4b3096a2072022c0a5004608443d585f3008a1a8406489790102315ca108c7f18ca0f343f84081819225e448888f900460114351821104ae1a8401c8359014a0b443d584ab055e09ac2a9861928661d740b7857b09b6039c1ba84a5021620bc41e9579013a0204929410ba8422ada064c023008a1a8c10882530d4200e405282d1124e0324255810b14ae065c135861d079a0abc2709333130206340c785590609065e0858a570422008c0528045019248bc35182530d4200e41ac82d10f561a4c3f0829f032e21fc2ac855b0bf217d413584ab06b20f3415783b713020aec182c8ff1042136c26f883f01ce02720cbca570956249c3bc826b0c3a0abc3018981031a063c47f84db09be128c07381972af10a7e0858a570422008c0528045019212ac49386a304a61a8401c835905a21eac34987e10aaa09ac43f861d055e16ac3018981088606340c788ff1042136c26f883f01ce55e20cbc83f11b6208422184fd0d6211f2085c2110046011405280c90f56034e30c80c4819350841ac87ab0d26315c2a9922f0d461a8412785f318fe31941e682d90fe22b7c4bf89130af6032437f84af076e311c2fd939d18ae31fc6328c590cba11c48f040c986b21f842a9887f0be631941e687f112fe0b6449386cb240e006c2d08c59019220b435680d2819331640c286270ba62b7c15b80c91719034e639941d0c56311a064d6ad02ba48ac06485ce808b008c36580d3056e01140cb8b8c808b0a7c49380d305720aec37f86f504220d643d5804514ae294c135861d079a0abc4c0897f25de22dc354837b06f211540b6827b02160424301427b9046560a069c21101a6154c34f827b12f20c1213dc0d30aa61a7c39684ab14a6295c2ad855904220d6401187ab0d261f84917882d04d618741e689230fe20edc4bf818f116e234c1bd82a102da04ac428888d103a20dc357830f04f5034e10883590f561a4c3f0829f01a621fa14fc0a5042224e44bc829f08160c1613582af8c3a0f3425b429f98ae0904a108c7e84830d641e6931681a708441ac80a5245e0904a108c7f079a034c1d8424180461a4c3f084ab0e5a20b43568241008a09ae33a8cd484831cb43f08693095620b439e8211124e0d6401186cb0f5618741e684b70c0618f44c0897f031a063c97788b708161aa41bd837914ae332422a816d02561b14428826f04822072069c3f90be6315ca108c7f0e56319416c80d315bd065ea518c730d9a31e2052c02304221eac34987e1014a004c2a98197145a28a45a08c0b0e5e09641ac83cb056a0abc28093392d5e0b7c14f82eb04d6027c093883f06f6202444888b9116a0634977922f10fe1aa4a768457104220dc18284668a030f2c1ac82590e5e154c36587ab113a4c4c47488b70a022604354837b06f215e43e393e518fa4bec63f42eb856a0f2c1ac82590e5e154c3d58833107e0bac1b782df113a22dc28083790f8e29aa233c6b304f50dbe135809e85d70ad41e5835904b21cbc3d588090e92063c04f42af8db231e2135c3cb00fe12d43694197814a004c10887ab05d60aba052c2110f5602941ed83d90c2a0abc12c82eb19aa0f4489d826b048e534c0cb81850b321382175c2590e5a0112157c61516aa0316364867911c502961088c57168209641ed8c7f07a2186c1ec913b04d6091ca698197030a166452240238046119c10880c51272506c5a09421014903160118c5708ce08440628c0b07b631fc30d852f2c6e2d02062c0c5095e311c62b85530e461eac34987e106b221fc157936318fe186c29782d916820cec56f42af98fa1eec3de8c730da23162062c92718ae154c39187ab0d261f840628c7d055e302c1ac89d910fe2e343dd87bd18e6316414492a705d6311cb388ade855f0f6c40a8c7e818b315c0628c0b055e4d8c63f42af924e186c2979653168206141b740c598ae1c8c34987e113b22e349b18c7f0c3614bc1e682d916820abc062402388ce08443d584ab0dd218642a080228dd3119c33a881919a9119e2338cce8ceb0f6ca10801288cf119c63c452faf8e4f92233c55304221eac25586190a5e119c339802282df154c30c845d0eba05bc2bd421197ba19d45e38a030c32) (ReplayFast.packedGroup 6 0x3a2427d85032bda35b2040c6990d2a018471c8279111e214c0258007004a365401b8d310d2e26cc6eb8109103e01ec041807f1ada35140788203019e595c749816f005e0d9c2bc8e8108d60cbc1cc4061800e01846fd960b1cd60e5400380251b2a16ec0bd8d3101023a6c0b085f0810300dc0bd809b010223cc06c88c500f25f541518e2081031704742804d008a026c24c949480c30e5c73f8025071239ac0038d9502f6020403085bf1d2e0784455887710f623ac95797d51c42026c04e406182f6030403085ec818307340e9942d1bad020607580e91d12393c152866880c31f145e14007804a365434c86950ae201846fd80070b0a3a4c7358389011604c41b98e21010209e40858e39013b5dbc74d4081911e214cae38dd72b8a19c474b40079d02001c04080611bf615c40128d950d321a543498e6b011602743c580c11c720e6413c888f10a62374ae3848b1bae3a142e08c1e81830e3c5e88e20813b3a04003808b0ae234c434c8695019605ec0228693111e223446e88bd09160ea474287c50601022e6988293053238e4710839505e9001e0308dfb02f63a4c7358007051a0a7472786690d0a3a22003c5bb0236595c2b087970f1201846fd8571004a365401b817b008a1a5c349808b08c6237446c885b2b8e55ec6eb8007041e20bc06e8d6c81171a6424d849f09263a2474d8e850bb2051cb098e4f0d8235b471c97d7060e022c6eb4081804a0e22030c0251a6201849ba809c80c315c40128d95008a1a6434980c11d361954727817111b2018474080811c42057c735837304be1ecc923417181823a6c2b880251b2a1a4c42d888b02de375c0b88e81010238840088e6a82e3045c0fe94d91d0a26cc2cf86970d2a018424995b0818303042b880251b2a042c740806111be236442d816f11d6375c04d89b282df0114a44410b9a621a6434a858b0b0a39ac15080cb84f238e41ca8138818315c40128d95008a1a4c447889710a6221446e88f500c23a0473580111c42020474d809b136652246eb409b8d2e1a542cf85c11d0a126423d40818caa5504a7882ab006209142ef82fd08d9018634b869308ca2c4c26596451d11009669886990d2e1a54349809b010237ec749806124d200940dc85710b1a38e46a28e8104f2135c44788dd08c902760ee93b6813739ac0bd8d31051a0a4c14c8e391c42009413a80790b0e16ec91b4081821e011469886990d2e1a54349806124d215c42c68e81004a38e413c888f111a237443b8463091601747428231039a5362012c395004901860bd8d31015204fc2dd85ea808b01146fd81711cd501160228e8f02ea39aa022c0451b6a059c735405f8372351202cc1ad1bad011602c805f0d321a5402281cd03fa08141018dd71cfe35b404180611c7209e406095c080c301140ae8d31072a39ac0b68d95004a4f1cb05405584f238e2022c06100be34c434b869500aa541ca6c859f0b763a14054847b11e622540228e39072a39ac012816d1b2901560878d9502da39aa022c6990d2a09e201fc31f0479008e1ea8382803715d4a494019813a4d8c00c803f2c6e2cc461c4019807e015400d869d003230e200dc0810136008c3978055007e011406583d127ca2604989933905621bfc159801b07de061495c40cb813a4d8c01f869d187d02963f083a28103184c0224023807e2ccc5ba809d00460204065409d807e18da02ac055013600fc02280232f7a30fc30d8c3927be2ccc29786cb0d9a528c617409b807e2fec5df881907b63002040c73707c900fe0228023007e02745fd9787165a0ad439183ad0aa6280c26586930fc24b5c600861b0fe226044bf8979262622a44898bbd124e48bc0b48bd3010225ac1ab809b16fe02dc5678647062a2f8a04dc2b50e8a0cfca1382dd159e51bc18992f481031a4c39182b51406186c3f8897902d22f4c2a9898125de4c4c085825104aa48bc4f889f50ef6030ca0280a507f22b3c0c2818d031e08d40b784b30bf6020441288bd1076235c0c98b7f102a0b741d2809b0686027c87396a90a3e14648714193860610120b7c9270fc217f44ec86272c962dfa0b4c7e1095e0be2085c2b50e4658543b482da813b00fc022855314061a4c3f08359013a2dd43fd8aa70e5e0f2c15a810b1a5a186c3f8852f04262394120898112fe116c150887f262622dc3e396af14d60dea085c03f013a2dd41e587fb008a008c9a983f10c260c943c5913b162e0e3c97a409d807e0eb40228a030046132c02a92d7013a032e40c8b7a813b184c1ac855304b20ad4192809d124e48bc47896d1076e0634085889d262623a445b89812836483430589df0c820dec9bc86cb141615dc65387550d865074afe847319ea032c2d8410b813a48bca7682b504b21c8c34587d32d5e0dbc066c84311ae101204ec2b504b21c8c1ac8939113222d498b89d328365abc1bd8ab70db21b6c09382ea80ab5e1c011403f804650840228693013a015401f8d2d0e464f7c1f68235176e0adc309810b115223bc6538169030a05bc468882b27fa54f43138cf5082210e40ae80cd06a20f5a0b7d42127be2edc15b823507da30041ac83b907f210da0b4d4211a5a4f7c5db8745046a0fb405781c124d2104421c8221067a0e7c059831282170114a108613046a0fb401193df18020d64057873b0aa6280c4678915125a))))) (q (q (q (ReplayFast.packedGroup 6 0x1960028db50092011434c810d006e1a5c13d80831ada04ac42888eb00f61a542939597039a3a5cb8494cd00af13ec23f8e8480773a243418e9280231a6434b8538800f00ec74786930d2e001c008403b800e1a5c34980651d12015c6fd803b08c2132cb22403b80ca3a2402b8dfb030203fc03c828d0076365424f849301363a6c742888f04e2221473580811c41015e0328e8900ae0036002800d1b69015e01d8d95000a36d402b8e9280cb00ec6ca80070d2e1a4c58985791d25017e3b486dc80771a5c349800700763a6c24f805e8077001c34b86930076017e23084630c3e3a4a01dc17f0d321a4c031849b09263a2474285d91c9e002c6fd809b01fe223c13888851c42097416a805e801700146da800b001b073c0eb81db1bae35b42c48e96801700346b680f5248a002a006c17f0bb2393c0028db500762834735800d1c7100ee34c869501f6351401d8e39060e0bec13b403b81f635140028db5008a00ec288800a80771b0435e848f0062167c36b83030652053a003c03b000a36d447388df112a211c0038dfb00ca018c24e849b093e124c7478e891d363a140518e4f0116365402a80f501f635b46a281d7110e57cc181830709f61b8c71c408b90ba00146da80490d321a5c083808b103a07340eb807b08b235b202ac6990d2a05fc50680548147019424f8e9b09363a2424e8e8f11b2216c0028db5008a17640bf8d9507163a4a032c0071bf6237c42e88d9007600146da80650152365406080a30175030601d88d9000e37ec03288dd10f2001408a8db4817705946eb40a9807623640038dfb00ca237c42e808b800a561c6da4065800a36d40248045039e075c0ec8dd71ada39fc1a48e4f01d2022c03240a381c606cc6a2404f8d023a4a003c8df0076013c0038e8f0aee00e46ca400791ce225404d88d9007600146da8049008a001c06c80fd00ca0276727808b853a39aa003c08b1d12060447388950136237c475803b000a36d434b8695013a3a14af3823f08f23a5c2cf84fb09fe001c3358d6d247e511a04ec8d911ce00146da8049008a1a544bb828d00ca03b47278afb055238e41128e208117060447388950136013c2b888df11d6238434a869301fe01e42f8960b051a1f142cf86df047e3a6c0458e8481371a5424e849b093e124c7478e891d363a140c080ff0117283413880619c720924710404f91b2216c0028db5009e524c6ca404f91be00ec01cc0051b6a012434c8697037206b46a28dd700fe043440e4007800a36d402486990d2e08041058dd71ada0434003400b8cfa3a5a003c083103900160028e39000e3a3c34c86951cd60a4c13c888f11ba01846ca800b1d02127401c400b9cd6001471c82930d321a5413c888f110a01846ca80811c420e240038e8f112e23dc0278e9b10a620f402294f12a820b44018846f08da15c426580af0256351400580a281031a64349837304bd01860038e8f1cd61a6434a80051c720a4c13c889711ee013c74d888f107a05dc74986811bf606b40dc8dd71a8a00d403082ad0556393c4578e2080c31a6434a80051c720a4c13c88950096001c7478079136203642508e88804b143c1254011893a118c2b98e92800b001c7478d310d2e1a5434983951cd600942b8801102e63a0424e846311ce237c47088eb009e3a6c0028513027215743b98e931d0a11ec2d18e97090a01363408dfa800b001c7478e6b004a15c43498697072a34c400881731d02127423188e711c2013c74d88dd10f2236401d8177072e39fc0228e21053200146fd8a0d01b20194118804d03c2030474285c71d2d001602281b91d26351400280d9141900460128e6b000e3a3c6ca8389002222fc4a6804f1d365dbcbea8e20809f1a5434987cf0542129436f40119b2a15c4735869310a622140088080804b39ac0038e8f008a1a5434980251d361f3c15084a50dbe23dc46383a880731a5c349857708c5009673583951a621a643498025013a0e546988789009e026c01c8e4f004a0a9c735808b1d1203b4030408b936237ec074806180c21124740404f8072393c01282a71cd6001c74780450d2e1a542cf85c51d0a013424b847b11e623ac462924706da49a46ca8037017641846fd89b11d1100e6045815b02ba05542ec8e89015217142b38e85007203840738d6d009e3512054c0251cd60e5469886990d260272045c0251cd60e5469886990d26022c04ec1390152144c9348e211b2a0dcc12f8885117e5f52045c3951a621e2408d808b0072026e3758e84811734c40458e8901d603846fd8d6d040607b2045c0d9054e26c45068dfb02a2038c06e8d451ada0c7cac04039800e3a3c24b804d004a39ac0228d310d321a4c0308e8103d6092c7109269007236544178373168901860038e8f092e013402286970d2a1a4c01d959500ca230c47a88d908f6118c2eb8577074e36541b69268804b39ac698808b05320a7408d8e211c9e090c35f8061004a495a030c0071d1e170c0aa8e970bb219cc744402583aa18342b74007804a001c0308e391cd60e2414c8081871e3882030c007052639aa003c061000e319a030c0810d321a540308e3904f2225c47a80250d2e167c2df815d0b823a5c742960508fe3a2427d85031ada51ac14a81c081031a6434a80611c7209e444b88f50d2e02042cf85bf0b823a5c742960508fe) (ReplayFast.packedGroup 6 0x204c9b183f12c765c9c19c83db2842017c3248d190026241c5bc405fa6c65e1c3248c7c800b5e1c9b18005188a5bac1d78c7c800b4d8c0a29421000a2d24b758a98800b4dac38483f10fee1e2430781852c760d643909363028a1f8c15a97c9000a0edc40988cf17c24bbc989805f0e0203fc90684cd0d1503fe64896eb1a31017e1f8963b2e4e4d8c0a287450ebe1d8ca0d805f046e2eaa07ec541144103ee0ac861081eb1324019407580ea1ddc03c40f1a3d61a3c88e40ed855601e2075c3652c0103a6198905f0665039e549912f06ea465a071c2ab0bbd0386b2f858f0509037693088711e72076c08140d18c5a33ba065d4b709ed03064b0876e81774b1c439940481530ad41e7862f0316232418583b710561dd44c188b2814711d43e1807e813f155c325898b12fa2ef40f185b2813b0fb4040406d80da102a04dc0f505ad0246a008470811f02bc22840638a4a018a045c4132949020e3678998810310d401b843680ff18ac332407b8fce2d2a038c569267d018e079821c80c317840f4405d80ba1a1c34190ec80bb43c434791b080b3179c03c40459a3600646844037886210bc116806117fe0114a27923f12061edc02e87030eb2081c01b8119009a016437b96ed00c6206440d8c3b1a0e089c65140638cee340c61b8227193d01660228061085e10c402c923f0f6e01744818703006e0134103944f17fe1f9c1a882a5055a0cd40b58063028a048433b859280c72064276881b0a5a30ec5bb844b1a2d0176217805d00c10116217804501fa018a030c42f01fa018402280638472018a032c48317f5018e57d839880c30164218833d00bf12fca109359067201842968145102618dc4e28c7d1a32017c6694061903620445fd8d150c6e2dd463c8ccf00bf0ad420e405980b210bc92f4059886221f411a85af01fa10bca83838906b6092ca528a5907c6090c4a98059097d017604889e6806f508401b87f480b317943eb40578076082202ad2d7101a204c2c9404f90262064693404d96224f32022c3f50f1619543ea403b90222034409814526c62c5201cc813166100de3c59707073100d6057852105ed009605784e280370c7c9144011803a4faa006c5712c15002e2a28078800f0aacb27846e800b00ec0058d95000e3a3c01b8011001a37ec7498575000a35140d780651bad00160038e8f001636547498575007600440068dfb01fe009401b80051b6a041c01a8049008a1a6434b8695003609ec428807b00fa23ac6b6845900ae0342012c1cd002300146da800b1b2a041c0038e8f006e01c442f80051b6a002c6ca8853000e3a3c00d8e92800f001c0088d6d2bda00ea003c03b002235b407a80071d0a00946a280051b6a002c6ca8107006a012434c86970d2a13ec28c8e970b5a11fc47688f311ea207c44a886700fe259451e8dd7039a07cc6fd89371cfe0604181832d00f25e3c71c4011800e3a140128d45000a36d40058d95020e00d401d80490d321a5c34a80db00fa209440f889511da013427d8011007211e40068e9b00c637ec13c818101fe283471c404d8d2e1a640028db5001636540838035009200946a2807d103e217cac3803b000a36d401a800b1b2a041c0128d4500921a5c34c807d104220fc0068dfb153a5742003c0251a8a00146da800b1b2a041c01a803b000e3a0402486990d2e1114ae78e97009a12242cf804f1ada01f40f883c0809f01540038e81088a00946a2803b2b9e3a5c02684890b3e3a4c0028db501ea1524265804f039a079c14a8dd680ab00946a2803b000e3a0422295cf1d2e0134071891d1bf5013e0058d95000a36d44b2885f0ce220f46fd96072c62375a026c0051b6a002c6ca8107006a00ec02484fb0a2a35b406d807d03e2004201cc6970d2a126423c40258076001ca968e808017001c740803b009a163404580071d0201342c6817f007600146da80450d26002c72781010cd22bec15480611c7238844478895110a2194acc85eb06da167cb0c81408017016402e80071d0201342c6803500760cf40058e9b09323a14222960f1d26573c2658e97004a20ec01c86711bf5009601d80071d02027cb0e807f1ada023c6eb400b809e01340bf86990d260094427800b00f20154155888f1c422214363402580b20174027804d007600146da889500aa03fc6fd800d004a047a005c04d009e00ec07f8dfb00163a1400680f51ada001c7408d312be6221c2818309060e3a5c73f8e390b92058c2dc839102c1009601d80071d02013c026889500aa03d46b6807d0b1a00d40028db5009234c434c8697103a0414012965e80b3013c0268035000e3a0401d80051b6a012402286970d2a0164475888d00c2393c072883111c2017c74d805501fe37ec0058e85010211ea02fc04f0d2a1a4c02f4061809a05fc01d8695020219a457d82a900c10166027804d006a001c74080051b6a012402286950d26252c41380e301ca37ec727865502c63a6c3e286de809f01340bf803b051a19a404e404d9d1e3a4c026804f1a8a016401b8035007600146da80490d321a5c086807f103e217c03881e703c63a5caf78d6c809f3a4c34081b91bf500de2cf803b000e3a04002809b1b6900d601d80071d0200dc01a8d951a8a06e46fd8083009e3a3a04dc5a70b523a5c2798e84811724bc6a240838b1a24ba040c59f0b91)) (q (ReplayFast.packedGroup 6 0x88e02f83268443017c99b421d80be309a109c05f156d084602f8a9a841f017c68d420d80be2aca105c05f15ed082602f8ae4840f017c561420580be2bfa101c05f17f1080602f8cd483fb017c57641f980be2c6a0f6c05f15a907ae02f8b0e83d3017c58a41e780be2eda0eec05f19e9076602f8c3e83ab017c69341d380be33b20e7c05f1a25072602f8c9e8387017c5d8419f80be329a0cbc05f18fd065602f8d2c8327017c5bd418f80be30da0c6c05f1a1105d602f8d0282e7017c68f417180be2a7a0b7c05f180105ae02f8acc82d3017c63b416580be2afa0b1c05f16e5058602f8b0882bf017c66640a78a120b2c05383c7098e13241b58032829b58942f0850a81f7056c2b286112c4203ea07ac44f0ada03d208ac05f17462e4c5cc8bb11582105c5c540e781ce2a1a07ec05f28020112054c2590f5624fa051c0fd166a14f459d409d82f604b2041c3c90101000e181867700060734041841317fe0204030809d0fb61f5400e88a528e605ec016409d88262ffc3db87e7160202743eb8b71066902763e8816a80c3104c3f380608107000c1fd86771032203415b87ed010601943d38359079a504c21388cd1a0a028c66787b10abe55fc04e8b75029e3452051c80d0c4255fc4914083800619dc40c880d0fda4fac2e980a3264e06fc0088ccf016234149ba87a50aa614dc04140a38cee4fac163835b0b5e000c0e68819101a1fb406880a31a0a1fa40a583e10bd616d41ce817f048634441c440a3800618d433b93eb07f6206440682b70c2e058405483c916ea1ad4441811480072064406815f02c6000c47d8bfa800720643f689032dd24df4b94873d029a2f34001820d17ca028c5ef414d9206022c0a685b482c72c5c56487e708261edc000831682bf206440682b706da1e9c1ac83cd02c605940b7817102be05a458b937d15c505c633b8819101a05c4b74841119de020400e970082e32c5cb6f8af482df206440681692dce2c5a0b4c819101a5ba420881691a2a55fc040823507da256c9798b750ff6227a0afc7e90cee206440687dd02de5ba4907816d0332057c667416f962e2c34209816d15d60186a0094b300c22c020b6c631123505a6310862310322034b748c792f42333a0b2c819101a341457e841326fa5ca45ff80811916335c67e823507da11d49798b5f067a529c247816527ca1a1c341910a82cb2604989933919f1058e1e6835906da206440682b70c2e058c0b2937d162e1044040823507da4bcc5ba833d0e664f944c0931307ed059630b87a7103220346508ae308265ca45ff8081190e325c1f687c3168e16749f241638c2e0f3440c880d0c5612c468a83cd095e12c42098bff0102058c0b297291609059667283ed16b21ccc9f2868912f1058e1e6875106b21e9c186979910560fb44c193e516dd058630b935082bf052c1b38365081102760af84130139057e40c880d056e2fec49186230c2e188463c8d05199e09a4021415d84b21cbc3d588cf119a4c4c45b93392d5e19041bd816d03f10566312814a82ab15543de8695124210820a7c25911d222dc143413184b60b14b8d412f800a0512060c74302d20302095d4f10899042e366831a80ff50b4b1281c2800b206440d800500fe30ecb91812a80ff206c002812b0262206c002815d1a460564095810b19e2053ca3f8ca30a7a04bcb74807f1a0d053e085815902aa0c5c095410b903600140ac81550256312cb948ca31632053c08581bf1a0d0576b73812a82b304ac40d80050e8a04c20aac12b103600140aa947f2e5210646518cf1001e2ffc29e8d23025e08d403f8d070cb25b6c2a5407f8f8601fc33f850482ab1f8c095881b000a2c640a787b7120648fc31387590ea62ed46518d23056e042c683865119e204bc425892518f62ddc021c3ed0085053e1fd8131a47e2ed2095c81b000a29ca090c7ad2721047e1ff811d8316174208dd1cb1232277a08ac5210cdd04363cb8365023a1812085c10b119e24b41fe410b856e0b82017c73b015e0fb40e381c9047200dc11d8035163a13dc03c8263005e023c0a0402f805e04dc23741098a4259d2083d6250711041617482a913ad040e02f84be81ff0b8c178854d0b96492497c40bb836a005a02fc0051022017a041c9112d4501b6207808080bf001440d806d0c92017c1ed80050106514c61c83f117f650845ba83cb056a0d646678d150ff60a6c49c8943245e228445d83b70d1655ac1bd408380da192402f83db000a30e45fd942107e21e841ac8b7505a634543fd82b5079602ec682843f01060614069c123101102ee68a869317f62dd41e582b50ff60d643d084ab0c2a165405d913b19de2c5c123973281071ed42af843f0b36061422983b72e561aa2036c64900be00141f580831a2a0ce466782ed0496187c2ee8123049e01b2062c4130101020e40d800480bf192400297871391017698992ef0d260ad41e5920d28364ce43458761099a5daa009c7a90189001600283392f0e4d8c1aa801307e20f6ca109727028a020c02e8037047608d402f916d0eda153c8d8405faf922af459e8b6116a227541bb405d86aa0174be48b3d16c22d44062837680bb1fdc02e831d27860eea009c33926c60f6c60c8c2b0f525e1c603800501a63092002c3db26c60514009800518225bac4098c3c800b0014009d363028a) (q (ReplayFast.packedGroup 6 0xfe406802d00120cf41e48053007e0ad4b9a88cf26264ce440981ce80cf00240814053901a0fb4027c81302c500fe1f4827c805b0024081803f005a10ac027801d07ea4a3a027c81300120fb440681630fbe006c313842b01a21f041f4827d07b2063c056835903860d341a780eb009a05cc02784030faa52cc98e839907361e6c010866912ee03dc190815702da1a6c0e4404f806e1b2c1d981ce809b528c1c697172642086a01fc02d001200fc40c83ed03260fa4004820f006e0cf41e4827d04b20f640ec82b507664ce4365889d089a52cc4748201008a102ca0a8196807f00fc0048037032a34541f68b7507d209f41ec82531872094497883b2807f0fa401f800907da2dd40ca87dd241e006c01b827d0f4e0f641298c3904a20ad41ac804d1a0a194c32b819919de32840b68021256a037c260404d832a1e9c399861727ca26041a08ca10cba09ac677403f8012006c01f804f10320fb40c983d907d2076413e87e3056a0d64026818d00a64c9c02240539032064c0ee8555008e083a026c8190c4e194c32b819903ba067c41c84a72c0608043d6816c807f1c9439483ed032500b602b80098ffa00fc016804d102e0022026d23f003600b43e2842b17fe00dc1d58005009a0fb41ec8a37037249641fd88d5025100b691f812f007e10ac5ff803700a600741d58bff02f60184452802c80a74be43ed403fae520fb42158bff007e48fc51b92f9269d00fe1ec801b0cb25ca4a3f842b17fe08741f48005028a06e433b801f040607240e9817502e61e840aa401b8f6e019c055842b006e00fc02b8103003656dc072942c8037031c05e80f307c20cd4152801b063e567407b80cf0eaa0bbc0a4403f80ce10ac01b805701420e7c1cd925f00a606d413e803f1e9a03745e583730cfa1472033c42b006e0fb4033822901ee0e7a033c0ab006e12e4033817b0bde17649a6406780ce03c2073c1b5030503963ed842b0fae546cb8b8c04815702ac01b84b881c7012400e842d046a08ec0de81b101c648fc403810b2dda312ca2385bf100a5d3407282370d062d8a072c1e50231038e02480ab803a040a025c1ff04a901269db81810bd608ec3d88661046a4edc0c085eb0f6201241cf809d0f220e62024c413001b05f411d8165023609f411a800d030217ac27889f30cce1ec4203842d00d601242e584e9015e166c02a812b141101260c0823b02ca17ac3d8817d001a01ac08d827d046a13c44f98667085a012407187d48093039c34189da8043333c406815e801b4edc0b089b3035e10b40be80370f8a06ec2c1800d209641548248ef900421b5402580e525b500360dd816103020614216823b02fa00dc02491611ffe3c048aa80e505220034a4980ab10ae21042f580790f62098c0a39191092a12648c9919b0556153c0f5912a809300dc0be842d02c21f140dd89b30daa01248a78ff705260ea445f885303d901260be842d136606ec36a87c5053a0ea40be842d035e06ec45f885300923bb40f6c00d2925012645f8853107a230c024842d047605f40c088350bd601e42b887b12926098c0a39007092a126480490110556153c7f781eb89960e4a0ddc17d0476046c0b089b3035e101c21680370826015417b839d042e100a0b5d20f078a0652062c0c50375058611d8181141a05840b2c41302050586a59960a82370604216848d058d042e625891c818b15f426b84d11df9002600481f88183002406081f880a30d1c27281b500a1030640981e8814b4cac37184ce801308140f48005247e0024052800f067a1aac209825f0875029691f800903d21d9400282072dce07ac34a869d00c207b40fe82b7014900260b081e90216312c104853d247e081c004816505661ca434996e703d61b3406080c4821707a4007820b00120594002836902d64df41048161023607ac3a98bff28520fe44f681ec801307a4002923f040e00243c5879b0b5e1ec412e816b03fa05840f686930e460adc052820b02164df4104410b86b21f8c0f4810b040b5b9c0f540a583d248fc10387451896082405280c5adbe0812004c1e9051a0024062428d83d21f5c00242098412206457140ed81da1f6a143ca6f0a661bea142d3eb24d103c614780f080eb01d457c427d80ca09ee40c881302dd04862a887c10c96048213cc35b25ea09de083839c84eb0b947bc427189f60c0c7d4893d2702511c298426b8f861672131c21b0fa9097e3ed87d707ea0e6c19a82a70ded000693480012c49097620693b484af1314943410d834215942fb8609021a0a0c16287112fa5095602b862f1a0905f611d817c837741ec4b6907682fb06ec04081bb035a512c209817c837319dc0c7417d846a06b40dc803702fa095c12a889313e658942e487c500f217ac146813f29660aac17b80551e4e42b48dd919922de46ac83380e509ae581c0b3825b918220fa12bc4d32c150956af0960a84a7203440c80031871094610c81c3101a2eca0f8c1f10581017e2e480ba809f017c02740d180be034202ac05f00a900e602f803880cb017c032404580be0112026c05f0099015e02f80568493017c2c9413380be04ca08cc05f0231091e02f85348163017c058424580be282a120c05f084508fe02f851a847b017c1be401f80be007a10cc05f043108de02f8ad88463017c96b422780be5eea112c05f2ee9) (ReplayFast.packedGroup 6 0x262c5de8913009a09bc4be80b3047a1fa490182ed0b6a23ec0af81230276054c12182a303d215442ea9233149602e404f847301ea072425687550eea14aca24800b048101560a5810280a7074c02985d30baa111ca00815e80a7014c10185f3003e06540e986330f8201341378041038601540c780ad2416047c0b1833d03d210441ae4055803e06540e986330082070c20392a3289658d40f486672b6e4732029c8fb03a615542f9801f032a1f04026826f0082070c0f480230802063c04f890d240602c200fc0532f56014c0ba947f039212bc0e984130c52019c2238145003e0bb4901812302be02c43cf8096803f5c8c0c7805302ea51fc0e481d308261f8403381450406007c3d08155044d014e209804d04de074cb7b81c900a61964a5f817304ae5b6c0b440538082070c20996f7039207a405c81d300ce111cb91818f04e20fec02494b90a9a035413a404d83a601340ca84130116080c03381450f424df411381c92e46063c3f1801f02aa05d4b74839906c6063c3c5841303a65bdc0e48067088e1f9c02081c303d209c405c83fb009252e42a6809d01aa3de421481aa809b074c31981d30f8201040e1804d0822529410192a3031e0dfc124823508220e7c0a88432809b014c1ad804d04ed014e4ae818f0082070c0f4840103a61f043fe820306b204742db8175030a13c410181e90082070c0e9895d031e1f041ac943d13161f7c0af8551043e073a020c1d3081e01040f48053040648fc0ca805b031e0ffc02a806302e64feca5181630d964ddc0e7406383d20ffc3258203078a2624909973502c6028415e834b01d2085202ad23f032a01040f4805b031e0ffc02a81d30c96014c101840f04fe0a24141817302661a541e281211312057c90984f12e6a058c050834b038a017e0d7843880b74b0c02ac1d3008207a491f819500a6080c0ba811f2f7a063a029c40f010201361b680528083103c01ec235007d001e2088006802b000c02640078826040c02a80150b5e10ac01b840f146e0e2412587d70faa0d6c02d8105007a010499381b7000e13d4087814d29b20b3c521822300f5016e08384f480ab00542d784130856040c3eb80a3071100562088014809b00844098200804f018c02d401784a6094200ac165002e10ac01b81cb002e10ac01b81c7006e104c0138349002a02f4215804d07a6017c02a8073014602ea039c2a902224e8405d8a6701c1017e01b8015017a10ac02683491f461a1c01b8015017a10ac02683490dfa0a647d18027002e1f142098f0b1eee40c40b3825b00fa036caeb805f21d501568618f8703ae410a013d327009a005405e842b006e103c02a81412d0e009c05f828680ab01cc0bf886d26de0fd40524017802a02f421580370156005c0d98287009b49a49939624802f005c209827d002a02f406380ab085600dc2488089009a015406783731e8207447eb40cf9f0e074484b408989221bf4be1837315c2075c7c3404d811210ac01b95c52b6e4c640bd8117080e0424a84970a802f104c13e80ab01f2005405e842b006e1f6c1568017009a05dc06384910d1a1692063c40f020901567ce90a8809b00dc21580150fb60ab433491ae802f0a1c0d981830c7e005a00ac407009a0d4c1a8842b006e031c02c85bd0826013402a80c706a20d4c02c85e5019e113413e80af0a9e0ba4209842b09ca06cc35c8014819f104c3f4827d06a610ac01b80a30b7a0ba407f80af019d031e026834b06a60fd43ed80c725f20296052821a819f1ae429d40c7882610ac01b801680ab104c026834b06a60d44215803700aa0fd43eb94010fb6031ca8d8017014b133c24380a4818f25dc00b864d24d2056cb854055882609f4026835306a202f421580370bca199c290817b02fe01541a480ab038101567a6837101b901362098055018e0eb402640c78826101c11840bf81e6033a05ec41300ad02ae1919580814705fc29040919032204c0ee403f807e020201dc03b073602043c586e480ef0044040403b81020fb400083c9100e197c99385bf050a5c8cb7688050eb21d6c5ff87c5087606f40bc823b0fb603b4ba684f90122088c03b83bd13fa028c370829707f6045200dc03b0102000421d80e327d65004994806701fa0fb40d8922109ca486400d40678102000421d80e30fb600241cd817907322ffc54b8a0c807700ec1ff804d8d3a018a01fc001087500b6107819304b205ba00dc20f032605bc0cb819f120e0802004c78b08760fd4372804880030f2419e80370856006c004802d039a00fc1ec80670156016c00083fb017a09441a7834b009a02fc063827d00b603440ca8193041e09141d940d190322dd401082b50c424f944c0931326723452063d25f0b5e004404e93ea80b700e461c4001806e10ac03383ed003600b402d80d1069a002401b842b00ce0fa413e83ed003600b40e680ab00b6173413680c709de037c0008a2e81bf039c22f40c782f605fc06389e481a307340558a3701a2040406f89e1003a17ac3d8809d0a45037e343868321f100060a694010001034651b81cd01562bec05e40c78d0e148a02dc02d039a002400d80c700b602ac08140c78012040c38383ed005a073421580f7017b0cd41cf86e507c102ae3c286e514cd00fe01f848080c7204c406818e80b7018c02d40a187da058a029c3e90405)))) (q (q (ReplayFast.packedGroup 6 0x8d40138a51031a486c0cf86390036174c2f0823f0d21006e0118021001a07644968235004e29440c6921b033e12a4002854100464c9c3ed823f0402083c3658606801b004c1e48915000a008401181dd010200f4107800d23fe50041004013800a0084009820100364c9ca0080490079006e01081d900260804901816f000a233c1f680010035004e46780050042076400983e907da00040b7801b832653b41fc83b50035004e011861f122a0084107801323fe06340ee803d006e486c0cf85472c5e1b2c373406191fe4bbc107926f07be1b2c122941d033d008e0048061004600840cb40619026002202fc3ed05f9016e1f6803c80af28d40268055867e0862026c04d1032064a029c71b05860afc35d404fa9e20932026c80b009d010601382210081010e14583dd03b60312012c0430049012e0bd85af0a0e04b2021c04300963d440ef9032804b14a42a181ee801700941f680af006e0bf401782bf0586002a012c0af0cc604f409b8024803f157c910819d003d010e02581e103ea3d22020c62f031900ee0c9833f03cd004611a8010804f0304011c8190011008620980670009007e9de83ed011e09a4a534017a436010a005c7b1035a1fbc024856280130134004800b007619da004c00b0012007c30b8016803f008c010800b0082007c1e783cd004e019409f805702050106005804100ca0f44b1b80268083008c9e08020806b0fb401a401180220102025c1f303e100ee01d8060803f007c61c4027803e2dd200bc01f0046333c0058017004e073400485f30096007c029800b0cce01543f88979124e48bc05b91bb07b230e202ac023003e333c00587a724062fea029c01f2ac6002a01ec053010100961f68024804f009c01e8063001500f6951823500b6002a00ec1a309e1005e99395668013002400e800b007a4fa2004c00b00be01340048055002e002a004c04d0016103c33b808102960004004405586c60152026c023009a008202fc03d0ced008e005802300be018e20c80670ced017e005880d0046017c9518c3880bf002c1d68023046a016e1298251082a00fa020c05300ed008e005804d00460eb402083e904a601b4128405787d2094c128979701024fac11d811a8083007c026800b0c42008c0138bfb00062ecc0208d0506b20f343d2805707f2016c5ba82b5116625fc4bc922f076e061402f8c792442539c1f38cef05125b1c907405f8016007c026806e80b70fb41a582bd0872085411c80e904fe178a02bc01f009a002c3108023004e000c5d980411a0a0d641e68aa715461e94a0580c3120a2dd49ef8c790e6213541158923130225fc0c2818703121be415c88ff00ae33bc90c8ca1074218e4a7f932f09ba58f422096c31251015e00f804d0016008c0018bb306b25b1c9fd920e804f013402b4023809a016c0058621004e58dc011801f17f62dd49f28979124e5c54a2596d71a09016e0d2804a80a7001c21e4027804e0136005803d0cd901060c580c9079a0d6437a86f3076e21ccb29403d8826019a01dc41900cd007e406800a803b19dc005c1cf007a07a400f818f003a05d4005821102e201040ca803b038608bc026403b884a00ea020c03b07f200740ba801f031e00f40f4818b070a057c3fe800b264e040a01ec411007700f400596e50076040a01ec1e90076020c081800b0cb6072400f818f003a05d42cf82110eb607ec0e1403b803e063c00e8175001600ec0ca803d03d2062c1ff8385264e057a00fd723032a00740ba83d9254607a402082c91056007c0058407283e512ca87870b0e3a02540c2819b070a176c019815f02d211a413980cb16d5010620093850385007e00e8175003e07a4112862b032a51fc0e4401f803a05d400586430c8a01340ca401d8082065400e801f03d2002c31c804c8083007400f863b03d1007600581bf0406010402d81850c9e07240298195003e07a402f81c32702100405c81a3031e0d6415b81f702064804343868d0d1e050c0d58fbb1f82001ca55801d0cdd017e181800b037e080c02d8053032a007c0f481a3031e0d6402f816304925cd415a881102ba073a02fc40f07da0d2c02f821480b7016c20380a680b7002c020864f00a6007c1a2816900a6065400580410c9e07243a6801f03d2063c02d81c307fe06fc10182e702c6018c4c68909265e02cc15e840f06960cdc388963880c706541ff93fb02d5016e005801f03d2014c0ca818f0082193c0e4874d0fbe159405c82b7244205a44aa81ce8083016c0e48053032a007c0f48063038601040c782cd0352101c06b4041801606fc1018359003e07a402d81c900c6070c05c856500e218440c284c3008101c63f487090e2212f418c8093048e3ef2031c00b037e080c029819500b6072400f81e90aca018c30883c3097a063c0b483ff05ce058c2b2861109921c44384840f27f603ec098807080c7002c02d840f0219016e90d800a80a7002c625801f001619449b381c303d215940e480b92a125c742a382472f19013662581c8808354240b4401f83325bec005c1d3003e06543e0804d04de01040e1863300a605d4b8a818f047a106c15b920b12fa262c4c4833d177a484c0058203015a4d940509731030a06540e986330f8207a427881e3254a057a005c01f032a01040e181d30f8218cc02981752e2a063c20d89892426) (ReplayFast.packedGroup 5 0x174c03a40299026206400b8023000a184c1f480350f52154c0078723006200a41af8361070e048c127857f274e27fa00dc81910261a7400640179032204c00b97150019005ea7381851032204cb8a8033006a1c8c022803f000a1f140df801b0042005c01e83590f5a0094024802d056a20241db8127119e23349779313116e1a9c16d96af0c821b6496d40359032204c0214013802600d2003c0af00a6001c987805e806b02bc0d38663047208ec03c401387e6098443e92030e7602bc25d84f7089216bc09d80350a420e04954871b0271003e00780128083003c020402d801e00b200cc00f003101260078230808b003c1094043801e083a01fc00f041900f600782008077003c0f34039801e0772019c00f03b100ae00781d4804b003c0c94023801e0632010c00f02dd006e2f0801a800f0fa402294a500a6001c954401d8b6a103c9ef96a4802b011492b85b48007003c2af800300a1003e01080088003012401f8001003a012402e4001a40615c400e80150092003c013805b007a0f640008023004a04d47a68007036a2df4002860101ba1f14132850d13e61472011d203009200fc1fc803d01660f6402d800f009a09ec01c94ed119e22a435b840f04310006024803d00b6007400a800f02f600143d889f30002013404e80ef00aa399a00ec015001e199a00ac049001e009c0019237002a007402d803d007e0004011866b18ce2b7402b85170a9e02d42f584eb02fe01aa011c0030092005400e802718ce04d200ec003002a012402d801d00564e64235802328c61e0c021401d8092000c01f803d00020fa402d8015000a1fa400780270136319c04c87d10226139403587970ada15ac043958100660cb4195804e802b012400181a3030a003c02d803f07f2103c026803904320054119803a8007003c2788061009200f401f83f90792016c3658185003a480c013840f009a09ec01c82190896012c001820e80c352cc002405d8012001c02d800f18ce48dc20780270432013419f808d271611da021c027008605ec03f403b809200fc02494170012204c01d404b8e82278c5f0853f012100ee2f48411081e003c1fc87e903b2017401d8193119e53b40b783e9009613d201dc8a92626003c0ec81e7056e1d1402e803b03260c44137804502de08c43e9820e80bb012402d404587d209e201bd7a12bca1124a0a401ba56a01a40d08158802716bc3d88044801b008c01081d9000a0034009801b007a016c1f4819302de0174107401b8092178403082008027003497780050042008ca0087db04021b2c937820e801b004c1e4803d001a24d449680050042008c2a081d9045a)) (q (ReplayFast.packedGroup 4 0x4940938a6b29460ea4b57803b117a22643a28869245e20b4ba19713010a0642005c8191026008401983590fc60004011800d006a1eac00380390e460fb400f95e5006e4f7c057802f007a114ca3c80270076061423783fb24d600c446788cd28ce4bbc2c887130d4a00ac36586c2800320644098021006a001400c8001004a1a74005800c8003206440980010d3a00ca000c03504b2204c00288190be6003c00380390aaa1eac02287c506b20f2c023802b002223a445b814f28360dec32087970d961b6436d8a6b0fb20364000805905024bd2008c81910260eb400684cb07960ad41ac803504b21c8c44e88cd0fa60b7cb5794ed277250140669606800f00d440c8813000a005c011800f00361a740198007004200641ac800b0bc215742cb802500924e5409184530151001e00280111032204c34e80330036005c0118035004e062c021803d00320104a80892d1152007401293df00761d1415b83fb000d007601388131032005c011869d0066062c021803d006a00640209501125a4bbc495891312622f84014801b007e0fec00e803a80872064409869d0066006c0028017001e00d4901800b0bc215742cb802101a6009201fc8131032005c01180050c260fa401a87a90aa61a74019818b05a228141ab888305da502409182670afe) (q (ReplayFast.packedGroup 2 0x2c01282b5009200d4016800d0002008c010800700721c8c2a880470056003c44e88cd0fa60b6ca7693b900760cf41fc81850eae02d438594da801f204c40c8021001600940038039006a00cc2a8804700560ad4024802d06b21f8c00087ab0e461a4c02280050f8a23a445b941b06f6190436586d90db6) (ReplayFast.packedGroup 1 0x91026206400380010d3a0034009801480031a7440988190002008c0038005001a002c01e97a10005002e40c88130066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32402 : (runProg 6 (evenMask 217) (s32402,get4 s32402 0) p32402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h92 h96 h100 h110 h112 h114 h120 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,(R Z7122 u92 92),(R u1 Z4 1)⟩,⟨Z735,(R Z4408 u120 120),Z735,Z735⟩,⟨Z1573,Z5417,Z1573,Z1573⟩,⟨Z2319,Z6316,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z181 1),Z3483,(R Z7288 u110 110),(R u1 Z181 1)⟩,⟨(R u91 Z952 91),(R (R Z4680 u114 114) u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1802,(R Z5713 u120 120),Z1802,Z1802⟩,⟨(R u48 Z2467 48),Z6537,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3677,Z7459,(R u68 Z379 68)⟩,⟨Z1128,Z5035,Z1128,Z1128⟩,⟨Z1986,(R Z5832 u120 120),Z1986,Z1986⟩,⟨(R u53 Z2736 53),(R Z6768 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,Z7667,(R u68 Z590 68)⟩,⟨Z1322,(R Z5231 u120 120),Z1322,Z1322⟩,⟨Z2161,(R Z6088 u110 110),Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z6943,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7179,(R u65 Z25 65)⟩,⟨Z752,Z4502,Z752,Z752⟩,⟨Z1595,Z5558,Z1595,Z1595⟩,⟨(R u48 Z2360 48),Z6361,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z251,Z3534,Z7337,Z251⟩,⟨(R u4 Z990 4),(R Z4716 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z5749 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2573,Z6574,Z2573,Z2573⟩⟩,⟨⟨Z436,Z3722,Z7486,Z436⟩,⟨Z1162,Z5077,Z1162,Z1162⟩,⟨Z2018,(R Z5865 u120 120),Z2018,Z2018⟩,⟨Z2753,(R Z6829 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z634 78),Z4092,(R Z7703 u92 92),(R u78 Z634 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5284,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2190,Z6150,Z2190,Z2190⟩,⟨(R u57 Z2950 57),Z6995,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3376,(R Z7204 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨Z833,Z4550,Z833,Z833⟩,⟨(R u1 Z1663 1),(R Z5657 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6422,Z2415,Z2415⟩⟩,⟨⟨Z307,Z3583,(R Z7400 u92 92),Z307⟩,⟨(R u117 Z1058 117),(R Z4933 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z5778 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z6642,Z2649,Z2649⟩⟩,⟨⟨Z490,Z3782,(R Z7535 u110 110),Z490⟩,⟨Z1198,Z5137,Z1198,Z1198⟩,⟨(R u48 Z2044 48),Z5982,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2808 53),Z6891,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4176 u120 120),Z7780,(R u78 Z699 78)⟩,⟨Z1496,Z5355,Z1496,Z1496⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z7027 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3425,Z7251,(R u4 Z156 4)⟩,⟨Z895,Z4604,Z895,Z895⟩,⟨Z1735,Z5684,Z1735,Z1735⟩,⟨Z2447,(R Z6478 u110 110),Z2447,Z2447⟩⟩,⟨⟨(R u4 Z341 4),Z3633,(R Z7435 u92 92),(R u4 Z341 4)⟩,⟨Z1103,Z5007,Z1103,Z1103⟩,⟨Z1951,(R Z5804 u114 114),Z1951,Z1951⟩,⟨Z2691,Z6716,Z2691,Z2691⟩⟩,⟨⟨Z546,Z3826,(R Z7633 u92 92),Z546⟩,⟨(R u121 Z1271 121),Z5169,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6042,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z6920,Z2866,Z2866⟩⟩,⟨⟨Z715,Z4278,(R Z7812 u110 110),Z715⟩,⟨Z1533,Z5387,Z1533,Z1533⟩,⟨Z2271,Z6270,Z2271,Z2271⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7072,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3263 u123 123),Z7131,(R u1 Z11 1)⟩,⟨Z739,Z4414,Z739,Z739⟩,⟨(R u96 Z1581 96),Z5530,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2342 u110 110),Z6324,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u65 Z206 65),Z3495,Z7298,(R u65 Z206 65)⟩,⟨(R u91 Z961 91),(R Z4694 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1813 u100 100),Z5724,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6545,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3684,Z7466,(R u1 Z392 1)⟩,⟨Z1137,(R Z5045 u114 114),Z1137,Z1137⟩,⟨Z2002,Z5837,Z2002,Z2002⟩,⟨(R u117 Z2740 117),(R Z6782 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z613,Z3882,Z7675,Z613⟩,⟨(R Z1337 u92 92),Z5247,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨(R u121 Z2933 121),Z6953,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R Z7184 u110 110),(R u65 Z29 65)⟩,⟨Z756,Z4509,Z756,Z756⟩,⟨Z1599,(R Z5572 u114 114),Z1599,Z1599⟩,⟨(R u48 Z2402 48),Z6374,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3540,(R Z7343 u92 92),(R u78 Z263 78)⟩,⟨(R u68 Z1008 68),(R Z4720 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5753,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2585,Z6590,Z2585,Z2585⟩⟩,⟨⟨(R Z461 u14 14),Z3735,Z7510,(R Z461 u14 14)⟩,⟨Z1167,Z5085,Z1167,Z1167⟩,⟨Z2025,(R Z5869 u120 120),Z2025,Z2025⟩,⟨(R u53 Z2757 53),(R Z6852 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z645,Z4118,(R Z7744 u110 110),Z645⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5298 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z7004,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3384,Z7217,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),Z4560,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5663,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2419,Z6438,Z2419,Z2419⟩⟩,⟨⟨Z321,Z3589,Z7405,Z321⟩,⟨(R u117 Z1065 117),(R Z4948 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z5782,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2665 u123 123),(R Z6658 u110 110),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z514 u27 27),Z3789,(R Z7561 u110 110),(R Z514 u27 27)⟩,⟨(R Z1208 u32 32),Z5145,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2078 u100 100) u112 112),Z5994,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u53 Z2818 53),Z6902,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4186,Z7785,(R (R u78 Z703 78) u110 110)⟩,⟨Z1500,(R Z5367 u114 114),Z1500,Z1500⟩,⟨(R Z2236 u123 123),Z6222,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3069 64),Z7037,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3441,Z7255,(R u68 Z161 68)⟩,⟨(R Z914 u114 114),Z4616,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1743,(R (R Z5694 u114 114) u120 120),Z1743,Z1743⟩,⟨(R Z2451 u112 112),Z6486,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3641,(R Z7442 u92 92),(R u4 Z351 4)⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨Z1963,Z5810,Z1963,Z1963⟩,⟨(R (R Z2716 u100 100) u114 114),Z6734,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R Z7641 u92 92),(R u4 Z555 4)⟩,⟨(R u121 Z1279 121),(R Z5180 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6056,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z6926,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z719,(R Z4300 u120 120),Z7835,Z719⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5403 u114 114),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6280 u110 110),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7078 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u48 Z3270 48) 64),Z7135,(R u1 Z15 1)⟩,⟨Z743,Z4470,Z743,Z743⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5539,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2347,(R Z6334 u110 110),Z2347,Z2347⟩⟩,⟨⟨(R u65 Z213 65),Z3501,(R Z7303 u110 110),(R u65 Z213 65)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z5740 u114 114),Z1817,Z1817⟩,⟨(R u48 Z2476 48),Z6550,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3707,Z7474,(R u65 Z418 65)⟩,⟨Z1151,Z5050,Z1151,Z1151⟩,⟨Z2008,(R (R Z5857 u114 114) u120 120),Z2008,Z2008⟩,⟨(R u117 Z2744 117),(R Z6789 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3886,(R Z7690 u92 92),(R Z621 u14 14)⟩,⟨(R u91 Z1378 91),(R Z5262 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2182,Z6122,Z2182,Z2182⟩,⟨(R u121 Z2941 121),(R Z6971 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7192,(R u65 Z33 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z4518,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1646 96),Z5578,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6390,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z277,Z3548,Z7365,Z277⟩,⟨Z1023,Z4728,Z1023,Z1023⟩,⟨(R u53 Z1887 53),Z5763,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2621,Z6606,Z2621,Z2621⟩⟩,⟨⟨(R Z466 u14 14),Z3741,(R Z7519 u92 92),(R Z466 u14 14)⟩,⟨Z1176,Z5113,Z1176,Z1176⟩,⟨Z2029,Z5914,Z2029,Z2029⟩,⟨(R u53 Z2761 53),Z6871,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4127,(R Z7755 u110 110),(R u78 Z681 78)⟩,⟨Z1469,(R Z5308 u120 120),Z1469,Z1469⟩,⟨Z2211,Z6186,Z2211,Z2211⟩,⟨(R u121 Z2975 121),Z7009,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,Z7235,(R u68 (R u65 Z116 65) 68)⟩,⟨Z871,Z4584,Z871,Z871⟩,⟨Z1706,(R Z5668 u120 120),Z1706,Z1706⟩,⟨Z2439,Z6454,Z2439,Z2439⟩⟩,⟨⟨Z329,Z3595,(R Z7423 u92 92),Z329⟩,⟨Z1076,(R Z4975 u120 120),Z1076,Z1076⟩,⟨Z1935,Z5786,Z1935,Z1935⟩,⟨Z2670,Z6666,Z2670,Z2670⟩⟩,⟨⟨(R u91 Z525 91),Z3800,(R Z7574 u110 110),(R u91 Z525 91)⟩,⟨(R u96 Z1219 96),Z5154,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2086 57),Z6010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),Z6908,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z707,(R Z4238 u120 120),(R Z7791 u110 110),Z707⟩,⟨Z1518,Z5371,Z1518,Z1518⟩,⟨(R Z2241 u123 123),Z6238,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3092,Z7050,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3463,Z7262,(R u68 Z166 68)⟩,⟨Z924,(R Z4634 u120 120),Z924,Z924⟩,⟨(R (R Z1764 u100 100) u114 114),Z5699,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u48 Z2458 48),(R Z6502 u92 92),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3647,(R Z7449 u110 110),(R u68 Z365 68)⟩,⟨Z1118,Z5021,Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z5814,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2723 53),Z6742,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3854,Z7650,(R u4 Z563 4)⟩,⟨Z1300,(R Z5187 u120 120),Z1300,Z1300⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R u57 Z2916 57),Z6932,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z723,Z4309,(R Z7843 u110 110),Z723⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5408 u120 120),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6294,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u48 Z3278 48) 64),(R Z7167 u110 110),(R u65 Z21 65)⟩,⟨Z747,Z4484,Z747,Z747⟩,⟨(R u96 Z1589 96),Z5548,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2353,Z6342,Z2353,Z2353⟩⟩,⟨⟨Z225,Z3527,(R Z7316 u110 110),Z225⟩,⟨(R u4 Z984 4),(R Z4712 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5745,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6558,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3716,(R Z7479 u110 110),(R u65 Z427 65)⟩,⟨Z1157,Z5054,Z1157,Z1157⟩,⟨Z2012,(R Z5861 u114 114),Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z6803,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4082,(R Z7694 u92 92),(R u78 Z629 78)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z5273 u120 120),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨(R (R u121 Z2945 121) u123 123),Z6979,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,Z7197,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4530 u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5583 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u48 Z2410 48),Z6409,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z301,Z3568,Z7386,Z301⟩,⟨(R u53 Z1041 53),Z4732,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),(R Z5774 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2635,Z6622,Z2635,Z2635⟩⟩,⟨⟨Z476,Z3775,Z7526,Z476⟩,⟨Z1180,Z5130,Z1180,Z1180⟩,⟨(R u48 Z2035 48),Z5966,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2788 117),Z6884,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4150,Z7761,(R u78 Z689 78)⟩,⟨Z1473,Z5329,Z1473,Z1473⟩,⟨Z2216,Z6196,Z2216,Z2216⟩,⟨(R u121 Z2982 121),Z7020,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3418,(R Z7245 u92 92),(R u4 Z152 4)⟩,⟨Z882,Z4590,Z882,Z882⟩,⟨Z1724,Z5679,Z1724,Z1724⟩,⟨Z2443,Z6469,Z2443,Z2443⟩⟩,⟨⟨Z334,Z3613,(R Z7430 u110 110),Z334⟩,⟨Z1093,Z4994,Z1093,Z1093⟩,⟨Z1943,Z5793,Z1943,Z1943⟩,⟨Z2678,(R Z6690 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z532,Z3806,(R Z7601 u110 110),Z532⟩,⟨(R u57 Z1242 57),(R Z5161 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2846 117),(R Z6913 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z711,Z4266,Z7801,Z711⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5379,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2248 48),Z6258,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3102 u92 92) u123 123),(R Z7064 u110 110),(R (R Z3102 u92 92) u123 123),(R (R Z3102 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3470,Z7272,(R (R u68 Z174 68) u100 100)⟩,⟨(R Z941 u27 27),Z4646,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,(R Z5704 u120 120),Z1788,Z1788⟩,⟨(R u64 (R u48 Z2462 48) 64),(R (R Z6518 u92 92) u110 110),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3671,Z7455,(R u68 Z372 68)⟩,⟨Z1124,Z5028,Z1124,Z1124⟩,⟨(R Z1976 u110 110),(R (R Z5824 u114 114) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2729 53),Z6754,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3873,Z7661,(R u68 Z577 68)⟩,⟨Z1310,Z5191,Z1310,Z1310⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨(R u57 Z2921 57),Z6937,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z730,Z4382,Z730,Z730⟩,⟨Z1553,(R Z5413 u120 120),Z1553,Z1553⟩,⟨Z2308,(R Z6306 u92 92),Z2308,Z2308⟩,⟨(R (R Z3208 u110 110) u128 128),Z7112,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3258 u123 123) u128 128),(R (R Z7124 u92 92) u110 110),(R u1 Z6 1)⟩,⟨Z736,Z4410,Z736,Z736⟩,⟨(R (R Z1574 u27 27) u32 32),Z5521,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2320,Z6318,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z186 1),Z3488,Z7290,(R u1 Z186 1)⟩,⟨(R u91 Z954 91),(R Z4682 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1803,Z5717,Z1803,Z1803⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6538,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z384,Z3680,Z7461,Z384⟩,⟨Z1129,(R Z5042 u114 114),Z1129,Z1129⟩,⟨Z1995,(R Z5833 u120 120),Z1995,Z1995⟩,⟨(R u117 Z2737 117),(R Z6775 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3878,Z7670,(R Z595 u92 92)⟩,⟨Z1331,Z5232,Z1331,Z1331⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6944,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,Z7180,(R u65 Z26 65)⟩,⟨Z753,Z4504,Z753,Z753⟩,⟨(R u91 Z1596 91),(R Z5562 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 Z2362 48),Z6362,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3536,(R Z7339 u110 110),(R Z253 u14 14)⟩,⟨(R u68 Z999 68),(R Z4717 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z5750,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,Z6578,Z2576,Z2576⟩⟩,⟨⟨Z440,Z3726,Z7506,Z440⟩,⟨Z1163,Z5078,Z1163,Z1163⟩,⟨Z2021,Z5866,Z2021,Z2021⟩,⟨(R u53 Z2754 53),(R Z6833 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4106 u120 120),(R (R Z7719 u92 92) u110 110),(R u78 Z635 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5288 u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2194,(R Z6154 u110 110),Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R Z6997 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3378,Z7205,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),Z4552,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,(R Z5659 u120 120),Z1680,Z1680⟩,⟨Z2416,Z6426,Z2416,Z2416⟩⟩,⟨⟨Z310,Z3585,Z7401,Z310⟩,⟨(R u117 Z1059 117),Z4935,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),(R Z5779 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2660 u123 123),Z6646,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z493,Z3783,(R Z7542 u110 110),Z493⟩,⟨(R Z1203 u32 32),(R Z5142 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,(R Z5986 u92 92),Z2053,Z2053⟩,⟨(R u53 Z2809 53),Z6895,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4178,Z7782,(R (R u78 Z700 78) u110 110)⟩,⟨Z1497,Z5360,Z1497,Z1497⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z7031 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3427,Z7252,(R u4 Z157 4)⟩,⟨Z901,(R Z4606 u120 120),Z901,Z901⟩,⟨Z1736,Z5685,Z1736,Z1736⟩,⟨(R Z2448 u112 112),(R Z6480 u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3635,(R Z7438 u92 92),(R u4 Z345 4)⟩,⟨Z1105,(R Z5008 u120 120),Z1105,Z1105⟩,⟨Z1954,(R Z5806 u114 114),Z1954,Z1954⟩,⟨Z2701,Z6719,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z548 4),Z3827,(R Z7637 u92 92),(R u4 Z548 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5170,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2119 121),Z6046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2868 64),Z6922,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z716,Z4282,(R Z7827 u110 110),Z716⟩,⟨(R u78 Z1534 78),Z5389,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2272,Z6272,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7073,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3266 64),Z7132,(R u1 Z12 1)⟩,⟨Z740,Z4416,Z740,Z740⟩,⟨(R u96 Z1582 96),Z5531,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2344 u110 110),Z6326,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u65 Z207 65),Z3496,Z7299,(R u65 Z207 65)⟩,⟨Z966,(R Z4696 u120 120),Z966,Z966⟩,⟨(R Z1814 u100 100),(R Z5728 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u48 Z2472 48),Z6546,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z396 1),Z3686,Z7468,(R u1 Z396 1)⟩,⟨Z1138,(R Z5046 u114 114),Z1138,Z1138⟩,⟨Z2003,(R Z5854 u114 114),Z2003,Z2003⟩,⟨(R u117 Z2741 117),Z6783,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z615,Z3883,(R Z7682 u110 110),Z615⟩,⟨(R Z1338 u92 92),(R Z5254 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2176,Z6112,Z2176,Z2176⟩,⟨(R u121 Z2934 121),Z6956,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7185,(R u65 Z30 65)⟩,⟨Z757,Z4510,Z757,Z757⟩,⟨(R u96 Z1634 96),(R Z5574 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2403 48),Z6378,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z264,Z3542,(R (R Z7349 u92 92) u110 110),Z264⟩,⟨(R u68 Z1012 68),Z4722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5755 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩⟩,⟨⟨(R Z462 u14 14),Z3737,(R Z7512 u92 92),(R Z462 u14 14)⟩,⟨Z1169,Z5086,Z1169,Z1169⟩,⟨Z2026,(R Z5870 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2758 53),Z6860,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z651,Z4120,Z7745,Z651⟩,⟨(R Z1420 u32 32),(R Z5300 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2206,Z6174,Z2206,Z2206⟩,⟨(R u57 Z2955 57),(R Z7005 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3385,Z7228,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z854 65),(R Z4566 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z6442,Z2420,Z2420⟩⟩,⟨⟨Z322,Z3591,(R Z7407 u110 110),Z322⟩,⟨(R u117 Z1067 117),Z4949,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5783 u120 120),Z1924,Z1924⟩,⟨Z2666,(R Z6660 u110 110),Z2666,Z2666⟩⟩,⟨⟨Z515,Z3793,Z7564,Z515⟩,⟨(R u96 Z1210 96),Z5147,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5998,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u53 Z2819 53),Z6905,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4188,(R Z7787 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1505,Z5368,Z1505,Z1505⟩,⟨(R Z2238 u123 123),Z6226,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 Z3070 64),Z7038,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3445,Z7259,(R u68 Z162 68)⟩,⟨(R Z915 u114 114),Z4618,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1760 u100 100),(R Z5695 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2452 u112 112),(R Z6493 u92 92),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3642,Z7445,(R u4 Z352 4)⟩,⟨Z1115,(R Z5017 u120 120),Z1115,Z1115⟩,⟨Z1966,(R Z5811 u120 120),Z1966,Z1966⟩,⟨(R (R Z2717 u100 100) u120 120),Z6736,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,Z7646,(R u4 Z557 4)⟩,⟨(R u121 Z1280 121),(R Z5181 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6058 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R Z6928 u110 110),Z2878,Z2878⟩⟩,⟨⟨Z720,Z4302,(R Z7837 u110 110),Z720⟩,⟨(R u96 Z1539 96),(R (R Z5404 u114 114) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6282,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7079,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u48 Z3272 48) 64),(R Z7141 u110 110),(R u1 Z16 1)⟩,⟨Z744,Z4478,Z744,Z744⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5540,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u48 Z2349 48),(R Z6336 u110 110),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3503,Z7304,(R u65 Z214 65)⟩,⟨(R u4 Z978 4),(R Z4709 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5741 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6553 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3710,(R Z7475 u110 110),(R u65 Z421 65)⟩,⟨Z1152,(R Z5051 u120 120),Z1152,Z1152⟩,⟨Z2009,(R (R Z5858 u114 114) u120 120),Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z6790,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4060,(R Z7691 u92 92),(R u78 Z626 78)⟩,⟨(R u91 Z1379 91),(R Z5264 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2183 u110 110),(R Z6126 u92 92),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2942 121),Z6973,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7193,(R u65 Z34 65)⟩,⟨(R u78 Z786 78),Z4520,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5579,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R u48 Z2407 48),Z6394,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z281,Z3550,(R Z7366 u110 110),Z281⟩,⟨(R u53 Z1027 53),Z4729,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R Z5764 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2622,Z6610,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z467 78),Z3756,Z7522,(R u78 Z467 78)⟩,⟨Z1177,Z5114,Z1177,Z1177⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u53 Z2762 53),(R Z6878 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4128,Z7756,(R u78 Z683 78)⟩,⟨Z1470,(R Z5309 u120 120),Z1470,Z1470⟩,⟨Z2212,(R Z6190 u92 92),Z2212,Z2212⟩,⟨(R u121 Z2976 121),Z7010,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,Z7236,(R u68 (R u65 Z117 65) 68)⟩,⟨Z873,Z4585,Z873,Z873⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨Z2440,Z6458,Z2440,Z2440⟩⟩,⟨⟨Z330,Z3596,Z7426,Z330⟩,⟨Z1087,Z4976,Z1087,Z1087⟩,⟨Z1937,Z5787,Z1937,Z1937⟩,⟨Z2671,(R Z6674 u110 110),Z2671,Z2671⟩⟩,⟨⟨Z526,Z3801,Z7576,Z526⟩,⟨(R u96 Z1222 96),Z5155,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2089 57),(R Z6014 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z6909,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z708,(R Z4240 u120 120),(R Z7792 u110 110),Z708⟩,⟨(R (R Z1526 u14 14) u32 32),Z5372,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨(R (R Z3099 u123 123) u128 128),Z7053,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3464,Z7263,(R u68 Z168 68)⟩,⟨Z930,(R Z4636 u120 120),Z930,Z930⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u48 Z2459 48),(R Z6506 u92 92),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3649,Z7450,(R u68 Z366 68)⟩,⟨Z1119,(R Z5023 u114 114),Z1119,Z1119⟩,⟨Z1973,Z5815,Z1973,Z1973⟩,⟨(R u53 Z2724 53),Z6745,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,(R Z7656 u110 110),(R u4 Z564 4)⟩,⟨Z1302,(R Z5188 u120 120),Z1302,Z1302⟩,⟨Z2147,Z6070,Z2147,Z2147⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z724,Z4310,(R Z7844 u110 110),Z724⟩,⟨(R u78 Z1543 78),Z5409,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7091 u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u48 Z3281 48) 64),Z7173,(R u65 Z22 65)⟩,⟨Z748,(R Z4490 u114 114),Z748,Z748⟩,⟨(R u91 Z1590 91),Z5550,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2354,Z6350,Z2354,Z2354⟩⟩,⟨⟨Z228,Z3528,Z7317,Z228⟩,⟨(R u4 Z986 4),(R Z4713 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5746,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6561,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3718,Z7480,(R u65 Z428 65)⟩,⟨Z1158,Z5056,Z1158,Z1158⟩,⟨Z2013,(R Z5862 u114 114),Z2013,Z2013⟩,⟨(R u117 Z2750 117),Z6821,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4086,(R Z7695 u92 92),(R u78 Z631 78)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5275,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R Z2187 u110 110),Z6138,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2946,Z6980,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,(R Z7198 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4534,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5584,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u48 Z2411 48),Z6410,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z302,Z3570,(R Z7392 u110 110),Z302⟩,⟨(R u53 Z1043 53),(R Z4915 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R (R Z5775 u114 114) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2639,Z6630,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z478 78),Z3776,(R Z7527 u110 110),(R u78 Z478 78)⟩,⟨Z1181,(R Z5134 u120 120),Z1181,Z1181⟩,⟨Z2036,Z5970,Z2036,Z2036⟩,⟨(R u117 Z2789 117),Z6885,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4154,(R Z7763 u110 110),(R u78 Z690 78)⟩,⟨Z1476,Z5330,Z1476,Z1476⟩,⟨Z2219,Z6202,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z7023 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3420,Z7248,(R u4 Z153 4)⟩,⟨Z885,(R Z4598 u114 114),Z885,Z885⟩,⟨Z1726,(R Z5681 u114 114),Z1726,Z1726⟩,⟨Z2444,Z6470,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z335 4),Z3620,Z7431,(R u4 Z335 4)⟩,⟨Z1098,(R Z4998 u120 120),Z1098,Z1098⟩,⟨Z1945,Z5795,Z1945,Z1945⟩,⟨Z2679,(R Z6692 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u91 Z535 91),Z3808,Z7616,(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5164,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),Z6030,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z712,Z4272,(R Z7804 u110 110),Z712⟩,⟨(R u96 Z1530 96),Z5380,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2249 48),Z6260,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3103 u92 92) u123 123) u128 128),Z7068,(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3471,(R Z7279 u110 110),Z175⟩,⟨(R Z942 u27 27),Z4648,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1789,Z5705,Z1789,Z1789⟩,⟨(R u48 Z2463 48),(R Z6522 u92 92),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3672,Z7456,(R u68 Z373 68)⟩,⟨Z1125,(R Z5030 u114 114),Z1125,Z1125⟩,⟨Z1977,(R Z5826 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2731 53),Z6756,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3874,(R Z7663 u110 110),(R u68 Z581 68)⟩,⟨Z1313,Z5192,Z1313,Z1313⟩,⟨Z2157,Z6079,Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z6938,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z731,Z4386,Z731,Z731⟩,⟨Z1567,(R Z5414 u120 120),Z1567,Z1567⟩,⟨Z2310,Z6309,Z2310,Z2310⟩,⟨(R Z3209 u110 110),(R Z7114 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3259 u123 123) u128 128),Z7129,(R u1 Z8 1)⟩,⟨Z737,Z4412,Z737,Z737⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5528 u120 120),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2321,Z6320,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z193 1),Z3489,Z7295,(R u1 Z193 1)⟩,⟨Z956,(R Z4685 u114 114),Z956,Z956⟩,⟨Z1805,(R Z5719 u114 114),Z1805,Z1805⟩,⟨(R u48 Z2469 48),Z6541,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z387,Z3682,Z7462,Z387⟩,⟨Z1134,(R (R Z5043 u114 114) u120 120),Z1134,Z1134⟩,⟨Z1998,(R Z5834 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2738 117),Z6776,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z599,Z3880,Z7671,Z599⟩,⟨(R Z1335 u92 92),Z5233,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2164,Z6094,Z2164,Z2164⟩,⟨(R u121 Z2931 121),Z6947,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,Z7182,(R u65 Z27 65)⟩,⟨Z754,Z4506,Z754,Z754⟩,⟨(R u91 Z1597 91),Z5563,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2365,Z6366,Z2365,Z2365⟩⟩,⟨⟨(R Z254 u14 14),Z3538,Z7340,(R Z254 u14 14)⟩,⟨(R u68 Z1002 68),(R Z4718 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z5751,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6580,Z2581,Z2581⟩⟩,⟨⟨Z450,Z3727,(R Z7508 u110 110),Z450⟩,⟨Z1164,Z5080,Z1164,Z1164⟩,⟨Z2023,Z5867,Z2023,Z2023⟩,⟨(R u53 Z2755 53),(R Z6836 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z641,(R Z4108 u120 120),(R (R Z7727 u92 92) u110 110),Z641⟩,⟨(R (R Z1416 u27 27) u32 32),Z5290,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2195,Z6158,Z2195,Z2195⟩,⟨(R u57 Z2952 57),Z6998,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z88,Z3380,(R Z7211 u110 110),Z88⟩,⟨(R u65 Z843 65),Z4554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,Z6430,Z2417,Z2417⟩⟩,⟨⟨Z315,Z3586,Z7402,Z315⟩,⟨(R u117 Z1062 117),Z4936,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z5780,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2661 u123 123),Z6654,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z500,Z3786,(R Z7553 u110 110),Z500⟩,⟨Z1205,Z5143,Z1205,Z1205⟩,⟨Z2060,Z5989,Z2060,Z2060⟩,⟨(R u53 Z2810 53),Z6898,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4181,(R Z7783 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1498,Z5361,Z1498,Z1498⟩,⟨Z2230,(R Z6218 u110 110),Z2230,Z2230⟩,⟨Z3052,(R Z7032 u110 110),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3428,(R Z7253 u110 110),(R u4 Z158 4)⟩,⟨Z911,(R Z4608 u120 120),Z911,Z911⟩,⟨Z1737,Z5686,Z1737,Z1737⟩,⟨(R Z2449 u112 112),Z6482,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3637,(R (R Z7440 u92 92) u110 110),(R u4 Z346 4)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨Z1957,(R Z5807 u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),Z6725,(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,(R (R Z7639 u92 92) u110 110),(R u4 Z551 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5178 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2874 64),Z6923,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z717,(R Z4297 u120 120),(R Z7833 u110 110),Z717⟩,⟨(R u78 Z1536 78),(R Z5393 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2278,Z6274,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7075,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u48 Z3267 48) 64),(R Z7133 u110 110),(R u1 Z13 1)⟩,⟨Z741,Z4418,Z741,Z741⟩,⟨(R u96 Z1583 96),(R Z5536 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2345 u110 110),Z6328,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u65 Z208 65),Z3498,Z7301,(R u65 Z208 65)⟩,⟨Z970,Z4702,Z970,Z970⟩,⟨(R Z1815 u100 100),Z5730,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6548,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3689,(R Z7470 u110 110),(R u1 Z398 1)⟩,⟨Z1146,(R Z5047 u120 120),Z1146,Z1146⟩,⟨Z2004,(R Z5855 u114 114),Z2004,Z2004⟩,⟨(R u117 Z2742 117),Z6785,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z618,Z3884,(R Z7683 u110 110),Z618⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R u121 Z2939 121),Z6964,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7190,(R u65 Z31 65)⟩,⟨Z758,Z4511,Z758,Z758⟩,⟨(R u96 Z1635 96),(R Z5576 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u48 Z2404 48),Z6382,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3546,Z7359,(R u78 Z269 78)⟩,⟨(R u68 Z1015 68),Z4724,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),Z5759,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2618,Z6594,Z2618,Z2618⟩⟩,⟨⟨Z464,Z3738,(R Z7516 u92 92),Z464⟩,⟨Z1172,Z5087,Z1172,Z1172⟩,⟨Z2027,(R Z5871 u120 120),Z2027,Z2027⟩,⟨(R u53 Z2759 53),Z6861,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4125,Z7746,(R u78 Z679 78)⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z7006,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3386,Z7232,(R u4 (R u1 Z92 1) 4)⟩,⟨Z859,(R Z4574 u120 120),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5666 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2421,(R Z6450 u92 92),Z2421,Z2421⟩⟩,⟨⟨Z327,Z3593,Z7408,Z327⟩,⟨(R u117 Z1069 117),Z4950,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R Z5784 u120 120),Z1931,Z1931⟩,⟨Z2667,Z6662,Z2667,Z2667⟩⟩,⟨⟨(R Z517 u27 27),Z3794,(R Z7567 u92 92),(R Z517 u27 27)⟩,⟨(R u96 Z1213 96),Z5149,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6002,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2820 53),(R Z6906 u92 92),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z705,Z4192,Z7788,Z705⟩,⟨Z1507,(R Z5369 u120 120),Z1507,Z1507⟩,⟨(R Z2239 u123 123),Z6234,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3071 64),(R Z7042 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3446,Z7260,(R u68 Z164 68)⟩,⟨(R Z916 u114 114),Z4620,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5696 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u48 Z2455 48),(R Z6494 u92 92),(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3644,Z7447,(R u4 Z353 4)⟩,⟨Z1116,Z5019,Z1116,Z1116⟩,⟨Z1969,(R Z5812 u120 120),Z1969,Z1969⟩,⟨(R (R (R Z2718 u100 100) u114 114) u120 120),Z6738,(R (R (R Z2718 u100 100) u114 114) u120 120),(R (R (R Z2718 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R Z7648 u110 110),(R u4 Z560 4)⟩,⟨Z1288,(R Z5182 u114 114),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2879 64),Z6929,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z721,Z4305,(R Z7838 u110 110),Z721⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5405 u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2292 u100 100),Z6284,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3275 64),(R Z7159 u110 110),(R u1 Z18 1)⟩,⟨Z745,Z4480,Z745,Z745⟩,⟨(R u96 Z1587 96),Z5541,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u48 Z2350 48),Z6338,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7305,(R u65 Z218 65)⟩,⟨(R u4 Z980 4),(R Z4710 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5742 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6554 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3712,Z7476,(R u65 Z422 65)⟩,⟨Z1153,(R Z5052 u120 120),Z1153,Z1153⟩,⟨Z2010,(R (R Z5859 u114 114) u120 120),Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z6791,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z627 78),Z4078,(R Z7692 u92 92),(R u78 Z627 78)⟩,⟨(R u91 Z1381 91),Z5267,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2184 u110 110),Z6129,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2943 121),Z6976,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,Z7194,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4522,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5581 u120 120),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u48 Z2408 48),Z6402,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z289,Z3563,Z7367,Z289⟩,⟨(R u53 Z1032 53),Z4730,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z5765,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,(R Z6614 u110 110),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z472 78),Z3761,Z7523,(R u78 Z472 78)⟩,⟨Z1178,Z5127,Z1178,Z1178⟩,⟨(R u48 Z2032 48),Z5958,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2763 53),(R Z6879 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4133,Z7757,(R u78 Z684 78)⟩,⟨Z1471,Z5310,Z1471,Z1471⟩,⟨Z2214,Z6193,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7013,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3415,(R Z7238 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z877,Z4586,Z877,Z877⟩,⟨Z1718,Z5670,Z1718,Z1718⟩,⟨Z2441,Z6462,Z2441,Z2441⟩⟩,⟨⟨Z332,Z3601,Z7427,Z332⟩,⟨Z1088,Z4977,Z1088,Z1088⟩,⟨Z1939,Z5788,Z1939,Z1939⟩,⟨Z2672,Z6678,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z529 91),Z3803,(R Z7578 u92 92),(R u91 Z529 91)⟩,⟨(R Z1231 u120 120),Z5156,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),(R Z6016 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),Z6910,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z709,Z4246,Z7797,Z709⟩,⟨(R u96 Z1527 96),Z5374,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 Z2243 48),Z6246,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3100 u92 92) u123 123) u128 128),Z7056,(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7266,(R u68 Z169 68)⟩,⟨(R Z938 u27 27),Z4642,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R Z5702 u120 120),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z6510 u92 92),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3651,Z7453,(R u68 Z367 68)⟩,⟨Z1120,(R Z5025 u120 120),Z1120,Z1120⟩,⟨(R Z1974 u110 110),Z5816,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2725 53),Z6749,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3866,Z7658,(R u4 Z566 4)⟩,⟨Z1305,(R Z5189 u120 120),Z1305,Z1305⟩,⟨Z2149,Z6074,Z2149,Z2149⟩,⟨(R u57 Z2918 57),(R Z6935 u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z725,Z4311,(R Z7849 u110 110),Z725⟩,⟨(R u78 Z1545 78),Z5410,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2296,Z6302,Z2296,Z2296⟩,⟨(R Z3206 u128 128),Z7092,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7176,(R u65 Z23 65)⟩,⟨Z749,Z4496,Z749,Z749⟩,⟨(R u91 Z1591 91),Z5551,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2356,Z6354,Z2356,Z2356⟩⟩,⟨⟨(R Z249 u14 14),Z3530,(R Z7332 u92 92),(R Z249 u14 14)⟩,⟨(R u4 Z987 4),(R Z4714 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5747 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6562,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3719,(R Z7483 u110 110),(R u65 Z430 65)⟩,⟨Z1160,(R Z5067 u114 114),Z1160,Z1160⟩,⟨Z2014,(R Z5863 u120 120),Z2014,Z2014⟩,⟨(R u117 Z2751 117),Z6823,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4088,(R Z7700 u92 92),(R u78 Z632 78)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5276,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R Z2188 u110 110),Z6142,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2948 57),(R Z6982 u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3373,Z7199,(R u68 (R u65 Z62 65) 68)⟩,⟨Z811,(R Z4538 u120 120),Z811,Z811⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5585,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2412,Z6414,Z2412,Z2412⟩⟩,⟨⟨Z303,Z3581,(R Z7393 u110 110),Z303⟩,⟨(R u117 Z1053 117),Z4918,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R Z5776 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2645,Z6634,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z479 78),Z3778,Z7528,(R u78 Z479 78)⟩,⟨Z1182,Z5135,Z1182,Z1182⟩,⟨(R u48 Z2038 48),Z5974,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2806,Z6886,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z692 78),(R Z4173 u120 120),(R Z7778 u110 110),(R u78 Z692 78)⟩,⟨Z1487,Z5337,Z1487,Z1487⟩,⟨Z2220,Z6206,Z2220,Z2220⟩,⟨(R u57 Z3002 57),Z7024,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3422,Z7249,(R u4 Z154 4)⟩,⟨Z887,(R Z4600 u114 114),Z887,Z887⟩,⟨Z1729,Z5682,Z1729,Z1729⟩,⟨Z2445,Z6471,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z339 4),Z3621,Z7432,(R u4 Z339 4)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨Z1948,(R Z5802 u114 114),Z1948,Z1948⟩,⟨Z2689,(R Z6694 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z538 91),Z3809,(R Z7619 u110 110),(R u91 Z538 91)⟩,⟨(R u121 Z1268 121),(R Z5166 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z6034,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2848 117),Z6915,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z713,Z4274,Z7805,Z713⟩,⟨Z1531,Z5381,Z1531,Z1531⟩,⟨(R u48 Z2254 48),Z6262,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3472,Z7281,(R u1 Z176 1)⟩,⟨(R u91 Z945 91),(R Z4674 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1790,Z5706,Z1790,Z1790⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z6526 u92 92),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u68 Z377 68),Z3674,(R Z7457 u110 110),(R u68 Z377 68)⟩,⟨Z1126,(R Z5032 u120 120),Z1126,Z1126⟩,⟨Z1982,(R Z5828 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2732 53),Z6758,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3875,Z7664,(R u68 Z583 68)⟩,⟨Z1319,Z5205,Z1319,Z1319⟩,⟨Z2158,Z6082,Z2158,Z2158⟩,⟨(R u57 Z2926 57),Z6940,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z732,(R Z4397 u114 114),Z732,Z732⟩,⟨Z1568,Z5415,Z1568,Z1568⟩,⟨Z2316,Z6310,Z2316,Z2316⟩,⟨Z3211,Z7115,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3260 u123 123) u128 128),Z7130,(R u1 Z9 1)⟩,⟨Z738,Z4413,Z738,Z738⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5529,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2334,Z6322,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z202 65),Z3493,Z7297,(R u65 Z202 65)⟩,⟨(R u91 Z958 91),(R Z4686 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1808,(R Z5721 u120 120),Z1808,Z1808⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6542,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3683,(R Z7464 u110 110),(R u1 Z389 1)⟩,⟨Z1135,(R Z5044 u114 114),Z1135,Z1135⟩,⟨Z2001,Z5835,Z2001,Z2001⟩,⟨(R u117 Z2739 117),Z6781,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z611,Z3881,(R Z7674 u110 110),Z611⟩,⟨(R Z1336 u92 92),Z5234,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2166,Z6102,Z2166,Z2166⟩,⟨(R u121 Z2932 121),Z6949,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,Z7183,(R u65 Z28 65)⟩,⟨Z755,Z4508,Z755,Z755⟩,⟨(R u91 Z1598 91),Z5564,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z262 78),Z3539,Z7341,(R u78 Z262 78)⟩,⟨(R u68 Z1006 68),(R Z4719 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨Z2582,Z6582,Z2582,Z2582⟩⟩,⟨⟨Z456,Z3733,Z7509,Z456⟩,⟨Z1165,(R Z5084 u120 120),Z1165,Z1165⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨(R u53 Z2756 53),Z6845,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z644,Z4114,Z7743,Z644⟩,⟨(R Z1418 u27 27),Z5291,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2196,Z6162,Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z7003,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,Z7212,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),Z4556,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5662,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,(R Z6434 u110 110),Z2418,Z2418⟩⟩,⟨⟨Z317,Z3587,Z7403,Z317⟩,⟨(R u117 Z1064 117),(R Z4946 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z5781,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2663 u123 123),Z6656,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z506,Z3787,Z7554,Z506⟩,⟨(R Z1207 u32 32),(R Z5144 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5990,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2817 53),Z6901,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4182,Z7784,(R (R u78 Z702 78) u110 110)⟩,⟨Z1499,Z5362,Z1499,Z1499⟩,⟨Z2233,(R Z6220 u110 110),Z2233,Z2233⟩,⟨Z3061,Z7034,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3430,Z7254,(R u68 Z160 68)⟩,⟨(R Z913 u114 114),Z4614,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1738,(R Z5693 u114 114),Z1738,Z1738⟩,⟨(R Z2450 u112 112),Z6484,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3639,(R Z7441 u92 92),(R u4 Z347 4)⟩,⟨Z1113,Z5011,Z1113,Z1113⟩,⟨Z1962,Z5808,Z1962,Z1962⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),Z6733,(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R Z7640 u92 92),(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5179 u114 114) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2876 64),Z6924,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z718,(R Z4298 u120 120),Z7834,Z718⟩,⟨(R u96 Z1537 96),Z5394,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2284,(R Z6278 u110 110),Z2284,Z2284⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7076,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3269 64),Z7134,(R u1 Z14 1)⟩,⟨Z742,Z4420,Z742,Z742⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5538 u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2346 u110 110),Z6330,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z212 65),Z3500,Z7302,(R u65 Z212 65)⟩,⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u100 100),Z5731,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6549,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3691,Z7472,(R u65 Z415 65)⟩,⟨Z1147,Z5049,Z1147,Z1147⟩,⟨Z2007,(R Z5856 u114 114),Z2007,Z2007⟩,⟨(R u117 Z2743 117),Z6787,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z619,Z3885,Z7685,Z619⟩,⟨(R Z1340 u92 92),Z5260,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨(R u121 Z2940 121),(R Z6967 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7191 u92 92),(R u65 Z32 65)⟩,⟨(R u48 Z765 48),Z4512,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u96 Z1640 96),(R Z5577 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2405 48),(R Z6386 u110 110),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3547,Z7364,(R u78 Z274 78)⟩,⟨(R Z1018 u92 92),Z4726,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u53 Z1885 53),(R Z5762 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2620,Z6602,Z2620,Z2620⟩⟩,⟨⟨(R Z465 u14 14),Z3739,(R (R Z7518 u92 92) u110 110),(R Z465 u14 14)⟩,⟨Z1175,(R Z5109 u114 114),Z1175,Z1175⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R u53 Z2760 53),(R Z6870 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4126,Z7754,(R u78 Z680 78)⟩,⟨Z1450,(R Z5307 u120 120),Z1450,Z1450⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R u121 Z2973 121),Z7007,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3388,(R Z7234 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z864,Z4578,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5667,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6453,Z2438,Z2438⟩⟩,⟨⟨Z328,Z3594,(R Z7419 u110 110),Z328⟩,⟨Z1070,Z4951,Z1070,Z1070⟩,⟨Z1933,(R Z5785 u120 120),Z1933,Z1933⟩,⟨Z2668,Z6664,Z2668,Z2668⟩⟩,⟨⟨(R Z518 u27 27),Z3799,Z7568,(R Z518 u27 27)⟩,⟨(R u96 Z1216 96),(R Z5151 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6006,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2821 53),Z6907,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z706,Z4206,Z7789,Z706⟩,⟨Z1509,Z5370,Z1509,Z1509⟩,⟨(R Z2240 u123 123),Z6236,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3072,Z7043,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3462,(R Z7261 u110 110),(R u68 Z165 68)⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5698 u120 120),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z6498 u92 92),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3645,Z7448,(R u68 Z361 68)⟩,⟨Z1117,Z5020,Z1117,Z1117⟩,⟨(R Z1971 u110 110),(R Z5813 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2722 53),Z6740,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3840,Z7649,(R u4 Z561 4)⟩,⟨Z1299,(R Z5183 u120 120),Z1299,Z1299⟩,⟨Z2131,Z6062,Z2131,Z2131⟩,⟨Z2882,Z6930,Z2882,Z2882⟩⟩,⟨⟨Z722,Z4306,Z7840,Z722⟩,⟨(R u96 Z1541 96),(R Z5407 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6286,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u64 Z3174 64),Z7085,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u48 Z3276 48) 64),Z7160,(R u65 Z20 65)⟩,⟨Z746,Z4482,Z746,Z746⟩,⟨(R u96 Z1588 96),(R Z5547 u120 120),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u48 Z2351 48),Z6340,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3506,Z7310,(R u65 Z219 65)⟩,⟨(R u4 Z982 4),(R Z4711 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5743 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6557,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3713,Z7477,(R u65 Z424 65)⟩,⟨Z1155,(R Z5053 u120 120),Z1155,Z1155⟩,⟨Z2011,(R Z5860 u114 114),Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4080,(R (R Z7693 u92 92) u110 110),(R u78 Z628 78)⟩,⟨(R u91 Z1384 91),Z5269,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2185 u110 110),Z6130,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2944 121),(R Z6978 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3357,Z7196,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z790 96),Z4524,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5582 u120 120),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨(R u48 Z2409 48),(R Z6406 u92 92),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z295,Z3566,(R Z7384 u110 110),Z295⟩,⟨(R u53 Z1038 53),Z4731,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨Z2634,Z6618,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z473 78),Z3763,Z7525,(R u78 Z473 78)⟩,⟨Z1179,Z5128,Z1179,Z1179⟩,⟨Z2033,Z5962,Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z6881,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4142,(R Z7759 u110 110),(R u78 Z686 78)⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨Z2215,Z6194,Z2215,Z2215⟩,⟨(R u121 Z2979 121),(R Z7018 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3417,(R (R Z7244 u92 92) u110 110),(R u4 Z144 4)⟩,⟨Z879,Z4587,Z879,Z879⟩,⟨Z1720,Z5671,Z1720,Z1720⟩,⟨Z2442,Z6466,Z2442,Z2442⟩⟩,⟨⟨Z333,Z3611,Z7428,Z333⟩,⟨Z1090,Z4991,Z1090,Z1090⟩,⟨Z1942,(R Z5792 u120 120),Z1942,Z1942⟩,⟨Z2677,Z6682,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z531 91),Z3805,(R Z7586 u92 92),(R u91 Z531 91)⟩,⟨Z1235,(R Z5159 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z6018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2845 117),Z6911,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z710,Z4252,Z7800,Z710⟩,⟨(R u96 Z1528 96),(R Z5376 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2245,Z6253,Z2245,Z2245⟩,⟨(R (R (R Z3101 u92 92) u123 123) u128 128),Z7058,(R (R (R Z3101 u92 92) u123 123) u128 128),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3469,(R Z7268 u110 110),(R u68 Z171 68)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨Z1787,(R Z5703 u120 120),Z1787,Z1787⟩,⟨(R u48 Z2461 48),(R Z6514 u92 92),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3661,Z7454,(R u68 Z371 68)⟩,⟨Z1123,Z5027,Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R Z5823 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2728 53),Z6752,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,Z7660,(R u68 Z574 68)⟩,⟨Z1308,Z5190,Z1308,Z1308⟩,⟨Z2151,Z6077,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z6936,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z729,Z4374,Z729,Z729⟩,⟨(R u78 Z1546 78),(R Z5412 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2299,Z6304,Z2299,Z2299⟩,⟨(R (R Z3207 u110 110) u128 128),Z7108,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7178,(R u65 Z24 65)⟩,⟨Z751,(R Z4498 u120 120),Z751,Z751⟩,⟨(R u91 Z1592 91),(R Z5555 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2359 48),(R Z6358 u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3531,Z7334,(R Z250 u14 14)⟩,⟨(R u4 Z989 4),(R Z4715 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5748 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3721,(R Z7484 u110 110),(R u65 Z431 65)⟩,⟨Z1161,Z5076,Z1161,Z1161⟩,⟨Z2016,(R Z5864 u120 120),Z2016,Z2016⟩,⟨(R u117 Z2752 117),(R Z6825 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4090,(R (R Z7701 u92 92) u110 110),(R u78 Z633 78)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5277,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R Z6989 u92 92),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3375,Z7200,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨Z2413,Z6418,Z2413,Z2413⟩⟩,⟨⟨Z304,Z3582,Z7399,Z304⟩,⟨(R u117 Z1056 117),Z4919,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5777 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2646,(R Z6638 u110 110),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z485 78),Z3780,Z7533,(R u78 Z485 78)⟩,⟨Z1186,Z5136,Z1186,Z1186⟩,⟨(R u48 Z2039 48),Z5978,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2807 53),Z6889,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4174 u120 120),Z7779,(R u78 Z695 78)⟩,⟨Z1495,Z5339,Z1495,Z1495⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z7025,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3424,Z7250,(R u4 Z155 4)⟩,⟨Z888,Z4602,Z888,Z888⟩,⟨Z1734,(R Z5683 u120 120),Z1734,Z1734⟩,⟨Z2446,Z6474,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z340 4),Z3632,(R Z7434 u92 92),(R u4 Z340 4)⟩,⟨Z1101,Z5001,Z1101,Z1101⟩,⟨Z1949,(R (R Z5803 u114 114) u120 120),Z1949,Z1949⟩,⟨Z2690,Z6702,Z2690,Z2690⟩⟩,⟨⟨Z541,Z3823,(R Z7627 u110 110),Z541⟩,⟨(R u121 Z1270 121),(R Z5168 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6038,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2864 64),Z6917,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z714,Z4276,Z7806,Z714⟩,⟨(R u78 Z1532 78),(R Z5386 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2266,Z6266,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7071 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3477,(R Z7287 u110 110),(R u1 Z180 1)⟩,⟨(R u91 Z948 91),(R Z4676 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1791,Z5707,Z1791,Z1791⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6533,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3675,Z7458,(R u68 Z378 68)⟩,⟨Z1127,Z5034,Z1127,Z1127⟩,⟨Z1984,Z5830,Z1984,Z1984⟩,⟨(R u53 Z2735 53),(R Z6760 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3876,Z7665,(R u68 Z587 68)⟩,⟨Z1320,Z5207,Z1320,Z1320⟩,⟨Z2159,(R Z6086 u110 110),Z2159,Z2159⟩,⟨(R u57 Z2927 57),(R Z6942 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z733,(R Z4406 u120 120),Z733,Z733⟩,⟨Z1569,Z5416,Z1569,Z1569⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨(R u64 Z3221 64),(R Z7118 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32402 ok32402)
