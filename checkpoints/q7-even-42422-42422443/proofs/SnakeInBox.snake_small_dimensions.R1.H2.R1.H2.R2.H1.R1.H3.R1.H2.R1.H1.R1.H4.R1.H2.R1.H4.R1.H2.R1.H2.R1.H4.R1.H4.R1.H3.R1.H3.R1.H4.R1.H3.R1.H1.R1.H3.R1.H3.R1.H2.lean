import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34290 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244303) (lf 882786895388737556) (lf 286725)) (node (lf 99517413531813) (lf 1144013269854748679) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094107697) (lf 9371900847131911159852) (lf 4094107697) (lf 4094107697)) (node (lf 1826911) (lf 9372081023002843512934) (lf 1826911) (lf 1826911))) (node (node (lf 1646745) (lf 3457347) (lf 855775192826560544) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1135020364117164037) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 8486340042399976734772) (lf 15638143177) (lf 15638143177)) (node (lf 1044962122311188646) (lf 1022420479572934678) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14161207443) (lf 3482023) (lf 6936804525309719674918) (lf 14161207443)) (node (lf 33538661720085) (lf 1144040757645852677) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080977173958426768) (lf 7822338323837052616762) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523735143) (lf 846773493613166640) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627475) (lf 927836086473162757) (lf 8191345265104976052286) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1080976071359070284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631495) (lf 8855401038958056620110) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443580633) (lf 7231790286609372577804) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1204363) (lf 3195163) (lf 7969840197942238478356) (lf 1204363)) (node (lf 127005875298467) (lf 927843786880041018) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 1135006070465789998) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 1022425976460066828) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13624369291) (lf 3440975) (lf 990893079265738784) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1135023663256404052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 954862083760619572) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 1022424877887946778) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14295670933) (lf 3539325) (lf 7231970450385677025328) (lf 14295670933)) (node (lf 134702591025301) (lf 819749700785061932) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 9298122885732774887482) (lf 14698569875) (lf 14698569875)) (node (lf 16175194345) (lf 999895880944042032) (lf 16175194345) (lf 16175194345))) (node (node (lf 12684845197) (lf 1080958477629521964) (lf 12684845197) (lf 12684845197)) (node (lf 4094124077) (lf 1080981568917209174) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 8043744303011894837332) (lf 14564384981) (lf 14564384981)) (node (lf 2056379) (lf 7305649320498383061004) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3260711) (lf 1044917583901622294) (lf 122887)) (node (lf 7046897705) (lf 1144016568860000314) (lf 7046897705) (lf 7046897705)) (node (lf 954875284611965060) (lf 954875276826345518) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491))) (node (node (lf 9961593089371192508422) (lf 3391835) (lf 1044943972181000224) (lf 9961593089371192508422)) (node (lf 7583703085) (lf 1144031962022789206) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 9372026952319524274228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 124807857881120) (lf 1941675) (lf 1941675))) (node (node (lf 7895918115861830975622) (lf 139646903238663) (lf 8117540266714912718896) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 131951999451182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 7822347340931912024140) (lf 121510330785989) (lf 121510330785989)) (node (lf 679987) (lf 1130512370738184252) (lf 679987) (lf 679987))) (node (node (lf 105014032031887) (lf 119855693643822) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 918828887084220460) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610379350219) (lf 9372026969911710318676) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204511707358) (lf 7969885229540465754124) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 598041) (lf 3506485) (lf 792718200034033690) (lf 598041)) (node (lf 3154468875) (lf 1135019265344110668) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 1144031961552699438) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 882786899080019988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456911) (lf 3408231) (lf 8560081973902582349860) (lf 11879456911)) (node (lf 12282405043) (lf 126452763508836) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 9298113876334496874550) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693645) (lf 1022439172210409508) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 131951999451141) (lf 7305793462074738245692) (lf 14563877015)) (node (lf 3825655861) (lf 100066162147382) (lf 3825655861) (lf 3825655861)) (node (lf 52232775721043) (lf 9298140910026889052236) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566517) (lf 1044959921273897028) (lf 8389566517) (lf 8389566517))) (node (node (lf 3422855203) (lf 963869282075574277) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866551) (lf 9297978762848117375020) (lf 140200551866551) (lf 140200551866551)) (node (lf 1567320846287667276) (lf 1135026961187111002) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3482023) (lf 891790796242812942) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 6125057704176870785044) (lf 286731)) (node (lf 810742502000967812) (lf 981884780365135877) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499761) (lf 9298140892434703007788) (lf 499761) (lf 499761)) (node (lf 69825364418639) (lf 1022399588180606988) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1006739467) (lf 3162439) (lf 1044926379994693664) (lf 1006739467)) (node (lf 95119232770189) (lf 1144027564110495822) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 7600977391653600460852) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 1130512368188047382) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3473779) (lf 7010609516003201613862) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1135039056419192944) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107619411) (lf 9298077849736501100602) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 1022421580829409328) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 954857687928700972) (lf 8560181070686570725444) (lf 14698373275)) (node (lf 105016045559979) (lf 963883580558852174) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917878962176150) (lf 8855419053356566134862) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16376463576) (lf 6493929530858903093260) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 1597587) (lf 3211553) (lf 8191210134026410508308) (lf 1597587)) (node (lf 1035927981128999046) (lf 963872583899070522) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 55531042021443) (lf 1035927976698888238) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245034143) (lf 1044959917515800588) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 9887797105876965343236) (lf 3424597) (lf 882808885621522464) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 1144030862041055239) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 8855401024664405458996) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 1044959918455324698) (lf 892971) (lf 892971))) (node (node (lf 10256777027746147745798) (lf 3441023) (lf 8191201142220318539824) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 963864888861179948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133264076869) (lf 9298140900131284402234) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175145137) (lf 1022420481854636088) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832279693) (lf 1144008872278605868) (lf 14832279693) (lf 14832279693)) (node (lf 68723570860077) (lf 1080983767940464730) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777877) (lf 981901273710936148) (lf 1777877) (lf 1777877)) (node (lf 8389500989) (lf 7305703363693911605260) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1171591) (lf 3457325) (lf 7305703369191469744150) (lf 1171591)) (node (lf 15637749927) (lf 963882476215304197) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 1144026463994478638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1130525561790906382) (lf 1892579) (lf 1892579))) (node (node (lf 7600770206283894702214) (lf 3539291) (lf 1044956066809085984) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 119855827943514) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232104501263) (lf 8855274924974350483510) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 124809334456352) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 98966650789940) (lf 8117414170323392626744) (lf 1677910037)) (node (lf 101717107957911) (lf 918833290633904180) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 9371873843126332932172) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007251) (lf 1044959920737026108) (lf 2007251) (lf 2007251))) (node (node (lf 122606218043535) (lf 131948911902725) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 1144008871808188460) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 9371927891819419615318) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555359906676926) (lf 666610812324053006) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1187975) (lf 3424567) (lf 8117423161029972967450) (lf 1187975)) (node (lf 12550774955) (lf 1144026464598868044) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 126450683117614) (lf 5973286981) (lf 5973286981)) (node (lf 65427989127207) (lf 1022438071625023508) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1450129) (lf 3228009) (lf 8117414159328276348964) (lf 1450129)) (node (lf 12550856883) (lf 138546787418117) (lf 12550856883) (lf 12550856883)) (node (lf 1695949) (lf 8855419040162426601526) (lf 1695949) (lf 1695949)) (node (lf 7315497005) (lf 1022420480646676518) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667668) (lf 138549069389948) (lf 8117459208518689669180) (lf 972878684850667668)) (node (lf 12416639157) (lf 918836589168787514) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1144026463994675276) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 1044959921408114758) (lf 2072821) (lf 2072821))) (node (node (lf 11476983971) (lf 98962757812229) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044470) (lf 8855274919476792344620) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810651) (lf 9371981937213971415130) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 8117315068041846112270) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 8560027921910960783380) (lf 1138821)) (node (lf 56628540203047) (lf 1135007169977434117) (lf 56628540203047) (lf 56628540203047)) (node (lf 466977) (lf 1135001672419672108) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 738667312957390860) (lf 17114587355) (lf 17114587355))) (node (node (lf 9597722763) (lf 3342663) (lf 882802288551657504) (lf 9597722763)) (node (lf 103915728511117) (lf 981901275925528660) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 8855355988668131672116) (lf 14698520779) (lf 14698520779)) (node (lf 13282160193960348811304) (lf 1130525562327777302) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 8117423167627042734118) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 1144046255204073479) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 9371873833230728282170) (lf 14430150867) (lf 14430150867)) (node (lf 16175194319) (lf 1130511270421233712) (lf 16175194319) (lf 16175194319))) (node (node (lf 120407194820747) (lf 981879285692973100) (lf 8560280149878373056580) (lf 120407194820747)) (node (lf 105015911211163) (lf 1144027565653999694) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1080977167783592014) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 792710503452639244) (lf 2056315) (lf 2056315)))) (node (node (node (lf 106501) (lf 3424547) (lf 8560181044298291658772) (lf 106501)) (node (lf 3288670247) (lf 102263641899066) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 918836583665713198) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579551) (lf 124804099473422) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11610988683) (lf 3424599) (lf 990896377800671264) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 117654455762949) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 9298140896832749518900) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 124806381305888) (lf 909355) (lf 909355))) (node (node (lf 118207768879251) (lf 94567060045829) (lf 8191210149419573297200) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 1135001674701570092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 1135009369001066554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 1022435875017654328) (lf 958547) (lf 958547))) (node (node (lf 120956615032972) (lf 100064618266670) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570810925) (lf 131951999451236) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777817) (lf 9371927890719907987540) (lf 1777817) (lf 1777817)) (node (lf 1139548161054703804) (lf 7305739392490930634764) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 139271) (lf 3408175) (lf 8117414151631694954518) (lf 139271)) (node (lf 12416589993) (lf 112156897542149) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 1135020364117164078) (lf 118211393151171) (lf 118211393151171)) (node (lf 59930430971941) (lf 137998641659924) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187857) (lf 3514795) (lf 7010510435711887654948) (lf 1187857)) (node (lf 1080961228892078224) (lf 1080983766396960858) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13893198023) (lf 8855355989767643299894) (lf 13893198023) (lf 13893198023)) (node (lf 1663147) (lf 1022408385884373028) (lf 1663147) (lf 1663147))) (node (node (lf 2214797333) (lf 113260301967438) (lf 8117450199120411656248) (lf 2214797333)) (node (lf 105015642841239) (lf 981883685417205812) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 9298113888429124780108) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 990896378270679102) (lf 2056371) (lf 2056371))) (node (node (lf 999886538786652302) (lf 138547391594542) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1144031961552814166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024113) (lf 6493929531958414721038) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1187973) (lf 3391803) (lf 792723697592205344) (lf 1187973)) (node (lf 837764100167843978) (lf 981897974504865797) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646791) (lf 1135033558256893998) (lf 1646791) (lf 1646791)) (node (lf 108203214782563847118798886) (lf 1022401787874983958) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 3441003) (lf 8560262117887677497380) (lf 5570207763)) (node (lf 12550824083) (lf 139646903238756) (lf 12550824083) (lf 12550824083)) (node (lf 1974479) (lf 1080963973644058678) (lf 1974479) (lf 1974479)) (node (lf 16980484301) (lf 1022425978204897318) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270046982567772170) (lf 139648581034110) (lf 8117450202418946539582) (lf 1270046982567772170)) (node (lf 12416622745) (lf 1080966175754420282) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 9298239989218691383372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1022439175968505948) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894275619) (lf 1080962874132037637) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196298398) (lf 8043699245025388494892) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16980353237) (lf 1080990361923141732) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 8117423154432903200782) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 7305703368091958116372) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 1144014369970962486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 9372026947921477763116) (lf 13356277955) (lf 13356277955)) (node (lf 14967038111) (lf 1022421578413490188) (lf 14967038111) (lf 14967038111))) (node (node (lf 10403045515) (lf 3457357) (lf 999895880608120864) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1035944469373550597) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 8855364995867386429492) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 1022408385213284378) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147925139) (lf 3416479) (lf 7231952435987167510576) (lf 12147925139)) (node (lf 103916265447589) (lf 1144052852273938439) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 9298113878533520130106) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 1022435874480783408) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539877081226) (lf 1035922479140667397) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 1080980469405581396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691760790363645214744) (lf 9298194954321929224270) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 972854491231813644) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3309861) (lf 792716001010778134) (lf 1155205)) (node (lf 3825541157) (lf 1080966174210916410) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 102261292744750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 1022413881966198798) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 990899676335603744) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 1135024762163740677) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480325) (lf 1144013269855141940) (lf 15906480325) (lf 15906480325)) (node (lf 1958125) (lf 124807320944672) (lf 1958125) (lf 1958125))) (node (node (lf 100615985488019) (lf 126452897726469) (lf 7969885249331675054128) (lf 100615985488019)) (node (lf 31339772698647) (lf 102265185058862) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 9371981919621785370682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 1022421581634715708) (lf 974931) (lf 974931))) (node (node (lf 120958896734348) (lf 113258757996590) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685107373) (lf 1135033560538775654) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 8855473099850629562452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 7231979437793722482700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3211569) (lf 8560145016600784257046) (lf 204817)) (node (lf 3154485291) (lf 1080976068271767557) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 1135023662652096558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 1130500273425743892) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3457381) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 1466419) (lf 1144034160575987717) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 9298086854736732602422) (lf 16040714439) (lf 16040714439)) (node (lf 8389533805) (lf 1022424878559035428) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972959257) (lf 10604019717) (lf 7231979464182001549372) (lf 5972959257)) (node (lf 828762948696850582) (lf 1135006072748081204) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9002984002601856041108) (lf 9298122895628379537484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1126034062429536434) (lf 1022425980218163268) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 8191210140077751713934) (lf 819754097153851444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705591) (lf 7896026213243641315372) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718605909) (lf 9372026971011221946454) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260675) (lf 738668406630514702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253521) (lf 3522875) (lf 972867685371379744) (lf 1253521)) (node (lf 33538124849165) (lf 1035941170838618117) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 9297978767246163886132) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 1022408384944848918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 3285391) (lf 7010555472807673069606) (lf 12013707411)) (node (lf 33538661834773) (lf 1080990363466727526) (lf 33538661834773) (lf 33538661834773)) (node (lf 1679505) (lf 9298194941127789690934) (lf 1679505) (lf 1679505)) (node (lf 7584211047) (lf 1130525563401519142) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671579283) (lf 819749699107340332) (lf 8560181067388035842110) (lf 10671579283)) (node (lf 34638576050203) (lf 954875281792467020) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 8855392031758801862734) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 6493893502061884063756) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414891845003001860) (lf 1135006071070359604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516153) (lf 8855364991469339918380) (lf 516153) (lf 516153)) (node (lf 2072797) (lf 1144046255204073572) (lf 2072797) (lf 2072797)) (node (lf 3260685) (lf 7969669061156398088212) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 972858889278324756) (lf 548869)) (node (lf 6641602578041397330052) (lf 1144013270459334708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107681) (lf 8855401020266358947884) (lf 4094107681) (lf 4094107681)) (node (lf 52232909938767) (lf 9372081028500401651824) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1646761) (lf 3195205) (lf 882796790993436704) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 1135020364721520718) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 8855274923874838855732) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 1022421579084578838) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 3359091) (lf 7010591501604692099110) (lf 12013756563)) (node (lf 93089501971846011145191444) (lf 1144040758115811430) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698111123) (lf 927836090164428844) (lf 8560289153779092930622) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 1135019266887614540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976631447) (lf 9298122896727891165262) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443580601) (lf 8117234002149041668108) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1335435) (lf 3244315) (lf 8117414150532183326740) (lf 1335435)) (node (lf 819747502366670982) (lf 954865384510095418) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8338874188302428700867) (lf 1144013269854748718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 1022435872064864268) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 999900278654697504) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1135023663390621780) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458688581) (lf 8855392017465150701620) (lf 51132458688581) (lf 51132458688581)) (node (lf 893027) (lf 1022425977399590938) (lf 893027) (lf 893027))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7305757426680649449520) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 837764099294576684) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 9371909862027747311674) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194289) (lf 1022439173015715888) (lf 16175194289) (lf 16175194289))) (node (node (lf 14832328845) (lf 1135001672419213317) (lf 14832328845) (lf 14832328845)) (node (lf 8389107771) (lf 1135024764445753430) (lf 8389107771) (lf 8389107771)) (node (lf 1777879) (lf 8855401042256591503444) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 8560027917512914272268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3309863) (lf 7305658333195195957270) (lf 188423)) (node (lf 11342766245) (lf 1144016568994218042) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 981896874993221678) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1130512367651176462) (lf 843875) (lf 843875))) (node (node (lf 113810124972175) (lf 3440987) (lf 990910671452045344) (lf 113810124972175)) (node (lf 7583703081) (lf 1144031962157006934) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 138001997414432) (lf 1958115) (lf 1958115))) (node (node (lf 7896026202252887867526) (lf 94568604295212) (lf 8191345257408394657840) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 138549069316142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 8043708269816829296716) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 1022435875286089788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218076303) (lf 8926298158) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091061) (lf 954857684640055340) (lf 16980091061) (lf 16980091061)) (node (lf 122610379350171) (lf 9372081013107238862932) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204511707326) (lf 8560181039900245147660) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598057) (lf 3522869) (lf 6789194537325686030362) (lf 598057)) (node (lf 3959775267) (lf 1144026463994478597) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 1080983764853276718) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1130511268542185492) (lf 1892455) (lf 1892455))) (node (node (lf 1187983) (lf 3424615) (lf 7231952429390097743908) (lf 1187983)) (node (lf 12550840499) (lf 126452897726564) (lf 12550840499) (lf 12550840499)) (node (lf 122609439662223) (lf 9371900852629469298742) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 1044959919126413348) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 131951999623280) (lf 7969876248729490063420) (lf 12416393365)) (node (lf 3825639449) (lf 1080963976731164726) (lf 3825639449) (lf 3825639449)) (node (lf 52232775721031) (lf 9371927886321861476428) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 1022435875957178438) (lf 7852564565) (lf 7852564565))) (node (node (lf 87650737709102135901454371) (lf 963869285364187188) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866527) (lf 9371765739143089799212) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853205) (lf 1144034160576069722) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 990869989521358862) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 6493992585651732906004) (lf 548875)) (node (lf 810742502202318980) (lf 100062269456389) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 499745) (lf 9371927868729675431980) (lf 499745) (lf 499745)) (node (lf 1576312102422495310) (lf 1022401787203895308) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1812045835) (lf 3211591) (lf 828759092217905184) (lf 1812045835)) (node (lf 103915460059277) (lf 963886874261880837) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 7822338320538517733428) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 1022435872735952918) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801122323) (lf 3539315) (lf 7231970444888118886438) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 1135039056553410672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151171) (lf 9371864826031473524794) (lf 5839151171) (lf 5839151171)) (node (lf 7449731119) (lf 1130507971886301232) (lf 7449731119) (lf 7449731119))) (node (node (lf 102815008776339) (lf 963864887183458348) (lf 8117540277710028996676) (lf 102815008776339)) (node (lf 105016045559963) (lf 981897979068366926) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 9298140911126400680014) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16376463544) (lf 7231799293808627335180) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1597603) (lf 3244321) (lf 8560145015501272629268) (lf 1597603)) (node (lf 1035927981061849222) (lf 981886979388424197) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 1080963973643681838) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 1022398488803180558) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 990895278289027104) (lf 9887797121270128132100)) (node (lf 61027123585063) (lf 1144030862645379156) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285601153092) (lf 9298122882434240004148) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909411) (lf 124805575901216) (lf 909411) (lf 909411))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 8560136023695180660784) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 981879287370694700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076821) (lf 9371927876426256826426) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 1022424879901212728) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607381) (lf 1144008872412823596) (lf 14832607381) (lf 14832607381)) (node (lf 4094074925) (lf 1135026963469008986) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 8486484175180238897236) (lf 14564368585) (lf 14564368585)) (node (lf 8389369917) (lf 8117360102938608271372) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1237127) (lf 3506477) (lf 7969786155846221561878) (lf 1237127)) (node (lf 11879653541) (lf 963882479503720524) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 981897974504865838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1044959917650018318) (lf 1859779) (lf 1859779))) (node (node (lf 927820697673220230) (lf 3342685) (lf 6494001601647080685604) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1035947767908483077) (lf 132503030833297) (lf 132503030833297)) (node (lf 12322920488879339946054) (lf 9297996782744185028662) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1859787) (lf 124809468690464) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 102265185689658) (lf 8560136028093227171896) (lf 2214797335)) (node (lf 105015777091751) (lf 927840489888661556) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 7896161338824648720460) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 1022424880303865918) (lf 2007219) (lf 2007219))) (node (node (lf 122608365592727) (lf 131950321729582) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341815) (lf 6862999537914772619308) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 1035945568885309526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849841) (lf 6051198666989325418510) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253511) (lf 3473719) (lf 8191210137324945391642) (lf 1253511)) (node (lf 11611234443) (lf 954876376337989637) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 138546787418158) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022439171136667668) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3309929) (lf 8191210142822503530532) (lf 1204243)) (node (lf 12282388643) (lf 138547391594596) (lf 12282388643) (lf 12282388643)) (node (lf 16174932173) (lf 9298140897932261146678) (lf 16174932173) (lf 16174932173)) (node (lf 16980517101) (lf 1022421580158320678) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269787) (lf 138549069406332) (lf 8117540273311982485564) (lf 1269787)) (node (lf 12416639145) (lf 954865386187817018) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470535) (lf 8855473095452583051340) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007253) (lf 1022438076188426328) (lf 2007253) (lf 2007253))) (node (node (lf 12013887651) (lf 98964972798004) (lf 12013887651) (lf 12013887651)) (node (lf 1144019321196298398) (lf 9297996777246626889772) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 139103053766869) (lf 9298239996915272777818) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 6936768483318561112078) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 6789194534027151147028) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1135007170581987382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 401441) (lf 1144008871808630828) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 1022408384273760268) (lf 14967070879) (lf 14967070879))) (node (node (lf 10403029131) (lf 3375437) (lf 891809487940616224) (lf 10403029131)) (node (lf 103915460010125) (lf 116554944118789) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9298077846437966217268) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 1044959918186889238) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 8191210143922015158310) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 1144046255808168048) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698586323) (lf 8043735281518988918842) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 1022425978875985968) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 981879285827190828) (lf 8191345269503022563398) (lf 120409073901723)) (node (lf 9224227824150620029098) (lf 963886879093735508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205854937160) (lf 1135020364117344334) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1024123) (lf 855760899175350284) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3457315) (lf 8560262109091584475156) (lf 172037)) (node (lf 3825541159) (lf 1035930177802911802) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 927843783054671918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699514015) (lf 1022407284896333838) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 13758472331) (lf 3178841) (lf 999903577189629984) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 117656804687958) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980293) (lf 9371927873127721943092) (lf 13758980293) (lf 13758980293)) (node (lf 811051) (lf 138000520839200) (lf 811051) (lf 811051))) (node (node (lf 100615985504407) (lf 98965106622469) (lf 7305793455477668479024) (lf 100615985504407)) (node (lf 1499191) (lf 1144008873956327468) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1144016568390025274) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958515) (lf 1022439173552586808) (lf 958515) (lf 958515))) (node (node (lf 120958896783508) (lf 102263507337262) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399665325) (lf 138549069316196) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 1080980466318475348) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 8560117989505461846028) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 204805) (lf 3440943) (lf 8560136009401529499670) (lf 204805)) (node (lf 15637815465) (lf 112159112331340) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 1144027563506122798) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140973581) (lf 3375461) (lf 8560036937906308562980) (lf 1140973581)) (node (lf 131953275011216) (lf 1135026961187028997) (lf 131953275011216) (lf 131953275011216)) (node (lf 14966972619) (lf 9298077847537477845046) (lf 14966972619) (lf 14966972619)) (node (lf 9224444023323630321834) (lf 1022413883442593828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410069) (lf 116558836850772) (lf 8560172056890246201400) (lf 3825410069)) (node (lf 105015642742935) (lf 98966650519604) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 9371900864724097204300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 1022439173955239998) (lf 1859795) (lf 1859795))) (node (node (lf 999903581552459926) (lf 138547525812270) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 9371756731943835041836) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 8855473100950141190230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 7305586271203111387150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253509) (lf 3440955) (lf 846766893925957664) (lf 1253509)) (node (lf 1417261) (lf 981897977524863054) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 1135039055815114798) (lf 14564270279) (lf 14564270279)) (node (lf 108203214755541699262988326) (lf 124804636344342) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812127763) (lf 3457387) (lf 8560280132286187012132) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 139647037456484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695889) (lf 1135007169977810998) (lf 1695889) (lf 1695889)) (node (lf 16980484269) (lf 1130512369261789222) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064574753816586) (lf 94566925844524) (lf 8191237178713918963774) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 1135009371282964538) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215052822) (lf 9372026965513663807564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443416757) (lf 1044959923018727518) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894308389) (lf 1080962875541815348) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358177) (lf 8855355984270085161004) (lf 4228358177) (lf 4228358177)) (node (lf 1810645) (lf 1135033558256894052) (lf 1810645) (lf 1810645)) (node (lf 3178765) (lf 8191210130727875624974) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 8117360107336654782484) (lf 1204359)) (node (lf 100616656707747) (lf 918836587491065914) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161584323) (lf 9372080991117006307372) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 1022424876948422668) (lf 17114587343) (lf 17114587343))) (node (node (lf 11476787339) (lf 3490125) (lf 1044931877552914464) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1035944471454072916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 9298086853637220974644) (lf 14698504387) (lf 14698504387)) (node (lf 15638257833) (lf 1022413882771505178) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295408787) (lf 3441021) (lf 8117396151526836600880) (lf 14295408787)) (node (lf 103916265447573) (lf 1144052852877934716) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 9371900854828492554298) (lf 14430134467) (lf 14430134467)) (node (lf 7584194665) (lf 1130522265537675312) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094669) (lf 1035922481221517356) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 1135023664934125652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1549287205854838808) (lf 9298239990318203011150) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2072827) (lf 1044912086343483404) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3162407) (lf 828744798566613014) (lf 1220741)) (node (lf 7046766629) (lf 1135009369605242938) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 1080966172666970158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827033) (lf 1022418280012775438) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3293529) (lf 1044942872669356064) (lf 1171471)) (node (lf 3288719401) (lf 1135024762768031830) (lf 3288719401) (lf 3288719401)) (node (lf 13758931085) (lf 9298194940028278063156) (lf 13758931085) (lf 13758931085)) (node (lf 1941731) (lf 138001460477984) (lf 1941731) (lf 1941731))) (node (node (lf 118209782145171) (lf 131950455947269) (lf 8117459201921619902512) (lf 118209782145171)) (node (lf 34638307581975) (lf 112160789856302) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 9298239979323086733370) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 1022424880169648188) (lf 974899) (lf 974899))) (node (node (lf 87421577519247) (lf 116557158711342) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 1135039058096914544) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608357357895706) (lf 9298194957620464107604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523604031) (lf 8191210129628363997196) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 335889) (lf 3375413) (lf 7969885235038023893014) (lf 335889)) (node (lf 3959791659) (lf 1080976069681348684) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 1144030862041055278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022420479438716948) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3506533) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 3691421747) (lf 1144034161046044762) (lf 3691421747) (lf 3691421747)) (node (lf 13893165199) (lf 9371873831031705026614) (lf 13893165199) (lf 13893165199)) (node (lf 7584194637) (lf 1130511269615927332) (lf 7584194637) (lf 7584194637))) (node (node (lf 5973155865) (lf 10604290148) (lf 8117423179721670639676) (lf 5973155865)) (node (lf 855785096552431766) (lf 1144013272002838580) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002017000365523092) (lf 9371909871923351961676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1022435875822960708) (lf 2007157) (lf 2007157))) (node (node (lf 158331889188880) (lf 837768490630152197) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705583) (lf 8043600165833586163756) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718605901) (lf 9372081014206750490710) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 792711602964267022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384593) (lf 3350935) (lf 990882084149297184) (lf 1384593)) (node (lf 59926403915789) (lf 1080977167783411717) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 9371765743541136310324) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999238) (lf 1130494776001740822) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14161191059) (lf 3375473) (lf 7231916401692590342182) (lf 14161191059)) (node (lf 29140480991253) (lf 1135033558256893957) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174915729) (lf 9298239977124063477814) (lf 16174915729) (lf 16174915729)) (node (lf 8523751535) (lf 1044959919260631078) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671579275) (lf 837764097616855084) (lf 8117540274411494113342) (lf 10671579275)) (node (lf 32439015923739) (lf 963882481047224396) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748119) (lf 9298113889528636407886) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 7231763265011608305676) (lf 7986798679) (lf 7986798679))) (node (node (lf 95119098552483) (lf 1135006071204577332) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228259873) (lf 9371873825534146887724) (lf 4228259873) (lf 4228259873)) (node (lf 139103053717709) (lf 1144052852273938532) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326221) (lf 8559964871516177481748) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 990873288056242196) (lf 90119)) (node (lf 774711505958748292) (lf 918834388467810358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 499769) (lf 9371909854331165917228) (lf 499769) (lf 499769)) (node (lf 69825364451415) (lf 1022395190134030348) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7379454317793767374980) (lf 3260741) (lf 891803990382395424) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1135020364855738446) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 9297996781644673400884) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1022424877619511318) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3391859) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1144040758250029158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 8486421110491804434490) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 1130506872374657072) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 927836090298646572) (lf 8117459212916736180292) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 1144026466142371916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 981897975176052814) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443449529) (lf 8559955859918876213260) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1597579) (lf 3277083) (lf 8560136008302017871892) (lf 1597579)) (node (lf 1035920284480454790) (lf 954865384644313146) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 837769590141796398) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 1022438071088152588) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155085) (lf 3490127) (lf 1044936275599491104) (lf 1155085)) (node (lf 26941189316623) (lf 1144030862041055237) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 9298113875234985246772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 1022438072027676698) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 3383707) (lf 7969840213335401267248) (lf 1237015)) (node (lf 134702322458773) (lf 927836091842150444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 8486484160886587736122) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 1130525564072607792) (lf 16175177961) (lf 16175177961))) (node (node (lf 14832607387) (lf 1135001673023848492) (lf 14832607387) (lf 14832607387)) (node (lf 33539064504365) (lf 1144031963700510806) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384921) (lf 9298122900026426048596) (lf 14564384921) (lf 14564384921)) (node (lf 8389566525) (lf 6936768482219049484300) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 319495) (lf 3375405) (lf 6789194535126662774806) (lf 319495)) (node (lf 11879653543) (lf 927853682350473292) (lf 11879653543) (lf 11879653543)) (node (lf 56630151012419) (lf 1080976068271767598) (lf 56630151012419) (lf 56630151012419)) (node (lf 811075) (lf 1022435872199081998) (lf 811075) (lf 811075))) (node (node (lf 113810124955787) (lf 3473755) (lf 1044953867785797664) (lf 113810124955787)) (node (lf 7583703057) (lf 119853479051269) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 7822257256844736544822) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056431) (lf 124809065988128) (lf 2056431) (lf 2056431))) (node (node (lf 7896026205551489900678) (lf 10604290094) (lf 8560280138883256778800) (lf 7896026205551489900678)) (node (lf 105015777091763) (lf 819754098831573044) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510599237829) (lf 8855365009061525962828) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056437) (lf 1022438074309378108) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592731) (lf 126450682675205) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091053) (lf 94564711252012) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 8855419057754612645974) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204511576254) (lf 8560262104693537964044) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 79791760605869320014184452) (lf 3359031) (lf 6936768489915630878746) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1144026464464650316) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 1135026961187029038) (lf 5973286983) (lf 5973286983)) (node (lf 65428391796839) (lf 1022425976996937748) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 11879456909) (lf 3457383) (lf 8117396144929766834212) (lf 11879456909)) (node (lf 12148170915) (lf 131948912345093) (lf 12148170915) (lf 12148170915)) (node (lf 131405532684431) (lf 8855401025763917086774) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 1022413883576811558) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 131951999639664) (lf 8117450201319434911804) (lf 14563877013)) (node (lf 101717107974313) (lf 1135007172259708982) (lf 101717107974313) (lf 101717107974313)) (node (lf 65427317923927) (lf 1080976068271964236) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564533) (lf 1022438074980466758) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 981883680853491717) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 837764095402262572) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853197) (lf 8855473103149164445786) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 1044913185855111182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 7231862348601457147924) (lf 286739)) (node (lf 1368103) (lf 1080963975053443126) (lf 1368103) (lf 1368103)) (node (lf 3825606689) (lf 1035922479141126188) (lf 3825606689) (lf 3825606689)) (node (lf 14967070935) (lf 124803965255692) (lf 14967070935) (lf 14967070935))) (node (node (lf 5033271307) (lf 3260743) (lf 846773490995822624) (lf 5033271307)) (node (lf 103915728511141) (lf 963886877550231636) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 8043699249423435006004) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227529) (lf 1022438071759241238) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801155093) (lf 3252619) (lf 8117414160427787976742) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 1144046255204073477) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107586627) (lf 8855364999165921312826) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 1022424879364341808) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407194820755) (lf 963864887317676076) (lf 8560262135479863541828) (lf 120407194820755)) (node (lf 103916399583387) (lf 1080977170870698062) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962077846) (lf 9371927887421373104206) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16376332472) (lf 8559964867118130970636) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 8117450179329202356244) (lf 7158066364012550996100)) (node (lf 1384489) (lf 981886982274367546) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 1135007169977434158) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579599) (lf 1022399588314824718) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9887797121270329483268) (lf 3490133) (lf 1044938474622779424) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 981902372551442437) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 9371909858729212428340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007727) (lf 124805710135328) (lf 1007727) (lf 1007727))) (node (node (lf 87421443301523) (lf 3506559) (lf 7231979457584931782704) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 94568604008492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1035930175722520634) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 1022425979412856888) (lf 974965) (lf 974965))) (node (node (lf 14832607373) (lf 98964972404782) (lf 14832607373) (lf 14832607373)) (node (lf 8389107765) (lf 1144034162723766362) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 8855419056655101018196) (lf 14564368537) (lf 14564368537)) (node (lf 114852565098911132447113276) (lf 8191147079233580695564) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1368199) (lf 3522861) (lf 8117360108436166410262) (lf 1368199)) (node (lf 12416524453) (lf 981896874993221637) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1035941170838618158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1022399588717477908) (lf 1859747) (lf 1859747))) (node (node (lf 927828394321764486) (lf 3318163) (lf 6789149506826970382372) (lf 927828394321764486)) (node (lf 97318323159184) (lf 1080983764853276677) (lf 97318323159184) (lf 97318323159184)) (node (lf 12322920488879339945998) (lf 9371783759039157452854) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1859755) (lf 138003608223776) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 112160789856261) (lf 8117423177522647384120) (lf 3825410071)) (node (lf 105015777091735) (lf 954862087652933684) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 8486457149184428113996) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056419) (lf 1022425979815510078) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592719) (lf 131950455947310) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 810742497637990444) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1080981565830103126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040509) (lf 6493920524759159963662) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1384583) (lf 3522871) (lf 7969885237237047148570) (lf 1384583)) (node (lf 12550758563) (lf 963883575726948357) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 139646433263662) (lf 7047159881) (lf 7047159881)) (node (lf 65427854647335) (lf 1044959918052671508) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1543675923) (lf 3359083) (lf 8560172045895129923620) (lf 1543675923)) (node (lf 12282388627) (lf 138547525812324) (lf 12282388627) (lf 12282388627)) (node (lf 1695945) (lf 9371927874227233570870) (lf 1695945) (lf 1695945)) (node (lf 16175177933) (lf 1130507971215212582) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738707987) (lf 139648580960261) (lf 8560262131081817030716) (lf 50031738707987)) (node (lf 12416639129) (lf 981886983952089146) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 9298194953222417596492) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 1022439175700070488) (lf 2007221) (lf 2007221))) (node (node (lf 8338730055520019054755) (lf 1035926877187244037) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 9371783753541599313964) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832853205) (lf 9372026973210245202010) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 8117360104038119899150) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 6936768486617095995412) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1135007170716205110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 9298194935630231552044) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 1022413881831981068) (lf 14967038159) (lf 14967038159))) (node (node (lf 11476770955) (lf 3391821) (lf 972874282441244704) (lf 11476770955)) (node (lf 130303739076749) (lf 116557158842452) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 9371864822732938641460) (lf 13893198019) (lf 13893198019)) (node (lf 16175145191) (lf 124804904779802) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182981059645284720644) (lf 3375485) (lf 6936804530807277813808) (lf 10182981059645284720644)) (node (lf 103915996995749) (lf 1144052852273938437) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916739) (lf 8486457139288823463994) (lf 14295916739) (lf 14295916739)) (node (lf 16040911055) (lf 1130512369932877872) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 94564711235589) (lf 8560280150977884684358) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 981901277603250260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691760790363645214744) (lf 1144027563506303054) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 882782497342226444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3195173) (lf 738672804677025814) (lf 303109)) (node (lf 7046766631) (lf 1080966172666970117) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 954865381221548078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9371950412022486253726) (lf 1022408384407977998) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 11611021453) (lf 3211609) (lf 891820483057057824) (lf 11611021453)) (node (lf 1450033) (lf 1080981565829988357) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 1035926877187637300) (lf 13758980237) (lf 13758980237)) (node (lf 614443) (lf 124806918242336) (lf 614443) (lf 614443))) (node (node (lf 118208171548823) (lf 119855827861509) (lf 8117450194722365145136) (lf 118208171548823)) (node (lf 34638441930791) (lf 98966650126382) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 8855473085556978401338) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007735) (lf 1130525564609478712) (lf 1007735) (lf 1007735))) (node (node (lf 120958896783500) (lf 102263641554990) (lf 120958896783500) (lf 120958896783500)) (node (lf 12685107381) (lf 139648580960356) (lf 12685107381) (lf 12685107381)) (node (lf 52233044189211) (lf 1135023662652227668) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548160517701820) (lf 7010609501709550452748) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 335877) (lf 3457327) (lf 8117423158830949711894) (lf 335877)) (node (lf 15637881001) (lf 1035940071326973957) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 981901273039798318) (lf 127008023109831) (lf 127008023109831)) (node (lf 59930162274341) (lf 1022408384810631188) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2214731791) (lf 3391845) (lf 6789194542823244169252) (lf 2214731791)) (node (lf 131953274978448) (lf 1135026961791287386) (lf 131953274978448) (lf 131953274978448)) (node (lf 13893197967) (lf 9371864823832450269238) (lf 13893197967) (lf 13893197967)) (node (lf 1941613) (lf 1022420480512458788) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 117658348478550) (lf 8117459206319666413624) (lf 5972893717)) (node (lf 855785096552530086) (lf 1035926880945750068) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8117540287063797563540) (lf 8486466156383682871372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 999903581552459918) (lf 139646903238702) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 6863008545114027376684) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 9298194958719975735382) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8117243010447808053262) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384581) (lf 3473723) (lf 882795691481792544) (lf 1384581)) (node (lf 26941055082509) (lf 113256409186309) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1144046255204073518) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 137998775877654) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 3506539) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 1482805) (lf 1080990361923141637) (lf 1482805) (lf 1482805)) (node (lf 1679561) (lf 1144014369366769718) (lf 1679561) (lf 1679561)) (node (lf 15906480301) (lf 1022435873809694758) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270064576834265106) (lf 810742499852582956) (lf 8117459209618201296958) (lf 1270064576834265106)) (node (lf 1531963) (lf 1144016570537721914) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 9372081008709192351820) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 639588115048153100) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894341157) (lf 1080962875676033076) (lf 55528894341157) (lf 55528894341157)) (node (lf 516157) (lf 9298077842039919706156) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1144040757645852772) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 675621310113693716) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 8191147083631627206676) (lf 1335431)) (node (lf 127004935774371) (lf 918836587625283642) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624729795) (lf 837768490630152238) (lf 13624729795) (lf 13624729795)) (node (lf 14966972575) (lf 882782501033508876) (lf 14966972575) (lf 14966972575))) (node (node (lf 13624270987) (lf 3539277) (lf 846777889042399264) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1080980466318344197) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 9371873829932193398836) (lf 14698504331) (lf 14698504331)) (node (lf 16175145161) (lf 1022420479841370138) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147957909) (lf 3473789) (lf 8191183127821809025072) (lf 12147957909)) (node (lf 101716973625493) (lf 94568603566124) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 8486466146488078221370) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 990888681689284656) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684845205) (lf 1080958476085460997) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 1144030864188883028) (lf 1548349) (lf 1548349)) (node (lf 1549287205720621080) (lf 9372026966613175435342) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2089211) (lf 6125057699778824273932) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3211559) (lf 972859988789952534) (lf 1351813)) (node (lf 3825606697) (lf 1135009369739460666) (lf 3825606697) (lf 3825606697)) (node (lf 954873085387358340) (lf 1135009369000722478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1810649) (lf 1022420479036063758) (lf 1810649) (lf 1810649))) (node (node (lf 43433863536651) (lf 3342681) (lf 972886377069330464) (lf 43433863536651)) (node (lf 3288719377) (lf 1135024762902249558) (lf 3288719377) (lf 3288719377)) (node (lf 15906480269) (lf 9371981916323250487348) (lf 15906480269) (lf 15906480269)) (node (lf 2056429) (lf 124807723647008) (lf 2056429) (lf 2056429))) (node (node (lf 118209782210711) (lf 138547525812229) (lf 8191246178216592326704) (lf 118209782210711)) (node (lf 65425170161703) (lf 116558836432942) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 9372026955618059157562) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 882808889312575548) (lf 811091) (lf 811091))) (node (node (lf 105014032031895) (lf 117656670355502) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091067) (lf 1144046257351671920) (lf 16980091067) (lf 16980091067)) (node (lf 104576584816600607743361050) (lf 9371981933915436531796) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 115457101795695841518534718) (lf 7305793435686459179020) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598033) (lf 3424565) (lf 8117459187627968741398) (lf 598033)) (node (lf 3020251147) (lf 1135019264605519877) (lf 3020251147) (lf 3020251147)) (node (lf 8486466157489772093574) (lf 1080981565829988398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598382910851810972958756) (lf 1022421578950361108) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288604689) (lf 3539301) (lf 7305703376888051138596) (lf 3288604689)) (node (lf 3959857203) (lf 1144034161180262490) (lf 3959857203) (lf 3959857203)) (node (lf 14966972559) (lf 8043735279319965663286) (lf 14966972559) (lf 14966972559)) (node (lf 7584194605) (lf 1022425978070679588) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893333) (lf 10604306532) (lf 8191210156016643063868) (lf 10268893333)) (node (lf 855784546461073558) (lf 837769596852715574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834291348) (lf 981896875664425036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566565) (lf 1022438074846249028) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 837768495797583924) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 819749696892747820) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556749) (lf 1035947767908565082) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326211) (lf 828740400520101902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646737) (lf 3547567) (lf 1044925280483049504) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1080977169192976462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777865) (lf 7822257255745224917044) (lf 1777865) (lf 1777865)) (node (lf 1071984270166999206) (lf 1022413882503069718) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403111059) (lf 3408241) (lf 8117360117232259432486) (lf 10403111059)) (node (lf 33538930286613) (lf 1135033558861054054) (lf 33538930286613) (lf 33538930286613)) (node (lf 1974473) (lf 9372026953419035902006) (lf 1974473) (lf 1974473)) (node (lf 7584211023) (lf 1022418282294476848) (lf 7584211023) (lf 7584211023))) (node (node (lf 12550660251) (lf 918828887084204037) (lf 8191327250706466537534) (lf 12550660251)) (node (lf 94902964506261946789871642) (lf 981896879556739148) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 122610110881943) (lf 9371900865823608832078) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517145063587) (lf 1144013269854748677) (lf 99517145063587) (lf 99517145063587)) (node (lf 516145) (lf 8855392013067104190508) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 9298240003512342544486) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 792714901499150356) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155659) (lf 3178773) (lf 1044916484389994516) (lf 155659)) (node (lf 810740302977712260) (lf 954863185486839862) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4094042145) (lf 8855419034664868462636) (lf 4094042145) (lf 4094042145)) (node (lf 69825364451407) (lf 1022398488668962828) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1138699) (lf 3293509) (lf 972868784883023904) (lf 1138699)) (node (lf 97318390292621) (lf 1144027563976278094) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 9371783757939645825076) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243941) (lf 1022425977131155478) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 8560118003799113007142) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1135039055815114757) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 8855355991966666555450) (lf 6107603027) (lf 6107603027)) (node (lf 8523735119) (lf 855780692867924016) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111115) (lf 954857684640038917) (lf 8191246189211708604484) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 954876381304094798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962176198) (lf 8486484171881704013902) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 15638143161) (lf 675616912067182604) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1335443) (lf 3178785) (lf 8117423157731438084116) (lf 1335443)) (node (lf 8486322021408760414342) (lf 963872580610506757) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55530505150531) (lf 918834384642424878) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 1022439170599796748) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9887652990688889487364) (lf 3375445) (lf 855787287454646304) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 1144030862511161428) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458688525) (lf 9371900851529957670964) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 1022439171539320858) (lf 893003) (lf 893003))) (node (node (lf 10256632912558071889926) (lf 3408255) (lf 8117414165925346115632) (lf 10256632912558071889926)) (node (lf 6936804533563976614036) (lf 954857689606422572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 8855419042361449857082) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 1044959919931719728) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684796045) (lf 1144008871808172037) (lf 12684796045) (lf 12684796045)) (node (lf 68723570860085) (lf 119857371447386) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384921) (lf 9371909876321398472788) (lf 14564384921) (lf 14564384921)) (node (lf 8389501021) (lf 7231916387398939181068) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 581639) (lf 3440941) (lf 6936768487716607623190) (lf 581639)) (node (lf 12416524455) (lf 954875280114745420) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 1135019264605519918) (lf 56630687948871) (lf 56630687948871)) (node (lf 811043) (lf 1022439170734014478) (lf 811043) (lf 811043))) (node (node (lf 711647915559436422) (lf 3490139) (lf 999920069864292384) (lf 711647915559436422)) (node (lf 91882494582086001678942224) (lf 119855693725786) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232104534031) (lf 8043618185729653817398) (lf 52232104534031) (lf 52232104534031)) (node (lf 1958091) (lf 138003205521440) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 10604306478) (lf 7231970454783723536440) (lf 1253401)) (node (lf 101717107957927) (lf 837768497341087796) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 9298086866831360507980) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007267) (lf 1022439173821022268) (lf 2007267) (lf 2007267))) (node (node (lf 105014031999119) (lf 126452763508782) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 1135001672419229740) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245066907) (lf 9298140915524447191126) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 8191345237617185357836) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1106053) (lf 3408183) (lf 8117360110635189665818) (lf 1106053)) (node (lf 11611234467) (lf 1144026463994478599) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 1144034160575987758) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616103) (lf 1022435872601735188) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187981) (lf 3539303) (lf 8560118002699601379364) (lf 1187981)) (node (lf 12148170899) (lf 131950321729636) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 9298122883533751631926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 1022418281623388198) (lf 8389500973) (lf 8389500973))) (node (node (lf 14564139161) (lf 138549069316101) (lf 8560172059089269456956) (lf 14564139161)) (node (lf 101717107974297) (lf 1144014371514466358) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232775720983) (lf 1135019264605716556) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 1022439174492110918) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013838499) (lf 981883683873701940) (lf 12013838499) (lf 12013838499)) (node (lf 105015844192414) (lf 8486340038001930223660) (lf 105015844192414) (lf 105015844192414)) (node (lf 16980353243) (lf 9298194960918998990938) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 6493992582353198022670) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 7305649324896429572116) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 1080963975187660854) (lf 56628003266595) (lf 56628003266595)) (node (lf 466993) (lf 1080958476085919788) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1022407284762116108) (lf 14967070927) (lf 14967070927))) (node (node (lf 1812062219) (lf 3293511) (lf 855780690384781344) (lf 1812062219)) (node (lf 97318390243469) (lf 981901273039798277) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 918833286741590068) (lf 13758980291) (lf 13758980291)) (node (lf 13282128667113555558440) (lf 1022439171270885398) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 7231979452087373643814) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 1144046255673950320) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586579) (lf 9298086856935755857978) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 882802292242808880) (lf 17114734831) (lf 17114734831))) (node (node (lf 102815008776331) (lf 981879282806915077) (lf 8191345268403510935620) (lf 102815008776331)) (node (lf 105015911276699) (lf 1135020366399242318) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 1035941170838798414) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 15571026104) (lf 738667307118886924) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1089541) (lf 3359011) (lf 8560172037099036901396) (lf 1089541)) (node (lf 2751782949) (lf 981886982408585274) (lf 2751782949) (lf 2751782949)) (node (lf 55531042054213) (lf 1144014369366392878) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609976598687) (lf 1130485979371716622) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9731940491) (lf 3539285) (lf 972881979022753824) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 981902375571374166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 8855419039062914973748) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909387) (lf 96763667415072) (lf 909387) (lf 909387))) (node (node (lf 100615582834835) (lf 3539327) (lf 8117423173124600873008) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 1080958479173025836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 1080966172667314234) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 1130512370469748792) (lf 958563) (lf 958563))) (node (node (lf 103364428988556) (lf 100064484048942) (lf 103364428988556) (lf 103364428988556)) (node (lf 8389107757) (lf 126454441230436) (lf 8389107757) (lf 8389107757)) (node (lf 1777865) (lf 9298140914424935563348) (lf 1777865) (lf 1777865)) (node (lf 1139548161054703836) (lf 7231952416195958210572) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1630343) (lf 3359023) (lf 8117396137233185439766) (lf 1630343)) (node (lf 15637749925) (lf 981896877879017548) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 1080977167783411758) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930430971973) (lf 124804502126612) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 927828394254614662) (lf 3342687) (lf 6936723459416915230756) (lf 927828394254614662)) (node (lf 131953275011240) (lf 1080983766262743130) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644899552838074382) (lf 7822338321638029361206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056363) (lf 127558583386144) (lf 2056363) (lf 2056363))) (node (node (lf 5972893719) (lf 112160790339660) (lf 8191210153817619808312) (lf 5972893719)) (node (lf 101717107859607) (lf 963869286907691060) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 1022435875420307518) (lf 2056403) (lf 2056403))) (node (node (lf 855771350710796430) (lf 138546786975749) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 8855247897879028072492) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1135024762163855446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040497) (lf 675618011578810382) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646727) (lf 3359035) (lf 747687700647411744) (lf 1646727)) (node (lf 12550758539) (lf 963883579015348302) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 1080990361923141678) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1044916485665652756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3391851) (lf 7969885242734605287460) (lf 1812111379)) (node (lf 12550824099) (lf 139646433263621) (lf 12550824099) (lf 12550824099)) (node (lf 16174932169) (lf 1035927976699265078) (lf 16174932169) (lf 16174932169)) (node (lf 16175177901) (lf 1022424878693253158) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738707979) (lf 139648581017726) (lf 8560280145480326545468) (lf 50031738707979)) (node (lf 12416622761) (lf 1035930179480633402) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 9371981929517390020684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 1044959922616074328) (lf 16980549845) (lf 16980549845))) (node (node (lf 1351717) (lf 1035926879268028468) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 7822338316140471222316) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980353243) (lf 9372081016405773746266) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 8117414147233648443406) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 7010555462912068419604) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1144014369836744758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97322144410151951708749891) (lf 9298239971626505338924) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 1022420478901846028) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 3440973) (lf 990888681219162144) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 116557293060180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 8043708256622689763380) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404841) (lf 1022407285701640218) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268876947) (lf 3391869) (lf 7010591507102250238000) (lf 10268876947)) (node (lf 103915996995733) (lf 1144052852743716988) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916691) (lf 8855392020763685584954) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 972874283179769904) (lf 17114718415) (lf 17114718415))) (node (node (lf 120409073868939) (lf 94566926286892) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 116558836564052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1549287205854937112) (lf 8855473096552094679118) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1007707) (lf 891789696731185164) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3260709) (lf 747680004065984534) (lf 565253)) (node (lf 3288670245) (lf 1080966174076698682) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115943860034904068) (lf 981886979388424238) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967087321) (lf 1130494775464869902) (lf 14967087321) (lf 14967087321))) (node (node (lf 13758734477) (lf 3227993) (lf 972885277557686304) (lf 13758734477)) (node (lf 3288719405) (lf 1080981567373705302) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 1080962874132430900) (lf 14832738501) (lf 14832738501)) (node (lf 109412288176133264657432618) (lf 124807186710560) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118209782161559) (lf 8926298119) (lf 8560172052492199690288) (lf 118209782161559)) (node (lf 65425170178103) (lf 100066161770542) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974708232082422267924) (lf 9298194943326812946490) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 1044959920468590648) (lf 974947) (lf 974947))) (node (node (lf 990895282450497676) (lf 112159112134702) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139100906021045) (lf 1080990365010231398) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825608357357961290) (lf 1144030862041186388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9335178535360133824700) (lf 7231970430594467725324) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 598021) (lf 3522863) (lf 8191210135125922136086) (lf 598021)) (node (lf 1400875) (lf 1035940073407561804) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 1080980466318344238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328208785445) (lf 1022413882368851988) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473615) (lf 3424613) (lf 6936768495413189017636) (lf 3288473615)) (node (lf 1080961228892078224) (lf 1135026961925505114) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14966972615) (lf 8855364996966898057270) (lf 14966972615) (lf 14966972615)) (node (lf 7584194661) (lf 1022421580024102948) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825475609) (lf 119857371734106) (lf 8560280143281303289912) (lf 3825475609)) (node (lf 855785096552530070) (lf 1080962877219536948) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9003002018649834406036) (lf 8855401037858544992332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 1044959920871243838) (lf 1728691) (lf 1728691))) (node (node (lf 999903581552427150) (lf 139647037456430) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576148527) (lf 7527091331768779194412) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398294605) (lf 9298239994716249522262) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227907) (lf 693632410088325134) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646725) (lf 3506491) (lf 891802890870751264) (lf 1646725)) (node (lf 33538393350157) (lf 113258758176846) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646789) (lf 1144052852273938478) (lf 1646789) (lf 1646789)) (node (lf 128108608413863) (lf 1022407285433204758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3539307) (lf 6936768496512700645414) (lf 10403094675)) (node (lf 31339638579221) (lf 1080990363332509798) (lf 31339638579221) (lf 31339638579221)) (node (lf 1974477) (lf 8855473083357955145782) (lf 1974477) (lf 1974477)) (node (lf 1957999) (lf 1022439172344627238) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834265098) (lf 810742499986800684) (lf 8191246185913173721150) (lf 1270064576834265098)) (node (lf 34638710399003) (lf 927853684028194892) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110882003) (lf 8043735292514105196622) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 6051171644292049518604) (lf 8523800663) (lf 8523800663))) (node (node (lf 88253503491431971867082756) (lf 1135006070465789957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325425) (lf 9371864818334892130348) (lf 4228325425) (lf 4228325425)) (node (lf 1810637) (lf 1135039055815114852) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 6789077440436839301140) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 7231970434992514236436) (lf 1597575)) (node (lf 127005875314855) (lf 927843786745823290) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161600707) (lf 981883680853491758) (lf 14161600707) (lf 14161600707)) (node (lf 17114587295) (lf 1130511268005314572) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476885643) (lf 3408207) (lf 855785088431357984) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1135023662652096517) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 8043735278220454035508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145129) (lf 1022421579353014298) (lf 16175145129) (lf 16175145129))) (node (node (lf 14295441557) (lf 3506557) (lf 8560118009296671146032) (lf 14295441557)) (node (lf 134702591025317) (lf 810742501530304556) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569923) (lf 8855401027962940342330) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 1022438073504071728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832328853) (lf 1080958477495304236) (lf 14832328853) (lf 14832328853)) (node (lf 4094124085) (lf 981902377114878038) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 9372081009808703979598) (lf 14564384981) (lf 14564384981)) (node (lf 2056411) (lf 7231862344203410636812) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1613957) (lf 3227943) (lf 990874387567869974) (lf 1613957)) (node (lf 7046832169) (lf 1144016568389681157) (lf 7046832169) (lf 7046832169)) (node (lf 954875284410613892) (lf 1144016568389681198) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14899970264) (lf 1022424877082640398) (lf 14899970264) (lf 14899970264))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 990900775847247904) (lf 9961448974183116652550)) (node (lf 7583703087) (lf 1144031961552699397) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 9298239976024551850036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 138001863180320) (lf 1941707) (lf 1941707))) (node (node (lf 6715326495144419672198) (lf 138547391594503) (lf 8560181059691454447664) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 10604019758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 9372080998813587701818) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 1022425979681292348) (lf 811059) (lf 811059))) (node (node (lf 122606218076311) (lf 119852807602181) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685058221) (lf 1144052854421438588) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825607806998102042) (lf 9298239993616737894484) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 8117450174931155845132) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335897) (lf 3473717) (lf 8560280124589605617686) (lf 335897)) (node (lf 3959808043) (lf 1135019265209892940) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 1135024762163740718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 1022424877485293588) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9731956877) (lf 3359079) (lf 8117360116132747804708) (lf 9731956877)) (node (lf 3959873587) (lf 126450683117573) (lf 3959873587) (lf 3959873587)) (node (lf 16040714383) (lf 8855392018564662329398) (lf 16040714383) (lf 16040714383)) (node (lf 8389501029) (lf 1022435873675477028) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 126454441500774) (lf 8560145037491505184828) (lf 12416393367)) (node (lf 1515577) (lf 981884784928833590) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855419052257054507084) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1022439174357893188) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 927840488345157684) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 8855256905078282829868) (lf 105015911309471) (lf 105015911309471)) (node (lf 1567303803656110156) (lf 1080983764853358682) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3416479) (lf 882783596853854222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384601) (lf 3424579) (lf 792724797103849504) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1080977169327194190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1908937) (lf 8043618184630142189620) (lf 1908937) (lf 1908937)) (node (lf 8781695141208057757862) (lf 1130500273559961622) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3457393) (lf 8560081975002093977638) (lf 12013723795)) (node (lf 31339638464533) (lf 1135033558995271782) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974417) (lf 9372080996614564446262) (lf 1974417) (lf 1974417)) (node (lf 7584210991) (lf 1130504673351368752) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698143899) (lf 918828890909671468) (lf 8560262132181328658494) (lf 14698143899)) (node (lf 94905178124558541550665770) (lf 112160790052940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 963883576666538062) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413499043) (lf 1144013270325116980) (lf 99517413499043) (lf 99517413499043)) (node (lf 516129) (lf 9298113870836938735660) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 9372026979807314968678) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 828743699054985236) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p34290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244c3fa4ac98422332a362c4fb1d9a1e7c3ce86c50e8a1cac3c4878b159209440749293253e021494ecad71636007c27b863b09e218f42d48a6108762a1494e8aa2a53f1d143c4879f0f3a00fc56a8b1709ee18ec278863d0b52297c5418aa1253b10c430385d7231d4a4e3a287890f3e1e749498eff807e1f3456d84f70c7613c431e85a30b5229945438ac11dfe2a9a949c0e90e8a1e2c1288ac9010a1d143c4879f0f3a007c3e68add09ee18ec278863d0b4616a421d8a6915122b0c5558eff8862176c301918e9ddb08447764ecd8e8a1a74759c47d0f1135fe05a829c95931d143c481670f1513ee3a284fb0f1a16c475984fb0e8a1e2c34e869f0f1a13fc3cf879d1b262b242d1863b1d9a13c46bf4ac995922b1c0424d7f8c0a181c6bf4eb38e8a13ec3c5841108261ca477f44fb9d664a4c34e8255253a13ea759d2930f3a1e841b687291d664a7c20983e91d754a7e3d0836d0f3a3acc1f48f0a9d670ff41ff8eb2a53b1e743e684ff1b254a662ce87ef80ca1fbc45c529785960212949c4fb0f3a1b143a2872b0f120944074847d02ce1f346c9caf115e60212576c0e3010913ee3c8879d1bf61e7c6f087a11a624a4c3a292970f1a1e2c342869f0d3a1a546f98d930eea1c043218aed15d6181c24587bd1256249c480891911ca23049368dcf0b4e16840428db509f6215c6b3529795da2bac36292970e56095434e9299253713fc04252998d8a4a5c39586951be61e1c342879d1bf61e84698929302be4a646c9c4f11b254a663ce8dfb0eea1c04321879f1bc21e443a7860709161ef4495890111462394265926d0886162c6e7529795da2bac12887450e5213f427f8789252b059c042529387b631aa463c7770c0a14242dc88c711a221dc49683830d621ef2948c6071b054a3e12d83a907054a363cd85fd23414a2e1c188790b7d15761ae835501fa057c0a045558aaa1d242ae52898f3e173c36387c8a50f107c20c8552a50b05f48d4c3b923514a0e17882ef091d21e643c887d11914a063ce87130f8548763cf921ca4371e6c90d527f921e22c293ec8d1114949ee43e8878a4f321ac93bc90111c9488e35b922310e949d615b82aea4e7470c48a52218f320f2c91052278c86489a938c0e1019149be36587530ba149b6223866ea3730ef43d091b8a4d71bac3d852698f42466c1cc919d05de0bc491c481f9222207a933c7ef00c9466e3d086d104da09bc8cd52658a1215c23f3c7e71089498e47986b6a4c31c3c3e0525f8bce1ecc3a485ca89271e843ab82ef05e2124c2e949178f4217a40c485cf0b9a1b443ab839a8fbf1f7c48b47e185d21f8292ec17d249d496637a9258a4b709a41dc9259816e0a7292bc925117d49563b785fd0f6517d61de87a10be91f1e38787c6a4a71c448f852518ede155a927c7a105d20f7c1ca42d38a2a145c01642cf85a601ec167524d827a0d72925c7110da5492624c8495005919d63218674a48f1924326822491db22fc47685b70e7a1ada922c7e711da1ada921c6b7055a23bc48c8850a4831eb435b8915124a23b291fc4f7093d1f8e3f188c6a47b02dc14f523b9232230291cc49d0927126c016448f8926123c01651c1a382230291bd22d125148d6325864d005948ce28c86250ba546d648e8899920222622fac5f52369215e28385d70b6d1f8609e8356898b190c43888750fbe1f8442888e111e60acc33a84c50d6d1f963f28856a4271e5412c9212a463100419f522f8ce2214c916c90f11c548ae12f82aca453096415c82aca34f469c35b5227888e19d2909c3d5056e1ef490982aca44b1adc4629223920223ca910c2df06fd487e282856ea43b1dbc2f587aea43717c43b787aea43322fc4928892a42f22fc4928914a42b240442a521390aa2404495521181ea048a907c04d04451fbe47c87eea41b106422c520b807a090c0f2820686630d341b94327864e1d2c1985209809a0914111520790124816489882882ef14642e6417582ee001c0ba520381f603e43ac520185c60e4a8ffc2e106ad47f623884d90a0115de2bb8758a3f700ec0b18084a3d319dc23a91e88cf3192433c86d2a3f3079410251f78eda0caa8fac04d04ce08928f9c24504860a6285ad0b52182118c85d50b588ce11ac85a51f18f4209a436951ef846208fc844429580720a5425e80b8a3d301348f451ed809a091c04251eb8b921b4a8f4c2270056116a8f3c04f08ea02128f2c29105ad478e1b991e18eda0cba8efc31906e520d64898834a3bb013411380150109476e0268245045122264888888a3b313d404251d78c3e18fa8eac7e7122a1eb28e9c269053e068c1cc51d188fe02128e7c6a30f5a24543f3886f12060dfc35987428d471a8c35491cd8e860dfc8e5c907121e21ca8e4c5e3238f16a431f51c58a26178c8d9c79f0c1e46ca0c8c89b0d6e1f8c47a418d831a064401651c3924a21ba8e0c7df124d46668cc85d2a35719043b286e3235546fe09e8588a37b0b8c19751bb8f361bcc1e291b98ed21ec28dbc121036546d637887b48c431e7c28c86212367125c2e551b1924e46be48c8870a35b0b741bf51ab83ea19828d4c269072d469e48c88eea34b1e5c28385d90b6d468e20c846f0ed610f2491c925124546863b787b6a33f1f8c496519d8ba21d5c1cc519b8ba2466628f85210059465e03c807f05ad) (ReplayFast.packedGroup 6 0x3540698f950ca63e6a060cedb15d61d3c54d8ad515221db43b58aa10eb613ec060836313a22a6c57e874f0eda27e43b58aa115d624fc01788130e8a043408580650fd21fac48889130fa61fd40538039005e00f401f8f9f1f3a10a4107800e8e8b01c401d801100ce00f47e5874509b6032a409c0710022019c01e807504e60adc166872b1fce1c44065436393a21fb44e889f903e207d449f8073007200bc01f807506c60bfc086810b00ca1fa43f5891112261f4c40987f5001e029c2148fb91f5e0cc40938f8a818303044e84f3589ee297a797d0010ca6401a3f6c3c907aa2c5c222c70f0f85030676d8aeb0e9e2a6c56a876d13f21dac550875b09f625a406081f5088a26941e483cd250a28ea060cafd127e00e40178067002e00f403b87ed0182130c22c8745021a01943f589130fea3cbc0538fa31f4219ac7ce4f2f80e201d413982cd0ffb00f415b90e121ba19ac865444595fa24fc01c802f00ce005c01f807703ea07c41b1810d021601943f487eb1222244c3fe87d30fea030400780a70986111421484591f790d8e0fa89a5127e00ec01c802f007a00fc78a80a70fea244c3f5806506c63c9414f826914760e7c80f865320493c961ce83b9060e28ec42d879904be2494437837e9e3700e401e872b0d920a6a78ac03b007200fc7c286531f012b5657e876d13f21dac550803b00ce005c01f80770d1210bc56a902f05fe454c3c2918d08ca462427884589db72a6c033801500ea0892731c0d501a63e3a70fc4f70862297a3f6c03b007200bc01e803f10021ff448689110fda1fcc032810d1efa403421880a895ab00f401f8689085e43b254dc4f11522284c3a78a470e1a19ec3a48067002e01dc22b85a30f1e0d3c2c4861912d12a463a78067002a01d41998a9115fa088c5234a9180e201d4039833300ee198c8ee876d13f22bac1b9836114ae08444e84a57807a00fc86691070ca64412523c70d0cf926c631892608e9f13ec3a78b1724c218ec3c4474f8e9e23b62788a8291630964156474f8e9e182455d87918b461e223a7c7070f2a1e443868afd13a21dd41ea87bd1252243c45887890b461d3c47647918e0e13dc52f84850f22132c450890f11621e24476c5910b4616a455d8aa10eee487a3c8c4430f1219ec2d18afd0e9f111c55d4745807600f4808900f0cd64022367c79504ae09a451d83db0f7a0b7449391af06fd1b16471890f114113ee27d89b1007200f436286cf0e520a6c27b803b007e1a54320879f0f3a1e443a787a10e8a23b43708a4715aa2c5c51d8afd134a122412d87010d6e23cc48088c509e23c445418aa10c0e215a527c5a10b0d291e370803b007e1a14320879f0f3a1e443a787a10e8a1d7470f8a90948b240446c48ed807600fc3208a6514ae286c52f897f149e1c0412d86df0eba0ea42788f11148a291c303848b0bb247544764a919e22291e5118989148e2a9c54d8a910752096c38084890bb6490270fc75d0dbe00ec01c803d007e19043c887510e8a10c42ee86591c3e398c76d88d7121e246c3d6839d04f20c0419789749e2316a42ac4ef980820302776c7010cdd3b3648687ed00c93b1e46b890f12353b0e0af80849d7f0db40424ebb916639fe48888129cf716c40424e51a4ee2312482c919120a1d0a724c7cd158526c627d8eed0d8a1a5434f86851d9a1ca44d884ff1ca239ec3a7804b009e162c00f879d0f421d143e68e491586290c27b84f1074610ec54485530ab2111c0d58f409cf71d143c6875d0dbe19043ce87910e9e1e8404291fb06da15642ab84250baa196446b890f12361eb41f483f51d7539d60ed8e59a55a205a728c9b10d2a1a7c72c879d0e9e3944025804f1c92162c3e68ac309e22a242238ec29ca31d143c6808523f6051c0af8e5109ee1102728ce511cea03b40198ec71d223afa72cc74513621e34394869f09ee110473d808523f6051c0af84131e3639fc7888e5901da3bce01b8e918a5a38dc0888e89916a202648988089cf71e743e6841314d22aac2188f109c931f345824e4397a60e9c5f64e3788d21672717c065014e26e694987ea936313fc3c387290d3e16c431d84f10b464ae48f3804b009238dc4d88e7f1d2238bc74482a5099226e24d8c0491362390c73d8e48936338dc0258751009a0d647798e7b1e6a26c47924e7b8ada39ea779c04b0ea201341ac8f1513623cba73dc79f0f3a29bc5618607155d38de0268049009638dc73d8ef31df215b42648a6e93630ce415289b0a53b03b40944eed8d8a1a7c27d8ecd0f3e1e743a28eed0f1a4a7495c5205a40a1fd295dc45b09cd4ae62d8929a9ddb3bb43ce87a1256e34fc1ea8c3ca56f0f3c1e68c76a5571dd43be8cfe9e170b7416f8c7890d3243c4344eed8d8a4aac34a869f09f63b3427f8f0b0f0e19043cf879d0f221d3c3d0808523ce47b40258ad7163628f457f858b0e021dd455e8eed0c0a14241b487bd13f624a416e92b58eca4ace48789070e853c2e1b68f0a916f243445b52b1904e4abe48887fca55b24344155291a55a4a446e352ad8c0a18246c54f0b8f3a1e841f48ebb9e16104c75d52ab8e521b12954c3cf07a6332a953c7750e02162c2c4860108861ef491b866e9ddb1e743d083e915fe274c50a83d51dd94a9693b8874a54701943f6890d1056076a950c3d719fd4a7e2eb8d74a527)) (q (ReplayFast.packedGroup 6 0x8944e88afd00e200f426389f90eda149c509821120de102c20990cf21960efc16644c795d6023434289d104c21b3c4d2876509f61fb401e84c70ad619541af840f0b011b3e3b286410dc60adc12c83ab0cb609fc32bc8d7121e211a32ac039007a0a6c150874504d20e744378a3b124a0b7442d83048ad72bac046876b0f062a8470f856a8b0341c420890d48ad700f401f907521b6103487144c78e520232130c08d0d2a2bf44e887050d0a2bac32084fb0fda0984509877d042219c447088e311ca2464487890110e2214c43582b113f21db4159c2b30e8a2694252c2b711610ace4e88071007200f403a82b5059a0ab412b825f053e0ecc51d42b185b60d8419f426185622bac13086570caa23bc29389f903ea269429389f9017613ec4e887ed011a1a5457e870500ea019c00a82250d0a2bac3208039007a1c84394874505360a8443a887304ae1b44134839d1202243c51d88e511e6241c3cc86b705661ff425287c3162e1dd43678eed0c02131c22184e7150512963ab89d106a216044b442b38a4e27e41348a3b05ba1e644e887ed0d2a2bf438286850f0e0acc3e18b170eea1b3c77687430c0215ac22185030b0e2aea159c9d1094a25a2158c26109f627443f6808d0d2a2bf4382868515d6190447782b314261df410882b10ce20ad415b88e1134a246443887448ffb149c4fc878d11da0d52336d21510e912961a288130a061d62159caeb04c223bc29389f903ea26940f986570caa13ec4e887ed011a1a5457e87050c8201c401d80390022019c01e87290e8a0a6c150887510e6095c1348901121e28ec42a88f3120e1e6415782b30d6e0af420984a51e5e3f7417f8fc88b03095c38283e50ffa2c5c39c86cf1dda18042b584430b1e2aea252c52713f228ec16e89a513a21fb434a8afd127e00e4017835f0f0e3c942c08f93215e12940aa84690179160651d82dd0f322744038801100ce0d143ac850310261d0c06383ed0ef619b49308abb0b023f82477caeb0ed6387c55048ed80e6004c033875906b2140c2bd88130281213e2f9855490270f7c3fe825f14751ff61ef83e514762c5c3cc839f05ba1dd48e647f5a3961d0a130c7f500ea019c0468695002a08944e88afd007e2bac39487fd0422284c29389f90eca09823fed083082643ea130c9d104c22baa3fac9d115d61d6c3b689f904c307d44d284fb0fda02343428aeb0c8200e401e872904c1149e01d803d05c2149a158c7050efa084491782b08e9f24944274745807600e401e829b0542095c134839d14761e64910837f14260b6416e89f90a4f0da4196426185360a8412b8269073a28ec3cc82dd06fe21bc49288d30cb21b8479a420f83ea3b52046c03d007e02341078ed91dc61d1c3c4864915fa019c00a801700ea01dc1128ed10cd63b7422d85a104c22a82107c08d0d861cac1078aea84c3387c575420f8e8e1d4c01d803f0e8a083c7888aa0841f192457e807500ce00541128527127e083c130474580e201d413982cc8a4f1a2c217c22f1df5083e107803b007200bc1be842f0862194c7148ecf1cda054405e437d807600e4017803f1c363af472f8f61011205443448e2e86c726e403242618c922bf4038801100ce0304218865314be3ddc72540c180ea019c3248015044a01c4008803f1c7e3d8477780cb0cd6136c7ac40bd80ca26e4056408d95361d3c3b689f90ed62a845758067002a01d41be8225017a023416e87fd147502f6038801100ce398a046c37d06c603043a7876b154200fc5758039007a274404680bd01122a0c7cf843109d6297a046c363018227441308a9b15fa1c1403a8067002a08941be8aeb0e9e2b543b689f90ed62a843ad8641127e00e4017803d09f61d1408688130fda01944d287eb1e36244c15a87f5055e214c428890f1232241c43888ef011a10c429380ad1f463e7470886690e85023601e803f20ea102c046437d86c60304575874f15362b5457e876d13f21dac55084fb03ea3e2c4d28f1b056a274438287ed04c223b41578851123221c44778e6106020df470f8a9086fb1db44fc8e6106021dac550810d05fe07d449f8039005e01943f589130fea0234218852d0ca602b47a0408d934a00e401f808d1c3a3edc1bf83b9147502364d28641005e00fc046808b015a0df43708a3b0d6e0ee479e4e618c8200ec78a808d1cc2194c32a8e6f0d6d3986320803b007e398481786510d6d23b64e880bd11d90d8e54d8afd0e9e1db44fc876b154200fc575803b00ce005401e80750d1607cc80890ed0a5a43c43c290e70466089486940c195d61d3c3b689f91db60d8c06082dd14763e2c3fec039007a3e04139807100ea27441668a9b15fa019c00b80770e561c4422c87fc9f1727e416e8a3b007200f40fa8f81934a3df61348f7b87720a7a1b1c74f0ed62a8457580710022019c1b18e639ef610c452f8e631eef13ac0654e639cc600e401e8f7701b23f627bdc039007a00fc83a80d91f3d398e01c803d1cc50d8e3a7876d13f21dac5508aeb127e00e401784fb03ea07c44d2820f06c60bfc0858301152210c4214852d0ca6003c3eb890d0fee02ac7a0cfb30f0a3f12548cf1b0e463c6c03880390022019c01f8a9101b23dec797c4f101952a46038801100ce00fc8548fdf050a032c26a86d286c700ec01f8f1501b23cba107c039007e) (ReplayFast.packedGroup 6 0x275422283e51289030604683ad00ce088c324803f007a13ec06084450f9a2c0c52083cd1dae3d2c57886530945030604687cd011a0eb417a8067044613ec13083c704e603041388af081830eb41e480c124c20f9430086df075a1d843a987470f2600ec01c803f11da06c42ea87ad122a249443788bf0b823c44308861b144628b450f837d89164692060c649007200fc581894110aa128c0f986850ca6386c75e80c101b20df2130c6cd00e200e401e8075053e3adc16684131e05019e11186cd011a13ec13089750f9a24fc22284d300ce25ec4d644d3807200f41ce83af11c6134a033c7cd127e0f8c483806700ea491c4e389b9076a27aa4e3c01300e6019c09f8075248e192401d802f007a00fc48389b90716271c10883b513dd271e72a8eef1da23ab473c8e990ca6052c20880f31d223bec77387871de926e63248ee911c608444f749758a4e15ac3e689fe89a70a7c4ba42618446023427d82610f9a1d1c03982f500ea0dcc3c6864909a6498422283ad13720e2c01d80390c6e06c24dcc03b007a396c76a82ff1e510986046822309f615ac3e683ad15e209841dc89d500e200f403a82cd135207d415b8ed284c31b3401c803d1daa0a7c0fa89a88447023427d8261044525ee1da88e3807600f446cc76d2379088e3e688e300ce01d400a88d9044623cc3fec7fd00ce01d400a8223007a00fc50b89d515e22c0c1f48a4107a21904382877d0422443c86883a304be194c91092a50ce1238e49f844524c21c3c01d803d12f61db4171832f0712238a4bdc3e31291241e01d803d120e276249fc03b007a27fc483c76d0e892366293887193fe11141f2894884c302343e6826089a701cc17a807506e6019c00a8223142e27545788b0307a20b6c1b086410e0a1df41088a57067e1a14436867110fa239a130c06700ea0054130822311e601cc17a837309f6134c3fe8a1707d2275458183d110e11ff693084450fdb187c1f345c38e0a1df410884c48b83097c8d644d3811a13ec3fe88d924c21c3c222803b0072004400b85c307160e240d886d30b82134a2e1c03b0072004400b81b9035e170c1c886d309a7134c3f648d991b22bc2479c695148d098604684fb04c209c43e68af084e311141f2895a84c3023417a807100ea13ec13082cd11de23cc1e387cd00e201d416686df0c8200f413883b103ea41cc20990d684e3005400882710f2626a44bd897313361c3c1d1825f05ba0f3438286d306fe120c91148f38ad61f3446c48ef8d2a2396386872a91b301c403a82cd0dbe1d843c9803b007200f44ea89a9075a096415b81f504fe41c486b884d07fe21f486c892107161eb42ea81b08ad70f842224261811a1f3427d808d04c21ff42b5844513aa29041d683cd10a915ae1e484fb011a09843fe83ad10aa49841f283ad0dbe19043b08793007600e400980110ad61a1432d88d7121e246c3d685d511c915ae2b5870f1e360a1447148558dbe19043b0879313aa290412f82dd06fe21bc49288d310b62454330865b060a0c2c3d6868506be14bc3c5876b154d098604684fb04c221522dcc5090c0a16e242ac44511b223bc48383ad0f261f3478d82b5088a00fc4ea8a41079a215414288f322bd241e34a87cd1605228e48088a291b30eb422288ef0f9a275452088d9079a3c6c34284a291b30eb436f86410f2600fc4ea8a41079a2364251828511e7194c8ac48ef85d209a41dc839284c3023436f87610f2600ec01c8013002213ec1e482610d2a23bc4e383ad0ffa28cc12f82dd06fe21bc49289150f5a17543e68b0324c20f94472c61111c923be13086850792023401d803909f60eb43e687fd094649841f288ed0c7206c2476c013002218440cc47ed8bee127a2b5c03b0072004c00881b9035e170c0cc44a38dbe19043b08793007200fc52087ed13aa097c16e837f090621bc49288d3122a19643d685d5094613045324261811a13ec13088ef0ca63c6c15a83c905ea1e4c1d687fd11da15aa477cf1b056a0f243c983ad0ffa23bc476c2850f9a23b442aca411606275412f82dd06fe1c3433d8a470cf221d4268820d12022a1c42a870b055923be01d8039007e42a420887cd228e0d2c5238b0324c218e40dc426184c21ff478d83c9011a1b7c32082f50f2613ec1d6856b050a1f3447688d98fda120c2bcc7230da515ae039803b005e00fc03a90ad22ce4094208815122960cc482980ed1d2245b42b5803b00720fb477f817f035d098632987fd00ea019c00a8663044a0bd40468017007e01dc27d83ad11b2442c130866b0f121e2c8b0834508b615e43ac48d99e360f2414288d911db498438788e391c61b4a472c1990361238e2698011002e184491f48d98e460eb436f86410f261b4c24187cd0fdb29044ea825f05ba0dfc159c705244509863a4866300e6019c00b803f00ea01dc854910b082219ac8a391610f0a0cc422d845909ae1622046c261011a1a5457e868515d6190427d89d10fda0acc4fc88d9134a1b3e0fa86ce91b31b3401c803d0e520a6a293c76d0a4d22c63cc825f07ae0dfa438c21106c2440a159c9d10e0a1db42938a130efa084433888e111c62464487887110a60aca409d27905611ff601c803d1ef91d1617183b5065d1956182858191b2240442f456b8c764982263c25b07424882130c26100ea019c0468695002a))) (q (q (ReplayFast.packedGroup 6 0x1b7c3d64fc98e2e1f0278ac7171e293ef6450927f0add3bb612c88ea9363106422d48578912215a251c7650945241e24a89069293187c4a449258f2a4a9a262c70b098902f601880bc92331e649454207849a081a489c7a123a524463c991ce8b4f01ac2d3449980321262487c4fd25711576437855c918f1e6446346a58f3e4662351c6a50d4524363bd926c92171e7c92f49098e12484a481c7a12339229632188a48ad71e742b545c18f321702480c043253923fe3218eec91f31e744d845b98f2a16e247bc799251d0cc60af833091eb1bfc91448f18dea48f242bc79710ad23a612691de91bf03948f246738c8619ca1c1c799070519663208658821f00cc087466f8c8619ba0fcc03503f107de01a81f6886700dc2194435806e10d2055c0310155029e01880a6815300c405440ad806202b2095c043025504a60218128824f010c09341138066044a05fc041017d08560228214842f011410b4213808a084a08ac033022910de01b84368433011410c411180660442225c04708951136023844c8893011c22446718c8619c244ac9191129235648c88d490ff249443f47eb924a1faa468c92511bd219649288648fb323e43ec488591f22212420c8f9108120de47c88368ff323e43fc480391f2200a446c8f911191f5e48687d690fb2434474483f921a20fa40bc90d102d202e486880a90db21f4436486390fa218a426c87d109922b646888ac9137234444d48eb9202498a20bc901082d078e48081e291af240447f482f921e20ba3f8c90f0fe12176487885c9153243c45448cf921e235a43dc87b119d232e43d88ca917b21ec45e489190f62242466c8cd11d5210e46688429073233441c47d592261f52441c9131105208648988208fa724443e9483b922220ea3a1c90b0e852206484874290ff240c3a146b791ee1ada419c8f50d6d20c647886b6882f220420b482f90fe105a0f1c83303c51fc641881e28fd720bc0f140658fe201923f4c7eb00c91f763f48064801f1f7400747d98fb2003a3edc7db001d1f5e3eb800e8fab1f540074fb988621b843b184b1014a0a7c0f786609183249c48c88c10b7d0dfe3cc837e870f1e641c343818f320e021c2c79907091eb63c987ac8f7b1e543de45bb8f2e16ea2dfc7970b7d16de3cb85b68b7b1e5c2de465b8c82196a32fc6410cbd1976320865c8cc319043304dd5809e3752708c04f1c2111163ce84449f6f01249384a478c92291a7d7c6f524b513ee3cd84fa9f471e848d44fa18f424a123e3c79d0f8d3e7e3cd926a9f3b1e749304f958486483a7c9c79b23413e3e3cd92549f1700ec9084f81809e48327bec79f246505de3cf81769eef1e849004f41848647e279ec24923d10a560738294844b01341124227809a089a115c04d0455116e027845a88bf013c22f4459809e116222bc04f08ad1176027845c8f8b1e743e247c38f3a1f0a3e0c79d0f811f263ce87c8845301341144205807a08122e7c79f0b9d17363cf85cc87371e841cd45d38f3e174a2e5c79f0b9517463cf85d08f671e6c3d941ed8c9a07b2211c64b0845032e02480ca819f012406746838c921a0a0a0c04b0281050e0258142828b012c0a240cd80920332063c049018d032602480c8817300e405c41238076048a09fc04b027d1a0632486808cff192433f467d8c9219f233dc6490cf5080e01e8202841700f41054f35807a081a104c03d041110ee01f843a887300fc21c443f807e10fa21ec03f0879110601f844087271e841c943958f420e521cbc7a1072d0e663d083988f6f1e6c3db47b58f361ed23d8c79b0f611ebe3cd87ae95ab1e4c56a4a838f262a0a00ec03d00393cbe3cf926e9e4b01349234f1b807e468a3e9c7d3001d3c563ce861b0f813bfe04e86d29de73bcc15f82c1178d3bce63982b7182d3ba622d864b083e1d62773c6cd04de09b43ac8edb8a3614740164e7b8d9a39ea748c1551de539ee36580a3246939be1aa81cb06b1398e87b91150672411a730ce61213a103c8464e618822104c88a4e2f8052008424f4e1f8842127c01085229c3b06e40d98093017122963808670899b1e5438384cd0f7a467c4524e1189a2375620e845895e31d1c3c44ad58f2e1e646944abb971e18245d14a9b8dc607d413f4a91a10210448814a8785d20f7c9264a838f2e1e546f7497592ea295e027858c946719343668207053528b632086431be5287e208909693df1dac2d6878c93d7103c20990a293b31dd43bb8dd4938f18648df48bf86da22fa471c13711c526b63b585a10f19169e09a85a7135926e685c865320f512660128499257525d62c689750b1126b62c6858908e225d620f8458920f107424d89070c6925163b58f10928316bc73d493f82c2057c3c649078b4e162a479c7890f1623b60b383728a831dac2a0875891c7169c2c648bf86d60212438c69f06d61e2a00ec06d003a081a437c04b009a0d722d5c76b0b561e2242ac36d02660d5a424c6430e0a1df410886708ffb00ec01f808c8fcf1f9c43744d38e9215ec3c644a38c82234c42d865b060a1a141af878a84e31d7436f86410f26234c42d89150cc20c2c29787ac84c31924479422390be03064808848811b16a42aa4067811a13ec11180670182192413085270f9a21c2060c0670446192404684fb018209863e687fc8183023427d80c10f9a) (ReplayFast.packedGroup 6 0x4eb29dfc6491b6e37043438dbca77b059c0428251049a0a6a759c74708fe3aca9ddc24d1e694ee63b2865306094ede75a8eab05fe393a9dad3b51d6a103c75853b58822104c77e53b39ece3db42b48e8ea763091411253af84aa0dca9d6c0f7012648d29d5c187030600b29d4c7ef0b294e9e44288b8a74b20a4404810ea747091c1134f8b82ba3e2a9d0c1e5040542763b7909ca28f1a0c8a3867aa73f1bd414f45798e4e15e20ecc04b009207622f2c19309264e7a248c4910bca173a9cfc193273a0e6a249c75709254e76368826d04de1a929cdc5090b7d4e662189374a72f09341055395873207141f75393804e3cd29c8c26111de09149bf538f8ab212fc2ab5247a0f6176c923538d83ea1d0a936c76b24d92436321890c9f3f1da47cf538b85b61dfc43f414582be05129c4c6110f89124e2e9849d09254e1e28c85868bf717ec7c952bd8f424af29c2c60d02ed4e0e12582cc90b3183483942c7847e036c05382c7252621629c0c2e724060cba9bfc0e905994df6160827ea6f70ba41c9537991d622023a1d2f705b61d0a9bbca4511894dd632c937389564dc644d88daa6df18443e0536d849e082a9b5c47b08814da628a878926cf11ec21d47339146132a396c7330e5a1cc43ad886924fe0d042b8835f0b221e329b2c79d26c70b843ac536184b60dfa8dfc757268646fc1cc535f849e1a829aec5130bda47e29adc6870cb147fe1b491fe8687212410888e710da0d0a9acc14107ca050a9abc69f00ce02129aac0ff02024d429a9d31f08714d463c08758a69f0aa4109534d85fe07da9a5c1432693040407f8758a68f14b40768112a68b1a0c350534385de09b41cc53418cd60852002c0d90062054408a880d0ff2499c00280a8a6134c243f4533f8e4a1c84369533d863a048a99dc1f308694ce6448881ca66f042417f852d0ab20cb46504ccd87aa0f341e88ccca66b11fc23e808301020dcc999c76d0f114b3e03f92ce801b049c0068212a6630b5412882530f1d4cbe23a845ca65b4a4c055532b88ce3b32994c08305a94c9e1708354a64b1bcc991c7710f6d12f625a84bd0da504ae0aa80ed0ad204aa2a4c53d0a921d62990d27711014bd606f92f4a63f13a422b531d82061d6298dc0e32633136c065531781da044298ac1e71e690c96127802724060c9479a5313821e001c053531186921d62987c0ef02214c36480930b902a4c264048110904716d4411480f9072203a983c33903be085a981c08926054c1694987fea5b7043c96d8128a6073be498187fe904703cc0b98129102e208a981d29301514c0604880df01914bfe3aa8358a5fb09a487883b905c60bbc14e829f25f7092c79a52f9849a081297bc2db06c20c125e8cc8507422f4297ac09101714bce28c8588a5e314242828daea5df1fd42e052ed811e3be2975cf631dea19ac7b752e9869a0512973c065119a1a4a972c5090a0a36c2971c87b103926c623789b0a5c3077c0fb52df851e08125e5c3af07460eb45e552c984d24b7c964439784d20e5a96fc74b07314b7608792db9012205296cc7090f794b5e42e8306a5ab1b041cc52d385b6484a926c75f2499434e3af90d2a57f0ba41f092bf258149ae370926aa5a30b741cf8380a59f01e416a52cd891212c2965c7690f114b2637983bb0f614b1e07e8140a58b0d8416d8340a53b0da494e52c384d20ee41c952c187c21f0a95fc6c907354af61748758a57716448d0528b8eda4a2a95cc71508aa19ea956c1f50eca196a953c6b5070d1cee39d87bca54b0e9c2e0529d85c247da947c7690f194a2e1b4878ca50b0b841b48328a4f3036405652718a221d62937c1f5060949861f082e924c21f0a919c6e5246549b62d48788a4d710c43305269876a3dda1cac3b5072947a609091e8a4c71f7c3d644cf89161c2c2675249a4921b4a90bc7610dce485a930c6c924bf0e6c0d28392a4b7024401652558e1231ca926c6e50f59491e37290d4a4831df43bf8dd2a47f057409f523d84220ab2919c6e717e548be3be8211109248a693c833ea42f0ec43d652138c861df4959439585c60e52776c70b1dd9351624584891a89484628485071b4548360b081448e87218c3a15201848e08a28fcc7730242155a8f4c77306554796171832aa1e30ee487851df8742096c1c151dd8a0a14c28eac38b07d5474e1348392a39f0b8c3ac40cf8136033a8e6c2691eed472e13691bf84de0b4a839c49120e546b620d8438a3531c4c3e051a38ece4aca8d0c6850f11467e0c49268a33b106422b5199886246362989189895645b644c88aaa2cf091c8b0c4570056483a8a9c5110aa5452e21d8552a28f0924907510f873a1eb2885c4312011441604c80c6a207057c09f50fb84aa1a82878c269073143b61da8398a1cf09441b950e38ade49fc46150e18132033a843d0870cd643127ecc6e11fb140262eb900910ad4376493923b10ad435690b87aca1a71b9c3d650d18bf21eca867c6f10f5d433604c80c8a1971afc3d750af8cb214c4856c8ad11b542a607180cca13b1bc42fd87aea1071bc42ff87aea0f714242ed9075891216da839c5e50b9541be36387c0a0a724743d6502f8ed21e2a812c5f90f5d403e283900d891616da804c5311152230a7f3c029027d14762c685870a3a04fa7efc60d0a32172a7eec2530d413f6621886589f97)) (q (ReplayFast.packedGroup 6 0x3ac0108f031e0a04ac891831122424d1c846944308564c647f5442b829211a4892801301d64234a2191e71e7a205401080271e063c142158fa5052a515c26884d90da60a2410254578026479c23a802928ad10ae044842aa88701740a480e301ce3fac7d28089288610ae02e9293101202a42158110a68f04ac89190150292010c0198063268e516406887dd1cfe1e1c731908ca8b30524021803300c6004c01491e71e7a2064a2c92669e7b42340b38e6381d604949ec81270abe0ccc79e8e62a8b3423423a80d51fd6136ca2bc5a508ad4d1e9a39124a6a3036484653479e0a3c0c09591230622448480a8149008600cc03180271e6a0bd41739347101a499c8fb801301a2479c01383711e690c46010801b0026009c014942905a63cd417387730eb104ae80a80210036004c013802902564494188912108f650a421d82d31e6a1dcc25b855686230524013831101d651a4403412b82560ccc09280270f0e4d42a1ec333024a006c009802701a202140b39351a41e398a99dc46508c6449419291208257009c79a82e7202a04ac892878723ed3a2699c844c864b008400d8013004e00a47818f0528520b4c79a82e726a104ae0a480eb004e00a4095881510120c9489094290a4a3cd417a8112864b04ac40a880902920c469a382f51e69018e0319115048244ac11c90d71e063c1419283108643006c00980df022e0212188c063222a08e486b8027045a3cd403182e723ed081e297943c80c7009ca2e801b0026009c010820705a651641168f031e0a046c80a80632246519487b822f0622435a031d457208e1e1c89285690f0e4494103852500c6017c075941a840f515c8238029040e448c99d82f528c60c8480a942922423a243c3912486434cec1738f031e0a03ec1904e898ad2018c02f93470a5a3a22a2ed45928c14ceea2c822d004e5174a338207224651643c3933b22494e9e9d38594a8d339fc25a533ba8ae411c116802700523c0c7828f3521ae08bc87b82270cc6480c80a945f082a018c2b4844d11162024441933aa8cf5164013878328c308b4a2e4207845a5164013945d28b2515c823806300be08b4009802700523c0c78284750f061e1ca329203224a43dc80a822f21ae50a4890852d040e50c417a9347100e204495788bd28c21662a32c677044d518ea2c822d004e5176895823528b94e969d281daa8c3515c823805b00523c0c782855f0ace115c89484c328321d647f5810525da419299dc06300be4d1c296933aa8bf50a489054598666017ca2b904701d6049c73f882700b6076c8465457845a3c0c782945f28b2515c88a5459a8b208cc11c90f72416435aa2fc22d28be44540af945906e5517e11680270466517690790f6a8b71e149a45457869e43dca2b822f21ad51667818f050eda4d22a2bc101004e0c461888f34a8ab149429684392241514e20c846f0871514604580a8a87b0544a1e544f829639d4094544d84aa02129fbc5130ba14c2e0a4930b27ed512e1238372a8931afc273544781a63be2a22d3490281510e41481daa8830d443ac543f88e6115aa1ec0ed282d50ee26184db224650e620a856d089150de07a81c702810d161a28758a86b076c0a8901492e3144c2e6496f92e225bc042532b808e4caa2bbc76d05c615daa15c0130036021218fc01100320212188c31f06221d620dfc1bf28554c4e9499312a86712a40544675920a238433a543186223cd2a17c12306260c861908758a85b13cc4a0530f8e2a19f204bc151261d025604a80970da550ae2be84dea85311ec21e45e18f561782a13c2a9017d4e8612193a0a61300cc984444b882a19ac225542583824412992c76f0f65137e0b092c689ab135426f86d2a53f0e7c1e685c08c5b18b47e443c187824c9221fc41b087d139694f8dee89c3138427286d2a84706fc96344b58ad204a2141c0e7096a025c05c427d84fa1aa41414065808a119c33580651086085aa10c07f0106154421e80290245507e0158027087a0204091541d829603cc73a8126a8370444744ce890b29160e2c1810102815066271845683f308bc0ef81f88137026c065541783b6481c08851d181d24742a0ac03708d2499a2a7c477096e153c21c5413811e02faa08c6f30e8e0f143d843fb91aa23821f9c3fb07e63c0a77ecefd1e0610347944efd8806101c77e540f813248d2a03c6cd280d50361b493baa817012c02692fea813012c07e923502f604faa03c29f27f20a72a02ce4f02aa3b12a01c14927ef03b4093442fa7ee10bc7714e6782b205447335401901a04429ffc03d00720a7a9fec0d927f7022c05353f98c9a4bea9fbc23b046a3b42989c80926254fd601980371cbd4fce18e93baa7e301140208e34a7df024406553ed903204a29f5c72921f54fa60778e90a7cf23ac43a83848fdf1fbc71b53e58a5a39aa9f1ce5d0a5a3d2a9f0c5b51d193aee0948ebb0b294f7e06c808b014e481690281daa77719349dd53dda386216a9edc6531d794f660a58128a7af011c0218e86a7ab1d4c324864b0b16162426b8458a7a719349e8c24f1e6942be3708431215d4f3e75e852d1d894f3626e9300a797192c2a2843c946701c403d80e701d228ca9e4c64921f63f749da53c7919a0192409c77d07a221241088812a78b12dc23b843aa7870b2412a872aa7830ce473953ad8076) (q (ReplayFast.packedGroup 6 0x1d243c4428983ea435a09dc0ed2615045e0a493168227057c1a6813e800b39840029125022e04ec82340638e2a451a002c117208e03d480a8005052a018a002c465000a448a031c117208e0a2407a850a800b045c82380ff000a020c0148f031e0a018c895846d08d64494890857f0a924d4a031c029022e411c02e828901ea405407e9065000a01ec03180eb00420924127825521ee435c88a82ff085a449414a8113101a1fe441b92e103f209cc192945108d23e9489084d9897602e2216c11709b10a2608b904701ea40547818f0502aa054c892945b2229045e73081170abe00140418289224a00a47818f05048e09543c2812f054210ac891856d225218dc0d9442b88ae4c3c22d412d811204b2144c1170ace44a42b4912300520014041855f05110a560028083005214b42959455052a4482188c2a9085904b606980a8822f423408b906501ee40540a580eb27b2205473f8809104e0444292842b224200140418029087212ec7d280d903b5045e0a580eb27b2205440c8809111a04b47f5811700ba398c26184dd09b6153c894912322421124188800b1046449a731c00500f6008406548ed83be084a2a7c4dd287644a2188c005010600a425b854f087240542928096825b035408bc0eb289d0016075800501ea411c846812d1fd6035408b91250622448ca27856d0c7644a2188d08d000a045c8928311025a3fac07a904701d6006c00980290642157ca16845686430354a274117862242340968feb000a03d482380f720ca045c89180d5029603ac01481db289e209c2af92af08ae130c9764117a11a04b47f580d5000a03d4823814b0086018c07584b508ca20649339415006244847d280e7022d0c46846812d1fd6035400280f5208e052c021806301d611c423e84772246449489084b5282a2062096c00501c6045c8908773224a11a41888fa511da20544418e6322461054190847f035244ac89385290259398e238832091db00140718773224a03d4823908d029603ac0148129096a157c2b39123225211c4a0c4311800a03d4823908d0296036418881da8ee7006c00981650a8b11f40424311822e448401b800501ea411c846814b0086018c415882d1d9a5054230912502ca50aa08bc00508ee045ca15427b88e60212097c785240504b60028027086a194c86b81191e69040690280a8800b0c4407e81af202a0c4407e812f000a44ac13d912508da040403180eb0042006c00980e70a8a44842969309008e01048918feb08e2136c042812d019115160148477097606cc2f98438825f09ec892901500521514296852b2242449c84680d91f4a11dc0974545800a44ac13d912508da0404285d01501d6044440888bd0b3912fe0e493cc86230014895827b224a040480a80eb0052411c18891210a5a12fc2af85670ad244a48918471051112fe236941a8623411c002912b04f64494080901501d60c44846930d08ee0c44021852b224e11b40198063005204bc7d280d9090f499c45c859a862300a42af85670ad244a4891846f05110a5625b91268513135c22b427b84f6448c010931b202a423413d912302023fac144801b00262502144c0d508e603ac01485a90c7a13e4a0b9127087214bc890427b8202001489590150066018c23e8289208e0584a1580d1265620ac13d428980424054846847d020203ac00d8013004e3c0c782831101a20364a1e80d5010a3e940938feb02ce205488a8809021e0bd417f90d7052a080c14484d527dd0c4680a80052256119c02381010066018c188442d8cd60862188c7dd1cfe03ac0938333008e018c002912b08ce040480a803324ce2034075810f05ea0d84476911484f750d484641018202405209dcf031e0a516a002d0150202001480a802904f6149409d91250a5a14ac890912708f612fc21c427b84f604ec892427b800a00a413d912108f60a5e25d843a84f740540758111102222f471b4005a02a03ac0148297000a1e0489281550222204445e876b285238dc890410182a24232002d015000a05540a991250f0e4452002cfa526a23e9414b80eb202a044440687f9100e39fc080800521ae00cc03180210036004c01380291e023c0c782930908c20c44250842d0b2211a42329121224610e416985570baa4d243ac904702060bb48329465011643dc05381df04f61f6424384ab112e20bc2858128885b40547d282970622128408080eb00c64c242308111100e39fc0149125085a448421c8545037110b67818f0508c6448c9a4908d208e1e1c731432589421184216843b22410c460758111101a1fe47818f050152022c83282a1820a4c7214bd0150052149409d91250a5a517a080c0430202411a09dc7871cc104be2969455097e4482095c2970d820a82002c005211904060138029008e011498c912321ee04ec23a867708b50016188812b208e040480a8063004e00a4097912108f650a421d83250a4a3cd425082f50ee600149c78fa4825f4054095904702a20c4403180eb0042006c00980271e7a11fc0428161025a04bc892852d26324c2406a80c71fd54c6602380452246519487b4f3da02a054407580d11e7a449429694169e7b04ac26cd0471e063c149aa442b8a5a14bc892863d224d0c46095904700523c0c78284612676448c188912108d244940b0857f285613cc22b412ba02a) (ReplayFast.packedGroup 6 0x5476301837c8867194c219551b8b62168c0a154818bb25202876c2e321d954662189082a7c74f8c7a7551788d2121aa8ac0b7059d53ce21894f2aa2712144755511907e085aa87c70b11d554363bf8910aa17013402786829083084c4208818aa132cbc15b8b40a95b141ca565507891212ba47ac3d1042223d2a82c3b9286d540e0f28358aa03079411254ff876a50daa7ec5e903124e12958d2b103b5040604580d9020153ee077810ea5bb4b7409353a581de05449d25207a40e076aa7cc033006e14e2a6bc64329ad1f6e42187daa9ef125c30785cea9eb42b433054f38a724b3408480a5035d1fd63cc82df098e1dfc3fa52858eda4a128b6d16d0a7153c61e6825f070553be29690c2a9db4dc496654eb8c260742a74c17f0c261732a73c6430e0623aa9c3c60d270d4b362eb92cca9cb16940b454e38c261242176c2ed005953860b58384a9bf1ad41c254dd821214e2a6dc61329b305fc2485419a8325252a66d4cd2929535e3bd92b2a51305fc944539f816e531c9cf54d58bee51a2a2cc2e528b1534e28386ff04be1e6436d949527fe1cdc39f94cca9a31c4c33e54cf81ee048aa66c79911862324959927b0d660e1aa65cf8b036152562eb9494a99302c40da54c7877e0474a5054ad891616f29ffc5d7091252b29cfc6f50d924e7c9ff820123b151661339458a51318442f49288a8eb51d40cc54c5807a00e409554c3833203dc0dc54c18c221242a5fc4f5087952f65b983cd168552ee0148198a9730a840cc54b796e60e8459854918bae5242a5ac0e5059952663219498a96701fc03c82cca963121425854af81ca02e2a56d225292952ae37488eaa953094416654a783fe0a7aa52c0fd0225528e5dd82bf168552862fb80b7037147361d991cca0c7418c88e85b52235527e9ce8493073152762e685cf0eae1b441cc549b8c861df4a4cc2110b2552463b18431292252562839494a92f291444c8fb8a92b12242de549390fe234aa48d3770cc1523e23c843ca90706e40728e1ca8f7520ca3d8c18a91b33fc1e88c76a9170594091428987560a22a44c6c70ba5521e3438e00a90b05840a0548385820adc63a54818a0e16f2a3fc04b0092075aa3ec0e905ad10862108522a8f70afc5e454798c063762a3bcb6507a22d0aa3ac0250a4551ce0c98613273a124c1cd5471a282406c2969134a8df0ba41ef839aa8db097c16f821110d70cfc156921510d5331666283cf0796338a662cd1b07a63312a35c0f5028151a605b81b48cb71b7c3ae865aa4731d5c17392390ba5519e30994658bd251749d594638b9a173c2909461893a00b2a2fc22103d9517628f849b0b95516e015841f282951660ff81eca8af0fbc1f4945582fa514617190f0a3b313e48ec53e78f324f9a9bec39f0dae4df43f39360a89f1bac3798bfca8870eac15b825915354c2e96086c926154df60fa825b26f947ce13486ef23e550f623a8456a86f17a48cf52538dde125c92948598a32216297dc6f5273e4bec14e490b8f6a1afc485529b89fa4a6a9b0c2dd074a4d8233ac6430ce94d5e34e9356a85f11e422049078842241a492c64312494cee0a8933a80cb08d4032536982c650ba29ec53d26d14c7e23e931e9dcf1e847734ee9809e3ba22cbc4650b2d4d6e236935aa6a711949a9534781a64d1a86bc75f21ad15de3d08576864303cc190543181e6513a188c23506210d0e3be8342a013141c804510b8ec6442aa0ac713228d4f7e375943aa6a311b49a8531b88ee4c6a225c46b089512d60a784b4a787052c9ef534d8dde4f0a9a0c15102214c0e06993028fe308d49a047eb84724d32323c6470fe1078e32381e28c8b191c3f544178c8a105a417c645105d4e9e07293a6a80f1374a0a467788ea19da902c3c324094f2e1269430a6f70574a1b4a338d7628ca99ec6bb280d4c9e0b1933ca5930da4993490d8e0624321ddc3bb25914b7e12592dea5d3057c97452338db248ca452c775114924060a4890091ff1dd447f48df84a2237a06fc0df27dd467623c93ca8bf71bc42fd4e1188de467235ec4711c2113ee35e84fa9f2b07947ca4f8188de3e027a0c03d1e814c2e1f0937aa5070b9c985448f891e4a0c0c08398a8370554a0d543b878a1ed2a1ac6070b75506643c8384a82f47043de529584a24a529d3c24b051e0b5a2cbc14f082a15a49d384348b272414433833e80c3164c03085968d4b0e7c352455188e2135c22e45438a8615443ac41bb83764332a0ac1c921513bfe021814f1d99026e07080cb01363bfa9e6c62f0b1919de33b84588387038c26e81c321994e3e2d1858ca6b709040adc15b1d994d562948e36a6a7158c2cd535182b616729a3c4a926054cee2979416a6571ae43648298a63b04240dc531b807e039c25d8085003e10ea98cc0e30195136607384d8a3a3094c8e8409f8142027c3695317896e06e2986c0e904a61ca4168530b85ca00b2352c2dd253e4f7418341958d4a065401652e18dca12242ed84aaa39f1e848e752058bfe4c8a8eed0f123e244560c281812469435e2ee91dca107121425550658ed2420a80ac7490f193cf62c684d30b0d3c1632586490ea6161c780c47108b1398e5d28b910c062eb239ac6eb24351ade37f82ae8a9f1cdc39a86b68a930f7c1ca450b8ed21eca216c64b08790c9636b935a85ff146431185ca852b))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a0ddc1591d2214b49f480ed1c6e41ac82b88b7037620ac9718ff2805f460c2368159010a47ec01f803d005e00e4814917321d63eec2968653126e08ec06c87ee9ceb1ca48c1825108fa4a548fd803f007a00bc01c902922e643ac7dd81510ca611ac49b823b01b24a8a030d5f100c139669a4813e80c30ffc205915d0822453c209913100c20efc2a1c25126fd0186128854306e601847dd82912969150637580658ed21eba030c3332052036403281a52302018482b815103b63964a01414188f200fc02480e12529018606c8f551ea60d241a7855d0abe05048be852b00c222d494988092682001ca1991731cea1dac93841418f0a15ec3ac406581b2029419990291eaa3d4c83581b1283a415c1a4834f222601943c28759269215ec0a0406582a200cc1288f551ea645f49f491730a8239d40a0802726921e0c78d8f35230645dc87581df00c939d673a87491e36161a73acf551ea61d643c4851b2851150e7aa8f5302c6067418d906b06e60ccc0d581a71f760364a0e9057069251ac7c585430a221dac2d0855289c3075c82b80ed028e01e47aa8f532a924b3c16686ef05220a142708fbb22ee036473a84b4abe30ffc208914f02ce057c82b8079082644c4128840b22ba0b3413982911f764f0c83581a50c7d57be29684aaabdb1d2c961538d87564e328cdc9030bde466a0b8c7d9104a05c2acdc18929ed54d690b83b103ea566c48d52c3a58654d487855eb8be647e2806c5090c064032adac5e32b690d8e1b193fcabd3180c92355cd87863e3a984c0ed261156c624488eaa69b0b249a6443388d610caa74c5e929d1517e3bb95b0a4d71d8c93552f38c1a4bca0c5c6cd03153f663b18fd8a7970baca2f52ad8dc64ab20f3c1e72795240e2f783bd03120e643a595cd12054cde1af93369f271864adb46558dc64ab40fa86548bfb17f41e286f31f25579e21890d6ab230b7cac888b0ab2718442f395e52b261b1c9b755e58d724dba911c25f244622c2804c6032011578e9098830abc3187c7ce55df8bb217746af554384be490a311c5190c46550caeec5e90d8e172aaedc5f902fe184c86555d9824a575e1f481d2a8771bcca1d50738c2241caaeac3a51835574e1f387c4ab970204ae5477187861dc2ae8c5070a0a3722ae7c3d7168106462428190ab9b1afc3db55cb80f21402458c2df116157260bf81d0ab8f185c7ce52db81da4b6aae2c25f06fd570e2c6847112e94a9e1cf83048833106421d5249a35e48ec95349718db62fd2388c711249117b62f68970a36f17cc8db4ebb829e3aeaae0c9e92b722ac2953d2a70b7d544e3729512ab7b190437095bcab7f1b1c26055bd8f321c2412f88eaa1bb43743de51c1ab66181c8e055b78be656daaddc4250ab51dc63b890d09217179c48555b98be614442cf91f8925f49ec49788770fc6142430287bd0d5e16faadbc59f0c7d56d63098970996f1ebc3758cb6ab17562c43a55b38e0e181c3de50cb8b9a173c3a490caab631c1c30487bcab5b1c24ad655af8d7e1b1c39555ad8e0e3142ad5c0f729154c863219321109156a693b8848ab4f17a40bb55a5816605ec0da55a382ba050aad0c25f24e5564eac987aeab33006cacc559f8dde1caa939c37f24e61eb2acec7490d7e1742acdc85d060956660358122ab2f09448fd445188a2108aacac03f0072130296bd2d71235564e3a485caa69b0934995934cab2308444398869067d563e0af8142ab1b097cab8558b8f32096ca55c485295556267a08358ab0f1b5c15c92ad2b0b195c54d55838b020c2aac0c2dd04b607d41c2957fa7ba0c2aaa9c3bd2aa555f637987b4a6470f0c991557ba566230c2db55798ee21ecaabbd1c311a555d63b883c30f6555ce3b883c30f6155c63858485248923de1d488f721a5543e245950eaadf1b2414e556d8dde0a6aab5c75705da126c2e95461a8ba51842e55569830e12742e955678dde0a72ab2c6d711d5558e0d981b901260662ab0c18921e14f7e2f793de85db0bac176555f831251420bbc17f02ed4b8e06a81da8c4b4b8c3054497892e1892314c6eb0f5d189631485ce82ef18940bb48f7a4e623daaaed06f0b9d0c5618a8758aab746bca9191a6aab3172c0d285d2a47b096415b923caaa717bc3d987490e96554aaabc5190c46174a17fc2ff2aab1b1caa15553831217bc1cc95518da21742aa7d1c326c151ae0ae946aaa9b04942c4406388aa018a921c6430e0a0844921554b8c0e403aa9fc799235e54fa8e0d1c1201955260eb81d30132032a2a4c17d0a91551e0bc8106a65301f499446278c4e3f22aa2c6310f8948163789204a33706248cd55438c461f02aa0c3e50f850e361c686d2aa7f548c482553d8c565362247c3bf05c609a48ee88f103fe123a96ec477088115c6076814925b90d9e092857086570b8408e8367065554ee389867a8323064484154cd8a0e5332885c507221554e6034802caa6f058c091418b85d20f7ca37818f10de062c91a553582fa0fbaa99c17d072954c62ee85d91ac552fea5f84c0aa5f1b2c3ac550d85be1d7ca86547387be51caa71c19329c554b6a218df89dcf1db41718ee721d948e61729238a8d317dc1df9468aa5704240d855298e2a19eaa93d2830eb1549628294d6aa471acc39f837eaa1b1414a8652f38b464bcaa90c125041a0d72a8fc5652565) (ReplayFast.packedGroup 6 0x4e45de420f86d2083a837c3a1074641ba107cdf90d9a1aec9dd8cc105320e7c1078c18a0df3064a088e029f731e342408fdc9efb03f4a074d978e8e1e2a68ec3e12c19313e12c958695db168c9654a878fa2370253fc6c10d921caa0c7c26f031e51ba42ac47d15d91f86015822108b119de1ef95448c5f2a1c1ef87e1048e18bc17488550ced29f60be946e8cef04f430c938f0b46271c3a4851b0f12479c27986768c5f05f43174a31a14e425c1ff912e8c5f0f7c09e862e944b0adc16089ca8c5f01c4008862f0196073a50ed2d70f59245e2d0878891cf1a7434f80848c53239c31d8069009e012403790650ed2245c280863d0c51245e3b4863d0f5e1ae4a2448e78b46289451789170baa239a48bc63b143a13a45108a25145e28a43018a3d009a28c422388172352098448b8a42946318ec02785f72325289650e94db1295287651e8a1d0fa228e250eca1d0c76013c026801f00de13c45108f9d148616a42d18261144a10e451488170c12111c5188431230d245e3e58a3892071c4ca8548e78b5228942ec85d7147a287446ac769219d0636a2e818d28c5225634a867a8c4f1b9ca0b45e384b249d2249c5e30c4e124ca7e889511aa375c3048bbb1b36064c24bc5e9092d23561de81890c02179ca4e48959c062c4c587919a90db29fc53e802c8927124ca7e86268927124c2f1862703122ef42f687df8bd253da2f6cba10c122e32249c7930c4e178c30081930f9a47f45898b0f07be124ca4f8c75073a538c6b986e50bda37043af85dd0f5a247496185e92b363064a3d82cf0b9e3c7468e8d9c8c4f17a42f18d3d0c4e34343048b712b4e347a313d4f702fe2dc22f1c9170bc60f8cac98d3b0c02240c24886271a3e55547be4627922e178c1f18793187618048d4881707920f946648d070dca189c68684852be22fa4108877d0c861c2c51c8a372a5e2384473889511aa1f7c8d3886d04ae0ac4641876d2472174c3e085130d72345c697875f0bba443c7dc490382fe178a313c6011f91178e5b88627122e178c300896512c62eec9ce89028bc7245c62783e10c022d040c48d970c0225944b1949f073a2d8c5d0849117021b948d487c1176e1b1c10885e30b9e54bc5cc85d511c21d7c9314d97a0de555a627c3e116c60f243008c4f14fe29f49ce81892aa643b46cd8c9905b60d843b087930c0246a46cb877d29321f042819488922f48fc3008916a47f4a245b851fd9a7a2ef45898b0f0bc9429e209840907fa429a268c47123fa140426886d28c5f18bc0e9523181ea48fa13dc04f04f51f9638582df07961dfc108952f11c2239c8d787e510da22c4918922aab2b1b4436095949ca33944a97561782be508a811d165204614b48b547e7a53e1f9ca2156158a12535ab09c2db0ece58461b085928cdb1c14336492f8eee24bab07c355037a0d62b06c6170f8954ae3089464a4930294a9543878c0a14244979249070e249c358c6b10f79582e238845aac130b743b09272ac0f1a14486552f8ef6489aa93c76d0f3e1b2c24e95268ba71e7ca9785d2ac0b1dd43de56038b8e1f02ac8c77d2b2158069b095ffa362517a8d1c5072345559632095648e7f14243fa40b38166130239ec73d0e5e1cdc39f8910aa0f1b942ed9506abfb2474afdca45255957e6370875d0bb61eb2afbc6410dc21214419466d87ae22c4108866d055957d61278204abe70bbc136839aabe3096415b9242a44f1c0c9135435891650d2aeec0930059570e38483d50f79563638184470c86469c44f84caaaa31db401e803b0659458e0be90ec963b0b0458e5021a04214bc8b15265824a49929cec3912739552623a8458a96b1904a5a55218f3256322d2c6190e92169409a8588aa1f17a47ef54f387ca4a02a76c6170f812e4e5ca8605172552e614080db04fd0af615e9266a96b1b8c776544d8bd20624aa890eca8531214ade541784b2469a9e3c431231a57bc2984575aa4215d20c8c43103214b8e12f950ea4e30df42ec90d4a31b141c21885d70a711cee3ca8707090a23ac43a892b0e760dfa8c1c4890bae1b84218917d90ae45de4629173913212aa8aec43129da49aa8a7c687121944c6994911381d21402875c5e9236541ae2ee8fd91d8e1eb282bc50729e5123e37a939f091d40a63a486112bba4dba7f9c605282e16e27ddc3e31aff187c3e24d398c3e3d5269bc5a91a6b1dac3c64d258e1e4dba68ec4831dd934569e386909a0b215c9bb926a990311cc22d4be78dde35fa5b7c09f297124de23f944c902f2dbc69b82f31a6e1bac69a88171a2a17c43e78d390b52475a40bcfbb1a4a34dc3788d0509121bcc5f38d2d0daa205c68e85090bae1d8c21885f90ee232040fa926b1fe6234c30089369fe718fc2c8918c9f77576c69b4f1b8c663f2269bcf1b1a6d178e28985e30b953c6e78d87d11a693d561f287c49e371f34af08d389ceb144ca744937a4ae215a40bc8171a6e24dc3e68d38902f205c71bc6eb05e71da481241eb83d60bca49bd5c7102d20ae2d18fc92b85205e69a88170fa234da40bc5a30ed21e343f7c78909df11fc87d44e1848a06ee0f4920e801b205c41f800c80c3022405f402f88260ffc20584112262453c8ae806101d2094416a947f04a21ca473a917d005e058c0af84e1205100bea3f802f09de11dc8b981bb2052067418d81d30b56)) (q (ReplayFast.packedGroup 6 0x4774887872aa3bb2b0401c9263017a1b0c3aa86bb0c9a1d1c7a483ad07460ebc8ee832f25be1caa8eec6c30d961d5435d8c87140647745e9506b958200e420080bd04aa0da434e878701ce41ac45f83ad1405443e0728291295141ae3a987470ab210041b68369158200e493180bd01ce22fc6c98a0315561d9436f906b09ee29a279bc401281a2b0401c86cd0d760a6476a80e71e0622fc79b82b713ad3b561d183af17d92f2636f906a95832b042009263017a1aeca06836b06d20db45e4910f04e60f1c34583af1e923b5434e93571b2607d4501510f817a1004560940d06d22f2436686bb1e6e0a6c94b92751636443a94bc729017949d6560840106d21aec366940d017a2f2479b829b1c92443e35d92749e6f10041b49263017a1aec4d583c718364d5c5e58f4897930d7c36686bb1e6e2f2414d83c718362f2c78184131d6d2f2616583c71792304c60d8bd317da0f3412f86df0eba2f2cb0486a50baa4c7279bc273078e1a2c1d78ed51c2e09d40748f029583100419986cd0eaa4e7479b807100d20344a069297222a0e6c1a680e91582104ca0e8e7c9e6f3cdc20082732952498c05e940d06d20db4a0589d513ae31b461188e7221d502e200836d06d6498c05e82b728163c9c34e8d92a81710041b49263017a1aec36782b714064d5c7934f37a73a100493180bd0d9a1d5435d940f13563cdc1cd834d26ae502aa07c40106d20ee499e540b9c523a4c9e18ea8a6af0db49ab53db9c1a3ac413a8eaaa73b4a5c13984010d9a1d549ce8399030206149e494a91c1a3adc13b8eb0a793193432580712a714e7694b8401076a4eec93180bd1d9e383475582750e523ac294bd297077226a40c58b32a52f1d54366839908021aeca0691e7853e3cde4d589a92229100620093b49e5324346c64adb84920892560ce971d3609d4705440188022b0475a84051d6d2b062058f2888033cdc1dc8755017a3cdc94b829123ce0d541e4923f0d961d4c324840107da554458b89ff160627545208e6f027a1e4c3b092a505ba556456088732c2a2b6a9bfc2451e493cde931937f04a63b3c2088f36859b01d403882cc8d17306c6618d3f07421a2c76a534198360e8469f52ffa22a0e62794c4111e51100e7188e3b080638f294bd2970e8e1e3294bc0bd007a502c3a38871121d498e3a3868524c61e2a769ced30ca63c322bfc64d007a092c94b820488b71924325857f08b54b5e76886531ddd4a262a58efc8803502c3aa82c905223c942008354a4c71a1405e86c30d761cac9318685017a1aec1b48e4924eb019c93a4e49817a1b2c3a98a03075a1d8457884f109ee168c31d863d151229a472485cb2bd22b7293aceb301d222fa931c6851d7f02f436186bb0e8e2c6c58b872b10e21e2c75980e91d7d48fe324864d27624bfa91cd3db1d55100636687550d760a6c8f382c906b20fb4200813923fb071c73d51e78d9a1aec14d82c91e494096a438dfa8d1737ec0fa8c1a81671b2c35d80b2817b1a2c32484ef017928ce35d8747204902f634580bd0d761d1c1b583690fa228cc8128dfa9467479c5198273058251f47934a3395e216a477e8f6123fa2c6c58b8c1b146625028fed41120ca30042188bf6a3cf1aec32487470d0e4094700519d85ba0e9c18251879cae14b4786510f83ea3b8a867c7d11ae9429e1248f249f7301f403d86a09e8b192432595489e7319246cb87471f713bf623c842c9c4b067408d81a71cf52c366d38d7d0c0636c2200c7550c92193411283552c1e0fb21b1cefd1d6e3ad42008eb0851b1934146820f8496081205ec68b041e2c3c05e8d3d16261b0c36587550d760bd434593bb06d60db458691dd1bf22c4c5878c1903ea16a42d78dc1085a3b642188362962307d460c4b0d961e02f469e8b130d861b2c3aa86bb15e21a148ee8df918321b3c63a468b8e8e1a2a05ec747017a1a2e6cb878d09024f221bcd4d710e502f605e820f86d2330205ecdf920de0d7c10782b503e63064a088e0305ea02f499e93bb04a22c4c58787530d9a1d54326864b11e202c46b9802d161a068c74e868b0352041c1bc83311e711a2e6fc82dd0eca41bc3a987550d160c1c08490a6961b3d142ed8ded03063cba345cdf90dbe1b2c3a9885b10ba470c48d83850f5a57e40b585d50ba237b205ec20f056a0d7c8378df906d250341b68cc103e63064a0880bc83e70b743b2825b03ea2a6c1118304817b37e43248dff017a1a243458cc105ba237c128835f20de0dd45868b111c060f1c13981f304e637e436f82dd0eca0d7c5868b1316222c3c326864b221e05ac0ce93ab1bda433c71287ad1cd23b2406c891502a2470c76683850fee099405350cf96262c3c867510f9bf21b7c3b28b13161e1b2c3a981b10ba204246f68a1d219f176c1b1d1d91ae507ce36f86850eca17540d287ad143a246c42e93b903e6467457841f39d7a386c75080d902a20d8a05eccc111be09445898b0f01d20214230847f1bf21d9416e835f20de195460c94111c061b7c5868b110d961d4c35d8e291dc607cc76780bd1cda287418381ab033a217c2e88a451bda19642ed8425098235ca05ec6df02a203647669267017a1fdc406906b014e001c9a0420f841e37e41b4940d1982433c60c87e718e9433e5898b0f0ea61b343aa86bb0c9a192c14d81a10162069c01690a7820e) (q (ReplayFast.packedGroup 6 0x71c09f802101c6031a066c2171e9601f4128833105ea118406686c30f8111861f781bd1d7a3a849e293a4842f085c1fe8f0c842f0f2436182170f8602ba10bc7bb1ebe033603e815f04a249d499a80e915e250ac2be814280fb3bbc3619403069a3d2c98e807d02a23af203ec34d1e960ccc41e80330c9a01f42bf84611ec24f04a0580cd03be3b6401e93bb049a081418c91cd1e76085c71f80d701a6505a10bc04b0c92192c7be8ea106ee205c3358f5909c6161422f40cda69e085c71f866b039203342718f5888c301f41a68f4b02be0ccc022883d04aa503476c81df269e084c71f82a30392031c786801101220c7c70d846127921fa2a0bce1b25be3c322bfc22f04623b64786828d27d501f60af804b0c9201f4a0b822f046208d476c8f0d1ec215fc87d5417869a3d2c199883d281a3b640ef934f01c638faa01c333102a500c742540f8abe192432585670ada3d6c6408f58a817011411a87e8a7eb01140218eef069e3a129f5cf3b08163af29e7c59d08ce03a413d8f58a793034c71f804923a14f1606a80d91c7e386c0e3809101a2031a9e0c4610b3a119c22d8f58a77f0224324864b288e130c2648f011eb14eae0258e7aa73b05ec91a531d9ebe1f2479cc7bb015d30961e98c249c73035406e8e388a8b00ec2a24f119cfa03d472b4b7587962dd2057cf111e7202bc3a387290f153ce60578f38844f19243268245044d3dbe7b78eb4a4b300ec326864b013203dc01652398db21b7c6fc51e784b649ca251d1c309454776324864d0492089a837c2490f1540262008d3f2baa330a73cce791d2619ac7434f6fa7823ab2788c0af27690aee3be870507ae51b2057c2bb015e3c442d48af09e231d1c77e87889df7020404183729c87390c7604ed588ce11947b74e498c964f12721cead0cd63b3a2cec46b08da3d6a2a2ce251f1502f6324864d274502be05782bb017a1b0c35d872b04a21514ab982bb0e8e16743c449d788b23d622cec649017a193415d86bb015e1b0c3958251044e275c14680e9266a16740b3942b063e364c033923525ae09ec582866b14333d643298edc93af275c15d8af093af02bc15d80bd0d861b2c3a986bb0c9a192c3a3859102ce16a439587b109ee13c499a84ff0c7618f412885cb28560c7c6c980670b4600b458d8aab158629a45448add0ebe10c4804459d857602bc05e86c30d761cac12885452ae60aec32480bd0c9a1aec05786c30e5609441138efb266a03a47b087530e8e275c8fd8e6d143215647b7852d0b3a316a50cc2bb0d761b0c39580bd266a03a4033929493af2864582821113ad15163a388f2815f02bc9dd8319057615147a4840b1d9d151605793bb063a1d4c3a38f110c9a02bc12682052822390c057803d27760c64326824d040a504472493bf063a1b345898df91c064a5c2188d3d1ae60dc41d19259263a03a42a24e499e76390c589906f252e34f2721c6490fa24092521c25128f913be9e78e4e815f0aec2778251015e2c4c5878af101d22502057c4ef05762bc42d7816704a21f4405786bb0c921d1c074863d1b261ebca4340af857602f43a384ef04a223cc0578f4901d20efc16b44ef8576290c20984ef146237e2521c6bb0e8e3c9c7698df90fa22bc46fd863d0f5d28c691c8ece89df104c38e8ece815f0aec05e86cd0eaa1aec3a3839d0f6202bc19788f300da01d41288299252e13ba345c40908163ac2057c6bb073a1b340578251053201b401d87470f624a5c1b784ef873a2f2c34540af82c600ec35d839d017a1b2c366864d0c960dcc521806902324f24057829f252e03a40718e7b07d2067c9d584c102421d1c35d839d0f62390c2778e491462175c6f74a43857602f40b1837315e200ec3a386bb073a1ec42778b1b128113be1ce86cd0d760ebc1d184ef14863b548ee829e89df1b343aa86bb0732066c8f342bb8c920aec2775395a19e35ca98ecf431e7614b472d4bc98ec62f2298dca871b85461e8c38f18a5ff395c9f48e9a962337e45888cc0a52f1b343aa92fe857749d415d4f458d9a1d549ca83e89dcb07141cc459d9b7a084467142bb8d3a1e1c32480bd0c9a095411387530c9613dc27884ff08763d1494b91fb128a0aec772931b042233d4671859d19a94c6e325869d09ee10ec3a9825509fe192405e864d044e1e1c2788f45252e47ec4a28df51b7a16746b74ee58c961a7427b843b0ea6095427f8649017a1934113878709e23d1494b91fb128a31b46248c5b0b3b10c478682bd88263af215dd3f51dea3b947778ef11caa11a402381550a5a316c2ce82bb057a22e294bc0bd0c92012c50c8b0513ae4f541088ac31dea39e42b48ef0a4eb192423f93eaa4c7057ca1581129d7f4ab4abb93609c9330041d08d1a9c872fdc1d08d0a95831aec3a387b1035a1eba107c64d041d02f651980bc8803390c1d883a9190d02f67248b1b1582100405e86bb1d7e039c9ab4ebf9c923afa79bc39f1a7d39265608401017a3cdc27e8e48a0d70eb41d18c869c9302f436186bb0e560da401c80e51c9222fa79bc401158241ac1b581630ea61d1c3c38f3703524c6c2a94f37880202f4560906b0d3a0da40cd836b02c61b343aa8123034e50ac1cc80e51e6d477601c86cd0eaa4eb41cc8ed50162046491a506ba0d62b04200836b06da4c6a835cac1080202f436186bb20d6) (ReplayFast.packedGroup 6 0x44c05d887b0412007471292fa90f702ac06a864900fa11dc9ea89b1119622d49eb842d0a4a1ffc102887b1c52388c7048e211c1e15a4476c23b275121ee03e87ff040a02ac06a864b08ee10ec250812d0fee056c76641138c9201f423b93d5136210b43a987470aae046c08f91f90a4a1ffc055864d022615fc0ce887b267a0822089c0ab00fa1ffc23b842d0a4a1d4c3a385570c924f544d888cb022600fc476887b003a39ea476c0ab01b200c4324807d08ee4f544d893d7007e01240718085045a23b2089ce051c463824710857f0ad2044c70549d781ba036470a48ed916a4a8a465ced51ec611b47b448b582b2052c745487b840a4f5c7258e451c6638147168e4108da056411d80d9101715a49d447fb808e011477847eb90f63d922efc15902ae3cc2102c0350062383a0adc22d1e4a10ba0a0d2b12825044e0798eba8157044c03e87530c961d1c718804908ee39243ff80e3085a10ec70685250942056c76780ab028209cc1028ec50aae15fc9f98e951d6a022c2ef93508bc31fe445c4205828200fc36686bb0e8e4ef43c541418c9a1d1c102824d0f1502ae0ad84770ffe39243a38eab0bc202ac47693da81574a24727864b0876128421685251c1a00fc3fd880d0ff220dc05680ab01b6002475887eb02823ad23fdce4f0092045c7398f7d036117860ad8af08bbf4cb445a415b8ffe3834018864b08ee10ec250842d0a4a392476480e300921d4c324874706223ac406d89d710163b142ab857f1d2a4fec3fb87fb119617842ef8eb70b6a3b2c26e8f811d82011c72f8eab046e056c75a8e8584aa47ea72fc32327a5202e3ff84770622275c7068eb101b6192c21d84a1085a149494487871c9e3ad40a980ad0fee202c08a82f527a64eda4ebc64d04e657d49ed48ed82821e2a45bc4db1f01044e03e811313ad16661ec80ae837f0ce409d41138c92130c7c08ec109923b2c3258477087612843ff8e0d025a1fdc405842d0a4a39243a987470226393c2ab81b1022e06fc7394113916e1ffc23b842d0a4a392401f92891d8a11940898e730ad2053c2cc41138242046c08f883f1c1a034c01880bb0c9a012c71292351cf64cf40bd94090412044c1998eab1d9e0c448538eb11d5a08dc15288ec9c7f05e49ce49d793ae01f270dc14926110c46324831082b711940ad49d78c9611dc3ff843b1c1a128498143118e523f7205ec34f0179044e233883f00821d4c3a3859126b6155c75a93f31d5608ec77f8e7301ea48c40898333069e3ae41888eac90f73dac2b48e8c900b141429c47ff8c960a5e23b82968afb3dc47b2856d1d19158e1ed80ae88c34ecc23085630ace3a1a230cf630ada3a2a107c04b01fa150a03ecebd1d0a3d7c2be8ea108c238fc03e8e5f01aa06740cd8f3b1c36083c04493bf0c174c14053457d8afa18ec3ff87530d9605ac2e884611c7e15f47ae86c30d76192432587471ebe16d475e847d0f821ebc057860b098613244eb460b81aa1b0c36592ed100a21ec305855f0f9a09dc27392909d0b18ec2be446180fa397c2be86c30c761f047af80af0f763d2c2308e850b464dea230c57d1d7a012403e8e5f24b23a8431d8f5f01c611f401d940f28620374786929508c12076094881d117a166a2bec07d1cbe15f40d393ea8afb3b6475e807d1cbe00ec70d80d90afa3a1407a93ab00fa397c76c87ff0e8e1d4c2a98ebd1c3603642be8e851f161b2c35d84c10ba24c8c7ae8ee90c7d15f676c8ea11d7a3d6c2be94309dd3072441e4ed99d7a01f472f819d08163cea41ec83d1db22e6c2ed8b949db3175c2ee8baa907b2e0c5be85d916f115f62af85690af91ffe03e8e5f03564faa3f4c7530b3b012c027858a8b0b012492d457f809249622becf5904ef1924325960a841f09cc13c82771db2083c78645438c9a192c01c95dc80fb3af403e846188223caa15ec63b0b9508be3709374828f130c224407d9d7a01f40a3421785360f1a0a3c4131e1901f610b807d101219340a38e1b0072024c96f81a11db23cec1808ebd02a2043c07580ed246a012c7424147845e01f494981471c7e022405382730a85051e1178147042e01f4404804901323af40a89313021e09cc07582cd2469051e0a3822f81b23af20a3c0e9042e01f494986c3028e029c0448e3f03863d7c3e080af0f7650947a5414785ea4eec76c92751ec208ec15e803304e607d45218719045e051c0b3859d25cd08be17a93bb1db20944139927514861c640fa8f6104760af401986bb1d7a054497393cf1466019a10bcebd1d4208bc70d807d25264ff413982170a863c3215ec04527ea02f4777422f9d4203bc03e88091d7a054408782f527763b641808f3b057a443c78642178c9a09cc13a92f91db101f603e80cd848e3c9203ec07d1d0a03b4066881508fa11c410b8f5a819b01f4742881501da1d543a686490e8e03347ad93d51dd2085e25a8f58819b01f474288151202503c31d8f5e80fb01f40af82171e960af478680e9019a386c2be8e3f038e031c010813e819b1ffc10b8f4b019a0af4786846100ee03a4128815f00fa012c777883d02121d5432692df1db2478c0ef822f11be08544738f610cd611c47ac457d8ffe0334271c0d300c11186074825102be012c9318085038e00e475e8e3f1c364f1403040cd842e3d2c0af807d1dde033478682a51c7e)))) (q (q (ReplayFast.packedGroup 6 0x12c2618e4100be049c725865300ba034421287530eaa1d1c72284ed02ea38d412280bd010a38ec0ae93371c5505d602f84150ca6112c4458835110607e421a82f50a4a14b47c58e2a82b7130c06a8e4109da0354716805f082a025c0938e4b0ca60174068864902b639149ea85690892372c559888b0cd6220c71a8435044e0914296923f010a058c715415b81aa38b402f8653012e016c0688649025238d4225866b111e2b8c4219295260e38ea094c04d044e4a5491f411380be025c09380d50122392c32692df1c66194c068804f04ee11c408d84d70226025c093847108b62bc2089c0390ea638b42c49295247e38ec1138e3506722d840e881790a85024604880c789b6046a048c6bb012e031c0d0874703461edc02f842500924eb43a9855b0d96070c2e5820f02d600e4048923501d64dfc093864d25be035402c86490b1e04a4261811302b605d47268e6b1ca6395473286530cd615b46e5415b82b63a320bac05900ba017c2978111100e2034444888502ea36a46da85db086d05d602f84251432112c96b41139d263b8c0898e6d1e923da42b6830125b504a604b80490072024491a81791f6d031e04880d1018e032a08dc6490c963c02063c11b009200e4048923501d6025c093864d25be034436184c309ba136c09480c71d260c443e48f391ead031e326809725be024408d84c309ba136c06880c726fe017c36186cd0eaa192474c8e971ce23a8c22581df062219ac44787c907363a7c40b8843015e0f6c3f840c78c9a025c96f81270122012401c923501d6046c26184dd09b604a43aa87470ea6174c9bf80d1040a0c440ba80c68623071c063420580be1d4c3aa8649020e39dc73c81a90ca64f846ee41758c9a025c96f81270122012401c923501d6046c26184dd09b604a43aa87470ea6174c36186cd0f92074c1cd80af027205d43dd8f4c82eb012401c8091246a03ac04b937f0c9a4b7c02881750f763baa0bac05f082a1924335844b102e222c0ba8ed707b60f64614417580be00dc32481df0ca61f540b78ddc82531d543a387530ba6025c9bf805100be00dc36686491dee3b847538e8f1ece3dcc0ef84150ca619ac2258baf1bba222c0e387d5073605bc696412788fe0c4208dc0970122012401c92350ea61d540928107034e193496f80eb035208149bf805900ba034402f80cb0986137426d81271dee3bc420a856d023604a2093c7530eaa049408380eb012e0164068817527b2049c23083390ee60944799856d1e5905d604b805d00b6206c40a88191072208444683f308063d9c76e8f3f0b6a077c0ba83a1073e07da201c12500be1054224844b0ada11847b9847d06210fce02f8ea728723a8a102c0d102b6032a0e6c841024d056e092805900ba017c26184dd09b615f47b28129082a046e40c888d0891025e06e87530eaa38e44eb8049012200e491a8097024a046c78f81a30352041a08dc0dd1c72275c04b80490072024491a80eb00b2017c08d852f1cae4eb474d815b0986137426d8f231e2616d42b686250251056e4eb8e3901a24fba08dc9d71c7201242ea8039012248d402f84250ea61d1c0ad811b0ab5056e2ea80dd1c72275c04b81250ea6056c98091b309d2137426d8b9525ea2de47918f130b1e176ca08856d1b49056e2ea8125009200e404892350d961d4c3aa86bb0e8e056c78481c1039a3a6c08385d11e4616d40d381190f6e3c0c64f83ad1b5d056e1f9815b034e395a0adc1250ea61d540849546812f012401c8091246a017c21287530eaa1d1c7888e7d0212083c25f8e9b0ba63c8c0ad8097100e207c102855b1e3e16d45ca81750272071c66e83cb1e1108160d6868b1e05056e0248039012248d4788810900be109429791870c7a3c7a089cea91c96070c7b9407d8826395a02fc07d00be16a477e410188ce499a055c7fb017a4f5a02fc05f1c9201f202fc05f00fa11ec325843b0c9202ac27b90fa815701f423d83112769017e055807d007e1d4c3aa86490e8e11dc3ff842d0aae047c08d81130096056c3f9805f01a2037406c80851c0a385445b937f04a215141aa405f80fa00fc3ff87530e8e11dc2168557023e046c08987f30666056c325864d009600b4043843b094202ac324810100be05642ef8e451c464fcc1a788b701523b7c77a92eb0fee077ca88410180fa00fc3ff87530e8e11dc2168557023e046c08987f302b6192c326804b005a021c21d84a123f2149420181010afe38fc7258e451c0a51ac23680a90abe17842ca41018c9601f401f804b08ee10ec25087530e8e10b42ab87ff0156192473d80e3116e0214465822d10f6482c10292a3008e3a8c0808e2090f71d541aa93f3040a1fec95147f38c961934025802d281204fc0a18e7b018a07247824403809601f423b842d0236047c3ff803f080650248fe813e8807012c03e8477085a046c3ff803f0ea619241a684031cf622dc2a2d37b280e161a201c57f033a100a0adc07d08ee10b43a987470aae046c325864d007e044c025802d010e10ec250811f23f214943ff80ab0c9202ec2a28e7b267a5694a04820928d6157c0ad87f3119613a47c047f3840a0354020887b025a1fdc3f98ecd255e05642ef94a5069e3d3ca138ef490f708147148e231c1e0564476411380fa11dc21687530e8e155c8fc864b08761ffc01f86cd0c9a) (ReplayFast.packedGroup 6 0x186c3e4445b80e627cc01f87d113f101ce2ca80730cd905ce16e929f27ba4a9a039c03f0b2a01cc58b89d115d611143b280670dde26943f3944303ea0eac51d884707c2217497b8a1280e700fc2ca817309ae2a9c22d859500ea01cc03880771b2600fc21a84dd1351135e7ce860109ae1a2c54a83ad096a2b1c315895a8d17135c01f80670dde1a2c4dd843512e51a2e01f80670dde3e7430084450e1e0eb43458989096a4dbc4c8468b875a1d843f3944303ea10d4511884707c2217497b8a0689af00fc03386ed088a1d8426b89b714a60eb43f3944303ea286c42383e110ba4bdc345445b88b62992345c03f08b62812251d36103ea128a336c9ff12923e722f0c97312f2129c4cd45df80e200e401e80750d921c3c2ef45d38c62115a253c25f0cd910b68528413223d0b463b2926e807f38dc01f42b9842254ba01fc5f90b2a1a2c4ea8b0f0dfe17848328a650dc210b42e9876900e200e401f80750f5e1ecc379839d13520b4412c82b9226a3e9c78784a702b61dc44ff468b80ee01c4312d0650c173c5428045e1a0ca1654039807100ea01dc6c98f150a02165403a807300e201dc6c995e112b5177e16a829a8ba716545328431154d16562ca85f928761dc43e7858500ca0ef437589cb15ce27cc51b87e7133d1666371815a8b2b1f344e887cf1612019c37789a5056e0b343768a5f15d60f543dc803d007e05cc550843121b644b40fa89f912f6149c1f4458f878a3e7a2c2c76921a1158e3b487b08a8b14bc86f454384d251ba26ec6ef00cd136e386889489af1bb4377897e897f0b6c10744b58bb21d7c37290d510ad11be2649302886b10c42ee843488b71bb4033444d85f64aca225c769073a434221bc2df24e510d690b8ec7235510ce3ae9246885b17c43fe4419841a098220ac0431c35100e34a878887e7267c130899a86ef0bec29c4311879e4d82113d3b92355083e32092b4840b1b7c36c8ae683f342e4a77900483bf1bd414d41c7937243220d7c447243d05e636f86e7132d05d637391e680c30224069860b00c105ce2f987fc82b7190492288451535051e3b190ae82534ab41d29584823310c48d541138dd6179c03240f392a2181c4ab40c788de106205ecf8b0a7e15343ac408f8efa4c8202ec6e12731016600780591ce5016e36187c1015e017c21293e30f764f947b64059801e016c02e864d017a4b7c0cd8e95034e3adc35d874703521edc764805f084a049c51880c71c62023c02c87ab0c9219346f993b11c850166007805904ee046c26b855f10463b2a063c64d25be017c212812714621d540cd86cd034e0e6475b86bb0e8e06a43db864926fe025c0638e430232205c65a83a71be502f602d805d001e069c75880d71c62025c08c80bd27e64f4c6cb40bd8d761b3414c92f509d2037a02ec05b0072003c02c805d00be10943a9874701e606840d18e4f1d92156c076852f0222201c44480bd1d62035c7188049018e070c71f8ec11d964c0420a856d028d02f60078eb71c9e016c02f84250eaa19343a392df1d560cbc05e40f381e6016c01c800f00b2034402f84250ea61d543268107012e393c71880ed01ae3ac423e92df024e04a47558a311d5a044c0d68eb70602043c40781f88227034402d80390252003c727805f084a1d4c3a38ec90ab614bc54b813b252a3dba079c00f00b2017c7628e4f0a5a03b4088880700a209dc73f84b51d8102f61808ca1024e28c204bc0390c9a192c2c240518ea601442c5405b80b6036c069800f00be109436586bb0c92025c05e82770c7a18ec7398eb11d823b24765812726fe15b42548e430982355205ec7530c7638c4063858e812f016c06d800f01223ac202dc00f1c19014623893d4801f017402f80d901aa025c02d8e05024e4dfc7148e13018e388420a866b001e38240288e0b01e602f4226933927b102f60638e210ada15a4713863b1c45014602f80c71c4210542bf81c31c0e389c2b68e891201003e06c805b012e049c71480d51c0a4dfc70980c71c4219ac02880491efa003a028c05f0c9200f405e8ae0801f016c06c809701aa38149bf8e13024e38a40638e210cd6012402f87530d9a1d543248e0b001e00ec0ae80511c2e0e6440b83771c32071c9bd94070b0e21541258baf017b194c707405180b6036404b80d51c0a4dfc70981271c52031c710866b00be19241468e0f0ca601440e38bae80a31b0c36687550c9238641cd8817175e07243e4856318d1003e06c805b1c16025c06a8e0526fe384c0938e29018e3884335804901a2017c36186cd0eaa19240d7828d1c1e194c0078ae1062248d470c839b102e2ebc0e481390f921664677400f80b6036404b80d51c0a4dfc7098e0f03be017c0938e290ca6381c07780c71c4219ac20a805100ba00dc3248087001e1f645d78891104a0724225844d02e6180c713405b80b6025c048c12715e1016e06a80910226390402f8097024e392c32692df1c66194c01c80d10c9211f402d8e2d025238d43358ae3252a48fc71d833919dd016e23e80bd00be035404881131c82105404b81271c96193496f8e330ca600e402e80d10c92012c0b08085048a38d43358d8f00b6221c21984a10a0218ec7ce888f1c8e02bc304844c80b7017402d88cd0d1d02f604881130d861b2c273863b00720244326809725be0354719811302b6)) (q (ReplayFast.packedGroup 6 0x26c448e8a45134913ae018803709d62954372899b1596176c4d7499b9336471454c499b89d62954372899b006a00dc3af899d0f5a2474522866115bd26c64128ade933f1d7c2ec850729f222ac44c8031006e1b94966499b89d629543728031133e00dc4cd8acb135f122425889a9912e233c4d2cadf0f9700d401b875d0cc113ae3e584eb15e9267e4cd8acb0bb613a452a499d8f962bd42ee84eb14a9266e4ce899b133126763e58af5006e017c92983a3102d266e1ce89390752243c40b47cb8f963c545804997867215c24c8c77b088e1c0c301848b0a123ef42654011802238fa42ac01110a9262e008911491cf00444734989802254aa4c1c0112a4d09ee008827a831b00440c6497f8022467a4bdc01129fd123e008848e92f300448cd471180221c422f2c0110bc90bb600882ec92e70044a304969802255aa4b1c0112a09256e0088ee692930044a324941802251ca0c5c011031524de0089482922f0044a33490f802250da476c011253523960089282832b00440ca48cb80224a5245fc011285922de0089408912b00448e54891802246fa447c0111db522360088e1c9117004473d4887802222fa442c0111281220e008890e85a70044169487b802248d2436c01123d900b6008802c810b0044042480b829e202a420c211104520e6050849e906b1d4cadd805e9057004494b86c4904b1d747e5475180221d4417882ef04d21c42411d52f246e517a2efc229240209243c743b380220ecc94b82e30f421db42ef875890431c4c112481f8f2e468a3b9c2dd0ee5206e1d396088c4f1e4c31343878eee0e1a40cc6e12a3120563bb8ff2901f185c41548038f2e4b8a3ffc7612a691ff63af927083e70e940f947f38ec246723f8c3d316e91fb63b1918c8fb71b848ae43d787ae564232ac3a50ca91f5637094908e8b14f421f410f8292043a228c51b08a11cfe2f4959a86571db419546ed8eda4792362c76d239d1a3e3b694208d171db49b243298eda0ca22d0c5110b4119de0b181650f1d19be3cb93fe8cdb1e4ca8946558eca5602319c3bf273d18c63b693808a7b1d2429e462b8db6420a087c0ed021d0d3e1a7910280170524076856d00164fb22f0d4b707460ebc59145df802251441d9876d024206148de81ff05a5174e008876b0316063c0be92bd2be60b4a2e1c1b100d200641e280b88a33013c02585190b151686027804b0b42162a2cac85726ee3f62196c76d0659160e0af8583262239622a5c59124c914ee34b88e48a67004449b4215808a1f6c10a414181aa0502005c803111a3be400584488a4f1b5c36c8cf289bb093418e9393264d116e2a58479087a106c9b443f3960e1bcc4ce432f8a22293a173c66f059b1b1426542a78c122e7a102c76b0aad056e15382a5222104a67f68fe905463fc203bc76b122d01d66db87e718b501ce3b283a504b604a432a83f71d7d01c60af8e590eda0dca033c76d05ce0cba01fc53b0e6214ca01ec01123b100e60088038807700440748039a3a24a543c540178022012c76140158ebe176486a948080271ae4364829e802300444e1801100721bb400880390eba190426e89af007626cc01e844500ce3e741f386ef0c6218ac4b989bd0e7e2702008c15b0026116c008401380221c64166803d007601cc00a80750a4e11147ce920f12f20f9c318863307e6262c3f28982802301cc29380390fa200f401d801107ce0b344cf85950f8500460ad803d1e3601c401c8205059a1e4c0098011002a005c12f83a3079a00fc15f8a0d10da2bdc2e188b080e3005400b8077282a174c8d4403f80720e8c038807505aa01cc01f85e08b2b177c01e42cd807a00ec01c8073075e0adc3e8815b059a149c50684a715ee4a043f691a8859b01cc293803d00760b34af083e6859b111401e415b80721f4401e803b00e628dc7ce85270fda111201ec59513aa056c4d482b70079056e039803d056a00fe1df94c4807b01cc29380390076165452083a313aa005403a920f142e129c3e88b0304c22c3a01dc97b00e500e6039876d007600f43a2803f14760b3401c803d02b60e741d0812b1349056e336803f147613745098075002a483c4e884a715fa09840ad8b088cdb00fc4e882bf056e2c2422d89a489bb149c03942cd859a00fc0ad8b0908b71bbc03341799da63c9a033c03f00cd056e01f89d1057e1c64038807505aa00fc03985270b2a2c5c5758719002a01d403b815b0d421c4c8a3803f0b2a2c5c78a803f0b2a2c5c00b807729da115a0adc03f142601d400a920f13a2165458b94d115fa1a1c10890fe80e700fc00a801700ea01dc039845b09ba19b4345868f0d0a056c4e88b0914be1f5457589a50d0e1f9c57e8a3b2a76534422b920f0cee25a20adc0730d16056c3e88a5a82b701cc3ea815b0fa2267a0adc0730dda1e4c3ea817908b60ec43e8825900e619b400884dd08b6004c00a801710da2b9c3858a2502b6122c567953d12c51a3e039868b08b61a3c3f88a5b0faa267c3678ae68fe31a3c345845b007e1f4452f87d5134a1b3c57547d580e201d403982d5007200f437a829b0bee56523dbc6b90f851dce3b083a72b411bb63e889ca8d1f01cc4e5803f0fa22742345c07100ee01cc26e84a10a01177e35c85de8cdb165401f8b1700e61f4458744dd8b2a01cc78a8b0f007e1f4458b44d78e2e) (q (ReplayFast.packedGroup 6 0x1f24425821388962ab2000c3ad000201544ce9221042519ce3af83ad0e82246c3d686e50f9a1f4490b82d905ba0b6c38b86730f911d0601a80330e81112e3e887cd0895212e1d6875f0e7e0624a7e8a6d095a2924a6087cd157d1f265158a270bd2168c9c3885928a60c9238bc3ad0ebe1e4c3218035006e00cc3bd8505100a1d0c45388a910fe246c16c92170f5a1f443e686e50ce628ac51a8d25147d19ce3388a09159a15ac56c46718bfe0624ab094c1134d13362668a8f0bba293432fc7d109ee2b32266c65f0f9a1f44266465f8f9a536c4b68d250fa2258232eca3f1a4a1f4451a44cd8bfe177426645ff94c6349452c45fb9266243c4ed44eb951e1f443e684cd953a349455244ad8dca26bc8da87ac88931b944d78897119e1f2c54940038006015c33886730e061122225cacd2b8e2b621f9c85920e62afa1e2c6df133620921dbc3e30e1e187c3e44325806e26e48b243098e2e46ccb0194f684fb0c0c184827d076e4194018803505e61bcc37583f312fa26543ed898f2b260c921dbc27d076e46ec4c343b7a0ca1cd490d86f307e626544be83c511b6226c25689811e2a0c963e789a684fb112c71b8325076e1ba42668769006200d413e8a9d15ca3e3c27588dd109a0a0412d83bd146913ae01a80372342197213ec031006a0b0413e88471096233c44d83c5095a29d478a85fa876f4194018803514b2112c160827d108e294446783c4864b38dc2669065076e2964160844b20ca00c401a803704fa211c467832514a10ede0188035006e1ba427585d7259a225c44e88a9109a26943b38585073a09f414082c104b628d41db89f089d716140188035073a13ac2ff926b11ba213413e82c1159a24ec4bc8a348bff17e40328ac515ca57942fd44eb873a1ba4018803504b60a0442388451096233c8e1889b24d6131c5628ae51416179c256928b09d514de1e991c0899b16a42d184cd151614dc71b8a9c8a6f2a4c1e288d30f9e2344552914f1e2a29aa266c5a30b22419401a8037006613343b186e30cc2236c44d88ad0a6e00fc28185050a0e17545248aad0a8246cc55a84ad14d913362d18591156238dc57284cd0bf71f3c57744cdab263c54562899114e90c2618485ff160e13344d18ae90b522a7c01a80370ec61b8c33090ad0bf5133618185a315721dec2d7893d0dde13c4540845d088e197c4e784ff110a0b2439584f70e1e18ec52e8b15090a18241ea84cd227a0a94411465f927a1a7c44145ff860616a454f80370cbe17ec4558a450bfd197e54f876315d117fe1928ae888eb1a1493643fb87f623fa184c47506110f1636b83c4864b1d8c19244759e2a2c543e784f1160d0c261818a8108ea17fc32f8ab9133228449368a9f1352217c184933313ed26a63bd89a893630f4ca2f49a9a4ee489c10889ce861300d4019836105b61d9c1844999860617fc23a893d15d21a1c58389678f1e0db41b588ec8cbf11d41818a810cbe2c1cae3926d0f1e1e4458a8ae9153e0d7c3a4875b0eda1dd44fb89991422271c4b34999806a00cc1e982db0612217c42d8a45124649acad98a5d10b22b4a32fc3030d0e2ba2256c031006e121436d84ac8bff11d4540830315d2197c46988d1121a2ae43c8874912ce271c2ff8a108cbf00d401b865f0eb61e2223ac96715d21a1454083031352234c468890d157218642ff8a11027a266423a938e93531a1401a80370cba1b5c3708b0709ee29724ccc619027a25d249cd203291522be1af878e90830f7442046f1806200dc24485db096117fe42489ce8bf700dc01985910b4614dc2828ab88bdf17644d244eb93d229d416e94e129ed0f1601a80370d0e1972181c3c5127217ec56584eb15f625e440b85ef0de227b41cf83030bfe55f44cc46f189d62bec2fd8acb0bde0f14abc430389d62bec2fd8acb15be24e44bc8817006a00dc01982dd073e0c0c42f8a45235626dc4cc86d727be2bd22ffc4eb15f60d7c3b485410f162bd43428adf189e27122fdc4eb15f617ec2ff8a990bae419452a45ff8bf617542758afb264a0f162758afb078a0f0c4f643c5878a1d9456f43c5873a13ac57d803500660f1418582dd077a205a1e2c85f148a2b7c2758afb006e46ac1e289988bf713ac57d8035006e00cc4d88817135227b416e89b314aa2b7c3b285ff153217f42fd8999073a560c8d545ff935227b456f876509d62bec4d98a550bfe1bc44d8881705ba00d4019850729f222bc431830b073a1ed24dcc031006e00cc7df81a7205926ce4d489ed006200dc24489b30962225c4678adf136f00d401b87650cc126ce3708ade936326a42758afb136217f413483bd006200dc01989b314aa02dc2ff8f831f7e507c97d49b389d62bec4d885fd153200c401a87db15bd26c62758afb077a00dc4cc89a913da26c454c85070ece53e44558a4523562b7a4d8c4eb15f600c401b928d0bf61b5452a8adf091212c49b891aa935313ac57d920514aa00c401a95cd15be1f6c54c49a58a0e53e2111c30b04460a023a0c8a910ba53e43a0830a933b0e8c01a80330ec24a7c16e957e93373b1c3e544eb89d61f4457a44eb89d629e449c899d13360e743d589a9135e269452a49af806200dca5849a9933a26a24d2c3ad075e0e8c4f68999091e205a4cdc99d13361f34580870f26de2b2c2ed84f714a9267636f8ade9337) (ReplayFast.packedGroup 6 0x944196443b88ee1362193c0d901aa3de205ad01d1efe3f342379018811b02341df812103720efc090876d016e02d421d8787090216b419391e9049e1d5c042855b003e4d9a21dc12123f2155428a9366852f1f4429e408d8e320b3c090843b06d20dc43c391f90a2e155423d935d2b9a095404682f50a4a0a5c26c83b5036215648eb83e703320c7c06887d1297a405c08a908e8ab31f443a2803d0a7b1f3c58d408d8be614f421d808d0f0e04842aa85592b9a1c643e88ef28ab30efc0dc80b70e89136607384d88a7b023421d87872bd510ee2d4843a89771024730443b8eda1e32216c151127910560208fd2811b16a404640db81ae036c7ba408d811a13b427485f3024247e42aa85150875023604685f30b52105208ac151240e045220ac12123f20b1629e8554811b16a404642c39c22115c20f855a811b10b4adc84f909ea17cc090808d036212ec250876d126a0c6417a85250ab224cc162871d058641f482090c1218a08dc20a42c382a2045416082c3101a1fe493c8fc51f863e3420ac465082924ce38e89329017010c4054933a00e3fec8198f852062404406e893b008600c42328569046e4ea225dc15f126502362f981210976023249ac5f3126924f60aa8149207924ee0a581591ff108f67f280d70479136618f84d8926b16a414b4933802e0d944984297824206e48fc85550a2a0a5a080c047020124c607e8142885b1c7415a840f085908f68038415208108ce119823d047e08c4883423d846643d411a911e846708cc120823d21fd23361a6958e897b12f405c4007854a001a005c4c9001522ee2088413202522ce04580891fad05ce3b38172916314bc20a489d8a12438c806489185822f0a18ac76d062921560248854911303a4394847f0a01218e07693d88ab3115c70885150ab121862b480ed2835195e0fa8a9b0cae49aa425c5e72195210e3028856905757ec42f481d85ba0b7c63d48058bd6487435f93f681c303840424801809a0924042408f85b6023a251c2dd074a128a37cc6ff0dfa1be462647cb89e613b404247c98d7e1ae4024804f09cd16063b187671971089e1d2822685a30b442c091aa84f309e432986968e870c045e94075994e300403a8d1a867f1de419f47418d0a22ba113c2dd1d7e4d84342887510e61e3c522885d06be089a079c0f31cc51ce606581d0807f10c446d88ad007d1bc62f986f08e674b247a0865e8e63207c46147178be2471a34bc69718261f343e78c111c6e303a378c5a924da13fc8fc88e706e24052355c76d06d21e2a34bc6ab0d2d1abe1f087c48d2f46a46068f9d181e2f1437886970d5e2f9234bc2bf094e1a5a388c2dd073e0dfa24dc49b13051bc63578be507460e7c608877117991abe7dd8b2c8d57187c596469797ba34e459646938eb2154c212805e8b5716ac8fc46738e662312338c07906e5197e1708369065901ce16e80728cbb05ac2fc85fa8bff483c123906e8bf71ecc3da874b25a917be30789488ba70f7c2e945ab876a22422c3c2dd041d106e20d843c81f74fdc2e880fb024504ae128824d025515be0a7881c839b0e649a1875505e21c4205fc6af0d5655ea006c5952576442a004c2e10651001e118800d100202fc0038009039913ae1ed92d8899b1db43c544ad8ed21a54477950b205e1e2423e81670075112e34c85aa8893136c34a84430f1216442b7443f8e02581217cc64106020be4a49866087e7031c21f942f0b0d0c9690d86b90f810c0e121950084fb025405c4055843e1a5c52340358f2e56c2000c27d00020c0c01a87cd00aa13dc53195e1129900d63e8803500662b9436f875d0f96236c46e88ad10c617bc54e8d37064a0d7c4f883ad06190c962d4926d1a6e4a2c109d33521f5015632187d10dca1bc444b88cf0f96224c92b899f0bb601541d68a932b82403483d86010c0a084a02ac6e50de2225c46787cb113224744499257133e12242ed87ad0e621d843e685b70c02084c806844915de01547ce95211391084e5778f151f3a29ea02ac03700be2bbc7ce8ab513e228d428886c480a7039c2804001800209f402a805280af09341b94055a392184428994e90f9a25b2029c5f30b52014c102811f00aa1f445664055926a13fc473926c80a724d42f9876b0f260c0c32180350a061444556877b00aa27943b083ad0e862824029811f0fa22b3443888ec80a716a402940558be616a409080538aaa197c3a240038c224722000c27d09d60c0c13e84cd0002000c1ce83af0746014c2fd87cd0cba243caaf893080a71d7c49a8a2b13ca263c2478a4d0dca014c3e68ad880a700dc02f80331e2a29c436289af0a0645b2001c75f060600dc019800300a6246c48a88a9238600fca7c88050b22140c3e487cd00aa27949458a09116226fa02ac5e921d60fcc1928f81270e29242568a6c80a71d7c41287ad0fa21f343728ac50bfe536c4ac40038ebe1e4c32180370066000c3bd8505100a229c454887f12360b6441290d30f5a1f443e686e50ce22b12001c75f0006246c45494f90a06014c49a89e5076a20aa029d4fd289a2782001c75f0f5a1f443e686e504260624a7e85ff29822afa000c75f00a6015c02a8035006e00cc1d6874110e6246c41287ad0fa21aa4339830b10be218493b88ad007e53e4402859b0e7222ec4598843119a222434980030002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc2c88089082a076c41388291cfe4a4c4048413016a0c9c087812d1fa1053620d831480c31e740b08060820316a400583bf07861b6438c863b059e0ed41ce82f51f9246a437c84730f8a0f242c8814d0f0e0da490083e7285e23a40b581a501b605fc56a822908261f444b0896d145a097ca788875242a235c475922b0e3e0404189866b11ea40642b890488453034c11e414d8b52002c1df83c30db21c6431d82cf076a0e743b682f50f821b0c8d48fc908e61f141e4879d0b221e2c342848105da3d54474816b034a036c0bf850100f608a420a814d235a1d6420882d90fa23bcc4b683830a7d053606984130299105638c82cf12b2265a176c3bf134e1f12030d34926b1002e005871900c20b3ca5080610b521c6431d8fc90f8202b423c800b259e419416782b50f8a0bb48d486f9079216441ce83b90bee03a40d882d50ab215340b582510e9640a41ac87d112f225844b68f0b25a221d490a88d72456085c38f86d70a4e204c6f9421784be28b438d93e702021a1c1088cf2820336642458de681b70704870400b8c761f040058061262e02b2005c63b1f921f0403080ad0d721f1400585f700ca42a41f181c1138102b631e89be801718ec3e086b900c212dc3e286c70b5206c41c5800b104252fa005c63b0f821b2435c8061096e01943e2859123523f242d482ed03620e2c1e3829b04e613e400085b108f2034c250847329b6085c044948f003a00ac04293d1045a002c0ed8829105a4a4c05684110201034e06d80d28017256484d800b08ce424a176c16126b200a4a47417389120052030c63b00c23f2438c913080c318ec47487c10d7201843c0817305da06943d842ed82e6018431d88e90f821b2435c81a5053a0bb43c38477040d0bb63e086c90d721f140d2829d0f0e1c641f182071de62f2c7304207937639820b9c1b90c761f0435c80650f8a23a41c583c70d920a6c8d4806109021c649af414d811205340ed88271cfe05cc20888bb133a081c8224173a03644ec8a1904d0ada24020a6d097212205347fe406191d218ec3e086b9139e18f431d87c511d206f42d487c10d921ae47e4871903720e2c1e3829b03de16bc280807b03ca01841f3931506b20d7c17687d116b22dcc0b98b4285db1f445cd423da16a002c8f7871d047a42ec864852f200d002e84c90931fb63ff4005903880c318ec3e288e9037a46a47e484730e3216bc28080e3082a1f0436486b903720e2c1e3829b00f6079406880010b6209cc2d48217011208cca1782ed00c24a8c209893280c308cc030908900620a947f242ed882a1c7443192a30061061e0c381890b96147c17648e98c7a06c210bc7c10d921ae47aa8fbb11d2085a4acc7d1057e25b22a6c5b10b5e26e229fcbe1178e48bc60a431da24e437c13c913486271a5c3438c1482570c749cb40138a7e15343ce878b033a004c3e1812b27e62652095c12b0a7e15340b2875912b20c4c1b9401382561b0c0098759063a4c52176c2ed07cd22c64588e7287071bfc12c871f11fa23ec8d7874f07060ab4564881693a3171ca3a4523a8b6148a4e7c7690f6206943d749cb887a26a4014948a93931f444b549c58b521e1409793691272148c1b7801f1109270e5ac8b1f07522d1a4cbd039211641fc4cb8ffc81b7037406d49c1836606c405b83c6937f1ae4adf49bd8816449a4ddc40b080a422a4dcc03900da0b524dbc7bf0da526ce0728038935f09d49e149a98eda0c6c3c5499da26e1e1c88c48f3a1fa3e5486f430f8eb21e2c18788f285db221c176878b10020d620adc69b010904a60ad8129133a44ba0dfc3ff0822445a0a6c52f037d001e0a68006837b06f426f4093812602e24d3c3b507ce197c17095888e671ccc1e349a3808641724cfc6bb0d9613024cec2a921f921ee3aa875310f5266e07a95a286730e8c63e40078672001a20ac0430829106e23c841a9043517449e41e583ca20824ccc24b01c1056e0ad8128932b1aec366829e931f1aec366829c8cf30e8caf441498d7255ba044c089029101867cd80611fc911ce239845c8b5b1e74a68953b0b5a19e24c3c25b27cd260e32086431be91fc63f88b5d079e2d9a18fd42b063e0662144cbcb073e34c41448bea93032c8c1d38b3092fb13249a3497183620a440d946d98db21b744b84979993632ec6588991195525b66288c5f18e226446324961902e348468789911a5124d601189348e8b3cd498a8744868f0d1c7928758882b011c20a414982923fd40a68ffe92b3153429f8344929b127c49ec02529750e3e1c787588b2f28c49ed8696806300c484542398b2e08e412090f2906b1d1c41a4935804e066243dc10710f506fe845903920fe06fc7fe4477857e2c72022c043008902260a8847680633e4484890392136425c28a8fdb0062053423580889267218c89b8463227d218e235846722651fe604f802c8e8b19343ac455b8ab62d4a2d6c41d08ad022676680890fee50ca022c047008a410a2cbd0e50476455a28ac0430a29156e1d68bb28ab301341228084808301047ea453d85220b3a190c5670641145e32985968a2b01047e7408d8be602320a4c15302a2052481d40e18092038226cc31f017104067d981011f610c9e7c48fad1f5215b443140d3864e3f6c0698f9088f71c64167447782ae052c7fb408d8b520234999446f8496) (ReplayFast.packedGroup 6 0x170229fc0cb0a7d22ee0ea833103a122562078a1e85df1b440f6426d84da0bbc0f64863805650fa003c0d7000d20b6361827709cd087e10f930e90531d243c542ed847a10b4801413b8ed64af4174813a82af055c59c83cb166d04ee44a839a822f04ec08b83d105da201a082c10513a11a4e3a387550ea61a4a101c24d0405209e2b1808d17760e8c5b845638ac60e8c1d68b4687630ec44e141498eae0522410c78d0e960d62409c7830eb120260fd81ec876326041d283b116e51fe681190210a5214ac80f4781a10e42f23a8c76d26c5024e07380928e3b1d7c3ae876119411c6e0fe8328863b1b9c18e449b86521d5c24d85d08bf705f42fd46f9a07e42fc2b490c28db31f3c6d146c785ba0e7ca9f45878f32161a068c2e106d20342347c3cf16e119ae091888c8ae32ffc1d08d188ac72dcc1cf8b5888370dc420d454d91ce1e222a3c69f06de1e3a29fc3e9039d14f6133802c8a6f039c13e452789162304ad944e38dde492a266cc77254234fa25ec05f084a02dc4cf44bb81ce12f207ec935127a03f43fc423988ce11ac8c2423384724e8411944b780be11ac2318f68895b00bc8594221844200b2251c7cd1735128616482cb010912664f5911d0822426224ac3cf07aa2ce2248c7790a6d123e37481a88903350c2188d8488f30f2c676445b879a5712228c8250dbe200c48e441b86de021220ac6e50ee50f0e25a8b7716fe0e0e36f87fc864f46c4275431d8dbe1a5a18bc6e309450c565e48696862734ec1ec8cfa861f3f3c152903685db4abc27142e79e820efc90542a7aad225a214ec2bf094d0a463aa875084f30efc2474031a40200c2122c24505a9094e37584ac8487181c153423d82a224ea114c5a3270d079612181e4842f125422842078dc2415a0edc52b2bdd00ee23e803a83831c0c17341bd8ec228720d4c3d12be1055e1e883cd16b9052610d8358825f011c4d1412d9f0e09d481a40d581aa03747f6410f87aa0f3c618406182ae052c82740319f2a08ac1728328801718ec7e4800a804b038c882401388fa0182005c63b0e32002c009946b004a00c40cd810e806318ec0098025001651ac38c80310f821b0c3ce81ab0a8e1b2435c82cf053e04b40979326825b1f0412581e5265206ac0cf86c9235204b47ee878a80631c6431d800b004a1f0489889bf09f20b54347854c804b002c01281a90f3a002c31d87c10d8600940d386c70336039c2e789c501b50096009863b0f821b2435c800b004a06ac14e800b0c761f04361879d0a8e06ac0cf946b0d9200c43c38781127243b4ae982e101a3562494240318f821ae42b186c30f3a1b2423b803121da1aacae940319272522c3a5800507321782012c00b0c761f04361879d004a03dc0ce8031137e116c06d40318016009431d91a9002616a438c847d0a023ee407b816502461db43e086c90d72067414e80650f8a1e2c355942f264e0f9c0c48477107a081a012c00b002651ac31d87c10d861b1c0b2879d0b9e16a40da8025137e11f427c89c513961e044008939062e0ed41ac95d2804b18ec8d48719004a12040e040258c761f04361800b0f3a16a40da86c70b9e1ae4032801328d61b248d48719135224e4a4585af0f0a009c2208501215201ec0688f35044a0a6c1198477006220f4208911a802718ec3e086c90d72002c0b287191eaa266c01282cf2652004c0cf81ab03520a7c4cc81d080270b3c3e086c9002614f49d388f12261004e009825301d20b52009c2cf0f821b2435c8165029203dc0ce801302460a7c99384cc82933d544cd81bc804b18f4005863b1eaa266c01280df03360742012c63b0f821ae40058f5513361b1c38c81490f0e00940ce80da83833ee4280402588fa00920a4c63b0f821e74361800b0e323d544cd81bd033a05243e281c101ee1ae403291a908e605942c885a9024605fc3b6878b08b64c9c0ed8959040f451418e8faa83b725640ed840b1f4a3fac890912312fa44a20edcf9120e242448468279213506f623e87c10d8e1ae4012c1d101c61ce428085a9004a52fa005c63d0015061e687839f1935040620891488017040400581610c761e743e287c126b206f435c86c3269201943b68187241a1abc4e041879f7627020a6d2f5093202e2087c5b101ca0b3c16a829104a20532005c7190c763f2400580e708fa16c4280863d021e16448328fc92352085c0ed91a91392081c3e086c70f8a40a40c342178922076c103c7d117462ee44c88baa83b71f445c7414d8f8216bc2a686c90ab204b63a583590732574a087c10100161c64a8a863b00163f2406f81d1021e1e1c0d080da821f0404005863b1f92419407380df03a205ac3e283e31eaa46a42c880b72a7a068406d812d06de22140878628825b48049cb812d0fa225e2096c6f912b21f44144912b12da2584785821721ed043e3e88a8513a6285455e87e515fd040600580e70c761c647e485af0a01036e25d8206816b0e2c0d840ad8be606c2030c0e30a01002e005863d0371002e31d87c50f821b0c005876d00c216a43ce8101015a02d40a6865e816b18ec3e287c10d86002c3b68061020213e42d883b50b5202b423c879d07ce036c3c588010169036e3b6878706de106c18740b58c761f143e086c300161db403081012a7a1c647e483bf059e17dc0d880db01a6419425082f52352)) (q (ReplayFast.packedGroup 6 0x41c43d809703a2250c0798947056e3c8a118c11b0022072c3a3878b029e1aec361872b022a18ec3e080af00ca16a402f84250d9a08c414d859708261f343e78e570a5e36fa118c11b0c9200442d181cb0e8e1e2c2d7814f0d761b0c395863b0f8202bc02f86cb01ce014c416814d0092025c1dc888701d60fa44cb8eb91cba003c99d41cb80221e1c9da41ad8c12181453941a58f9a27120a7cec908263c7a08dc63d0021045e9bf87fa822b1d4c3a68747049a0c643a240918c9a4be2028c1cb25d100463a3878d012200440d686cd0d7606749f9819b00be1094365819f098215fc06986490c9a058c513836927461d3434988b700a209dc234814f0f6a4fc41b787550e8e1e24759863f21f623b402d87eb022a20f430f8393046104560c486110c260fa43f88f4f1d0615a47a640118d9a1d1c3c481270d76045400881b9143e0a6c12a8eb30c9243ec27f801700b213c408d8469015618fc5198a1b0ea6017c2128945035a06941e3837106d2106c4008117063e187c118c1c5117202bc11889971e1106961c58a1c822b1d1c3c482551d66192487d84ff002e014402c81270d7613c408d84f7035a004431f8a330ea6017c21289450d9a024c0d0829927a6503417a841b00b6045c08a861f107a1faa08ac05f084a1d540578f452586265c9f18e5d022a3ae208bca3300be10940c486110c260fa405787f127c62862008c75300be10944a281ad0c921d1c31c85f70bf217a40d181a50f123acc093825521f613c427f811b1e0a005c230801100b7017c5258a8d08622aca008c7470f1219344c795f50d861f0405786bb13164d5c008828907d6433470b8e5b1d0238f402d811709dd06b63a3878d035a058c3a686490e8e1e24759825521f613c427f88ed0236005c2b887e90c721a4c0da831b2b311fa602487e908c207444aa45718e8e1e2412a812727e6058c36686bb034e0a642b843b1890a07020d6c7470f1a1b0c36683b106d206b40d890ed0c721f0450b41ad87620dbc1b881ad03660efc2b8c0e70c921d1c3c48eb321f613dc26c41ad8d9a43b436187550c7206b43e08a2523c10ec650d875300be00dc3aa86bb0c9219343a393bb076206c431c85f90f123acc093825521f613c427f811b1e0a005c0558059020e11842b8804926ae4e8c45a95171d8a104c78c4571911622ec4aa43b181ce4eec3a9805f084a251436687550d7619243a387891d66049c12a90fb002e13c427b81070236025c0558ac108d215c431c81ad03a20e645118299076115c64f98f2f107a073c2b888b506964772234c46900bd289e07b874d0246067c349457180b2053c45c44ef80be10947a993e31725101e1f791d285131d548f086cd0d760a645e58bd10ae20a2420384ee944b503450b4a2380be3d0c72d93e91d3922d602f823125fe3c620a7c8b5029d22e602f80372546499c7628ec911724d5250fc64d27a60efcafa4a17942e02ba50ec3b5131601b4035837287171d544c5838b10dd286e7339404942f0fa44cb8a1694331f3455144ef80be10942774a1780be3d3c72e93e91d3d08de02f84250c923b2475b8e4314621eac6f9414f9d8a053c7394231846e08c4768428f851e4e0a087c10f18920f34685447788ee5422509cb632b9e2dc2508c6c103d208aa506c79f23d526de3d08391136d282e84e8a0a88d3118c2348f6294171dbc8a54a0994fe55b2503d47d0106444a1c9cee5072528163e68dae93ff200c43a453ba02a162a115d20f0a7608aa1c6c26112e90bb63d0838c847b08f417649f988da11ac85b49f78e921622003d12f1fe2453482a8007222127ce02f8e691d4a4fa47b54135827a04d41b9442da18615bc81f42ed885a0bb40a78ff48d3319f40adc69902b5265e1e7899693e3495c806467180f619c22b0c5612a3d27b63428f291bd127ae16d83610bc90de63b3850506f106be3bd81ae8aeb1d5c28184470ef649fc916857493971b744e542538e1a094a398c731201d273e3b591a088e711cc4e749e99fde41448a49127000e44324f2cc671bd2084467649e18f9e301a4edc9db0c0e18146c049db9b1218246e248c18a1223024ebc3ff213127569d7878893a3319c1e88cec8b27190c16d821106c20f442c944bf8efe12fa110d529261e114c11049cfa50e117a4e5c2592b1927163e78d7093870f44382923c938320946b441938c26064a4dfc7cf1a0d26ee38483d521b926e63e78d26934f318c6e28de50fca33a24b6c96d1b450d9e94591ff0b220d9a47ac777079e517c47a89268cdf534c397866e832319040c849a38eee181486e499d8f9e36fa498cc770f9e31ca0ebc1d71262075234dc76d1339087634d821d261d087e34d821e92b325646f7499d88361e324ccc15f2695265e1ea8c24932b0f4c66344cf89e6221a154c2a9099d26463cc82dd0ece4bba33bc0550d2a23b4441836d026619dc0b449818eda11224bec2111ca125e63f28c5492db337c62b87e51b7125a62ea863e92c3470c1e695232a4125663e78dea927714142c349338c82114243cc87920192406ac584c68aeb15d4a9745e58efe08441e892292a5d076624592252019062e1ef82e9031621bc09d4193832607642f248f58a0a235a475c44703811d063a0949a91d30f5c20784a69183122c46048d78ece1b1a1edc77f05be4aca193c3db064e) (ReplayFast.packedGroup 6 0x12446cd861d18e61c244d18dd718e6380c67d83d302fa256c65f80630ece023c6fe4135827e05f40de85f90be617dc09a8a7d0a92493c12b8269073a3bcc3e78dc31aea330c60d86571bf504d62ea85f90bee17cc09f81bd0bd22a0c3e78dc31aea076c6ed861918ee0afca468d750db612242838cff02fa256c66186cd0ece0b6c1b0808f24ae380442b949500c6367c89895cb026a1cdcab8825918360ee496180db0e96275209ac8650e9e21fc1a086b31d5e3c5c19086b680c7018c22a821d0269076ea468cff03b6367c279856709a21d9c66141db83b640322b3c77f18ee0afc244850709e613449988cc305b61b3492b886510fe215c96285671e2d1b3636d8893095610c46fd41db918a226436541bd8bd206f43e887cd1bd906f62f985f70baa06f40ed87d10f9a34f46e08d730ebe1b941d187ad122a470c63a929f251633020edc1bd027e17cc2fb817d14fa1524927825704d20e743e887cd1b8235cc660947b1832195c6fc41bd8be617dc2ea87d1037a1f340ed462d89da1a6a0edcd3d1b8235cc1d1875f0dca1eb448e88990d9a4b820dec7d1027e17cc2fb85d50f9a06f209ad3cd026a3cf20decd730dca12246e0875f0a0e33f43168cc1075a0d8416d81bd0f5a247448d88991152076c29886cd886237e2316c17d0f421db41da945112b60b3c60c947b1bb2036c1d79125248e159c1b884ef208d134627682e3076a106c8fb83290f1e047412787ca827f17a42fc813f175604fc3e885e9175104fe366862d0bf204fc5a18f15171e49845b985f70baa4a2c2688b59174621e494f413f8bee17e42ea872b027e2e8c5c18f15171e180c80788c5113220645d9472b8be617e45cd462d8d9a17dc39586170c5a46a4ae584d10a391cae3e885f30bee1caa3a0c3a3075a320a395cb9917021d7c78a8b8d174257a430183ad16ae1db40068bb089a3185c3e086c90d7246a4b06879d101e0d343c78f3d1f72134228ec51d08e23c047f38974827f3c5430b91a9101e572c09f851d00523c02047c2db0e82023a369c5951bf51b362fc81ca8d9720646fd46c588622ed2361c70121b91aee28491c08d5b1d9c1e982db0143141c05090dc8d270afc448468b8746543204cc0992631193663282bf1bd50fee1fd8fd88c971dec475464984862e2a0b4c35902d22002318c607171d003e0078a0c8b2f003c4db4583801e4cfa176c00f05d915fe00789988277003c09d457d801e204a2bcc00f288114de007853689c7003c2714577801e1d4207ec00f01f912ee00784ba8ae3003ca2244ef801e4d2a13ec00f04f91366007893880e3003c03840bd801e02f2268c00f09a113560078b6e813f003c04f409b801e026a25ec00f0d8912de0078576812b003c04a44a3801e1352150c00f05410d16007834488d3003c9b44465801e15e2230c00f269110be00786308753003c3454393801e4af21c7c00f24050e2e00791f086c7003c3694347801e1d6219fc6e70dca2fda18dcb4f16aa2d1415c8b3486332e6caa58b8e846321241088685115e0cfa0e5c1cb0f9e08c217cc00f135a160c063858a854f003c3ce838e81571bbc13480aa85232e8c3028baa851b0b841ac42899b763f646f941cd839a2efa13dcdb7180252d462d42778ec257a211bc3cf16d908c65dd822b8f9a2ef2103c74b0f1907365c78ba316862d944208bb882eb2e140ba8b9c83972efc3e88bbc837f2f243e88df882f31f344ce4175976a2f245df415189462e720a7c00f0f06160a093c1a52729046e904822a822f1d5c153411589c22842079c413037d03363778290817f1d8c10340b3848e0d1a057c76505f102ae3d081cc81431ab405f409788ca202a048c0a1129901f6301889c80bf1194430405b81d211f44654053875205d2008c5a92915003e0298747001e049c3c5400f80221e1c02d93f302ce03343a3805304a203a413d800f02361aec3d8823710aa1b0c36587530b4618ec2e587c1105a02bc3e6840b25223d1a02dc00f00a61d54326805b23c24b7c08d81b880b7003c35d874700221ec402982510f0e059c9fc811b01d209ec05584b708fa033400b842f016608da02cc0e509b1014e007836300a6016c02c84bd01210166008805b019a1e1c00786bb0f6a1b0c324864b0b4618ec640805880b717dc029c0530e8e072c3c593f30d761b0c008800f0f62192432585a3190218f431d80cd00b31f0411b80af0d761b0c39587470f6201f2029c11b00221d1c0e5878b02ce1aec361872b08fa003c36586cd0b4618ec0d981b90126014c14c882d049a2152007c01100b2059400787470b52049c01d89a92b310166007811b00be10943a38059133e049c3c584f711bd016608d88350c92192c00885a31902003c08b828d00be1d1c2d885af012e12dc3c580e9007618ec0668251002e016c21780590afa02cc4588e4e8167016402f8037254605440a58e4c812f049c007c11b0022017c21286c30d9a1aec3a3800f0c7601943e080af03961cac3c581a727e60a6c2cb807d80be10943e684130f9e05e46fb400f802216a408d864b0b46017c21286cb0ea61aec3a3863b0b96072c3c58115019a053c11884e9297e12f405981a10d761b0c39587c1015e0044324864b1902017c212864d012e012c01680eb001e28c472187cf1be1003e02f800f267601f204bc7530eaa))) (q (q (ReplayFast.packedGroup 6 0x339c0ed8cf8845f332c94f8c2c811f08bc2838779005e04fc2f485f70bf21754278808f02fa08c4a99895b079256b494891c121ba351a118c5d50bf217dc2f4813f005e08bc2788a830a0e1de41e991c11936351c3b395ad0a0e1de48e090dd18a24a442c98d9903b7100c34a82610b4a512c3c7408f8a0e1de495481db2382351c118808f193508c628387790ece1ab436386012522219c96282b109fa0494106838c845f00bc09f85e90bee17e42ea8d61150613c46c5848504f608bc658876d28aa100c6048c65091e379a117cd6104f613c43b38d8b090a1c1c3bc8a8318ca08c4ae192911bc21b84218822f03221a1412c87912bda3022118c2db07a61de4495892924ee21a41588231041a09846f3427b950634a42788d8b0e0e3784370819104be3192038c02f0bd217e45d5402f827e17cc2ea84f1005e01c43e6827b1a3635f41d18cc50e7a316c2288db684f71f34017827b199a0ab661783cb187d09ee2fb813f005e1f3403884f10baa13fc27e827b0d3641aa13dc27b1a1635246248d690e7a114213dc6e5249a247444c92e1086234cc6368d950e7a200a038c5f7005e17a42f985d500e104f637286df1ab904561e7899480e31f344e88070811f13fc27e869a805f04fc01784f10bd205f404781151f421bbc1dc945721e21d2c16c820708060d7c9a692fd0662037c0e886190f9a33b46c68c671bd217946e44115811e04fc27885e90bf22a0c2f985f70baa1f341908d631b62302c6c683af21a6121448e921519da274463381a90e16129420c8de8811f04fc017817d09e217a42fc8a830be617dc09e8fa10dde0ee4a2b90f107921d2c16c820708061e241af934d0d0a4bf438e833101be074430087cd04f6141c08a808e84f7338c62d922f1b7904f63e6813f005e13c42f485f9150617cc2fb85d5027a18e427f84fd0ebe0cfc0be84fb055a09ec1e481d5263209bc04e839b0b0606f2156c33f17ee35a46a48c49075e122ca5a905284f7122413d83af249a247444c921525c210c46368d95056e09643858eed055a0834130898284f71d7c283869717f610c440c88971132233c454891d0d3649ac29c87432499079e1d787fc827b13c46008d531afa0ebc2448db72bf209ec48e40719ac636c46768d2b027a319a017c02f027e17a42f985f70bf218e43e683f109e213f403887f109fe12b473189750d3614740af878f0d0a158c0ba407189f6100c34a84db04c21e3c123920f00e200ac4fb8456822b215c2ca88c51bea31b4ad48cf4811f023c624402f805e04fc2f483ef022a0c4a017c13f0c720fbc0f3802f022b100c130874b022a497a017c7cd09e20fbc27e85e90bf217cc2fb8b9d170a00bc73189750a3a057ca59878f01b61a141ce8174805f12d401783f521650c4e1f785df0f9a0c4a190c6e70dca2fc2189c9d113ca2a44840840b0826442487c83b9076a52cc87342bb8f9a36c2109c4b5075a0ebc5e986970eda00320f3c6ef04d20ee49618397040e079c0d1829e819b0334961408f99aa35bc0478c94837b1d2c3c4413f827e018c69c81358c3e17a42fc8135042637ac67591a918ca19346f38fbb037a34a2109c1350bee17a42f985d50c3e3eec3e283c90fa2357c6d68d2718c633a409ec6e50ebe0e8c12f8436826b04d42fb85f30bf217543cb861f1e2a3eec8d487c5079204f46df8cfb18e6366c69d8dfd0a0e0b7c32187e504221df46eb9613101e32fc092876d23420d0a09ec61f23523eec09e8cd31a12311c6b682bf037b0a7420282ba827b3eec30f91a90f8a0f2478a87c10dee04f428385df22621e5c24486db037a084c6168cd904be064467942138f2e3eec30f91a91e2a44c42ef87c507921f0437b813d0a0e122436d81bd04260afc12f92431b3206446f942138c3e3c5462882130ec631aa109d1a918e20b7c28387972426225c40c8c6a837b30f46658817057e190c108877d035241fcb098beb081632141df90f6827b1e5c6a88ce118b234646dd84890db60afcaa141358bee17cc2ea87d10f2e187c78a8fbb23521f043e28d4522621bdc1e4813d1a9e341c6688c451ad6141c3af83a305be097c3be86a3026904f63cb86e5027a141c3af81bd0746493400a873d123a246c01a825f06f630ac9098c6e837b332461d88170352023c5f48c83077e1db406d82130f1104f666f8d1718ae35e46dc82df0746097c108877d098a116a09ac6432bc5018e2f485f9037a018c6f585e90bf21f3c6f7406380c606f409f85f30bee17e409a8e031b7e34ec18983cf1ae20c846eb813d1b36181c8c18df6827b186409e858d138e113c22a4321a4aa268a189c5f90be606f409a8dbf0a0e17dc6b880631a76380c09f85d519f60c4c3bc91c11b3618741908341197d0c8616f8507064104d63e7813483ff07fc1944455899e405209ac13500c606f42fc85f30bee175469f8dc31aea31dc244928b19864a7c8e186cc868313cc31643218ece235c1b094cd10ce0d040b595d883b7343c2488cca826b17e40de80630baa17dc2f985e915061f3c1f48d3f1b8635d42668c7704be122436d86ff03b604d46cf41db98ee0afc37f86db09e64cc478392450d9904d60c88dfa80c706f42f485f912b204fc0de85e90bf22a0c2f985f70baa04d47018d711b7e018c3178c731bae1c241ea89a280c7141c7018cfb07a6) (ReplayFast.packedGroup 6 0x475407944518a76241c742883903610fee1a4843f0da50ec6372871d0f590d266e1843f1b750aee2d1863e84af186422942298d3a1a5411484f11baa543a0c8c3490c2a1804228832f07e21a7434a86852b8e168c27b84fb09fe1ca431c85411506123c15d853b088637542c1825707620fec6f48def1bc6363438186e503210fee2598d8507f6361a259c4850e0e132c450927d245a57dc47f8ddc876336ac6d88d770eea0ec215dc4411d0a12cc15d448f87e21a7c476815d069218e42a0872908a213dc34e832f0882168c24784b383f2125e2099470891f0cbcae382bb857636ba1a4c3f10d3e168c1a489f7083204dc476434987e2168c27d878d0c7e0d2428d845587e21a7c34a85a3083213c44768f0111c5114e1f8869f0d2a13c42d388ec8693168c1a38589069208c2197c5a309ee13ec3b5851108a6031c17c832e88a71dac2d185f322a511462d184f709f61754228876b0a22454c31f82f98c320be2228c5d50a82168c27b863f0c3220f21f8c6850b4613dc1f885a10a32180430c894f12a6255c2ca895c851f0394147444f8c2e106221bc8fd0e3d1066118863e882b558c2e481b2881f168c0054403927e15c21f8c04b14ad08763bd821c872749ec2a7438da01e486440c437d87460df43fe88c90d5249ec910437b8f32488a1adc99b03610d0e16082bf17810886a94804f04410ca61948339877a1612194c3390ee20ca419fc7cf1c6e3242194c32905521f3c19f91bb068621cc9b08e3717e50d0e3bb85f90a82353c49d8d64867f17f439a8bf31aca16a41134329879e0f4c1ea8329067317e43e785411a0d0ca61de8b3b24ba309a154c2a91ab60ca43e78d5686530b9471b8d5885530aa45bd42e596f60aa43e68d5a8027004cae58328855b1dac1c942a98c3e35fc7ce83e51aae002c09ac13523ad09160bf8496843b111c32187990a12122c482867526f2227c15486a283ff0b940ff41e586b6041e666810681e703cc0f283f907fa422a0f2c0f3213e103c84741bf8dfa49120d4c9310f9a1f4463a4107932e0ab2062c26b0a79030e25c84b306c500162ea8321027e16442d185a9000a030c69c85f7018a0ba40be854924ba43c41ce871d0fa217542fb92330f5a246c45487cd1b8237646b995e71bf1031669c85a90fa21f3463a8dc11ae634f41e686e507461dcc66086ab0d0a06fa061c005064204fc31b87a301861abc0e540c3800a0c8409f86370b4616c42fb80c30baa0d0c3e2800b07922d5c5a08b71082a2e02061c7a3018a06aca35928523fe030c3ce83ec818b197c94e83bf01861e741f6833881870da4170876d067e15c41f6835903ca1f02002c7d1071a0c8409f85a90f4617a41bd8fbb07e20e34190813f0bd20dec2d18fbb000a1f346ec40058ebe0c8409f85e9071a0dec7dd85f70b6216bc31b85910f2617541fa87cd1bda35cc37280c32a360bc49618c75059e51ec60c83af249a001448e83b5018254b466040c389121dfc282817d03a231d40d48dff01863674301910b1bf1030e06180c5010a1c540ad821d0d3219ec12285ff10da114c3a4874b01b600b40d581068353164c0d48cc128aa30621fac7cd19f90dee2d186370b2217545b183431e2a46a41bd43f182f237021c6c321027e16a42d186370b2217542fb85e9071a3c543e291a900160f241f8924108060fd43af896d1af1100e68f8d271a1a01f440b43f587e2490416f83f524220e8c48843f5934e36221f8ccc919be33946688ce919ae1d7c33c438d8bd217dc190813f0baa1f442d485a30b220e343e68d3d1b8237641cbc3cb0d150e3667e8cdf19ca33446748605221633c21bdd24117522e845c6807d176d0d0e3d181ca868318f44b3433f8eda15c48ff433983561cca190c63d06410cc66248c951ad2510c5fb407d888e01f2194c4ef03a1090e73186491cc6090c3028b88864308bc11884ff09fa221c3c7832111cd068e13483b921e2068cab343218c721e3c394820709fa13fc27885e90f9a126406d81ab02d204cc09b8e6286370eb419c4313970600345d942b19b56368466e8d7712f2344a13dc6ef071508c609f802f045f18e47ce408f87860eb45a44071875a0c6c5a5402f8bf200bc0388bbf0bf217a401780711bde17dc2f98a83027e1754047876d1aea370c20184f11b3e08c442b900d0c0208bc6ed42318eda100c7008dc30a0e33fc6ba88c51186226445482311a7e05f41da80bf1bf508c646182df24261d8c6fd408f8be617e401780711b86330c3b385e91bde141c2fb8d75150604fc2ea84f11b3e023c44b86ca811f330c67f92d31c021a5413084030f1e512c2d28dfb097e376a038c02f0be617e40388b9b005e17e42f9807119c217a409f85d5011e1db46d784f1080635ec24892f11b4a1864117c79109fe169c473408f805e17cc2fc807119c217a409f85d5194a0f4c3bc8daf09e235ec24895b30a064bc44948da510d21864aa692c480e300bc2fc808f16ca17e4017808f07a61de409f85f70baa01c428391c103b61db420184f10c62351c3618d9883b713c41e986310a0e1de48e08d470d5a326a038c071011f00bc09f85e90bee17e42ea808f19d613c466c87070c0e552c46288c90fc6291493d892d03b61db42018cf9087e0f24a9992a883b7334c63c822f03b60f247d08be1023233ca0edc9a3087e)) (q (ReplayFast.packedGroup 6 0x10e453485dd071a25bc30e8a6900d2013c0378a890a02136c5828af3088e10c48c2438d852e01ac034806d00de0fec5614297963601ac034804f009601b40378297271e2c4c561838d15ba0bb44b7441580d201bc2a0806520ca101e3e48500871317cc8e3863b07110fee30c896e87131684561838915ba0e2c58d838d07e30a5c589438d8a12013c27884f709b62a245348b050c06122c2ed84470e0619cc2db438b8be6013c026801f00da01bc179873514161ae49a28294871301bc035806d00d239d44b741818dc206021c1c9d315fe084450a413587ca04d21bbcad10fa22b5a178c3e105e10d361ea8946868b001c55e4341879e26d2190c94b06422552197c6410c862b8a190c94f04be1c2c3368875118a4a9483d89e68633475c4b5428d809a012c14643138d0a01ca17cca6115ae215c55142e585ca2bfa178c2e910dd0bb6024804b2b910a361b4828c85cb013c026870d0d050a661a684612205039e0da95ab037102e607380b88513008c472841b0e35095e3b3952484531844aae421d842e330a0f3c1e70ac5085e8358f36842741ac66141e78bd20e7430994e902fe56d40d98521291618fa0f2c7cd20d5076e4fd83a313b906ae1a2878c8323097c10e41818a0e12248cc4173a0ca17c43b785a922a614443cd82f8829f1edc3d7413da5160f9a08dc6e502e503d607a811b028504dea3592311f1615ec2bb4047808e00dc23192a28263056423692a2823715ec23440fd8772031c7d780fd2942048c27b92ce81fb0ee413488f11f5e092ca50811f0079031e178818121e1021610882b704b221aa03bc6e703cd01c62ee924c805301dc04280c700522d6c27b8f9d1e2a15ac30087a30ac60f0a014c0c7010a01dc00384f716b611147ce8f150c0200a425a8c890706323a014cf9d0c0214943d183e700523e74300870f00e20ebc58f4071873a1bbc1c58071005620e49a140718a0e176483a88c524ee1bbc08d826100e1031e04280770bb2001c27b95e1192a280c65686e5064213c464e86030ffa0e7483584050812102c92e817d2142425c0d986711df6565a042c077010a57842ec800709ee031c1728d69075a2094278891513e23522063d5e10bb21d7c00386e5075a493448e891b1132031c6e895e909e23652063c8a90912141c9e3408580ee1e8c0638f9d0c02021425a855b10ae230c4548d0506021fb2042cf9d0c023c5429287a30109031e27b8b8500ee176406383ad249a247448d8a4511522ed493582fb0fd9031e03b83ad0bb2001c25a924d123622a43af8793176a2e9432084310ac2435a03bc4f700ee57842228f15018e03f40988c7f192e32341d186e5249a24544b08c1e82630f241d68131249a247444c8b6d0dca1dcc6258819167d04c66818c43027a1dca07ec5250f4620f2063d5e10a4a1e8c27b883d0ad657843af800709ee2e7c2828b51027a1e4c1d687ad12362e9c25f8b5e80ef1d7c3c9800709ee3724a9895d11ac632cc37283ad0f5a247448d8915148a22a48e180771a56031c6f494d71bc610c41bb926a818f1d7ca988d630dca1eb448d88a919661e4c26d8261018e482c6f18431086a12fc86b8539181633b42c881090dde0ee417489130ff101de94f8c66800f04c407e87cd000e04c430c860d15da2eac2d180070f1e1e443a4859d09fa13fc443813101fa1864306876d00ee2bb427b883d16ca076c5cd41318b46001c3c887490b3a18fc1a0841881fb13f427f86190c1a1804278808f0b46001c3c887490b3a1e3c3b6874b00ee2bb4ae3888701fa37bc6e18dfb1b3e175c1c640fd973a177407e8d8d1bc632cc40c8899123a0eb41d840fd842612d41ce840720d5023e2d180070f221d242ce876d0f1e01dc57684f709e2023cad784fd09fe221c11884191fbe180430c8028819f1f346a8408f8b46001c3c887490b3a1e3c128808f02be23b2047c0070f221d242d185890c32180497984f10eda01dc576808589ee00a65c18b7d011e2de2003ce370052001c12b84f7005f1f345c14029800e095cae384f71709001e71b869f07e21a7427b832f08821a54ae38007005e115410b84ff005100be2d183f12b8e001c01782570d2a0c842ea822903220cbc34284f709f6180430a80cf026203f40a78207026e021418c413787920d5410688a511c248ec18c40fd8d0a03f43a4874b0f0624941e48356826336ec2ca8df281fb0c4c5cd40cf8da6370a042c8c5148a0a243f1892d07f500a62d1802f010a221c09b94e50a7620840d587e12762036a003c69f07e21a741148257065e571c2d184f709f613c415d84ff010a1a6c0038029029e3e2c0988137040e2234961956280531ca434f869d005222348fd80da80531c8439287290d3e1a7404284fb005209a41c59567120e0792014c7290d3a1a6c34f869501fa09ac13380cf23ea223c2c584590052558c8fd8563107a27a207ec7250e521a5427d858305321af47178415264e14ea003c7210e4a1ca434e869b0d3e021434a84fb05da001c2c186bd01fa241c22881e5812a127a07ec72909f6053c09b83eb01e5001e1e3826b04ce033c14591f5111e0fb40038f8b01fa06c2003c58b08b224f40d891fb107a079400342ed8e421c94394869d0d3e021434a84fb077209f4229858305da0e240d891fb01e5114e34d86bd08a2053c7c581370362) (q (ReplayFast.packedGroup 6 0x38dc6d642b185621f3c6d842b1972a0ac41f843fb972a0ac678d82b087e336b41ebcd39081e0f0630f838a85631c3caa088f90c3e1f1c8d483e3056109e613c80fc87670f7c7d0438d8d2a49b2144c38f2a6d006600c82888717006420c40fd803203f21c4c019089d031600c80c4827f006409f4231803208c2031c01900c5033600c80cc800b006400240ab803202aa02dc01900b50e0e00c869a82b700640ad4381803219da09dc01902750dde00c9596869b00642a643458032106a1a0c01909350cbe00c84a0822f006408b4321803226ca18fc0190b550c6600c87ca85f3006437842f3803217ba178c01907650bb600c85d28073006401c403b803200ea172c0190a650b5e00c8e8485a7006447342bd803226220c6c01903190a7600c897e852f00644bd4279803209e2146c01912e509ee00c896283b700644a441c18032250201ec0190079065600c8632810b006448b406f8032243a036c01911d901ae00c819480d30064465404f803222fa026c019110d012e00c888480930064441402d80320b4a00ec0190059006e41482bc8033006c00e87cd009217e400c4049868a021200dc069003a006c304804f009a0124025806d0f9a184c0e783c928be249c91d806b010a13dc17c406b8c720066832801880d30134024804b03a201b200dc01d00de006c3e68a850bf2105200dc01d09e2006c2fc827a803713a4278806f009e0134035801b038201a409185c303650706278808480df007431c806f09e213a413d8019809e0134035801b00321dc4a1d8123035b02e40d8406f8c7218ec2af806f009a00743dc8049009618d43e681cf150a0f243b8943b03b60a72037c04d0bd253dc4a88049009653aa027c1ad09ee13c4037801d009e1f3400384db150a29841728abd13b21214223860908ea07020d6c06f010b09ec00e406f8b520e2a026c04d0baa021420a81ac80d301a40379205080e4c8a0d6c085009e012c0d68297271e2af20d6c1ad02fa0a320d6c085035a0bb4146c29712d506b600e816b051a06b4178408582d60074300806d0c3a05fc0be861905ae0214178c2f1079e1f3456b82f315090bc63e68a3c85af01b430c817d02fe1874300804d0baa05ac00e877128760b5c17883d506810bc61788a73145e279cb00899285e324bc1788a2105e72304a2f42f1a5a2477c4bb42d7955e28a453789e3131a2acc245870705ba0e7c32086e3130d0b5635c82f2853b28844ef8985044e29da14bc7cd00390a36278827b8f9e1f3458541db80d601a400d83bd0ee250ec2fa8f8f0cd501b60ed801c809b0074026806d0c26076e3e787cd12ca38dc4b5406d809a18e40b5801d00da255c30e817d0c3229cc5178aaf079e57fc14b406d803a01ac034806d00de076c18f87cd067225aa0edc04d0c7618e40b5801d0c3a07140be861903b6249c91d85b9286a29ba0edc01d009e012c0ed8a2114521be41ff945e83b70074027804b079e1f348bd905522ea1f3c2b48ab71c6e2af40038b0a809b0074026834d009a00743dc81db12ae06242f483ed009e0124025918120aa45d47f8856d09922554310895083b701340b5804f0096076c9c7895483b700743bb8509102a470437d895109e22592026c16b003a013c025947f02fe05f41e4804d0c5228bc2c68a290eee142440a91c10df628842788a38809b51fc0be817f02d609ec2fc83c9003a1ee4027804b051a18f42c6829d010a01343bb83870a1220548e082df0df6076c94584f107ea285213dd47f079209ec20a88770fc6007416a84f1051a50d40ed42d5882a0074027804b06ee4e3c14ec92f010909eea3f83c904f60a5e00e92d123be279c4c983c1051b1f3456b427b803a013c0258415271e021430288c70816431a0edc7cd150902163e68abc809b076c1c088c705ba278a00fc19b2acd0076034804d00da00744818297003e09ec1788fbb05aa02141da828d13922c2c57c8a0f139a268410883af056e43da146c01f04f601a403682d500de3ebc3054085852e240c00f827b05e201b4035837300d20b54026828d0fa22be450789f5139a1df41e883ad06c20b6c3828211010a44041dc89a0851b01345858a1513f60d844e98383057e43d213dc01f052e240c13d839d06420a7414b801f04f60e74146832112061f4457c8a0f147227d41b083d713990a361ce83bf051a240c16b829d95fe2c2c50a8a3d053a274a16bc9030fa22be45078a391342131c43a92151386273213dc27b052e007c034806f16163c5420785010bee0c6213dc01f04f60a3448187d115f2283c4e68a39074623a213dc01f052e0c8416b41db83b609ec1cf8a3c864334e44e4896485af007c036806b06e601a403682d501b5007eaf0801e84f70eb40ed401f9a4a0b5cae3870f09ee13c414b801b0032007c24f827b03310b5eae3870f09ee13c414b8019003e0c84114849f04f709ec16b42298bd208a2190d5c709ee13c414b89031a4a11147ce832f079218041f3828d12d62544190894685af240c4b5895112be255c4a38943129e25543c987030c86096437485db03b10a5e71b806900de189200ec06b0036007c037838915560a5c2fc87712876280c091843d15e600744d581f51c6e26ac034806d16260b5c16090db0a8a402a14bc29709ee0fc214bc2970c722c6c1c48aab00d601a400f806d00de) (ReplayFast.packedGroup 6 0x2454449805d01e2194c0438651091207dc0d685d70955023e8dd8b1880c7018c043805d015203c404784890ca619440d685db03ee45cc48e4063810e017405480f1011e495c16e87650c821e5c28385d710ae21fc03185650301018e043805d015203c404787650bae0604043805d01e2194432980a9011e495c42b8765021a18042eb84890b2212ac44c891d03ee376c0038063088104368dd80a8811f46ec3b286411aa6141c329865106ea16cc6ba9531074e1eb448d88a90a62023c35a81e0811f0b743cb850710fe16cca9883a70f5a246c92b8685234a15846ad810d248a19946b792b91a921bf4047410d84be3122078c10d04be31240b69257021a098c13286b50d52021c16e8765036e2aa455281ad0bb60e9c0fb891d1236291442e866106160c142138153022203c407785bc82231f64a00410d810e043428380cf022224541114111821a141c06786e109122a94554850f0a1a021c16e805d0eca19043cb91c3248a06b42ed83a710361eb41c2891b02de21743f9830b0482054c088880710761f4c3228667066a0aac10c410d810e0b743b286410f2e05b4086887e82db02a404388d3122a05b49358223835a07de2ed83a7076105b66a9816d03c746ec6ba416d85ba0e9c138410d810e0b7405491c302da46ec6ba83a7021a0dfa0b6c05d0c821e5c24486e1248a19940b681ad036f10c42eb937324d506b60fb8dc282db1b843cb86410912491437b808724ae0b7402e86850eca176c1d383b10b7a0f1448e891b02da05bc522885d24d619841858305155236f42138153022219f4403820d03c61f4a086c375021d02a602e80870eca19043cb81ad00ea141c0db8a6714c62fdc68586e303ea0b741d2825b04a60cdc54d94b9050208fc1118331015204343fb830b0caa20fc42f885b02da29148e1887f0cc24d8421487d70c8a0cf41518434866f0e9416e81f50dc61a143b288470182233c42e891d0cc20c2c182852f06be485c8178d748447096c1d282dd03ea1b8c28387651d9a1f743fb883b0446042c1b28281108e2114467885d0b0e470c182838526c205bc19b87e7086a198432384290fa510d6334821886cb0cc4054422384b60e9416e81f50dc61d9432a822302de02a2129c50708da11ac344868d06ca35bc6b985d904a635d2198c3a50116123421c41b7835a01d404384890dc210c42eb81b726e604620dbc1ad00ea175c21886e1010e1d941989009036e306a198c1ad010e01d43b287690bf21104300800c835b06b419883391ae90cc65fb80871aa6176490b891d01820cc2047c08f1ae506b604381ad18020ce46e185db242e2474060944318b506b604381ad053e306c1de865d0bae10c4370848922ee525214fc5d708621b843b283ad036f1eb448e889925c106b6043843503ea04643ea87db11b623740b580a5115a21343f69443021231dc1de85f9036d017602e8087035a0a7c8dd90ce853f31243678bf683c3043c40d405d80ba06b40fb8719263506b6043876503c2033c370844f1b86176c0d683ad0f5a2474522865b03de033c2ed83ad0f5a24548e1891d1132370460086ef18b64a7c68d826907720a7c0529506889f07840fbc339237601d20f0c05d1ae6021c0f08d750b6600a20f0cd730dd6163c8dc8bf700e6342a0d6d5fd242d017604385d70eca122402e4087992a329c24485d70b02017464a844f194e141c2c086e10bae10c424489fd140219043cb8453115623143f6853108a2525408480ef0b2211b40b594fb100e20344088837117a12ac44b88cf24d608ec22a87190b364d4c2b0882f03c21f4c0fb808700c609cc0d64455992a330422a84f1193911566538453118a525445587ed0b021144a7d8811117a10c428385d70a6211b4806859a88a7329c37085d7086212248b944518a0e175c21887ed02aa14c2227c6e1194e175c218848922f911062eb863f0b220602168c25b05ba10c408c865705a2234c1fb954e8873141c12d82dd0caa0e1443a8877148a1f8c8d5852f0b79106628184bc882b3bec3388500858b0b142ab4325864a30fc20c8c3d1c6e105220dc61329d202140bf863f0a42008c27f951b0e71106619287cd187d10563e78c3a864b0c9478a8c32864b0c94af08b38864b30ec20a8c3508320c9430f8b38882b30ec20a8c1d0ee210663e88c3c882b30ec2078415186e122c3b387d1187a41949658c310d0a175c02e8c38882b18443118f9d1876002cac98c3d000a18fa0cbc07f01024d1433f406b832e01aa10dc21b10110fee13394a686cb1d8ca7a85308567530c0da42019306346c0678ca71b6e316c6de86e1253e097c159400986ca080400443bb865235ca108c16b0775033e06782110f9e354a108c211019e002c38c813f0c7e187c5bc42118422354416ac61705aa1f02108c7d1019f353c0678c4107f63534ae38d4b0422340420a8ccf0fca106220ac70f2a822de2108c0cf1a9e571c6a583fb1a9a3104382856b199e08441e8841517de1294429922d0572106678a8d40882b353c067856b199e105464591cd07c62de220ac0cf1a9e571c6a58c4107f6353416d83610bca13c46a040cf9aa6033c6a78d53082a023c15444158abe0ca21fdcd4f07f6354caf08b7887f7094c06743f189fe01a4acf42b187e20ac46d643f187f636c41f88a04880f0f9c22243f18562))))) (q (q (q (ReplayFast.packedGroup 6 0x16c42d7863d09e201b431d84ff05a6011c2a0883d218e104c8a14061868a1e1426c40479f3a08b42a084fb065e016c39387230a6e0784414939108ba50bc1208243011206c409b883d218e01840234089845a067426f8089107a011e863918f1f8e464c06c8046848317340ce846f03120f1a119d5af0ba1088e197959e844318ec7ce421d87fa275a10dc8fb0e3d086622382cd0571085e30c815283e318f409f40918c3e2d0c10b84fd0c02187c30d861703e22dcc5d182190e1611141e4870f170612243cb86110f3a18e410d86ef043a2224197822106c616b40488bb912e2111c08e811f09962d645cd88a105ba095a110c26b050a0a1c159421d842e180430f861b0c2e2e0c0f8870f088a0f2410c8ba304361bbcacf8685043a23bc5dc421b96620adc10d421d8912192a10dcb7304be1c2c2448797296e2cc4374955b10a2227c915820d0996110c22386831771086630f861b171d085e30f861b171e187c5a1861f0c36185c5c1860103e22e8c30886390e162dcc5dd94a304be1b6c0058217107a07648988f1c842f2eec36d8b730e16209c4b088fb139e1c7a0f8cb8309124afc96083e105d205ac2ae8713041a085c46285bf0b764e6c28182ad03e1085e5c78ba324ee54bc5dc4215a51606fa109c683287a19f2108c7cf289e0192105cb5916a62d245a680050862177489a9151081a42e202ac05500910826242864a83ef0c3c81c41f38a3e108a0f8c2a90bae36920f1c611107907863a5878a807f00fc935415d8f320f6a00cc02b003103d60ae80f482f305e498d410b8d82042a0eec267043507663cb81d8837f37ec0548dee837b324c6848327188d06de0548bb4830b45d48bd9055204e45c4296805e83032d5c5b88b2f03e62ec20b8c4a301bd05be91885771f1505b638c813e82a704fc31f411182220ac42ee8de68223175c2ed8dba821b17cc8e3410b8d920a2c13e406b80d6173a078c7cf17e5018e0318db6815f1ebc37986968153014c27b805c811f085c1094053811e014c02e80a9015e03f469e40af81fa02ae3e88d3e815346ec047c05d0bee419404780a900c6141c3cb82cf28f602ac2ec8e0318ee1bfc12c83ab0b32122c2748d9e815741940fa858121be482c104939704164db487e802b004e0774119911b010601fc8a2843d024644d4a38901b006e10a42d1810b05fa0bdc0558e03204a4c7c34040ab83ea190490b8271123a21fc06086691536096412e82148153014c5f68c1900ba17d43e88c1a811f014c643805d0bea021a045c797091606fa029c08b00c60174029808f01520b0405540a980c6022c02980a91986419402e40a980ba018c0458053015202ae8328c1a81530174031808b011e02969be83f903e5023e02990651c05014e1ba85810dbe176420087ad123a03043e88cc118322c4416e825b0ffe014c1fb827e811701740318581011e1b7c2ec83a30f5a24548e19257123622a405b86f50bee13a40528109036205ac04594ad05ba3272052c5d90a0e14d429c8591084a18fc260860109064692047d1bb1c061b5c6618375043a0174031864105ba46ec28384e91b3e122c37e8c77256e097c22d83931321022ea6f8014810f33043e88cc280c706b402e84f7150d017605480630116346c02e83b31739017604580cf00c6346c054805d010e338c16d83391b86176c37084890eca0eb41b095f9123a246c44c885d060a4ee40f784b12636029413486ef1ef5022e0548111010e1d9407885d70a0e10c40a985310b22022c24491bb04d20ee404788570c0252540b590f105d20e2a047c431118a043444c94970c561bbc701408b8152044406383b904d246ec07885d70912141c02e8685010e022c17490f102d60614a4a88c5021a525c6cf86ef04424094701408b8156021c28380f10bae1d94218805d0152054c29c810b134a46ec370848900c61a143208797015e05b46cf808f19fe1c5495c82db0cf6376c221938b097e1dfc46988931186220493592cd292a105c0f8808b02e105b6054811101e2021c28385d7021a52540b590f10e961d94218805d02a64aec29840af810e1d9407885d70a0e10c402e80a90222054c298859123761a14700810d292a05ac0de90f08157141c07885d7010e1d94218805d015204440a98539077209a48dd86e1091219043cb8687015602bc0b68a45292e49ac37782fb1c06207c48d95f882db1d94320891d11020ec416d8cfe8157017434380a902220ee48dd80f10bae141c04392ab0efa043466d8cfd292a05ac05541538bae10c437084892311044605491bb01e2018c043829f1a7d02fe2eb80be821b10c43b288c511861f8c52288a9123e49ac29c8301076103c603180a900ba021c685810d01e2194c32791bb1aea04343b283ad0f5a246c42e92f719aa0ecc5c2410d8bb2078a078c0631a16141c054805d010e1d9407888a71152495c48d8111237604346ba41118d4e1b7c2de82111ae903c63b291bb1aea1b7c0788661119e246c086c3ad0f5903c68dd8d750772141c3b285390a6209a43d0868506020bec0868483091635242718d730d0e35bc38a867b28a603c2086d1bb1aea1b7c3d6891524ae246c1dc85070c821e5c2db86010ac2356c1f980f1800a4592031c0a900ba021c3b285b301e219440318915021a354c8dd8d752a620e9c3d6410d80c6) (ReplayFast.packedGroup 6 0x26bc836405588ce4a8c0a581590826412a023cd37003700bc2ea84f7000e033c023826109b61a5402a85db0562349402f88290f1e46cc00d943f083a026c05a406189b6098427d800709fe13f4278804d08ae138420e846480bf011c130824709b6001c23884ff09e201348b04055808e02240178061056217542a0805f1b86136c221869501260a548d98d7b0e0e0152049c04704c202241238048811317542a0802f008e018415880071b4a017c6e1877704c20834386869510521e3c8d985b10b5e35ec111860917fe242462c406189ee17542a085b3005e017c6e180071b4a181428487770f2a011c6da8261041a20f42788d7b00c233841e989b1011224a4652927f13010226320876505b65842030c381008d017e2ea854109ee0182023c05f0baa1504003802f008e36946dd877b09ee033c2788d7b090a111c38180891b86182432584cb0d0a2284451878f03c249fc916892b0b2254bc1a48573041a0f2419d835519c10226023802f0baa1504af08b9a80bf17542a0802f008e36ec0038da509ee033c02f82b125e21e5c24484ff09fa13c402683451af633846528603088e1c0c26588a1097e36d2030cf9d2bc2078a02fc5d50a8200bc02380071b4a36ec69284f11b8635ec380844700ab13dc01780cf090a17542a080071b4a182427f84fd099601344518ce1125626c2023c4f7005e033c2ed82b10126011c04480550c260e2a02ac5d5005e13dc06785db0562011c04484fd09fe024c27d8055052a0e2c16b85c50b8e160c0d9810b036101560038093008e051401784f7019e176c1588d250baa13c403084fd09fe0d14044845d09f6015402f87250e420b5c2be87930716003c2e881b1090614dc13d87cd0401003e0c1818903d6003a02fd5af046617440c483eb198a45fc8bc905900be40aa02ac4fd09fe0d142ea802f09ee033c2ed82b1011234942a088890e4e1c8c1bb838b25ba01542e88971050606c202ac1830312172400783ed198a0c6c0f980c5078e457a023c4fd09fe175401784f7019e176c15884f100aa222439188290f1e53a42d8863b0092011c11181db0b9a0064a67893680ab024c01784f7019e176c15880b10c2653a41c58055105102c6049802f09ee033c2ed82b11a4a044204dc8290f1e0784a7485d10b62062496383ed06ad024e03085d5005e13dc06785db056213c4692854109fe13f402680930d3e4dac4448049202a4a2ca74809904f6082c59e8b270d9e2e5a04cc3ed01e5024e27e84ff009a13ec27b86ab10521e3c00d94e90b62011c3938723065e14dc07340618d0a00bc27b80cf0bb60ac42ea84ff09fa01842d8863b0096076c044882903c2006c2e5855904960bba044c4ff009618ec02d80d880c300bc27b80cf0bb60ac43428d25052a53a43e68b9c805f022401780558d3e0122017c02f0112149404d80550c7613fc53f84f12bc216bc2d88007012629fc27d816f013217540d8806101e602c40918021263102c68b183e8812718ec02485b109ee02c497a809301720744010951a8163578427d80070dde05c40eb83e925860ee49a681e080ab022404d863b009229fcad785d5005e149427884f7285e16bc2a084fb000e015443886ab06d611743a4874b084629f406d83c70dde07740cd8171034202c40e881390039066e50482e72c1e532c1ac409b8baa00bc292808909e257842d785b10a8213ec27b8007065e13fc31d805b0e4e1c8c2ac81e10a6e026c0b786ab06aa0d641ef8f8b078e22320b7c5d503ae0fa40be835b03a102d68ed920910c6136a017c089008e00ba00dd5af003500be0178089016a00bc29280890baa036c07dc5af09f613dc27f8061111900be04485af0b6214942ea854109f613dc197816f107a349449b8137005e03940cd94af051e01a41a0849d01f500be2ea8525107a0a742f083ed285e039c068810722b23ed4254802e82df011c044413389b206c207dc5d101f61d24099416982ea1f340e64133864206c205ac0db269a0122044c089016a0dac1b6806c816b13dc3c784f1111203cc3c7869f0baa01b427b84f1111213fc34a869d0d0a081c4b4860101124a2c2a08007016a036c09986350f7200a40488d611b16379c1048dc6826739bc09983df241605a411283c7034e07a4ab640b587921e3c2ea800712d21a5427b84f10e4a1c8427f80890d0a4054103928b0a4a150427d8d250c2602d40b78359041a0fb414e839d02ea14942ea829d073a090205ac2530a6e223405a83c684a709ec1f6423382c60ddca67823284831f345d18b8f02ea208c5dc40898baa001c27e84f10c7e0904129808904c2459c26d425389fa13fc12083450baa18fc27b84f10a82001c1298257005f00bc5c242578baa15042ee8bb3039a2e8c5df8b6516b2190413094770a0a1ddc3ca820d2c25094e29285d50a8213dc0f140898baa150427b8007011109062ea863f09e2150427b80070f1e1a5412080898c26578404442418f1e13c427b88890baa18fc292854103c604461f780f28113022415482410222351a120c7cd2a6104466ba8cd3188e21046b640898a4a175c2ee81111b8e37bc6328d8b108233aa023c63d0b5e16c42d484f7000e13fc278806d0c760b4c7ce804701b2090c04440d98b620b4c53f95af0c7a16bc2e587571052093443681ed03b5022600384f70b52)) (q (ReplayFast.packedGroup 6 0x349c08180fb0b520ac2012c113004901766e68d1f05a2300a012c0f900ea00942f3810b073a04749c2832900ba554c8dd812d0f9e02665cc8b2f17620b445b8402581f2179c03a811d237604b4aa9805d024600943e780988107020c03d850081334b7431d868f2aea019404c80d31a2e36cc113944e8133104c2088180804b554c8dd85e70c7e00948cb8167013100960c187cf004a179c31f847d28ba554c8dd83ed092a0b3c25680f30f0e04bc03285a30d721afc2f6842b09cd04be123834f06324bcc2f641238246212c0ce890a824701742f39575023a1e6c30795cb02461da41c7412d8bce55d42a087cf16ad04762f388d482234e5c9b6882880eb03e403a410b8f6656743da40758bce142c08591bb0bce55d4aa9805d00ea0e745da811117da321c08c88dd109a510c192411180ea2ccc1688b5a821741945c240f9abb603e407f8d2b1bc61dc465991bb18161f9c63340f981f203fe2fc83bd0bf503e63b880f91c6e576c2fc850b073a41948dd80ff056216a44f08103879e1f3c6ef8227195d03fe1e789e10f9e377c65780fb85a24df46af40f99c6e576c4dc40f7a3762fa2069c0d303f242dc295900081df0a6420184d30af103ae31c80eb0be607c42fc85e90c7a13c41188001000e001410a9291093103b607687cf0fa237ba076cded0f9a37aa055c7cf015503ae11781f081bb1f445d5407d8ef601f200ac4890bb2141c3af80150f5a05ac48e891b113222a425792490a69036631b813e81af002c69c83c081ab1d5c17581030519034e0fc85290a5e400a067c121109d030e0618554819302dc0ef40c582f6532205ac3bf0012531c01e40b18916111c30186732735029e62b82b717f9027e34b80a91815026e40188c4812f03dc2344095a8aa03f2049cb61012633c404a95e119e902560498cf10f9a38dc67940938f9e33d438c87d119e61da42078f1520ca1e341189575082902262d18216807713c431a401f803e00e61b8811d0dd9007e00f854700d9007e171801f23ee47840b3824d00d9007e0b2876d00760b8c01c90f104d2007a01cc0890f420b8c09081370eda0e3c1a38039012643b40cf8189012a12dc7ce80d107dd0256210858301f61e2a049c26f072218f427b80b9036900e60b2847d0eda3ddc27f803905a629fa044d53307be0f8c17187a10c7a13dc8b1817d258606d436086c90a6d01860008d3680bf05ccadb405d8a2617ac2d48f8f24a2067440240558b220146000878e808b37b40548df88087010c6cd87cf1b3d010e3e887cd1b3900de69e87cd1a7500ce60c87cd182d005e1488bbe801f01746b4400189fe13f4026823109ee01140008783058a1a7c00b87210e4a1a54342838b09e213ec00781b1036614dc04a839d077200ccaf0853e806713c40038033080e18d2019c54109e213dc0038d2502d1003e27f84fd009a08c427b804500021e0c16287210e4a0e2c1a284f109f6001c04f82a1006600dc0cc8105001e15f201bc1890c6a11142cb8e1f054d00ce27b84ff09fa0134118804500021e0c16292dd0d3e005c34a84f1000e4cbc1c580470085000627f84fd009a0e2c118834509e2011402384f7000e0a54102800104a20184873801708ba4b740198037008757840e2818502fa041a01bc231052a081427b872325ba13c400384fd08ba011ca59803707ce1f0c0838184806f08c414a820509e2001c27e845d09ee4b7402383b903720a3c01b8541008e156c20581c6806f43a48b7916b20a245948b487f90a2d00ce02284ff09fa013411880010e461c9c27d84f712e214dc0d8400189fe13f4026838b046201140038001038600cc0e481448067011c14a820509ee00cc01b90c3207e03b47488041a5ba42e201bc04700be011c27b80370826419a01bc0ef27d200dc82f914523220374a2994310ad2465201bc46d0826413489a856f28a615a489d4033a00a104c80d400194fe011427f84fd009a08c414a82050002010c0204001808e13dc0198037000240b4a2984da808713fc27e804d04620e2c0228047000e585c0a2815f00a257844368143025203fc1cd8107204e3fc4858906922f605540a0404184620a541028047012608c40238041047e08ec11a88f28083011c1188041047a0e2c27b80070e32015406a92dd011215443318d1508da11ac8c5404180860102044c23101aa08f4097823900be125c94c405f8826450202ac23d2186145484b8fe308da035c24392990df2514c0fc4045808e13ec27b80070e32058c27f84fd09e20b940368345009a0ddc4368295045a0934118838b133629fc13085410aa2000404482330246533c96e8021012e017c31a80930f721c3c11184bb01a601540228029038e2eca04bc16309fe13f41a28089024603e4075802106ee01b412684f725ba533c172804d046221b41308001000e0e2c2a88a7f133608b427880472bc2032c0e783e90732069c0698093008a27e437c842c812743242099144811313fc0b182e524d9017e27f84f10191011e023801b0b521dac2ea84f709fe0b140b1834c80ab034c022805500be3e1c04b8f9880bf034c02a80891166017a044d039012e425202fc0d300be09d4096809720f1017e23382c7014e07dc3fb809710fa1e0434840559f2e41dc8498fe1210a22cc13a82a5058d0116022805502623f0482d90ef2272) (q (ReplayFast.packedGroup 6 0xb7c0bd40ed8c260632007c00f01d902ae00780aa81bb003c06e4017801e005a021c00f008500ce0078032824f003c0934257801e2aea129c00f09c9085600782148123003c04841bf801e06fa0dec00f0379021e0078086811f003c04741e7801e079a0d4c00f0351092e007829082eb003c0ba4151801e05420bcc00f02f1072e00781ca8483003c86741a5801e069211fc00f256d08f6007948c8477003c2b14187801e061a11cc00f107908de00785e0846b003c9a04233801e56b2116c00f2945089600792f08447003c779421f801e276210ec00f1505086e00792908423003c6fd420b801e332a104c00f19cd08160078c648403003c61041f9801e2e8a0fbc00f18bd07d60078d0e83e7003c6c141f1801e2e3a0f5c00f193507a60078b4283c7003c5b241e1801e34820efc00f190907760078baa83b3003c69441cd801e371a0e4c00f1bcd071e0078cbe838b003c6e141c3801e2e6a0dcc00f185906de0078cfe835b003c5b941ab801e2ee20d3c00f1b31067e0078c508337003c63b4199801e376a0c2c00f1a7d060e0078e008303003c6eb417b801e33ea0b9c00f1bed05c60078d9a82df003c6394169801e367a0b2c00f1ae9058e0078e0282bf003c60d4159801e34ea0aac00f1b15053e0078dee829b003c6f5414b801e37f20a2c00f078d05060078cc2827f003c5ac4139801e32aa09bc00f196104ce0078d468263003c6b8412f801e311a096c00f170504ae0078d608247003c669411f801e324a08ec00f1a1104660078bf4822b003c5e34113801e2cc2085c00f182d04160078bb28207003c6b340ff801e373a07dc00f1b7d03e60078da481ef003c68c40f1801e35ea02bc057289607b201bc00f015600da071c2eb2a05034e17581dc814b003c5dd4097836a06e408280968127003c0498be30f9a2f82049c0a5001e034c5ea8be10746571c5ec8d251f3a2f6c300809281a73eec5904093801e2f8427b8bd70866024a059c189045102be0bf8228814b003c5ef87d117c1028e4008828813f003c5df409993fe116a045c6410efe1d949c64073843a12b2032c7990dfa1214aad843680bf14143b1815c80a7306418b8df8804b045423c8d2a803b21d494f400f801e0b54012800b23761dc4007876920ca17e42a08339029e0f24029801d00ca1ae43e0861f0a160e7404c40258bf2019435c800f0ed2053c2a082d51e2a41943b8879b251e4b2c23f841521f606ac1a58213083e1a0a00ec5f900ca1b0435f86b90a16150483287690ee246ec3cd85a9058a34d49368025033a069c095838f0039014e6488d071aca0c5c5f9402d8b2201f200ec47f275e0b9487d80e32796028c00e802d250e02cc341402582c627ba007c053004a003c2f890650b521da4162810924361b5402f8073015e0b043e78339023e34cc12d8d3724da0d7c34282550632365402e8c6d0e5e1a92039c07300be003c90d86f300a617c483285a90ed20b140848f8f073a027c19c87cf17d901ce0298765001e1cd490d86f30be241942d48769058a042436a86c10d7e3e3c1ce877105ba047c0d3819d00e6291469a939724da1a1423f93af05ca196487d80e3084a4f2c051802d0aa501ce42f830706be34d202fc053001e17c483285a90ed20b14084921b0de63e3c1ce873500be306404f8df880bf014c00785f10ed21cd403980af0672017c69787171b9a0f3cb008d910c3a2ec2039c053001e17c483285a90ed20b14084921b0de63e3c1ce873500e6022c04fc1f50eca34dc936835f0d0a20ac186408b86722fa2039c053001e486c37985a90e6a00943cb83cf05ba089c02f8c030a1218143bb820f10e624a4358871080a7003c2f8805324361bcc36a8f8f073a1da439a8771004a0ce438b860100e6320c65b8cc1179e0f3c12d86410e762d5c30e8c9880e71f3c65c8bd3190e1904160825b24da1a1402e8c9d0c3a2d6a02ec6fd0116086a029c00f0e6a41943b8805319221f3c64a405380a6003c90d86f320ca1cd419c805f06520eec5fb8d0b06860292029c00f20ca1cd404f8d68801f41943b8802500a6003c039805d1c6e027e3e78d6480e7419419f405d8672009483280530ee2003c83291bb1c6e0ca4576868501e201cc4df40538ee200943d180530baa006c2eb8065067206b4379805d0db21ddc28480fb0f9e328c6d98bfd0b0e21cc188405d80a6175401285d70672006c06940538bf203e408180250a0e41943b487710b661e6c03285410a161ae436a86f3073a042c02e809f008a014c2c08cb9058203fc6998dd105ba096ca0c816b01ee187431f85af009e13cc08987f50126087c0a6813282270b3c78e40f79b2a1bf40ec8a071e3901763e78771004a03fc285839d00ca1bcc2a0876900ba32a465b86052305017602e85070eee210c46288c31192291493d81130232161c07b4113815e0c44697410b8a160e7403286f30a821dc401281b706721f3c04cc09916ad040e3b880250b46001c57685f90d0a18fc30086190b2a06dc3e78bb081a7034c0448b6a81a72bb434280070ee21e8c06981ac81f71f3c68b40f98ee21e8c0d683390ed238dc2fc87cf0422328c6d98d17079e0c5a069c7cf0422328c0398db280eb0f3c1ea8324804b009407c8bad01f2009419c82370bf2142c1ce9065067246ec2a09575004a1f3c6038caf1bbe) (ReplayFast.packedGroup 6 0x2dc494585c116ad03be0588ba124da1e245cc876d0a0a2d5c4c8806716e103a67ce815281c73e74052840f02a50376278841a80c3018401f85a900820374049c135010501863e8803f01c613dc06e80b117fa300c0308f1b1a723eec5fc809317d2180c1be40e38f9a1f4401f802d01c603740588bfd18062fcc0308f1b0ebe57a45fc40e3abc2001c6008bf7180a01c448d88a901c601442c890d708621a5a071c685062903763e8803281a3571c05bc6170b3e054a01fc03f164e010405b403f81a22ca43e68b33007e00b42ec875f063a1eb448a92572a3a3c5459240d98ad6019a068c0b70f9a571c599403f807e018469280b78fa22cba030c0af007d01062d48060807f1f4460395e1165500c6164934d01b500be1658be6805b00b40178067045e08840008040805f00bc01683ad075e0e743d587d10f9a10143d28031007e021c0038029195a329c2f9876b0b520e342788001197a11cc1358c9c807f09e4132801f28a235cc0b58df905e205e420c94950faa10c446181ef1152537446c403197a6007c60c402f805a0e74037402d8f9a0364016808d00620e8c17c8d3c805b034405b802f007e00c406c876d07461eac01b87cd01ba001c000801b1a22348c016881681a300c41d184f1006d02de00280418f56102c20290a0805f00c41d180b701a21f3469984f70bd200bc01284310816010206ec70d0d2a014427e83f10f15034601883a30f9a346a05bc031074600da01fc031075e0e8c3e68bec80631f4406c83a3073a020c06880b7004a00fc30f83e523520e2c0189459057a164430f91a9102e3c6caf085a31a1a347c69385db00f900fe1d180b7004a020c3e8879d01b21db41ce83e705c20da4945929d250a03bc8f480e30b22088408481ef1a2e34bc15e95df007d02de06880d9073a1bd405b819507f6037415e85f70f3a1db426a81b481bb065430f87c081a30ebc1d187d117d2571c041879d01b21db41ce95e1080603441f340d981b21f443a040d983ca1ee40f380290442018418d40c98c3a054a061c0f506d23e2a02fc64100bd02c62d1861702a5020e6bf8083088a02943e28611088a020c5d49281018611143e180832c1a135c0b586f7171a2edc0588ba08187135cb0692810106030c3e187c5088a184406c80dd257e032437b879d01d22ea45a08129041a2edc5d08b8d1ca24032074c6010f4e2ea45b8879316822edc5c68ba104be190c24580e910622d5c2ba857681bb135c85440c3a502020c22287c501b2029406480c314262d0406e87ab081244ba06ecb63176e23a45b840c9888a020c06184d7250258340648b630f861f1437b86010c2203745b88b41014a2ea45db8b8d174203a48ff8b5681d30e9c3b082dd032103763e2960d01ba4b3ca1140ddac1a51ac3e280d912e20b3a064c08301864a0426b9389056a02943c9833314262dc45a08ba9176e2e3412f84a709161ea492140c3888a019a041c71900ce1c64b06800b01060246074933081071c643e280d92c1a002c041811d27124a0406180910fde1db43b584dd1e6a009c49a9563052606c2048c7190f8a1f0c364938909ae4cac06483bf2b960dcc06e87d10121020e08e87c30d924e2438c84d7049a094404180c9018504763e186c92712583400587192502135c3c7811d08fe030c7dc86a10a02093c064411d8f1e11fc7ee40c39afe135cb0692810f8a18043e881f103ba07e40d5811303d21e5c24589ca814f1a4c05340b38e264b0478a80b30f3a06ea033c0671e2a3eec059879d0186047438992c1028e2ea45b1819703770ed425e945b04263e5421788d90242148a0cbcba10a122e343c98b57075a1d84af48b8104f22cbc0458bb0823b04740a3c7d100cd047606180671e2a3eec0598ba1176e2ea45c680771e2a3eec5c680b31752030c5d086031682019c13c83b917024c2c83d897d16c501de245864316821c2c3018b2f0c4e01dc4708b992c0e49b2061cd1d0b460e22033cfbb014a019c68e840f0711019e7dd81e9014a3c540f880b303ba122c0fc800b0c0604741f081e3028e06ac0338207235218e43898f150f3a34dc3b5926d089619c49d7825505ae105416181970376030a103cfbb03f204741f081e303d23c540f880b303ba122c30181470356019c09f82db0efe14243cb81c3020a19040458731022609e411c40678e263c54059879d0eda0ed425e808d28b6148c109838f1f2a019a0a3c70b043104767dd8f1503e207a438580b303ba4a043e181ab0d9249a409f89eb03c64afc0b580b081fb1d2c10387890ce23bec16b8231036500960128d0b0f9a0472012cb690c3e00947ce8d06804b1f4408e401b801e053c1328d2b074603f4659814719da009417c801b000e0ac4a868dc8828f03f465982e1001e1db494586ab09f60d1c2c8868505f2006c27b85031bc60ac40a38d6284cb003c07e8cb304c70ed400f40fd801e053c1318c0b05ea099407e8d630dca0eb43b08007008e00a46e487ad056224742d4838d09e249dc4f6805084cb34ac132825f18cd09ae223915484cb34ac0a783ad04ca1c4493d89210fa237b40a78de3008e2092132cd2b079a319a131c265123a03041314265829e1f441328dec84c7098c6334265829e1b9c1d68761008e1eb2131d4431bc500ee003803b0c7d0156342805484bb001c044418d82b2)))) (q (q (ReplayFast.packedGroup 6 0x1640b5805f02f606041e78387125e0b6416e91df038e042c1df800906560da494291e903de03ec0b98d05007a04c2072c059014305fc0524085814a05f402c406180b205ac0c081710142058c3bb8609010a053428480610a4d0216042818900b10286042805f01b205ea042c17100b205ac0c08159014a02140a6860309164e6c46188c90fc649ec49680c302c602840e3929f02dd028602f817b07ca06041d485750141030e3bb8707079e1ef2042c17f00b3017c0bd805902c6020c1f280a480b302140c080590c0a053412280a480b302143ef808503021ddc02f817b029a016405283df02de0564ae1892b018613a409895bd02e5030e24484e9026101660428059014a1874256408582de05c407281590e0e0604304877700b21ef449391af253e071c061810128b202941df808529aa46dc0a6813121ba03ea080c05f02f61c1c0c086090eee1ef449391af253e071c17080a5059e0da4737849881cb1c1c0c086090eee01643de8929018602943ca805f02f60f7c174946f2be609a416782231e0e4b2409d835506ba071c07d82031f1614143b390d9089a405a061c20d014a0604304877700be05ec0b789090216030c2a181588187060430487771212042c38381810c121ddc3de8927235e4a7c0e3892b077e05cca1494d5026101be30980c280bf017c052806f1f76058a050d281029501be0b783dd030201bc0a686050efe1c243de892900be02940be85090f2a0284a2890f1038e0b6408240a183021dfc02f806f029a1814052816f01420f7438487bd125648540be87950666042c16785e301d602ec0d9899b03a218740b8848b296a05ca050c3dd0e121ef449580c107720ed408581c7288605ca037c79500be0dd405281810efe124c30994e300de05bc09883b90e7e1c24ae1810b059e088c0b8892b04b23c84a55405f820204c40728181014a058c087833302b20f640c6877f0212071c02f814d070e05ac08981710c3a575c092810d01f6215c2eb88c30e5a0282089c3d92b661c1c49390dd235e03ec26391b7077e042a02fc3d91cea091407d805f02e1043e3028609029a09140b84109873e1dfc193816e82030ccc072815902c60f643cc818d014a06043bf94db029a14241c3860502d604044948927235e131c0859469038e04161078172820313ac0b7405fa8be24a402f817281cb029478d817102b2060430f816f0fca46a40a540e184661ef2061c17f03a902f692384b51b4d02a63bb8208812f0d4405e4069877e2d5a031c06301060102014c01b015236dc01481be80c70ff41fc83ff00c6020c04b87cf0f9a1eec03084fb00d218e431e80012145025e041806307fa0fe41ff809709f601a42f98005003e18f42f4821480d3011c8509097000209442d785a90b6201a407080e5039e030c0d840978106018c1fe83ff012e064c7d1800f02021f4400281a9059e0f4484b8cfd0bb2062c0bc4101810608f41ca81930106062c0df409f89e218ec98c81d480c7018c0be8097810600dc1e681a880c705f403a808302fe05ac1fc83ff0036011c27b806b020e043c002811b21420da4071926d00c501ce284808a80d708fc19283d5030901860b1805987aa05ba020c017039500c6030815e803f18f411840158dca005200bc01f002e011c003803101c6017400286390016027c2f4824b093100c602380510c7a012431d805d06d63e743f883eb2162104c897401f803e0e7400b84f7008e1ca402885b10c7a16bc19781450d560f9c0ab80831ea20414278809f025a06b408981e301d208cc480401f803e042400f801709ee011c00384fb0b5216c431e85af065e08dc85583ff0822456c8a483ed04a23e7402c8096803f005c02380db000218f42d784ff0c760d140268f9d04761fc41f5915a802f005c394801701c601ac06d401780d613dc27d80510b5218f400b84ff0092007c01880db0f0a0a2444640178c7a16c40358047053a005c020856b005a007c87381012155005e2d484f7000e054400b802d0209005e04f812d03f207a40ee80170eee26ea035c4f7000e01ac039811d013e04b40fc87950eee04a402885b10b5e0cbc08981e90dd20f5412c84f101d2095c242945f121224ac10694e704c206aa094c72900d50476039806b073a0414084c72900a1041627b87cd170a001c5d280470b2216a40a8875f00e2141448d88a90d8a14c2039c06b0e520884028406b808e01ac07180730082001402e407380d6038c34a8685073a13dc0038d3702a205d43e68105025a07e40d58fd911a6234448684f101d101ae023800700a256bc31e85af0c7613fc278804900ba3e74123804d049a09b41f780730486517403540e38f0e000202ec8952142104c88d400b808208b402080b10082029400580e300ba1e22071c041014a038c30881dd1e2a03a40f4876d020a190436b8067027e06b411d82dd013101763428041014a3c5407480e30c2207740f481050c821b5c02e825f00ce06b202ac77f1101010669281dd00823e7427b81c3020a1804096859500aa442a07ac0b7039503a60f880e90f9a2e42074c0e903e203d45c6802d008213dc3e0936f170e18041e18b8a81eb1f440f840e981061c3c3df8b8d081e03a2077cf9d014a00b47ce80b1174246a45db877b0c863f245c68b410f8a0f240778685121a238403391af2ba6) (ReplayFast.packedGroup 6 0x643cf85e901da18fc011802702c24c640a1800929b205fca74806f0b9e23341a988290da207b412780570092019419181ff0025015e0d881b3052602e2027c5e903b6009ca42863e8033183c01f80c309d213cc27690eb0eae0bcc2f487df0e7e47142d8804f01b6015c00c8345033a0cb202bc0db0eae533c06a826701a607b402b80a281b707ec0fe8110816302c400540d5828a2232067c0b7008d027e3e887cf0281025e0e9800a80cb074404b81d480271f3c00b808d014e1f441e4800b02be1b74160801307be4a2c35582e106d2066c23d80ab046a1a1412c809f29b6091412080650085027e02080eb003600ac04f82492c1e39bc8318499082216d4830409f8b6200f2009c017013e0234053847b07d20a5c1da80130056036c1b7803c813f005c3e8815f058211ec1f480eb076a26f484b404181d6017200bc3d70017002c3e880168017002c02040918e320242001c09f000500a60148002819b038c0014017802e000a01dc03b000500be01780028193098c001400f8e32003a061c71902a5011e023800280871c6402140b78e32049a000c00100050146028800281671c6420a4007800e000a058d5e1000502be38c81a8815b068c00140a78e3205e2052c5830005028638c81a481330cbc00140958892000a049d5af0005022e53f800281131c64521408785a6000a042c4f7000501f69a6800280ef47cc001406d80da000a034c4650005019e9c8800280930124001406389f6000a030c6950005017e394800280b31c9400140558e42000a029c6ef0005011634e8002807f13c4001403989fe000a01bc037076e00e401687cd000e13dc6308c49007e098c63384f1184609dc6294039807204547d083e303360f7c0dc8779079200dc066819f04f6011c00382050d7607da01cc03904c600da01cc03700720edc0cd403984020eac01c81f7006e011c27b812f007e0814284860520ea1f8c49684f10eee0114070403f8bd2070406e4039800e00de03381a880671824061402baa62094a00cc07b00310056016818680270ed401c400981aa045a001c015002605e400485a9019200540018042802b002400180131e3600546bc4009800603a478a81ca800700cc0e580090066004c5cc800317621d7432080b7174214240338b710f2616a401b8875007e2d8c945802a807f0b7c02a40378066000c0048bb10dbe19040338b7110062d02019c013001200cc016817900a6019c30f8d392352345c66f88e91b7100ce01f80590c3e1dac2d4805f09f213d40048033012a00dc0309239001237e4320802d00061e341c1804d18ea207404c405f80b2187c7c98009024e1f3400180091bb200b4af4875d1bf101662d48152807f018401f805f00a6018c03495b9168216a494582730006122c26185b3002a376469e8cfd00b217cc09091f9019e142412d83cb052a405448c825506e210ec0b580ac80c700fc0308069007e018c029406998ea3eec5a0406380c216a43b58063010600541e48b7116ae089c5d84063810e34f43c483131bf1017e016800880a7004c62b403f8006122c009870b007e014c6d18b990c060024373827300260b3c053802d0f9a370430f8d391f763c8466f837b1a2d014e01f805f00c2000c00a8273059e00243c98dd90a1203ac2d480531a7a0bb40be8cfd063e33040458df880a709cc2d4876b001200b438586e70006122c1e68df900a61904043837b251633f202fc273007e096438580090006122c3c98ba108ee00b42d487cd177a020c03b8bb7176216645ab80b3027900fe009803f01ea2e6201fc013007e02c40bc403f8b3e085a015cb57253e2d02001c03f00be00ac00980031731017e0e5803f805639d4015801300121f340578dc08057003c5d48013056200562d48092802700243e68009005a00ac01f8015002601161e48062802b002401682450c3a006c0a98591008a13a400a8d72808b00140044013807e00ac0098009005a0114015803f001200b404480090036367402c92390ff901166ce800929b607046b98d3d0bba1b94038873d122a548463a4013808a1e7c2f48613048a05fc0bb94db29d21d240098152808b002400785d9008a017c0308d3d072e02246ec40618f9a002202fc3f50011011600483f502fa002400780450f9a0b3c004802d0a0e17643af879328f630640758f1d224e434c04483b5122a37649c58cc0808b002429294510f9a011201fc02b0012019c69c8f1b0c3e46a4057803f0bb2318c6f28d2719d236243f280b11b8900fe0578083026a164430f91a91e3634e40048089007e017c1cb8d271a1a01f440b405f99ae33dc03e8ce8807f00240168ce51a3e31744748dd28057017c0e5802b1752019c5b88009005a3c540748b4112662ec2015c06716e2020c1e48009005a1d7c2f482bd04520c2430882ff005605ac07491a9174223dc5db845f0a0a00fc3bd8447122245a416e806880bf002402f80670455017e00485d9175217745c0885917421e4c5b8805f16ae1f3416e8bbd010653049b783c902d61c4c9688379176d017e00485d9175217745c088590f3e1db40e58083057a4dbc839861108060f9c38980ef06d21aac2d781490d4101664ed94791b390026052808900b20024050814c8013002403081810c0a017a004c0610012017e78a8162801303940a6808502b2)) (q (ReplayFast.packedGroup 6 0x1440048019000a222431c8499000e005a004c00f007e0214023800100a60142001c00f008e002c0248003001e015c17a80510b5200a2001c00b00920024009862f0005004e009800b009200543e6800f000e073200ac00f0f9a004c01580150916001c04281e103ee009400e80fe802b003c00381f28027003c005804900120bd43bb8013073a497401f801f0a121f3403191c10029007e016804d03b1004e0058049003e0084009800f0016012402b82f5010a01442d480250b220ac401f87670a0a009c1d8891b122a22a4491853128be1202013c049004e23d40ec4021801e007c3bb855f00ae1424302808500a216a4012802120ea00fc3c587e30eb624b4923806301c1007e2af800b0092000a009c035003500260078057000e014400980110c760022009c00f003e001c02b80510b5200842d8863d0026011c17a814501320154030912f216210348a6401f8016003c02b805105ea16a431e80e7000e007c2d8803f00aa037c31d81d680af003c0158057019a001c02380850032005c444805d0c72126200ed5bd0039015e0158005801e03340238085000a014e444805c809b079c1cf81368097003c042400d801e00340338052801b002c024800f001a001c026400d8abe00ac00b800f009602140328025001a015a036c779015101ae2d982250a0e03e2034c00f008d019e93680cd1a6d008e0348022802f01a400b406580d20192031c06900d500a60348028803701a400d406180d2041a02fc0691619016e03495d080b301a4972405780d2084202ac06907d1014e03481c4809b01a40cc404b80d2053a022c0691ba1010e0348d94808301a468d403d80d235f201dc0691b4d00de0348c5a806b00dc005402f80c21aaa015c00f007d008e1588b0d0179008631e800f02ce1e1c02d808b01261e14031806d007218ec04280b106d60dbc12680090afe136400880d500fa014c1f481a1012d007e14e80118016000e007817d005600441ef8a7d031e0ba4af986c100ce000c028800115b60d52008c00f010a05f401587a1003e00444cd81b10042014402c80550a6d00860d880852a36008405c4011801e00e4007801f007e0214064817d00561e8401792f5019606c4010826f013a0044011402f8056003c00f804702fa074431d805100024c3402e402b801e0ee4134802f005602c4003801f0192002c0be803f018a4b0c0d980cb1336074431d80fc8057003c1d982e907720364134802f00260134015878f0076017c056402b84d20ee40178013009a001c17483b3018e012ca42807706b1004e02285af00a1003e00587d1001e149402b87cf009206fc02b87cf0092006c007825d2ba21f440cc801300de0efc0c2803529aa13a40b5821102d2005c05a86410ec6122c2df81b702ba230a013c04902a9004e0098057001e14943e887cf02be0124061816d0582006c013861d02d2122c021802b010201e41c181be8057015c02487cf001e1f4401e8035005601bc84b804107fe0dcc1ef912e80871f3c061861d02d218040248065043a09740cc815f0dba01ec03f8043030a096cac6818302b61e22021c0490a4a010a009c057001e14943e887cf0092004c055804380de06fa009c00f00ae01243e787d10a4a06fc3e887cf06ea00d42d7801308f603cc27c8344806306bc0e4400f8f9e010c02480730c3e00c400d848b001d010e039861f0062010a039c10d010500c604185f30c3a471a00bc21b02d20664301801a801f005c00780ae802f035c0688082801f020c7c983d70f9e003c04180750fa2027c0218199011e060c04489eb0141003e04180750fa2023405187cf002e027c0cc808f009216a469b80910156087400780b31f5e00c4039821081471f44050c7cf07ae06da046c0750fa253cc04687cf011f0f3412f879906ea1bfc04781410b8221d4ab28210811b020c044c2ed0155020e1eb80a680eb1f4403a8013011a1f3c04181c480eb1f44037808d01ee1f3c0538089006900de01b807480df5154037408986ea015c04180b507cd01be009953280cb1db43b581be806b005c01a86ff033500d600b8025001601240a7803502d606140cd825f0db608fc032808d0cde0712032c16b030a097c24486db0282023c16e806527cd00d600b800b03360614012823f006a01963208210806b0afc12f8049029e12243cc86db234e00d4419885110ea22ac462889b055e4a7c05d8141011a071442b860103aa004c1df80bf04210096012806502ca01a602b800a80cb002c032802d004a1f440238049000e358c01f82a91a9240343f1891f138101963e880b0806f0f5401b40258f9a002c050806905520124095860500de00943bb8065024604bc2758929124e49fc8d7929f023e0efc94287cf0eda142404480950605028608c8049025604bc0378025074201a415486050eee019409184eb121206f4494820d24fe0226170836906b2152c945406f80d20aa43bb80650246002c0248549076604ac097811f02321814ae1892b0182510c08140698142001a032c06900ca0aa2034c7b900d202dc01f40698016012409585090f7204cc067849080cb1f3c003405787ae02c2029c05300d20a6a027c76d012901263098008804f0224986878e8047029402840198012184c0054009801217a415d4009801200640ed8023263257240054009809e) (q (ReplayFast.packedGroup 3 0x41d4397809b006d001600187cd00960094034800f005a01c448d88a90ebe016c00d8005001616442988431008a57a401f80428007002400182b08013003c008800d00960094034806b001203dc07c83cf0eee470401f80f08007000c007800d000a04dc0e6876d0eee0894015801702aa002c2c8801103b200cc494927f012a00c2005c00f00a200e40434009801e01a4035803f002e215c46187e324fe24b40088003001a00240ef81f503c212443bb945f04160f241b340098006003c00683cf087e00240f981eb034e1ddc02740098006003c00683cf2b6600cc036821f005e04e2002c5b10003003c042803f0002) (ReplayFast.packedGroup 1 0x616a400040038032003c003800f0096009403480030dca00b43e6801b000a00ec02c8011008200fc02f803d0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34290 : (runProg 6 (evenMask 217) (s34290,get4 s34290 0) p34290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h104 h112 h114 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34290 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7074 u80 80),(R u1 Z6 1)⟩,⟨Z901,Z4311,Z901,Z901⟩,⟨(R u32 Z1617 32),Z5156,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2401,Z5868,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z172 68),Z3627,(R Z7414 u80 80),(R u68 Z172 68)⟩,⟨Z1101,Z4545,Z1101,Z1101⟩,⟨(R u68 Z1864 68),Z5335,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2663 u123 123),Z6194,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z3830,Z7578,(R u65 Z428 65)⟩,⟨Z1305,Z4705,Z1305,Z1305⟩,⟨(R u104 Z2079 104),Z5522,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u53 Z2817 53),Z6453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4145,Z7791,(R u78 Z631 78)⟩,⟨Z1470,(R Z4998 u15 15),Z1470,Z1470⟩,⟨Z2226,Z5721,Z2226,Z2226⟩,⟨(R u124 Z3092 124),Z6740,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,Z7132,(R u65 Z28 65)⟩,⟨Z958,Z4380,Z958,Z958⟩,⟨(R u65 Z1703 65),(R Z5206 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6002,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z219 65),Z3683,(R Z7440 u80 80),(R u65 Z219 65)⟩,⟨Z1128,Z4582,Z1128,Z1128⟩,⟨Z1924,(R Z5376 u114 114),Z1924,Z1924⟩,⟨(R Z2715 u114 114),Z6262,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u78 Z485 78),Z3879,Z7644,(R u78 Z485 78)⟩,⟨Z1330,(R Z4906 u15 15),Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z5557,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2891 104),Z6481,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u78 Z686 78),Z4176,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1502 32),(R Z5025 u15 15),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2271 124),Z5753,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6799,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3503,(R Z7200 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4418,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u114 114),(R Z5248 u87 87),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3735,(R Z7472 u80 80),(R Z303 u15 15)⟩,⟨(R u32 Z1197 32),Z4618,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1975,Z5414,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R Z6322 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z541,Z3971,Z7678,Z541⟩,⟨Z1364,(R (R Z4933 u15 15) u87 87),Z1364,Z1364⟩,⟨Z2167,Z5653,Z2167,Z2167⟩,⟨(R u57 Z2928 57),Z6544,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z745,(R Z4222 u87 87),Z745,Z745⟩,⟨Z1544,(R Z5061 u87 87),Z1544,Z1544⟩,⟨Z2323,Z5785,Z2323,Z2323⟩,⟨(R (R Z3258 u123 123) u128 128),Z6864,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3569,(R Z7295 u80 80),(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),Z4508,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1818,(R Z5284 u87 87),Z1818,Z1818⟩,⟨Z2585,Z6139,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z366 68),Z3786,Z7510,(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),(R Z4674 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2016,Z5471,Z2016,Z2016⟩,⟨(R u53 Z2759 53),Z6390,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4105 u15 15),Z7741,(R u68 Z581 68)⟩,⟨(R u32 Z1395 32),(R (R Z4960 u15 15) u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2190,Z5685,Z2190,Z2190⟩,⟨(R u57 Z2953 57),Z6622,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4277,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1592,Z5100,Z1592,Z1592⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z5826 u114 114),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3335,(R Z6939 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,Z7082,(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z4337,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5170,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2418,Z5962,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z176 1),Z3642,(R Z7421 u80 80),(R u1 Z176 1)⟩,⟨Z1108,Z4552,Z1108,Z1108⟩,⟨(R u53 Z1879 53),Z5352,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z6208,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3839,Z7588,Z440⟩,⟨Z1312,Z4714,Z1312,Z1312⟩,⟨(R u57 Z2095 57),Z5530,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z6458,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4150,Z7801,(R u78 Z635 78)⟩,⟨Z1475,(R Z5003 u15 15),Z1475,Z1475⟩,⟨(R Z2238 u123 123),Z5728,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z6752,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7142,(R u65 Z32 65)⟩,⟨(R Z968 u87 87),Z4388,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1720,(R Z5217 u87 87),Z1720,Z1720⟩,⟨Z2442,Z6022,Z2442,Z2442⟩⟩,⟨⟨(R Z250 u14 14),Z3710,(R Z7445 u80 80),(R Z250 u14 14)⟩,⟨Z1146,Z4587,Z1146,Z1146⟩,⟨Z1942,Z5386,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z6286,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3883,Z7649,(R Z515 u15 15)⟩,⟨Z1336,(R Z4912 u15 15),Z1336,Z1336⟩,⟨Z2147,Z5564,Z2147,Z2147⟩,⟨(R u104 Z2904 104),Z6494,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z696 78),Z4186,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1509,(R Z5032 u15 15),Z1509,Z1509⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5762 u114 114),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u64 Z3173 64),Z6822,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z7231,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4477,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,(R Z5257 u87 87),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6092,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z329,Z3741,(R Z7484 u80 80),Z329⟩,⟨Z1221,(R Z4628 u114 114),Z1221,Z1221⟩,⟨Z1995,Z5427,Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R Z6334 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4058 u15 15),Z7693,(R u4 Z548 4)⟩,⟨Z1370,(R Z4940 u15 15),Z1370,Z1370⟩,⟨Z2176,Z5662,Z2176,Z2176⟩,⟨(R u121 Z2933 121),Z6562,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z749,(R Z4237 u87 87),Z749,Z749⟩,⟨Z1553,(R Z5072 u87 87),Z1553,Z1553⟩,⟨Z2336,Z5795,Z2336,Z2336⟩,⟨(R Z3263 u123 123),(R Z6886 u80 80),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,Z7366,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),Z4512,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R (R Z5298 u87 87) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2622,Z6154,Z2622,Z2622⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3795,Z7527,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1274 121),(R Z4685 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5484,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u53 Z2763 53),Z6410,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4114 u15 15),Z7750,(R Z595 u80 80)⟩,⟨(R u124 Z1424 124),(R Z4967 u15 15),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2198,(R Z5697 u114 114),Z2198,Z2198⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6646,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4289 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5111,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5831,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3351,Z6967,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7093,(R u65 Z20 65)⟩,⟨Z935,Z4361,Z935,Z935⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5181 u114 114),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u112 Z2430 112),Z5975,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R Z7426 u80 80),(R u65 Z202 65)⟩,⟨Z1116,Z4558,Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z5359,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2691 u60 60),Z6224,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z462 u14 14),Z3866,Z7601,(R Z462 u14 14)⟩,⟨Z1316,Z4719,Z1316,Z1316⟩,⟨(R u121 Z2112 121),Z5541,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2835 117),Z6464,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z640,Z4158,Z7813,Z640⟩,⟨Z1487,(R Z5011 u15 15),Z1487,Z1487⟩,⟨Z2242,(R Z5739 u114 114),Z2242,Z2242⟩,⟨Z3105,(R Z6781 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3481,Z7156,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4400 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,(R Z5223 u87 87),Z1729,Z1729⟩,⟨Z2446,(R Z6042 u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u78 Z262 78),Z3719,(R Z7457 u80 80),(R u78 Z262 78)⟩,⟨Z1154,(R Z4597 u114 114),Z1154,Z1154⟩,⟨Z1949,Z5395,Z1949,Z1949⟩,⟨(R u53 Z2729 53),(R Z6302 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z523,Z3902,Z7657,Z523⟩,⟨Z1340,(R Z4919 u15 15),Z1340,Z1340⟩,⟨Z2157,(R Z5575 u114 114),Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z6514,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4196 u87 87),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1518,(R (R Z5043 u15 15) u114 114),Z1518,Z1518⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5767,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3206 u128 128),Z6832,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3538,Z7253,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4489 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,(R Z5266 u87 87),Z1802,Z1802⟩,⟨Z2573,(R Z6112 u80 80),Z2573,Z2573⟩⟩,⟨⟨Z334,Z3763,Z7492,Z334⟩,⟨(R Z1231 u87 87),Z4636,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u104 Z2004 104),Z5450,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2751 117),Z6350,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4080 u15 15),Z7708,(R u4 Z557 4)⟩,⟨Z1379,(R Z4944 u15 15),Z1379,Z1379⟩,⟨Z2182,Z5670,Z2182,Z2182⟩,⟨(R u121 Z2941 121),Z6585,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4246 u87 87),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1558 32),Z5086,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2346,(R Z5806 u114 114),Z2346,Z2346⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6905,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,(R Z7399 u80 80),(R u68 Z164 68)⟩,⟨(R Z1070 u87 87),Z4521,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5305 u87 87),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2635,Z6170,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z396 1),Z3805,Z7559,(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R Z4690 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5495 u114 114),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u117 Z2787 117),Z6422,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4120 u15 15),Z7772,(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),(R Z4975 u15 15),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R u121 Z2979 121),Z6690,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z873,Z4297,Z873,Z873⟩,⟨(R Z1605 u87 87),Z5130,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u112 Z2386 112),(R Z5853 u114 114),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3357,Z7005,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z7111,(R u65 Z24 65)⟩,⟨Z942,Z4368,Z942,Z942⟩,⟨(R u65 Z1689 65),Z5189,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2434 112),Z5994,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3675,(R Z7431 u80 80),(R u65 Z212 65)⟩,⟨Z1124,Z4569,Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z5369,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2700 124),Z6242,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3875,Z7635,(R u78 Z472 78)⟩,⟨Z1325,Z4731,Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z5549,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z6474,Z2859,Z2859⟩⟩,⟨⟨Z651,Z4169,Z651,Z651⟩,⟨Z1498,(R Z5017 u15 15),Z1498,Z1498⟩,⟨(R Z2266 u60 60),Z5745,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6788 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,(R Z7190 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4408,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1760,(R (R Z5229 u87 87) u114 114),Z1760,Z1760⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6054,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩⟩,⟨⟨Z277,Z3729,(R Z7464 u80 80),Z277⟩,⟨Z1186,Z4613,Z1186,Z1186⟩,⟨(R u104 Z1962 104),(R Z5407 u114 114),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2737 117),(R Z6314 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z531,Z3954,Z7668,Z531⟩,⟨Z1349,(R (R Z4923 u15 15) u87 87),Z1349,Z1349⟩,⟨Z2161,Z5580,Z2161,Z2161⟩,⟨(R u57 Z2921 57),Z6534,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4212 u87 87),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u78 Z1534 78),(R Z5049 u15 15),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2318,Z5779,Z2318,Z2318⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3546,Z7263,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),Z4497,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,(R Z5275 u87 87),Z1814,Z1814⟩,⟨Z2581,Z6124,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z345 4),Z3780,Z7503,(R u4 Z345 4)⟩,⟨Z1235,Z4645,Z1235,Z1235⟩,⟨(R u104 Z2009 104),Z5462,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2755 53),Z6370,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4097 u15 15) u114 114),Z7733,(R u4 Z564 4)⟩,⟨(R Z1391 u123 123),(R Z4950 u15 15),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2186,Z5678,Z2186,Z2186⟩,⟨(R (R u121 Z2945 121) u123 123),Z6602,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z757,Z4254,Z757,Z757⟩,⟨Z1566,Z5093,Z1566,Z1566⟩,⟨Z2354,Z5813,Z2354,Z2354⟩,⟨Z3323,(R Z6932 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,(R Z7406 u80 80),(R u68 Z168 68)⟩,⟨Z1093,Z4533,Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z5325,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,Z6182,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z3823,Z7569,(R u65 Z421 65)⟩,⟨Z1294,Z4696,Z1294,Z1294⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5501,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u53 Z2807 53),Z6440,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4130,Z7780,(R u78 Z626 78)⟩,⟨Z1461,(R Z4992 u15 15),Z1461,Z1461⟩,⟨Z2217,Z5713,Z2217,Z2217⟩,⟨(R u57 Z3012 57),Z6719,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z888,Z4306,Z888,Z888⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5144,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5859 u114 114),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R Z7077 u80 80),(R u1 Z7 1)⟩,⟨Z911,Z4312,Z911,Z911⟩,⟨(R u32 Z1618 32),Z5161,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2412,Z5871,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z173 68),Z3633,(R Z7415 u80 80),(R u68 Z173 68)⟩,⟨Z1102,Z4546,Z1102,Z1102⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨(R Z2665 u123 123),Z6198,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z3833,Z7579,(R u65 Z430 65)⟩,⟨Z1309,Z4706,Z1309,Z1309⟩,⟨Z2083,Z5524,Z2083,Z2083⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4146,Z7794,(R u78 Z632 78)⟩,⟨Z1471,(R Z5000 u15 15),Z1471,Z1471⟩,⟨Z2228,Z5723,Z2228,Z2228⟩,⟨(R u124 Z3093 124),Z6744,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,Z7133,(R u65 Z29 65)⟩,⟨(R Z964 u87 87),Z4382,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1706,(R Z5207 u87 87),Z1706,Z1706⟩,⟨Z2439,Z6010,Z2439,Z2439⟩⟩,⟨⟨Z225,Z3684,(R Z7441 u80 80),Z225⟩,⟨Z1134,Z4584,Z1134,Z1134⟩,⟨Z1929,Z5378,Z1929,Z1929⟩,⟨(R u53 Z2722 53),Z6266,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z490,Z3880,Z7645,Z490⟩,⟨Z1331,(R Z4907 u15 15),Z1331,Z1331⟩,⟨Z2131,Z5558,Z2131,Z2131⟩,⟨(R u104 Z2895 104),Z6482,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z687 78),Z4181,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1504 32),(R Z5027 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5757,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3158,Z6804,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3505,Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4420,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z5250 u87 87),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6076,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z316,Z3737,(R Z7479 u80 80),Z316⟩,⟨(R u32 Z1200 32),Z4620,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1977,Z5417,Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z6324 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z543,(R Z4052 u15 15),Z7682,Z543⟩,⟨Z1367,(R (R Z4935 u15 15) u87 87),Z1367,Z1367⟩,⟨Z2171,Z5655,Z2171,Z2171⟩,⟨(R u57 Z2929 57),Z6550,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z746,(R (R Z4230 u87 87) u114 114),Z746,Z746⟩,⟨(R u78 Z1545 78),(R Z5063 u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2325,Z5788,Z2325,Z2325⟩,⟨(R (R Z3259 u123 123) u128 128),Z6867,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,Z7332,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4509,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),(R Z5288 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6140,Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3787,Z7514,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1268 121),(R Z4676 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2021,Z5472,Z2021,Z2021⟩,⟨(R u53 Z2760 53),Z6394,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4106 u15 15),Z7743,(R u68 Z586 68)⟩,⟨(R u32 Z1406 32),(R Z4962 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2194,Z5686,Z2194,Z2194⟩,⟨(R u57 Z2954 57),Z6634,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z833,Z4280,Z833,Z833⟩,⟨Z1595,Z5101,Z1595,Z1595⟩,⟨(R u112 Z2375 112),(R Z5827 u114 114),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R Z6942 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7083,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R Z4345 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5171,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5966,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3644,(R Z7423 u80 80),(R u1 Z180 1)⟩,⟨Z1110,Z4553,Z1110,Z1110⟩,⟨(R u53 Z1885 53),Z5353,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,Z6214,Z2670,Z2670⟩⟩,⟨⟨Z450,Z3841,Z7589,Z450⟩,⟨Z1313,Z4716,Z1313,Z1313⟩,⟨(R u57 Z2097 57),Z5531,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2822 53),Z6460,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z637,Z4154,Z7808,Z637⟩,⟨Z1476,(R Z5004 u15 15),Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z5730,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z6756,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7143,(R u65 Z33 65)⟩,⟨(R Z969 u87 87),Z4389,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1723,(R Z5218 u87 87),Z1723,Z1723⟩,⟨Z2443,Z6030,Z2443,Z2443⟩⟩,⟨⟨(R Z253 u14 14),Z3712,(R Z7449 u80 80),(R Z253 u14 14)⟩,⟨Z1147,Z4588,Z1147,Z1147⟩,⟨(R Z1945 u40 40),Z5388,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2726 53),(R Z6294 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z517,Z3884,Z7650,Z517⟩,⟨Z1337,(R Z4913 u15 15),Z1337,Z1337⟩,⟨Z2149,Z5565,Z2149,Z2149⟩,⟨(R Z2907 u128 128),Z6502,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z697 78),Z4188,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1511 32),(R Z5034 u15 15),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 Z2282 124),Z5763,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u64 Z3174 64),Z6825,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3533,Z7233,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4480,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,(R Z5260 u87 87),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6094,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z330 u87 87),Z3749,Z7489,(R Z330 u87 87)⟩,⟨Z1224,Z4629,Z1224,Z1224⟩,⟨(R Z1998 u40 40),Z5429,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2747 117),(R Z6338 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4068 u15 15),Z7695,(R u4 Z551 4)⟩,⟨Z1372,(R Z4941 u15 15),Z1372,Z1372⟩,⟨Z2177,Z5663,Z2177,Z2177⟩,⟨(R u121 Z2934 121),Z6570,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z750,(R Z4238 u87 87),Z750,Z750⟩,⟨(R u32 Z1554 32),Z5074,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2342,(R Z5802 u114 114),Z2342,Z2342⟩,⟨(R u64 Z3266 64),Z6887,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,Z7367,(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z4513,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R (R Z5301 u87 87) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6158,Z2623,Z2623⟩⟩,⟨⟨Z387,Z3799,Z7536,Z387⟩,⟨(R u121 Z1276 121),(R Z4686 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2059 104),Z5486,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2781 117),Z6414,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z599,(R Z4116 u15 15),Z7759,Z599⟩,⟨(R u124 Z1429 124),(R Z4969 u15 15),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2200,Z5698,Z2200,Z2200⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6674,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4290 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1602 u96 96),Z5113,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2380,Z5833,Z2380,Z2380⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7107,(R u65 Z21 65)⟩,⟨Z938,Z4362,Z938,Z938⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5182 u114 114),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u112 Z2431 112),Z5978,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3671,(R Z7427 u80 80),(R u65 Z206 65)⟩,⟨Z1119,(R Z4565 u114 114),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z5361,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2692 u60 60),Z6226,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z464,Z3868,Z7602,Z464⟩,⟨Z1317,Z4720,Z1317,Z1317⟩,⟨(R u121 Z2115 121),Z5543,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2843 117),Z6466,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z641,Z4160,Z7827,Z641⟩,⟨Z1495,(R Z5012 u15 15),Z1495,Z1495⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z5741 u114 114),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6784 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3483,Z7165,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4402,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R Z5224 u87 87),Z1735,Z1735⟩,⟨Z2447,Z6046,Z2447,Z2447⟩⟩,⟨⟨(R u78 Z263 78),Z3725,(R Z7458 u80 80),(R u78 Z263 78)⟩,⟨Z1155,(R Z4600 u114 114),Z1155,Z1155⟩,⟨(R u104 Z1951 104),Z5396,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2732 53),(R Z6304 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z525,Z3910,Z7660,Z525⟩,⟨Z1341,(R Z4920 u15 15),Z1341,Z1341⟩,⟨Z2158,(R Z5576 u114 114),Z2158,Z2158⟩,⟨(R u57 Z2918 57),Z6522,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4198 u87 87),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1531,(R (R Z5045 u15 15) u114 114),Z1531,Z1531⟩,⟨Z2295,(R Z5775 u114 114),Z2295,Z2295⟩,⟨(R Z3207 u128 128),Z6837,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3539,Z7255,(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R Z4490 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R Z5267 u87 87),Z1803,Z1803⟩,⟨Z2576,Z6114,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z335 4),Z3775,Z7499,(R u4 Z335 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z4641,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u104 Z2005 104),Z5452,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2752 117),Z6354,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4084 u15 15),Z7710,(R u4 Z560 4)⟩,⟨Z1384,(R (R Z4946 u15 15) u114 114),Z1384,Z1384⟩,⟨Z2183,Z5671,Z2183,Z2183⟩,⟨(R u121 Z2942 121),Z6590,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4248 u87 87),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1560 32),Z5087,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2347,Z5807,Z2347,Z2347⟩,⟨Z3317,Z6910,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,(R Z7401 u80 80),(R u68 Z165 68)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R Z5308 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2637,(R Z6174 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z398 1),Z3806,Z7562,(R u1 Z398 1)⟩,⟨Z1282,(R Z4692 u114 114),Z1282,Z1282⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5497 u114 114),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u117 Z2788 117),Z6424,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4122 u87 87),Z7773,(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R Z4977 u15 15),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z6702,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z879,Z4298,Z879,Z879⟩,⟨(R u32 Z1609 32),Z5134,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5855 u114 114),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,Z7114,(R u65 Z25 65)⟩,⟨Z945,Z4374,Z945,Z945⟩,⟨(R u65 Z1694 65),Z5192,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2435 112),Z5998,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3677,(R Z7432 u80 80),(R u65 Z213 65)⟩,⟨Z1125,Z4570,Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z5371,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2701 124),Z6246,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z473 78),Z3876,Z7639,(R u78 Z473 78)⟩,⟨Z1326,Z4732,Z1326,Z1326⟩,⟨(R u121 Z2123 121),Z5550,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2870 64),Z6476,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4170,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,(R Z5019 u15 15),Z1499,Z1499⟩,⟨(R (R Z2267 u48 48) u60 60),Z5748,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6791 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,(R Z7191 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z4414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1761 u114 114),(R Z5231 u87 87),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6058,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩⟩,⟨⟨Z281,Z3730,(R Z7466 u80 80),Z281⟩,⟨(R u32 Z1187 32),Z4614,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 Z1963 104),Z5410,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2738 117),(R Z6316 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z535,Z3958,Z7669,Z535⟩,⟨Z1358,(R (R Z4925 u15 15) u87 87),Z1358,Z1358⟩,⟨Z2162,Z5582,Z2162,Z2162⟩,⟨(R u57 Z2922 57),Z6538,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z742,(R Z4214 u87 87),Z742,Z742⟩,⟨Z1535,(R Z5052 u15 15),Z1535,Z1535⟩,⟨Z2319,Z5781,Z2319,Z2319⟩,⟨(R u64 Z3221 64),Z6853,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3563,Z7273,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z4498,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,(R Z5276 u87 87),Z1815,Z1815⟩,⟨Z2582,Z6130,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z346 4),Z3782,Z7504,(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z4646,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2010 104),Z5463,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2756 53),Z6372,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4098 u15 15) u114 114),Z7737,(R u4 Z566 4)⟩,⟨(R Z1392 u123 123),(R Z4951 u15 15),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2187,Z5679,Z2187,Z2187⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4257,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1568,Z5094,Z1568,Z1568⟩,⟨Z2356,Z5816,Z2356,Z2356⟩,⟨Z3325,(R Z6934 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R Z7407 u80 80),(R u68 Z169 68)⟩,⟨Z1095,Z4537,Z1095,Z1095⟩,⟨(R u68 Z1860 68),Z5326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2660 u123 123),Z6184,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z3826,Z7570,(R u65 Z422 65)⟩,⟨Z1296,Z4701,Z1296,Z1296⟩,⟨(R u104 Z2072 104),Z5504,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u53 Z2808 53),Z6442,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4134,Z7787,(R u78 Z627 78)⟩,⟨Z1464,(R Z4993 u15 15),Z1464,Z1464⟩,⟨Z2219,Z5715,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z6723,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z891,Z4308,Z891,Z891⟩,⟨(R u32 Z1614 32),Z5147,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2391,(R Z5862 u114 114),Z2391,Z2391⟩,⟨Z3380,Z7051,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,(R Z7078 u80 80),(R u1 Z8 1)⟩,⟨(R Z913 u114 114),Z4322,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5164,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2413,Z5954,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z174 68),Z3637,(R Z7416 u80 80),(R u68 Z174 68)⟩,⟨Z1104,Z4548,Z1104,Z1104⟩,⟨(R u53 Z1874 53),Z5338,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z6202,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3835,Z7580,(R u65 Z431 65)⟩,⟨Z1310,Z4708,Z1310,Z1310⟩,⟨(R u57 Z2086 57),Z5527,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2819 53),Z6456,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4148,Z7799,(R u78 Z633 78)⟩,⟨Z1472,(R Z5001 u15 15),Z1472,Z1472⟩,⟨Z2233,(R Z5726 u114 114),Z2233,Z2233⟩,⟨(R u124 Z3094 124),Z6746,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,Z7135,(R u65 Z30 65)⟩,⟨(R Z966 u87 87),Z4384,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1712,(R Z5208 u87 87),Z1712,Z1712⟩,⟨Z2440,Z6014,Z2440,Z2440⟩⟩,⟨⟨Z228,Z3686,(R Z7442 u80 80),Z228⟩,⟨Z1135,Z4585,Z1135,Z1135⟩,⟨Z1931,Z5380,Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z6278,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z493,Z3881,Z7647,Z493⟩,⟨Z1334,(R Z4910 u15 15),Z1334,Z1334⟩,⟨Z2136,Z5561,Z2136,Z2136⟩,⟨(R u104 Z2897 104),Z6484,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u78 Z688 78),Z4182,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1505,(R Z5028 u15 15),Z1505,Z1505⟩,⟨(R u112 Z2275 112),Z5759,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 Z3171 64),Z6819,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,Z7227,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4470,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1777,(R Z5254 u87 87),Z1777,Z1777⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6082,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z322,Z3738,(R Z7481 u80 80),Z322⟩,⟨(R u32 Z1202 32),(R Z4625 u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1990,Z5421,Z1990,Z1990⟩,⟨(R u117 Z2743 117),(R Z6330 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z544,(R (R Z4054 u15 15) u87 87),Z7683,Z544⟩,⟨Z1368,(R Z4937 u15 15),Z1368,Z1368⟩,⟨Z2173,Z5659,Z2173,Z2173⟩,⟨(R u121 Z2931 121),Z6554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z747,(R Z4233 u87 87),Z747,Z747⟩,⟨(R u78 Z1546 78),(R (R Z5067 u87 87) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2332,Z5792,Z2332,Z2332⟩,⟨(R (R Z3260 u123 123) u128 128),Z6876,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3572,Z7333,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4510,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),(R Z5290 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2618,Z6142,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z372 68),Z3789,Z7518,(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z4677 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2022,Z5477,Z2022,Z2022⟩,⟨(R u53 Z2761 53),Z6402,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4108 u15 15),Z7744,(R u68 Z587 68)⟩,⟨Z1422,(R Z4964 u15 15),Z1422,Z1422⟩,⟨Z2195,(R Z5694 u114 114),Z2195,Z2195⟩,⟨(R u57 Z2955 57),Z6638,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4281,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R Z5109 u114 114),Z1598,Z1598⟩,⟨(R u112 Z2376 112),Z5828,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z6944 u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7087,(R u1 Z15 1)⟩,⟨Z917,Z4354,Z917,Z917⟩,⟨(R u32 Z1623 32),(R Z5178 u114 114),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2428 112),(R Z5970 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3647,(R Z7424 u80 80),(R u1 Z182 1)⟩,⟨Z1113,Z4556,Z1113,Z1113⟩,⟨(R u53 Z1891 53),Z5355,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2678,Z6218,Z2678,Z2678⟩⟩,⟨⟨Z456,Z3854,Z7593,Z456⟩,⟨Z1314,Z4717,Z1314,Z1314⟩,⟨(R u57 Z2100 57),Z5538,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z6462,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z638,Z4156,Z7810,Z638⟩,⟨Z1481,(R Z5008 u15 15),Z1481,Z1481⟩,⟨(R Z2240 u123 123),Z5731,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z6762,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7148,(R u65 Z34 65)⟩,⟨Z970,Z4390,Z970,Z970⟩,⟨Z1724,(R Z5220 u87 87),Z1724,Z1724⟩,⟨Z2444,Z6034,Z2444,Z2444⟩⟩,⟨⟨(R Z254 u14 14),Z3713,(R Z7451 u80 80),(R Z254 u14 14)⟩,⟨Z1151,Z4589,Z1151,Z1151⟩,⟨(R Z1947 u40 40),Z5389,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2727 53),(R Z6298 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z520,Z3885,Z7652,Z520⟩,⟨Z1338,(R (R Z4915 u15 15) u114 114),Z1338,Z1338⟩,⟨Z2151,(R Z5572 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z6506,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4190 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1513 32),(R Z5035 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u124 Z2284 124),Z5764,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3183,Z6826,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,Z7234,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4481,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R Z5263 u87 87),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6102,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z332 u87 87),Z3756,Z7490,(R Z332 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),Z4633,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2001 u40 40),Z5430,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2748 117),(R Z6340 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4073 u15 15),Z7701,(R u4 Z554 4)⟩,⟨Z1373,(R Z4942 u15 15),Z1373,Z1373⟩,⟨Z2178,Z5667,Z2178,Z2178⟩,⟨(R u121 Z2939 121),Z6574,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,(R Z4240 u87 87),Z751,Z751⟩,⟨(R u32 Z1555 32),(R Z5082 u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2344,(R Z5803 u114 114),Z2344,Z2344⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6889,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3579,Z7378,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4517,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R (R Z5302 u87 87) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2633,Z6162,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z389 1),Z3801,Z7544,(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z4688 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5487,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u117 Z2782 117),Z6416,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z618,(R Z4117 u15 15),Z7761,Z618⟩,⟨(R u124 Z1430 124),(R Z4971 u15 15),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2207,Z5700,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6678,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z859,Z4293,Z859,Z859⟩,⟨(R (R Z1603 u87 87) u96 96),Z5114,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u78 Z2381 78),Z5834,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3353,Z6978,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,Z7108,(R u65 Z22 65)⟩,⟨Z940,Z4364,Z940,Z940⟩,⟨(R u1 Z1663 1),Z5185,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2432 112),Z5982,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3672,(R Z7429 u80 80),(R u65 Z207 65)⟩,⟨Z1121,(R Z4566 u114 114),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z5362,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2697 124),(R Z6234 u80 80),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z466 u14 14),Z3873,Z7633,(R Z466 u14 14)⟩,⟨Z1319,Z4729,Z1319,Z1319⟩,⟨(R u121 Z2117 121),Z5546,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2844 117),Z6468,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z644,(R Z4165 u114 114),Z7828,Z644⟩,⟨Z1496,(R Z5013 u15 15),Z1496,Z1496⟩,⟨(R Z2264 u48 48),(R Z5742 u114 114),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6785 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,(R Z7188 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4405,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1736,(R Z5225 u87 87),Z1736,Z1736⟩,⟨Z2453,Z6050,Z2453,Z2453⟩⟩,⟨⟨(R u78 Z268 78),Z3726,(R Z7461 u80 80),(R u78 Z268 78)⟩,⟨Z1182,Z4605,Z1182,Z1182⟩,⟨(R u104 Z1954 104),(R Z5403 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2735 53),(R Z6306 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z526,Z3942,Z7663,Z526⟩,⟨Z1346,(R (R Z4921 u15 15) u87 87),Z1346,Z1346⟩,⟨Z2159,Z5577,Z2159,Z2159⟩,⟨(R u57 Z2919 57),Z6524,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4200 u87 87),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u78 Z1532 78),(R (R Z5046 u15 15) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2299,(R Z5777 u114 114),Z2299,Z2299⟩,⟨(R Z3208 u128 128),Z6839,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3540,Z7261,(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),Z4493,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,(R Z5269 u87 87),Z1808,Z1808⟩,⟨Z2579,Z6118,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z339 4),Z3776,Z7501,(R u4 Z339 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4642,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u104 Z2007 104),Z5453,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2753,Z6362,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z561 4),(R Z4088 u15 15),Z7714,(R u4 Z561 4)⟩,⟨(R Z1389 u123 123),(R Z4947 u15 15),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2184,Z5675,Z2184,Z2184⟩,⟨(R u121 Z2943 121),Z6592,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4250 u87 87),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1562 32),Z5088,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2348,Z5809,Z2348,Z2348⟩,⟨Z3319,Z6913,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,(R Z7403 u80 80),(R u68 Z166 68)⟩,⟨Z1088,(R Z4529 u114 114),Z1088,Z1088⟩,⟨(R u68 Z1854 68),(R Z5309 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,(R Z6176 u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),Z3808,Z7567,(R u65 Z415 65)⟩,⟨Z1288,Z4693,Z1288,Z1288⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z5498 u114 114),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u117 Z2789 117),Z6430,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4126,Z7778,(R (R Z622 u14 14) u15 15)⟩,⟨Z1447,(R Z4978 u15 15),Z1447,Z1447⟩,⟨Z2215,Z5707,Z2215,Z2215⟩,⟨(R u57 Z3010 57),(R Z6716 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z882,Z4300,Z882,Z882⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5136,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u112 Z2388 112),(R Z5856 u114 114),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3373,(R Z7038 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,Z7115,(R u65 Z26 65)⟩,⟨Z947,Z4376,Z947,Z947⟩,⟨(R u65 Z1698 65),(R Z5194 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2436 112),Z5999,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3679,(R Z7434 u80 80),(R u65 Z214 65)⟩,⟨Z1126,Z4573,Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z5372,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2709 124),Z6254,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3877,Z7640,(R u78 Z478 78)⟩,⟨Z1328,(R (R Z4904 u15 15) u87 87),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z5554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z6477,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4173,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1500,(R Z5020 u15 15),Z1500,Z1500⟩,⟨(R (R Z2268 u48 48) u60 60),Z5749,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6793,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,(R Z7197 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4416,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u114 114),(R Z5233 u87 87),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6062,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩⟩,⟨⟨Z297,Z3732,(R Z7469 u80 80),Z297⟩,⟨(R u32 Z1190 32),Z4616,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z1966 104),Z5411,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2739 117),(R Z6318 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z538,Z3966,Z7670,Z538⟩,⟨Z1359,(R (R Z4927 u15 15) u87 87),Z1359,Z1359⟩,⟨Z2164,Z5583,Z2164,Z2164⟩,⟨(R u57 Z2926 57),Z6539,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z743,(R Z4218 u87 87),Z743,Z743⟩,⟨(R u78 Z1536 78),(R Z5053 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2320,Z5782,Z2320,Z2320⟩,⟨Z3237,Z6856,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,Z7274,(R u4 Z154 4)⟩,⟨(R u53 Z1033 53),Z4505,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1816,(R Z5281 u87 87),Z1816,Z1816⟩,⟨Z2583,Z6134,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z351 4),Z3783,Z7505,(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z4648,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2012 104),Z5465,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2757 53),Z6374,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4100 u15 15) u114 114),Z7738,(R u68 Z574 68)⟩,⟨(R Z1393 u123 123),(R Z4952 u15 15),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2188,(R Z5681 u114 114),Z2188,Z2188⟩,⟨(R u57 Z2951 57),Z6614,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z811,Z4260,Z811,Z811⟩,⟨Z1571,(R Z5096 u114 114),Z1571,Z1571⟩,⟨Z2365,(R Z5823 u114 114),Z2365,Z2365⟩,⟨Z3327,(R Z6935 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,(R Z7409 u80 80),(R u68 Z170 68)⟩,⟨Z1097,Z4538,Z1097,Z1097⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5330,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R Z2661 u123 123),Z6186,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z3827,Z7574,(R u65 Z424 65)⟩,⟨Z1300,Z4702,Z1300,Z1300⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5505,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u53 Z2809 53),Z6450,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z628 78),Z4141,Z7788,(R u78 Z628 78)⟩,⟨Z1468,(R Z4994 u15 15),Z1468,Z1468⟩,⟨Z2222,Z5716,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z6734,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z892,Z4309,Z892,Z892⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5153,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u78 Z2393 78),Z5864,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3382,(R Z7070 u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7080 u80 80),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),Z4330,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u32 Z1620 32),Z5168,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2415,Z5958,Z2415,Z2415⟩⟩,⟨⟨Z175,Z3639,(R Z7418 u80 80),Z175⟩,⟨Z1105,Z4550,Z1105,Z1105⟩,⟨(R u53 Z1877 53),Z5339,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2667,Z6206,Z2667,Z2667⟩⟩,⟨⟨Z436,Z3837,Z7586,Z436⟩,⟨Z1311,Z4713,Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z5528,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2820 53),Z6457,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4149,Z7800,(R u78 Z634 78)⟩,⟨Z1473,(R Z5002 u15 15),Z1473,Z1473⟩,⟨(R Z2236 u123 123),Z5727,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u124 Z3098 124),(R Z6749 u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7141,(R u65 Z31 65)⟩,⟨Z967,Z4385,Z967,Z967⟩,⟨Z1718,(R Z5210 u87 87),Z1718,Z1718⟩,⟨Z2441,Z6018,Z2441,Z2441⟩⟩,⟨⟨(R Z249 u14 14),Z3707,(R Z7444 u80 80),(R Z249 u14 14)⟩,⟨Z1137,Z4586,Z1137,Z1137⟩,⟨Z1933,Z5381,Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z6282,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3882,Z7648,(R Z514 u15 15)⟩,⟨Z1335,(R Z4911 u15 15),Z1335,Z1335⟩,⟨Z2145,Z5562,Z2145,Z2145⟩,⟨(R u104 Z2901 104),Z6486,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z695 78),Z4185,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1507,(R (R Z5030 u15 15) u114 114),Z1507,Z1507⟩,⟨(R u124 Z2278 124),Z5760,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 Z3172 64),Z6821,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,Z7228,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4474,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,(R Z5256 u87 87),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6090,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z328 u87 87),Z3739,(R Z7483 u80 80),(R Z328 u87 87)⟩,⟨Z1205,(R Z4626 u114 114),Z1205,Z1205⟩,⟨Z1992,Z5423,Z1992,Z1992⟩,⟨(R u117 Z2744 117),(R Z6332 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,(R (R Z4056 u15 15) u87 87),Z7689,Z546⟩,⟨Z1369,(R Z4938 u15 15),Z1369,Z1369⟩,⟨Z2175,Z5661,Z2175,Z2175⟩,⟨(R u121 Z2932 121),Z6558,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z748,(R Z4234 u87 87),Z748,Z748⟩,⟨(R Z1548 u96 96),(R Z5071 u87 87),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2334,Z5794,Z2334,Z2334⟩,⟨(R Z3261 u128 128),Z6878,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3574,Z7339,(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),Z4511,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R Z5291 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2620,Z6150,Z2620,Z2620⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3792,Z7520,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1271 121),(R Z4678 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2029,Z5479,Z2029,Z2029⟩,⟨(R u53 Z2762 53),Z6406,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4113 u15 15),Z7746,(R u68 Z592 68)⟩,⟨Z1423,(R Z4965 u15 15),Z1423,Z1423⟩,⟨Z2196,(R Z5696 u114 114),Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z6642,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5110,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u112 Z2377 112),Z5830,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,Z6947,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7088,(R u1 Z18 1)⟩,⟨Z930,Z4356,Z930,Z930⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5179 u114 114),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u112 Z2429 112),Z5974,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R Z7425 u80 80),(R u1 Z186 1)⟩,⟨Z1114,Z4557,Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z5357 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u60 60),Z6222,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z461 u14 14),Z3861,Z7597,(R Z461 u14 14)⟩,⟨Z1315,Z4718,Z1315,Z1315⟩,⟨(R u57 Z2102 57),Z5540,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z6463,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z639,Z4157,Z7812,Z639⟩,⟨Z1485,(R Z5010 u15 15),Z1485,Z1485⟩,⟨(R Z2241 u123 123),(R Z5738 u114 114),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z6779 u80 80),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3477,Z7150,Z35⟩,⟨(R u4 Z973 4),Z4392,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1726,(R Z5221 u87 87),Z1726,Z1726⟩,⟨Z2445,Z6036,Z2445,Z2445⟩⟩,⟨⟨(R u78 Z256 78),Z3715,(R Z7456 u80 80),(R u78 Z256 78)⟩,⟨Z1153,Z4592,Z1153,Z1153⟩,⟨(R Z1948 u40 40),Z5393,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2728 53),(R Z6301 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z522,Z3886,Z7656,Z522⟩,⟨Z1339,(R Z4917 u15 15),Z1339,Z1339⟩,⟨Z2154,(R Z5573 u114 114),Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z6508,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4194 u87 87),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u32 Z1515 32),(R (R Z5042 u15 15) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5766,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R Z3205 u128 128),Z6831,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3536,Z7244,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4482,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,(R Z5264 u87 87),Z1796,Z1796⟩,⟨Z2572,(R Z6110 u80 80),Z2572,Z2572⟩⟩,⟨⟨(R Z333 u87 87),Z3757,Z7491,(R Z333 u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),Z4634,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2003,Z5444,Z2003,Z2003⟩,⟨(R u117 Z2750 117),(R Z6342 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4076 u15 15),Z7702,(R u4 Z555 4)⟩,⟨Z1375,(R Z4943 u15 15),Z1375,Z1375⟩,⟨Z2180,Z5668,Z2180,Z2180⟩,⟨(R u121 Z2940 121),Z6582,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4245 u87 87),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1557 32),Z5084,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2345,(R Z5805 u114 114),Z2345,Z2345⟩,⟨(R u64 (R u32 Z3273 32) 64),(R Z6902 u80 80),(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,(R Z7398 u80 80),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4520,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),(R Z5303 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6163,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3803,Z7547,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4689 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2062 104),(R Z5494 u114 114),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2783 117),Z6418,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z619,(R Z4118 u15 15),Z7764,Z619⟩,⟨(R u124 Z1435 124),(R Z4974 u15 15),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨(R u121 Z2978 121),Z6682,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z864,Z4294,Z864,Z864⟩,⟨(R (R Z1604 u87 87) u96 96),Z5128,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u78 Z2384 78),Z5837,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3355,Z6997,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,Z7109,(R u65 Z23 65)⟩,⟨Z941,Z4366,Z941,Z941⟩,⟨Z1680,Z5188,Z1680,Z1680⟩,⟨(R u112 Z2433 112),Z5990,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3674,(R Z7430 u80 80),(R u65 Z208 65)⟩,⟨Z1123,(R Z4568 u114 114),Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z5365,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2699,Z6238,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z467 78),Z3874,Z7634,(R u78 Z467 78)⟩,⟨Z1320,Z4730,Z1320,Z1320⟩,⟨(R u121 Z2119 121),Z5547,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2846 117),Z6473,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z645,(R Z4166 u114 114),Z645,Z645⟩,⟨Z1497,(R (R Z5015 u15 15) u114 114),Z1497,Z1497⟩,⟨(R (R Z2265 u48 48) u60 60),Z5743,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6786 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,(R Z7189 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1738,(R Z5227 u87 87),Z1738,Z1738⟩,⟨(R u112 Z2481 112),Z6052,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3727,(R Z7463 u80 80),(R u78 Z274 78)⟩,⟨(R u32 Z1184 32),Z4608,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z1961 104),(R Z5404 u114 114),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2736 53),(R Z6310 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z529,(R Z3951 u114 114),Z7665,Z529⟩,⟨Z1348,(R (R Z4922 u15 15) u87 87),Z1348,Z1348⟩,⟨Z2160,Z5579,Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z6526,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4206 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1533,(R Z5047 u15 15),Z1533,Z1533⟩,⟨Z2316,(R Z5778 u114 114),Z2316,Z2316⟩,⟨Z3209,Z6840,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3543,Z7262,(R u4 Z151 4)⟩,⟨Z1023,Z4494,Z1023,Z1023⟩,⟨Z1813,(R Z5273 u87 87),Z1813,Z1813⟩,⟨Z2580,Z6122,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7502,(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),Z4644,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u104 Z2008 104),Z5460,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2754 53),Z6366,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4092 u15 15),Z7728,(R u4 Z563 4)⟩,⟨(R Z1390 u123 123),(R Z4948 u15 15),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2185,Z5676,Z2185,Z2185⟩,⟨(R u121 Z2944 121),Z6594,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4252 u87 87),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1564,Z5090,Z1564,Z1564⟩,⟨Z2353,Z5812,Z2353,Z2353⟩,⟨Z3321,(R Z6917 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,(R Z7404 u80 80),(R u68 Z167 68)⟩,⟨Z1090,(R Z4532 u114 114),Z1090,Z1090⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5312 u87 87),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2649,Z6178,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3809,Z7568,(R u65 Z418 65)⟩,⟨Z1291,Z4694,Z1291,Z1291⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5499,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z2806,Z6438,Z2806,Z2806⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4128,Z7779,(R (R Z623 u14 14) u15 15)⟩,⟨Z1450,(R Z4991 u15 15),Z1450,Z1450⟩,⟨Z2216,Z5709,Z2216,Z2216⟩,⟨(R u57 Z3011 57),Z6717,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z885,Z4305,Z885,Z885⟩,⟨(R u32 Z1611 32),Z5137,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5858 u114 114),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,Z7129,(R u65 Z27 65)⟩,⟨Z952,Z4378,Z952,Z952⟩,⟨(R u65 Z1700 65),(R Z5200 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2437 112),Z6000,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3682,(R Z7435 u80 80),(R u65 Z218 65)⟩,⟨Z1127,Z4581,Z1127,Z1127⟩,⟨Z1919,Z5374,Z1919,Z1919⟩,⟨(R u124 Z2710 124),Z6258,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z479 78),Z3878,Z7641,(R u78 Z479 78)⟩,⟨Z1329,(R Z4905 u15 15),Z1329,Z1329⟩,⟨(R u121 Z2126 121),Z5555,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2882 u40 40),Z6478,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z685 78),Z4174,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1501 32),(R Z5021 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2269 112),Z5752,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6798,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,(R Z7198 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4417,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u114 114),(R Z5234 u87 87),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6070,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R Z302 u15 15),Z3733,(R Z7470 u80 80),(R Z302 u15 15)⟩,⟨(R u32 Z1191 32),Z4617,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1968,Z5413,Z1968,Z1968⟩,⟨(R u117 Z2740 117),(R Z6320 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z540,Z3967,Z7671,Z540⟩,⟨Z1363,(R (R (R Z4931 u15 15) u87 87) u114 114),Z1363,Z1363⟩,⟨Z2166,Z5586,Z2166,Z2166⟩,⟨(R u57 Z2927 57),Z6542,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z744,(R Z4221 u87 87),Z744,Z744⟩,⟨(R u78 Z1543 78),(R Z5056 u15 15),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2321,Z5784,Z2321,Z2321⟩,⟨Z3257,Z6859,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,Z7288,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z4506,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1817,(R Z5283 u87 87),Z1817,Z1817⟩,⟨Z2584,Z6138,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z361 68),Z3784,Z7508,(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z4673 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2013 104),Z5469,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2758 53),Z6382,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4104 u15 15),Z7739,(R u68 Z580 68)⟩,⟨Z1394,(R Z4958 u15 15),Z1394,Z1394⟩,⟨Z2189,Z5683,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z6618,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4272,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,Z5098,Z1591,Z1591⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z5824 u114 114),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3331,(R Z6938 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3625,(R Z7411 u80 80),(R u68 Z171 68)⟩,⟨Z1098,Z4540,Z1098,Z1098⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5332,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2662,Z6188,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3829,Z7576,(R u65 Z427 65)⟩,⟨Z1302,Z4704,Z1302,Z1302⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5508,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u53 Z2810 53),Z6452,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4142,Z7789,(R u78 Z629 78)⟩,⟨Z1469,(R (R Z4996 u15 15) u114 114),Z1469,Z1469⟩,⟨Z2224,(R Z5719 u114 114),Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z6736,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z895,Z4310,Z895,Z895⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5155,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u78 Z2394 78),Z5865,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3384,(R Z7071 u80 80),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34290 ok34290)
