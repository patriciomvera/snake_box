import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s13853 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1044959919931719728) (lf 155659) (lf 155659)) (lf 8781505959233624260750) (lf 6510288977) (lf 3219847)) (node (node (lf 10805715085) (lf 972865486751203360) (lf 10805715085) (lf 10805715085)) (lf 139100906021037) (lf 7315693613) (lf 131956697071716)) (node (lf 34636831121435) (lf 13758980235) (lf 2039929) (lf 8412697194487219961932)) (node (lf 15503581351) (lf 729157) (lf 3162395) (lf 1022408384810631188))) (node (node (node (lf 1646745) (lf 1022425980218163268) (lf 1646745) (lf 1646745)) (lf 1466531) (lf 57731139018789) (lf 1474612)) (node (lf 1243022086067363858) (lf 1144019321196232862) (lf 16040911055) (lf 8412724190796216795166)) (node (lf 52231030431759) (lf 130305886822541) (lf 2056379) (lf 9371954915616207143002)) (node (lf 15637749927) (lf 119311441649815) (lf 3309873) (lf 1022425977131155478))) (node (node (node (lf 1207006482650996746) (lf 5903633721598635327502) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 9002839869819446395028) (lf 57731273498665) (lf 113263388508236)) (node (lf 14429708439) (lf 12027736550504451858498) (lf 811059) (lf 117659421818926)) (node (lf 123705863954585) (lf 8781587041621250719886) (lf 16980582641) (lf 1022399588180606988)) (node (lf 11745452171) (lf 104576584825607806998102042) (lf 3244369) (lf 1022408385615937568))) (node (node (node (lf 927828394321764490) (lf 720658405899059222) (lf 927828394321764490) (lf 927828394321764490)) (lf 34638710399003) (lf 109412288176133264657432618) (lf 126458199326806)) (node (lf 14563877015) (lf 13490512069) (lf 991349) (lf 113263388508236)) (node (lf 125905692565667) (lf 132506252353741) (lf 3195149) (lf 1022399588314824718)) (node (lf 8707709974640019669132) (lf 53332690001951) (lf 3375473) (lf 124805576376356)))) (node (node (node (node (lf 1335443) (lf 1022431476971077688) (lf 1335443) (lf 1335443)) (lf 11216124826914795126800) (lf 123709622460577) (lf 3408255)) (node (node (lf 14027071633) (lf 8560081975002093977638) (lf 14027071633) (lf 14027071633)) (lf 138551150198956) (lf 15906676941) (lf 138553901154406)) (node (lf 52229017165847) (lf 14698504387) (lf 13872496543863466033208) (lf 8855473095452583051340)) (node (lf 3288670247) (lf 12544308436063285182484) (lf 3244321) (lf 1022424877485293588))) (node (node (node (lf 1006739467) (lf 1044959921273897028) (lf 1006739467) (lf 1006739467)) (lf 31339638579237) (lf 9003074085041039229124) (lf 136351925076026)) (node (lf 12080840853) (lf 14161600707) (lf 62129454063665) (lf 95669054717996)) (node (lf 105014031999119) (lf 1062963875027697804) (lf 69826975096895) (lf 9298276025712291807322)) (node (lf 12416589993) (lf 9076770979996205891734) (lf 3522875) (lf 1044959918186889238))) (node (node (node (lf 112159850864778) (lf 972855590743392270) (lf 112159850864778) (lf 112159850864778)) (lf 855785096216887446) (lf 108807751456828358694338600) (lf 131955086458956)) (node (lf 2214797335) (lf 1035941177416278210) (lf 2007267) (lf 136351119769646)) (node (lf 123156108132504) (lf 1712209) (lf 139654890193136) (lf 1022408384273760268)) (node (lf 26941055131685) (lf 137453652033738) (lf 3391835) (lf 1022425977802244128))) (node (node (node (lf 2214731791) (lf 8560009908611962896406) (lf 2214731791) (lf 2214731791)) (lf 94905178124558541550600218) (lf 1941675) (lf 123159932829786)) (node (lf 12416458905) (lf 14027399365) (lf 16712114357) (lf 126458199326806)) (node (lf 810742502202319010) (lf 8265082710607389065360) (lf 3260687) (lf 1022408384407977998)) (node (lf 34637904994319) (lf 52232909938719) (lf 3482023) (lf 1022424878693253158)))) (node (node (node (node (lf 204817) (lf 1022424880169648188) (lf 204817) (lf 204817)) (lf 132503030833297) (lf 1859683) (lf 102265185058846)) (node (node (lf 1812111379) (lf 972881979425620030) (lf 1812111379) (lf 1812111379)) (lf 69823216705567) (lf 15906480301) (lf 102265185058846)) (node (lf 17044242358287) (lf 5436448781) (lf 136904835801273) (lf 8486529207877977800782)) (node (lf 3825541157) (lf 48934106488855) (lf 3195173) (lf 124804502634516))) (node (node (node (lf 5033385995) (lf 1044959921408114758) (lf 5033385995) (lf 5033385995)) (lf 64325255864341) (lf 108203214782563847118798918) (lf 1785946)) (node (lf 10256777031044749778962) (lf 125907840344261) (lf 16175145169) (lf 117659287601196)) (node (lf 104464343359630) (lf 52232238784583) (lf 14093884496544902398014) (lf 9298240002412830916708)) (node (lf 3154485291) (lf 8120901719) (lf 3293509) (lf 124807320944666))) (node (node (node (lf 9961448981879765196810) (lf 720654012013346830) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1107989974287171734) (lf 9150634525732254580904) (lf 123159127523406)) (node (lf 3825410069) (lf 5973286983) (lf 2023635) (lf 138550545711156)) (node (lf 2617548835) (lf 62127843434513) (lf 3195139) (lf 1022421578413490188)) (node (lf 103915460059277) (lf 8389353549) (lf 3391845) (lf 1022408385884373028))) (node (node (node (lf 5435957261) (lf 87967238717466) (lf 5435957261) (lf 5435957261)) (lf 1126004372998078634) (lf 1859787) (lf 138553095848026)) (node (lf 50031738740763) (lf 15638077641) (lf 8523817079) (lf 136354072559706)) (node (lf 1368103) (lf 712787) (lf 3277077) (lf 1022424877082640398)) (node (lf 105015240155303) (lf 69825364418639) (lf 3539315) (lf 124805710594086)))) (node (node (node (node (lf 1253521) (lf 1022424880303865918) (lf 1253521) (lf 1253521)) (lf 3959857203) (lf 1892579) (lf 139648580960286)) (node (lf 14161191059) (lf 12819325087) (lf 8523735143) (lf 9371909846634584522782)) (node (lf 52231030431771) (lf 112713566560397) (lf 1007675) (lf 9371927891819419615318)) (node (lf 7046897705) (lf 103367511432038939215151126) (lf 3211559) (lf 1022407285433204758))) (node (node (node (lf 11476787339) (lf 124809066037336) (lf 11476787339) (lf 11476787339)) (lf 101716973625493) (lf 9076870067985174806694) (lf 1966192)) (node (lf 14429659287) (lf 1630279) (lf 8892402629997261095088) (lf 126455380754476)) (node (lf 10625756950164884619280) (lf 100949364644900102929465414) (lf 17114833145) (lf 9298276037806919712880)) (node (lf 12550774955) (lf 123709622509721) (lf 3293511) (lf 124809065988122))) (node (node (node (lf 96217938911371) (lf 855765299369590804) (lf 96217938911371) (lf 96217938911371)) (lf 16711622837) (lf 909387) (lf 136353267253326)) (node (lf 5973155865) (lf 7047028805) (lf 1859763) (lf 126456320278586)) (node (lf 10773132750418941878306) (lf 101553901350691461298454544) (lf 3211529) (lf 1022435872064864268)) (node (lf 103915460010125) (lf 53332690034775) (lf 3457383) (lf 1022424878559035428))) (node (node (node (lf 9731956877) (lf 127550328913946) (lf 9731956877) (lf 9731956877)) (lf 68723570860077) (lf 1941613) (lf 131956428636256)) (node (lf 10404369013426501148682) (lf 6107553867) (lf 7986798679) (lf 131956697071716)) (node (lf 1324114368627277863) (lf 14430134419) (lf 3227927) (lf 124804099981326)) (node (lf 8781505959783715651750) (lf 6510338137) (lf 3424633) (lf 1022425978875985968))))) (node (node (node (node (node (lf 286731) (lf 1022420481854636088) (lf 286731) (lf 286731)) (lf 62125695688749) (lf 6510288929) (lf 3416479)) (node (node (lf 11879456909) (lf 1044923081460269088) (lf 11879456909) (lf 11879456909)) (lf 139100905971885) (lf 16175177957) (lf 136354743648356)) (node (lf 52229017165851) (lf 13893198019) (lf 66527500640313) (lf 8486529206778466173004)) (node (lf 1035923583082487970) (lf 729109) (lf 3277083) (lf 1022413882368851988))) (node (node (node (lf 1646761) (lf 1022431477776384068) (lf 1646761) (lf 1646761)) (lf 1466515) (lf 64328208785445) (lf 125356405981236)) (node (lf 10201768082) (lf 4765294659) (lf 16040911023) (lf 9371954882630858309662)) (node (lf 88521357582479) (lf 1062963875027697860) (lf 16980549821) (lf 8486529214475047567450)) (node (lf 11879653541) (lf 1108004270019068102) (lf 3309881) (lf 1022431474689376278))) (node (node (node (lf 1207006484530069517) (lf 675618015739559950) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12819308711) (lf 66528037642343) (lf 119860458373196)) (node (lf 963857191877664914) (lf 127007486173379) (lf 679987) (lf 119858445107246)) (node (lf 123705863954577) (lf 1071971074416656526) (lf 16980582625) (lf 124803965206540)) (node (lf 12550758563) (lf 16779010258) (lf 3342673) (lf 1022413883174158368))) (node (node (node (lf 927837190414786698) (lf 82469680529430) (lf 927837190414786698) (lf 927837190414786698)) (lf 34638576115739) (lf 1958125) (lf 136353804124246)) (node (lf 10805780629) (lf 14027399367) (lf 7852564533) (lf 125358016593996)) (node (lf 125906229436579) (lf 123709085556881) (lf 3244301) (lf 124804099424270)) (node (lf 1433647) (lf 69825498701855) (lf 3408241) (lf 1044959919126413348)))) (node (node (node (node (lf 1597587) (lf 1022435875017654328) (lf 1597587) (lf 1597587)) (lf 11216124826914795094032) (lf 15101272225) (lf 3441023)) (node (node (lf 14027202705) (lf 8560118003799113007142) (lf 14027202705) (lf 14027202705)) (lf 138551150149804) (lf 15906676909) (lf 136355548954736)) (node (lf 34636831121423) (lf 14698504331) (lf 16712016089) (lf 9150621000632472748108)) (node (lf 3825541159) (lf 1761367) (lf 3277089) (lf 1022425976996937748))) (node (node (node (lf 1812045835) (lf 1022431477910601798) (lf 1812045835) (lf 1812045835)) (lf 33538930286629) (lf 9003074085041039229092) (lf 1671244)) (node (lf 1237015) (lf 1613893) (lf 13577312605488510992464) (lf 98967589650476)) (node (lf 855771900802154638) (lf 1062962225558880396) (lf 69826438225983) (lf 9298194964217533874272)) (node (lf 15637815465) (lf 1108004270018969750) (lf 3309887) (lf 124805307432986))) (node (node (node (lf 112161729912970) (lf 78071634018318) (lf 112161729912970) (lf 112161729912970)) (lf 1107989974287270054) (lf 9150666052579048063176) (lf 138552156323916)) (node (lf 3825410071) (lf 1035945575462789314) (lf 2007251) (lf 139649654702126)) (node (lf 123156108132496) (lf 53331750412365) (lf 139654890193120) (lf 1022413881831981068)) (node (lf 26941055082509) (lf 794715) (lf 3539291) (lf 1022431475360464928))) (node (node (node (lf 5435957263) (lf 1044917583902130198) (lf 5435957263) (lf 5435957263)) (lf 9224227824150620029098) (lf 1958115) (lf 125358956118106)) (node (lf 14563942553) (lf 14564270277) (lf 16980549861) (lf 136353804124246)) (node (lf 1026915284316102818) (lf 8855378520966094717072) (lf 3326223) (lf 1022413881966198798)) (node (lf 34637770711055) (lf 69825364451407) (lf 3391859) (lf 1022425978204897318)))) (node (node (node (node (lf 335889) (lf 1022431477239513148) (lf 335889) (lf 335889)) (lf 797232803100295312) (lf 827491) (lf 1294366)) (node (node (lf 1812127763) (lf 972885277960503364) (lf 1812127763) (lf 1812127763)) (lf 69823216607263) (lf 8523751535) (lf 8043744273325080887326)) (node (lf 52228882915351) (lf 5167947789) (lf 9187586568371679461560) (lf 9150611994532729618510)) (node (lf 7046766629) (lf 52232641470535) (lf 3227941) (lf 1044959918052671508))) (node (node (node (lf 9597722763) (lf 1022435876628267088) (lf 9597722763) (lf 9597722763)) (lf 33538661720085) (lf 108203214782563847118798886) (lf 1835104)) (node (lf 1252047977019793426) (lf 1026932878649893058) (lf 16175145137) (lf 119858310889516)) (node (lf 104464276177038) (lf 44535523106831) (lf 14093884496544365527102) (lf 9298276031209849946212)) (node (lf 3959808043) (lf 66526963769431) (lf 3162439) (lf 124807723647002))) (node (node (node (lf 9961593097067841052682) (lf 855762000834707470) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1107989973884518550) (lf 9150666052579047833768) (lf 125358150811726)) (node (lf 5972893717) (lf 7047028807) (lf 2023603) (lf 113262180548666)) (node (lf 11208532131) (lf 62128917192781) (lf 3260675) (lf 1022424876948422668)) (node (lf 103915728511141) (lf 794701) (lf 3457381) (lf 1022418281489170468))) (node (node (node (lf 3288604689) (lf 1044923081459761178) (lf 3288604689) (lf 3288604689)) (lf 1548349) (lf 1859755) (lf 139652607492186)) (node (lf 50031738707979) (lf 15638143177) (lf 8121147479) (lf 131956428636256)) (node (lf 1324083581899038754) (lf 745555) (lf 3293461) (lf 1022425976594284558)) (node (lf 97318524477583) (lf 69825364418591) (lf 3252619) (lf 1044959919260631078)))) (node (node (node (node (lf 1384593) (lf 1022431477373730878) (lf 1384593) (lf 1384593)) (lf 1482931) (lf 1859779) (lf 1409068)) (node (lf 14161207443) (lf 105015911243935) (lf 7449927759) (lf 8265123216608507674654)) (node (lf 34636696838159) (lf 130306155323589) (lf 2072827) (lf 9371954913417183887446)) (node (lf 11342766245) (lf 119311441748167) (lf 3309863) (lf 1022408384944848918))) (node (node (node (lf 13624270987) (lf 1044959922616074328) (lf 13624270987) (lf 13624270987)) (lf 103915996881045) (lf 1908841) (lf 2031736)) (node (lf 10671546515) (lf 56630687948871) (lf 974947) (lf 138550008840236)) (node (lf 1297089471455674392) (lf 114912858267791) (lf 17114833121) (lf 127558583541864)) (node (lf 11611234443) (lf 1117012018962432152) (lf 3342663) (lf 15234482202))) (node (node (node (lf 113810124955787) (lf 882786897133862932) (lf 113810124955787) (lf 113810124955787)) (lf 136901614280873) (lf 909355) (lf 138552290541646)) (node (lf 10268893333) (lf 5973352521) (lf 1728691) (lf 136351925076026)) (node (lf 10773348923201055662114) (lf 101553901350691461164236816) (lf 3227913) (lf 124803965763596)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 3211625) (lf 1022425978070679588))) (node (node (node (lf 10805715087) (lf 792721501656055840) (lf 10805715087) (lf 10805715087)) (lf 68723570810925) (lf 7584194661) (lf 136354475212896)) (node (lf 1302559) (lf 13893214411) (lf 2040055) (lf 136354743648356)) (node (lf 11342766243) (lf 14698569923) (lf 3277079) (lf 1044959917650018318)) (node (lf 8781442908838841073806) (lf 6510338129) (lf 3449251) (lf 1022431476434206768))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1022424879901212728) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 62125695688721) (lf 6510223393) (lf 3359103)) (node (node (lf 14026940557) (lf 6789194542823244169252) (lf 14026940557) (lf 14026940557)) (lf 103916332548268) (lf 16175177901) (lf 131956831289446)) (node (lf 18144022421519) (lf 14698537163) (lf 13872496543863466164312) (lf 8855464088253328293964)) (node (lf 1384489) (lf 5973254165) (lf 3178785) (lf 1022418280415428628))) (node (node (node (lf 109962438312080) (lf 1022435875822960708) (lf 109962438312080) (lf 109962438312080)) (lf 12550824099) (lf 107598678076773038304280644) (lf 136351522422836)) (node (lf 98966248267922) (lf 13356277955) (lf 16040714415) (lf 8486529181489698734110)) (node (lf 105014166282391) (lf 936861435992506508) (lf 16980484285) (lf 9298185953719744233562)) (node (lf 12416524453) (lf 972895731106496662) (lf 3391803) (lf 1022435872735952918))) (node (node (node (lf 112711552868493) (lf 720654007852548110) (lf 112711552868493) (lf 112711552868493)) (lf 12819308695) (lf 66528037642341) (lf 123158993305676)) (node (lf 1253401) (lf 127008023044291) (lf 111830139851395718072385586) (lf 123156980039726)) (node (lf 88521290481808) (lf 1071971074416623758) (lf 16980517089) (lf 1022405085738827788)) (node (lf 12550758539) (lf 16779010250) (lf 3424597) (lf 1022418281220735008))) (node (node (node (lf 1187857) (lf 1044917583901573142) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665770) (lf 1941731) (lf 138552827412566)) (node (lf 12416393365) (lf 14564270279) (lf 958517) (lf 136353133035596)) (node (lf 99517413531813) (lf 132506252353737) (lf 3162383) (lf 1022405085873045518)) (node (lf 34637904994343) (lf 52232909938767) (lf 3441009) (lf 1022420480646676518)))) (node (node (node (node (lf 1597603) (lf 124806918553656) (lf 1597603) (lf 1597603)) (lf 97318524526761) (lf 15101206689) (lf 3473791)) (node (node (lf 1204243) (lf 8560118009296671146032) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 16980484301) (lf 139654620758136)) (node (lf 52229017165839) (lf 1679437) (lf 16712016057) (lf 9150666036628746534988)) (node (lf 7046766631) (lf 52232775721031) (lf 3326241) (lf 1022431474555158548))) (node (node (node (lf 1812062219) (lf 1022435875957178438) (lf 1812062219) (lf 1812062219)) (lf 33538930286613) (lf 9003074083391570215076) (lf 1687630)) (node (lf 47830836371475) (lf 6778626117) (lf 13577312605488510992432) (lf 102266124582956)) (node (lf 87971601760398) (lf 1062963875027648652) (lf 14093884496544902529118) (lf 9150621013826612281444)) (node (lf 15637881001) (lf 1108003719927611542) (lf 3350935) (lf 124805575901210))) (node (node (node (lf 112161729937549) (lf 7010483402019495477262) (lf 112161729937549) (lf 112161729937549)) (lf 1107989974287270038) (lf 9150666052579048063144) (lf 117661569302606)) (node (lf 5972893719) (lf 1646665) (lf 2007219) (lf 7896134300734210031662)) (node (lf 1008894837821472912) (lf 62127843434573) (lf 139654621692128) (lf 1022418279878557708)) (node (lf 90673421238059478307651620) (lf 745549) (lf 3318163) (lf 1022435873407041568))) (node (node (node (lf 2214731789) (lf 855771894291628058) (lf 2214731789) (lf 2214731789)) (lf 1126004373065261234) (lf 1958091) (lf 126458467762266)) (node (lf 14564139161) (lf 15638012101) (lf 16980549813) (lf 125358956118106)) (node (lf 1026919682362613922) (lf 8855446076609906933904) (lf 3178773) (lf 1022418280012775438)) (node (lf 91277957943850287122169894) (lf 52232909873183) (lf 3424627) (lf 1022431475763118118)))) (node (node (node (node (lf 598033) (lf 1022435875286089788) (lf 598033) (lf 598033)) (lf 1080961229026295952) (lf 843875) (lf 113260301500446)) (node (node (lf 10134659219) (lf 1044953867785846872) (lf 10134659219) (lf 10134659219)) (lf 1432179320012783646) (lf 7584211023) (lf 8265105202209998159902)) (node (lf 34636696870927) (lf 114912724082885) (lf 1040507) (lf 8855473096552094679118)) (node (lf 3825606697) (lf 52232641372183) (lf 3260709) (lf 124804636295190))) (node (node (node (lf 11476770955) (lf 124808529166416) (lf 11476770955) (lf 11476770955)) (lf 103916265447589) (lf 9076870068535266394310) (lf 1867876)) (node (lf 118207768879251) (lf 125357748953282) (lf 132506789224625) (lf 123156845821996)) (node (lf 1318945) (lf 52232238784527) (lf 115457101795695841518534718) (lf 9298240003512342544486)) (node (lf 11745468587) (lf 123709622509769) (lf 3211591) (lf 124807857881114))) (node (node (node (lf 9961593105864873607183) (lf 972855591146553358) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 1515577) (lf 9150666052578913616040) (lf 126457662455886)) (node (lf 3825475609) (lf 5436416069) (lf 2056419) (lf 117660227125306)) (node (lf 8338730055520019054755) (lf 62127843418129) (lf 3326211) (lf 1022425976460066828)) (node (lf 97318390243469) (lf 1024097) (lf 3359079) (lf 1022420480512458788))) (node (node (node (lf 5436088337) (lf 104459913379866) (lf 5436088337) (lf 5436088337)) (lf 33539064504365) (lf 1663147) (lf 125359358771296)) (node (lf 10404368998033136959498) (lf 1663051) (lf 8523800679) (lf 136354475212896)) (node (lf 10847144907794660253730) (lf 14698602707) (lf 3162391) (lf 1022431474152505358)) (node (lf 105015240155279) (lf 69825364353055) (lf 3375481) (lf 1022418282294476848)))) (node (node (node (node (lf 1646737) (lf 124807321206846) (lf 1646737) (lf 1646737)) (lf 12550840499) (lf 1859747) (lf 1425454)) (node (lf 945853788350218387) (lf 12819226783) (lf 8523735119) (lf 8412697169198452523038)) (node (lf 52228882882575) (lf 114912724033677) (lf 2089211) (lf 9150611998930776129622)) (node (lf 11879653543) (lf 119311441748119) (lf 3457325) (lf 1022413882503069718))) (node (node (node (lf 909820592747806859) (lf 127558583386206) (lf 909820592747806859) (lf 909820592747806859)) (lf 9002857885867424759972) (lf 62129454243941) (lf 2064508)) (node (lf 118208171532435) (lf 12027664488512367419458) (lf 974931) (lf 112161863598126)) (node (lf 1297089471455674384) (lf 1071971074416656582) (lf 17114800353) (lf 1022395190134030348)) (node (lf 11745452195) (lf 1117015867454455960) (lf 3440975) (lf 127558583386138))) (node (node (node (lf 113811198828687) (lf 972858889681436692) (lf 113811198828687) (lf 113811198828687)) (lf 1116994424494424216) (lf 811051) (lf 139651802185806)) (node (lf 10805780631) (lf 7047094345) (lf 9224480056518695862450) (lf 138550948364346)) (node (lf 10773348927599102173218) (lf 123709085573325) (lf 3260681) (lf 1044959917515800588)) (node (lf 8707655931444491223180) (lf 53332690034719) (lf 3457387) (lf 1022431475628900388))) (node (node (node (lf 11879456911) (lf 855771896439357472) (lf 11879456911) (lf 11879456911)) (lf 103916399665325) (lf 7584194637) (lf 138553498501216)) (node (lf 18144022454295) (lf 13758980291) (lf 2023655) (lf 131956831289446)) (node (lf 11745419427) (lf 14698569875) (lf 3293463) (lf 1022405086275698708)) (node (lf 8781505959783715651726) (lf 6510338081) (lf 3473785) (lf 1022435874480783408))))) (node (node (node (node (node (lf 1204363) (lf 1022425979412856888) (lf 1204363) (lf 1204363)) (lf 11215841098488869093392) (lf 15101272273) (lf 3383707)) (node (node (lf 11879587985) (lf 6789194543922755797030) (lf 11879587985) (lf 11879587985)) (lf 138551150198964) (lf 16980484325) (lf 136354877866086)) (node (lf 34636831121431) (lf 13893197963) (lf 13872496543863466164280) (lf 9150611993433217990732)) (node (lf 2751782949) (lf 565269) (lf 3211553) (lf 1022420479438716948))) (node (node (node (lf 1138699) (lf 124807723860036) (lf 1138699) (lf 1138699)) (lf 1482805) (lf 107598678076773038304280612) (lf 1523770)) (node (lf 12080816274) (lf 13624729795) (lf 1974385) (lf 9150611968144450551838)) (node (lf 105014166282383) (lf 8707800064226900869260) (lf 1139548161054703804) (lf 9298194960918998990938)) (node (lf 15637749925) (lf 1108004270019068054) (lf 3473723) (lf 124804636852246))) (node (node (node (lf 94567664820362) (lf 855761998686928910) (lf 94567664820362) (lf 94567664820362)) (lf 12416508055) (lf 66528037642313) (lf 126457528238156)) (node (lf 1677910037) (lf 963883583378350274) (lf 2023669) (lf 125356003328046)) (node (lf 1008894837821472912) (lf 1071970524325265550) (lf 16712081633) (lf 1022407284762116108)) (node (lf 1417261) (lf 137453652033738) (lf 3424599) (lf 1022424878290599968))) (node (node (node (lf 1140973581) (lf 720658410059857942) (lf 1140973581) (lf 1140973581)) (lf 94905178124558541550665754) (lf 1941707) (lf 139652339056726)) (node (lf 14563877013) (lf 15638012103) (lf 16980582645) (lf 125358687682646)) (node (lf 125905692598437) (lf 132506252353681) (lf 3244303) (lf 1022407284896333838)) (node (lf 26941189316623) (lf 69825364451415) (lf 3457393) (lf 1022421580158320678)))) (node (node (node (node (lf 106663500726410) (lf 1044959920468590648) (lf 106663500726410) (lf 106663500726410)) (lf 97318524526737) (lf 123709555343520) (lf 98966650126366)) (node (node (lf 1543675923) (lf 882809986878046270) (lf 1543675923) (lf 1543675923)) (lf 69823216705583) (lf 16980484269) (lf 8412526032412612132894)) (node (lf 52231030448159) (lf 5436448837) (lf 16711884985) (lf 8855401038958056620110)) (node (lf 3288670245) (lf 52232775720983) (lf 3178789) (lf 1022435872601735188))) (node (node (node (lf 2885902347) (lf 124807858077766) (lf 2885902347) (lf 2885902347)) (lf 31339638464533) (lf 57731273252903) (lf 1753174)) (node (lf 1252017190694215698) (lf 11953940561512800755778) (lf 13577312605488510795824) (lf 113261241024556)) (node (lf 104464343359638) (lf 1695823) (lf 14093884496544902529086) (lf 9298194966416557129828)) (node (lf 1400875) (lf 1777753) (lf 3547567) (lf 124805710135322))) (node (node (node (lf 1171471) (lf 7969714093854136991758) (lf 1171471) (lf 1171471)) (lf 1107986675349635222) (lf 8855486620552901755048) (lf 119860592590926)) (node (lf 2214797333) (lf 5436416071) (lf 2023651) (lf 102266661453876)) (node (lf 123156108083344) (lf 62128917192783) (lf 3162371) (lf 1022420478901846028)) (node (lf 103915460059301) (lf 1024091) (lf 3375461) (lf 1044959918857977888))) (node (node (node (lf 3288473613) (lf 972865486348091418) (lf 3288473613) (lf 3288473613)) (lf 1126003273486450858) (lf 1958059) (lf 136354072559706)) (node (lf 7969822190145161576596) (lf 14564335817) (lf 16443547829) (lf 131956025983066)) (node (lf 1026919682631049378) (lf 8855446076609772716176) (lf 3195157) (lf 1022421578547707918)) (node (lf 97318524510351) (lf 69825364451359) (lf 3473779) (lf 1022435873809694758)))) (node (node (node (node (lf 1188989886728962064) (lf 1044959920737026108) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1080961228892078224) (lf 1876195) (lf 119857371365406)) (node (lf 12013707411) (lf 12819325103) (lf 7584210991) (lf 8412679154799943008286)) (node (lf 52228882915343) (lf 114912724082829) (lf 1007707) (lf 8265123247394833252438)) (node (lf 7046832169) (lf 103367511432038939215151174) (lf 3162407) (lf 1022405086409916438))) (node (node (node (lf 13624254603) (lf 1044959922079203408) (lf 13624254603) (lf 13624254603)) (lf 103916265447573) (lf 9076870068535266394278) (lf 1884262)) (node (lf 10671562903) (lf 125358017388738) (lf 16174948529) (lf 125355869110316)) (node (lf 1297054836638023696) (lf 52232104501263) (lf 1148555360443678910) (lf 9298276032309361573990)) (node (lf 11611234467) (lf 136904298930391) (lf 3260743) (lf 124808529051674))) (node (node (node (lf 96217938927759) (lf 1044913185855619086) (lf 96217938927759) (lf 96217938927759)) (lf 1405154423310975000) (lf 909411) (lf 131955220676686)) (node (lf 5972959257) (lf 5973286981) (lf 1859795) (lf 119859250413626)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 3178761) (lf 1022431474018287628)) (node (lf 103915728511117) (lf 1024077) (lf 3424615) (lf 1022421580024102948))) (node (node (node (lf 5436219409) (lf 118753564753946) (lf 5436219409) (lf 5436219409)) (lf 68723570860085) (lf 9224444023323630321834) (lf 126458870415456)) (node (lf 10404369013426501148690) (lf 5302231115) (lf 8523800663) (lf 126459138850916)) (node (lf 1324114368224616482) (lf 14430134467) (lf 3211543) (lf 1022435872199081998)) (node (lf 7010555477762724118670) (lf 1843297) (lf 3408249) (lf 1022424879364341808)))) (node (node (node (node (lf 1384601) (lf 1044959920871243838) (lf 1384601) (lf 1384601)) (lf 1532083) (lf 1876069) (lf 113261375242286)) (node (lf 1220629) (lf 17114325167) (lf 8523735087) (lf 9371927861033094037534)) (node (lf 52231030431767) (lf 130306155323533) (lf 2056411) (lf 8486511200076538052698)) (node (lf 12416524455) (lf 135804250415303) (lf 3457327) (lf 1022424877619511318))) (node (node (node (lf 1206988890464952330) (lf 675618011176157198) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 9002857885867424759956) (lf 66527500755045) (lf 2080894)) (node (lf 14429642899) (lf 12027736546106405347394) (lf 974899) (lf 113261375242286)) (node (lf 1297089471455625232) (lf 936862535504150670) (lf 17114734817) (lf 1022398488668962828)) (node (lf 12550791339) (lf 6376087579) (lf 3178833) (lf 1022407286104293408))) (node (node (node (lf 783713206245908618) (lf 1044916484390502420) (lf 783713206245908618) (lf 783713206245908618)) (lf 1531963) (lf 614443) (lf 119861129461846)) (node (lf 12416393367) (lf 7047159881) (lf 8121131109) (lf 8486529196882861523002)) (node (lf 95119098552483) (lf 123709085556937) (lf 3293449) (lf 1022398488803180558)) (node (lf 8707709976289488486540) (lf 69825498701911) (lf 3285391) (lf 1022435873675477028))) (node (node (node (lf 14026940559) (lf 936836689732173856) (lf 14026940559) (lf 14026940559)) (lf 139100906021045) (lf 7584194605) (lf 126459138850916)) (node (lf 18144022454287) (lf 14698520779) (lf 2023639) (lf 136355548954736)) (node (lf 15503515811) (lf 5973368901) (lf 3326231) (lf 1022407285298987028)) (node (lf 8781505959783715618958) (lf 53332690018337) (lf 3187075) (lf 124806381682736))))))
set_option maxRecDepth 524288 in
private def p13853 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2400380b51205246e0198079008e0124030805f065b0bec252891a864b0cb423383248b1b01d42c68356924f028412b85a30ae5249607180a282eb10bc0ba49238aea145c057817301f6078c02f491788d211d4194457f8a1a0972241c51105e611442168511122e120c22843458aaa15fa19fc33f06892486074814e923f00740a7491d88c611b4194491b8922181a48cc02300360db248bc51108a5245604a80a29227020407544d385a6156a18fc4fd0946060421b4317891e13b42934251862e0c7c23b424984a2134c124491184361372487c223001d169e29a817880c300cc03c80608a5f1364267824e8983146425d84610b4e183429744bb8976130436ec8c9113e0992368c1a302d91aee0d2816a8af30414064890b0126159c2bc80b084eb1b4435d82750db91c7e1ea83cf0e3d24362af8506921700b4029490989fa10e2483c2db106d24160a881768fdf20b43f7842f1075240e47f83a691fb136c1d345d185c2174247cc55f0c1505660a8815883ab07540b548e589ae0e9a471c2b506451486290821f114d237e07380a8914306e445048a9843e22a245fc081009922c603c804c91530a5c0df8270913b060412941af835e09ba303c1b508ed13be277842887330ec41cc4603887610da09bc8df026d1806011801f077917fe23a81de8bf710ec215439786e20e5a2fcc27f0a4d17d60dc826a8b8b0a94163439787620e5a2d0c5c50a0a12262d085f485631224158842884f309e430445f384aa08f22f8c1ad089d17be00b853502e517a62a880168417005c2a8820a88bf02cc2ba845e8bcf0d7417d833c8bbf06ac22745d58356114a19fc46d067d174615282ca8b9b0ec428245a98a3216a22e4c41711f1171627c88e28b87105447e45bb89fe22a20f7c52103dd16de28c889c84f706a413d45ad810622c2212c413084910c620a84308a6314542984433882a10ca2d5c6030ba1168630385d48783177c1e045958bbe16522b4c5df0ad1166e2ef85b68af317cc2bc44618bd211822cbc5e90bcd157e2fd85f88ab317ec2e245578b5a170a2aac5ad0b75154e2e685aa8aa317342d045358b9a166a134c60104d100ee2ff803a8a2f17fc2cb44c58be21312261c5ef0989005e2af8016897f156400b445f8aae005a002c55500090f062a9800484d31544002426787de0a44078826709861454134845f097e116c28b86090c0617241e042658a320992133c51904cd145e28a85348783145c1e044278826109a2c8c083117d0f2628f83c881ef147c07b426b8a4209aa29bc1ad0b21147628e8536878b147c1e243c38a3e0f0a138c52104e10f1e28f83c682ab10740aa4439883210e2215c417085510de20c8436886b106421a426f8a4209ba216c4170859149e28d85268a9f147c472403b8a9e001201cc05f007200ec23b49018596106c15484dc807b137404e803c91ff0ddc1bc800e807b11cc238803d119923f624c843291f7087c14c83a491f31074239816d03b903ae075814e8c97192c1e686708c0b181c30288d28b3b17a42ce48f7857620ba44ec1b3113923be1f3852c87370e6c26e41e1850e0782476c1870fe51b3e47b801683df07bc0fa82708baf005c47b80428b7b175c2fd85bc8ba717a42e9455b8be6156c00b458d8b8604e42d6858c8bd70d64476801683e307c40c145758bfe15d213dc0e911dd09e630185eb098909de13c86ad04ee1aaa13cc27904f61b3a478c13911e215e22b7c6010add23de2b08558827f162409f48f5811e02c21b3c3670049138e27185ed8bf617b426248f38b0a15962ff856491e317cc2c445618c021582477c087004923b62ad85f30b81164e2f985928b9701fc01245af81da0092065c0cb01b20e622d4c269078216a42d785ca829b021c0a645c78bf6171a475c5af0b5117662f485d88a5f145429784bf04c923a627a84990a59239e03e806091cb11c426b83c691c70aec21848e185f60c8a2c0c5ff0b01237e2c5855d8aba005a2d1c5cd0b4502de05b80248bbb124c29644618bba118246ec21f1189236e467847691b301741a145338a2a14ca44dc5211135235e0e285e185321782136c521043e0a6413648d5818204ba1d5c52107910e9627f80c104a50c1e1d584d107490c0e1838303001d234e28a84f5093214ba468c419083a060a467c30105fa003a466c41b083a003a2f0c521043e09c2226c44d0bc1232e24988c98a2a14ba463c41709d6121c21548c589fe0304126452d8a2a14b2461c0ed04b9167e2f4859e8abb177c2ae409b8446137404d824c91830a9416441538336054c0b648bf83ae011a07cc0cf0122028409d856f0c02161a07bc3750785000607c800101ed025e04c809709b909ae10e826a917b086c126414b89fa052a45dc0e5004922e620b841b056522de17082e3064522d60cf802491670b9c01248b183ae085a2c8c2f10a1a12c422944818c021642001c00302b212040ae45b38bfe16ca457c35f004922b604a80a6915712941a34133818204ca454c0c1074d10a620b8428914f13fc26e48a58a3e0bfc1e348a38a36123417f852709960f1a44bc51f112d2286290821f04d5227e30485a58c06169244ec21904c9226e10f81bf04d522661768452912f0c141e4c375079111363038604829710642518181087105260a480190295112e22580230899) (ReplayFast.packedGroup 6 0xda20acc18702b124ae23d892a83ab068c0ea45c389ea170a47ac0c711e907c60ce81f08b5b06a42d6498580f2261218bc033062d0a9617082a4814b01e405245c585c21712460c2e111812626252805d040116be0d485ae930f1234293498580660184252805e930703342ad44ef82d213bc0b54981831a10840a8815a890b121425c47d388de11d41a3467181fe1f4a2d0c5a10cd20f54338497f811203aa03fc07f00c50126042804892fb106c20c84d7099e0e8c0ffc2e3059107de0ff846f03ed24d6243893484d709ac276846988d2149a33ec16102a9026607180a301320f1a1bdc37b078d16861e5867c89f313e41d885a08cfb0f3c33e45a78b4e16e24bdc3bf0cbd01060148040926f10340a74067803e24da020c067008125e60a8817292ef0b940124975805a014a024c31d009125ce1c580b292e30bb415a496f85ce0b2a4b6c02b008123c606480fd11e202c2485c1ad0049186601980790091030e04a812901850da6177808906d100de0d68450806b00d401b847680a70ccc02946178222242a15fc2a3085e0afa30ac6150c2e0fac30c431780f2011a141c283062d192e32583cf07ae190a4b5c091045e028212bc18b04ad259e00b85a304ad251e29a81769007032404980fd11e202ba0aec18702a205723e9c02d00a11e161c887a8808701b4021467584b2251a2f4c5e90ce915e60348578845708ac3e9880304661e123bac0690ee9258625487ca9297096449d493f8efe1e5a476c0c7011e02ba3c0c4cf09b2049c09182528e1b10643c082ad0e1a1c2e21e870a8f03111421f82ad0e110b563c0882905aa20da403c80711da1f8a48fc23302b112ce259844a922b01e4019805e91c701b445cc02b007d1b4620b841d0da122de07383bc8f0f008448f477f81b6245206ec0dd0a5d08ae45b878704561dfa45bc22d045e1f52406c0e30102053a00cc48f099200642934807832606343e8478185ba0b64411471580da01d43ab467f800e028a2e4c5cf0f7908e611c893a814b00cc031401988d611c423984170832106c247828312b20fdc05285c90cfe03b428785450a76101c4b3880f003209740c281a9033e24fc4a3871505920d0c15a80330646012238ac80709ae11c41e3846b067a1c5440685cf0f9e20dc40080cf00e60cc4167855d0cba193c2c583ef02711c5620c87930f1a1e0c3c084a90f160cc42178714900f173c41e45f1896a17c200cc01b003209723f7c1e70ef519fe05289590506133c26b84190836150c2a28967100e19fc40782cb0fde0e9a407c021004609723f7c0ab0fdd20362e788308fdf259c2e787a9115a1fd233fc9590a86151414180a512ce201c26784d7074619fa340c4430ded19fe2e7883d10620e3431745c9814a2564141846b08e2135c20c841b091e03a42e4840d028a102c2a1854512ce09742dd80230352067c165833d0cfe20cc41c883b0ffa1fbc41684a906621c5233fc0e904ba106c0118471082e238c235847108361064074825d00460b2c19e88b9128e19fc1c088228cff19fc34088270f230e143c8468186620e34326467f8f160e1441040a592b20294205867f014a256414185430a8a106420b844b0d02201e2e7883a8d031a2c20c841708961a043fac3830f251a2e07180a88d031064281868b0d011c3e21e86fe8d03105c37d467f814a256420b8419091e150c2a2840d0816112c405880f0cfe0e04402467f9012202c40684cf08d611c426b841708360adc15a88b70652201c19e83a303ae0cc41c687f509521c3a052c9590a8a02944ac84170832150c225880f12961a0422184450cfd18162a1863a814b02944ac85430a8a173e4b0894a846318ac1568634814b25ac3e7895907ee0a0c2a2853b0462029445687a9129e1ef407e8612814b1f3c00f80a50f7a023404a87a901fa035409d85850aea02ba118c4cf09b2105c20c87930c4208c44a6822f02a618d431b863f0c7211ec213824b0b9e0a34302496b92b2105c20c85430a8a112a4b4c2e912a5259e20b8419035a1144010825c9277105c20e893a92cb105c20c86778cee10fc33a495992b218ca4b1c33b0591258620c868112bf110c31b495d82a614ba4adc0c90161256626b8471078e255e1e586308f1f0e1c3c748e5882e1064258844a8d0b133c4724681882e1064342843f0d01254620289510f99101620284031065255620b841d034e05b24a9c41708360ad24a8c4010f95253e26784d908321074126824f053a060a4a6c7e30f2608bc407494b882e1064341868b8d16252621e8686928f03940544945824609324a1c4170836250617582b48bd319dc21e8678840f17a4103493f81da00940d481a503b924f60428368927706940b64939905e20e41c887a68b93006c04380810b9124de00d814e926b13ac29348c9892613c446442a5854a0ad2499c083008d24c621681a7085124ae26f892a925f020419442ff85fe0f12496c08701d515fe0d680e90afd168624a841508861682477c4f711dd04fe2ad813e87570eac23a82709253111428243c985fe0f222fbc5f70a091226244843084cb232422d82648bcb157c2f248e186ba23822f9c60d0c16174c2af84270a0e055c2f945e3925218322d5c5ab0bc52436486860a9257111421245f78b5617da494c597095922f627d825911791136226852c9207)) (q (ReplayFast.packedGroup 6 0x25dc3e38951019e01d409c4177903210640bc817703ca0a3c0a887f70db21f64368827d049d0b9e4138819099e11ac3f4847109ae11cc20b84190a1a14dc01b84b310460b9c17987f703f2208419e83a3104a07941c683310d9902ce2bb879f018e023c0598945904e09561c5841908360e3c1ca882512522082092c18d097d03760b880dd010e095426784d90249037612a80dc8bdf1f640a885ee920f0b3410882d31203178c410423f89b213240e9823f0da123fe019893291f700cc2c848ef920220823b5c06900e61daa387c43f0e1d237646e80fd01fe1d823cec79d012a1e0a46ec79702221d9246bc129013922f63cd87a9085e1e823edc7db1055121624287c885bf22f416f82dd106522f6483883a8fb720dc21787ec890b1f0421787ce84230b6416f882483b7208421087da82cb1194239846b004a0844242816503b514c60d485308fbf10843ef45f1882e106417885f0849f105c20e824e8fdf1d4c18888228fa31d143e181cb0f7d1cd63ca8763020a1eaa303c2f3087112c62358465081a12e20efc4cf099212c4289416588e611940ef8165010a009218ec31d0565178e20c841b07420b2a2f0c7d108421fa2297c4cf09b2106420e824d03e214ba2e5c50d0895156620b841b12e1148620c841b12e90abe0938944853311c426b83c70c95074e20b841d03a6093e0d1816a83fb11ac239829d129e048c0fe424b8f9e25843e14125828a092c092824e81d7102c075425d88e2105c232841b05d2087e19482b6837f1f1c3a987b300da033c15741838fde1fca0bfc2f10871039646b81bf0bc223ec14c88dd033e060c0bf80e511fe09742768520830723ec14c88dd033e087c0c143ab810e1cd20e2c2ef0b95039614c88dd01ca03b447d819f043e03041388183017e071427f817f0bc615620dfc1bf0532087c30383ab0c7906fe14c821f075606fc2a188a792ae18ca0e1c6c304061aca0dfc26d0532030445e828a830706fc0e181828bcb00340bf82c889bb1314453449d893a23ba1bec37d0a3e1792153c4a303020a9c216430b86120c2a110c4ff044213724c7c48f0a4d214e07f88528a3f0b8c16544fb8a3e13ec1e3426586e213dc132450582fe2422228c4130a0910e620c841708a10a9e21c8437054e0b1a4c6c1a702d517ee29285fb0959220628f88809317129c2a646fd888a10fc37e497585ce0b221cbc4f3072d22961e7865e86ff0dfc2ee44ed89da18f427684cb114a249a47cc4910645129627885dd11f212921aac4f70cc508161028355095d14ce2498532926312741f5852c86ff183430585d30abe0dfa486c4f1121a177231ec63d079e18c2399c443087a1cca495c2290bb90dfe278837e92530b94165490b85e2242a477c4f10a5904ce02e81328d9f173447c88ee805300a402842af8d9e238a078c29101e1089616c82ae8387070c112442d8a3610b22f0c4730bc112f611084bc8be7137c2f949278c7a0f5c31548ab87a618aa2f2c05d115512ae22284a50bca12541a784aa913f124c25544a589be24a222bc51b08ad099e252892681e3099c44f80f0924f01740fd425f84be0a1222bc4a508590dfe2708456855b138415685f6827b0dfc464413b8276004409e45f7888a17dc49545dd89e21772487c28f1191156647f83a888530a0410f81b9837209ba1c4c3b106e213842ac855f08520e2236ec21909e217b6147849f03661b72214c4290b9908a6222847b09e21384306860b06fe174c2af84270452141a1bfc445082613c428a84e10c1a182c2e9855f06fe17b2479c1c1040123ae23781de8e2f12741fa852c8d2b0f9c34a450588f61182262c221121d04ce14e813288bb0fcc38b42658a2a09920cdc19b0305115e222892b07021412132c457098a17b4475860b04c9115e22e845686ef0e9c183837705912286052812c8c0f0a04450442d891e0064303439989d6121c216437986e20e6205fc0bf06f2027239cc3290e720caa27dc47109b913a61ae840e84b313ec27482590a250abe21082ae885310ec155842886ff14141bf892a91b323cc09c458d819204242c64097812e029a182c305078922be14e85a8816f03040964057826204bc02b80b691030dd426e40ef877203ba301c2551189173627085cc8a13138428442b5856a0c922e6c4f30b9916ae03a84ba8b3f1254222847b055a0d3449585ab095507b62cf859703da12b40b88602873313cc1cc473986be0ad239bc35d05f60ca239ac1a9042517d61c1888084fb09f42fa47318e721cc421f87348643111439b431986320c8423b489d891a2382234c46904dd226e24b84ac852f0a5c44d489980420512284c4f3076214222f1c2c5001d122624485068bab021c0a245a989fa2272298c08b042d0896112827088a724c42298428885710ac44c842c89f3122c0e9842b085a0bb42ea43c389c213e20b4c42d126205a21bec4a511b106fe0df829b04e10c2e1e183c506fa0c2c00744bd82fe055222dc363115d11560d6845488b3124c23d88c9088a178a078c3ef01e214cc298845b08b212f42d4436782960c7c163c2e7058d0d961b2836691e3034449344bb812623c2241c1ad0905115e22b84ba92d703444b5437b80d625d2029c06b00a50afe16c82be86130c241bd491f830e247a0bac18d02e909ae13f826a8187036c06143698812) (q (ReplayFast.packedGroup 6 0x1e604a88cc80df089c45640558cfe011a021c47109ae119441383c70f660efc021832b0cd2190c1fc83fd0fde20944bf87c68087209c3d983bf08e2135c1e380290f12133c2328419083a106c02180330c32003c19180950f3e095432f83ad05c6258a021c7b300521e24267846b08e2135c3b88055065e0d0c1a3808500560e2c3bf879f00860e9c2bc80e7028e1f1a02ac0290f121dfc3d988270ee2045c1df847109ae0f1c267841908361e7c12a80430d361a4c1fd83a7075a208c17782c8808700a43c4880d025900fe410802b8832106c28f4029805200aa01ec8d103fa0522014c029100a027c0ca81910fee08fc3ec402b807a208c014880501a200ac3cf808f00861d4c02a80a1007e01dc29787f680ab00a44028417083a089c117822d0fb220440ec816e808700ac3cf808f007a208c014880501a2105c038803f0142089c117895d0fb100fe0478823005220140688419083615b42b885750aba0b34167882112e60b2a015c03d104601540218571007e00a440280d1082e107403c87f700de1f643d980910142089c116815312aa05bc40887e91052071c0ec81250ea61584015406f808615c4014806f100901e60148805013e08fc3ec806f92d61eca02ac029100a019403b806b00e201d43fb87710ea61f1c06e803302461fa40f9805e808700f44118595008601dc03580550fee1dc43f48051833a07cc4684043807a208c01f8029100a03442ae403f859a0b6c1678901104900f63d980910052201401e8227007d00f601487b30122201401e803f808623c2015c02b00de00fa01ec7b30052201402180d1013e133c26b84d909aa105c20c841d08361324117822d0fb2204411f816d12aa05bc0ec87f7004620a40e3875300de22e42b1855b09a6241c41089630079010e20b8419030a06640ca88290fee12d4178844e806f03a449b4029808601e43e380b30ac21ecc01b875300a21fdc0748091005215bc23584710142004406980c712da22e4412879f061a071c177840906d2178c1a383ab00ba0532021c0b30ac21ecc01b875300a2010c3fb405180de014445c404380f21f1c113893b0052022401b847308ca06a40218019096e085445481e080f31ecc01b8753005202cc2b088e3038e01443fb80438352022c25b8216806f1ecc0488029016615bc02187c7019e0284113893b0fb201e401b818f03261fdc2f8882880f300a420c841b059a005403c81771052241c169879f02f220842bd82c90ad20cbc19d86170ee101e60428825042205cc168882901be20840d688b2808700a4042892108120e0c4124037805202143d98091016615bc3e380cf0142089c49d87d90466204401b87f70352075c10988a9050900de3e380cf0f6601cc2ad8567006e1dc433881e703d21fa41218818806f1f1c06780730ab616243d98029013e135c26c841d083600cc007809d01be209c081813907ee0ffc41282ef02c900a60598481013e135c26c841d0836208c01b80290fd2015402187f70312020c3e380cf0236206408f81e303ce1dc40b580790066003c46b805e82d7020c01487e900861fdc0c480370ea601440df41658a1e0ef208fc82302ca00dc105411b831207940b2820a8107010c3fb80290fd2020c40c81e508d611cc0fc861c810703a402187f70166120401487e900aa1584041875301021fdc3f4882308d611c42398145024e1dc40fd88270686079c19a861e8107047c028c417083a071c0e586bb0fb1010e059856100861dc402887530fde0102028c0430ee206a4059848100521fa402a803708d611cc20b841d03aa020c3ec81870236075c2d682130f66078c100802d02d61f1c06780ff0ab6159c028416b81d205140a7829b0a8a0a2208dc41d082e07543ec804300521fa405984810ade11ac23988110466247c0e387b30122028406780c70f8e1e7c1d582450401010e059848100521fa402a856f02d61f6408d87c7019e010c01988cd011a23ec408817f84660282021c0290fd202cc240805502d600dc08d87c7019e15843a9817f038e1fbc021417f8fb2061c03e81a90426078c2f7416b835202cc2b08417083a05ac0ea81c70ea6047e45c87b2823700a407487810ba901564118417083a01dc03580710fee1dc43a988fb03aa23fc40887d9038e247a014c0371046067c468802900ee01ac3fb81f30ee100de1668036805300a4123879f011e031c4a2845e8053067c46881e304862064123879f082e107408f857d0af615442b4817f0fee07cc3b8811b005201543a9832f0666075441087d90a42064c414417f833e23440f18417083210740c781970fb220a44a5816b0896071c2538208816715dc059811f848e090c3cf881911da047c41341798f3e106420d82cd006e05cc0bb882905a6208416482cb06760e2c4138771023a23d20bbc1ad0a2205fa0b9c2cd099e136426a841909922094168868511dd00de20b841910460b6c16a88250a2200da0b2c4170832129c25485cb105102ce3f485990b0e133c235841708ca1074059824501be147431f82e71052241c0c68177085e20840bc817302a21f644a5893b034a05ac11a80190a92152c0b2836505ca208c25c882503aa034c3a98071097d05e640c84cf08d6147431f80df08e613640f181eb03ca0a4c14787710fee06a403e8215096e09c441186910246) (ReplayFast.packedGroup 6 0x23343ce8387000f00a44a1802912d2001a00bc417083210e40ef844e800f00a420b841b08ca001c238821e800f005c014808f000e01d4039802d0ff6156404783170032014423884d7082e10641e382a50fb6010a003c04d000e00743fa883a803b00a426b8017011e101409a8471078e103c00e40438d120f3c336401d882e10642d089650cf615042f4400780fa02a400382390052023c02682df002e101400e8043009e1dfc038404f88d61194014808f097208e400b806b009e201c09f404f80a2091c401876080871ef43dc87ad01ae064c09f401d809a007402187bc803b001c11c8029011e013400b8405003a010e12c85ce803b00a404782df002e107420d883b003a035c04a806b001e00cc3bd40078052023c02682df002e101426784170832107420d84c90a2601bc04380070102173c04a87bd001e00cc3bd804f00d6078c0ea88010336060a003c029011e11ac26c841708ca107426484b903aa08f42c880070085021e03e80a8810317242e7801d802e00a420c87a9003a12ec1c585d080fb02cc014407780e601b43a5407181ae03243d2406f81ae0354405406b802e03fc027813903c6162c2ae818511a2201a027c0ff11b219c2016c0750ee900862358471067a029200ec7bd106e1ea42d5883b0f0a20c200bc029002e013400e807b099e1364010840b018e24841574021816601ec0a28021099e11c426b8419078e048c1d385d108ca13242938083099e135c1d3803e804302cc03d84cf08d605140a78127081a14740168021096201443c0402d88e6136403d80b3028a049c138814f0816133c26485130a860a1c12d8237004a00b412e402188e2105c232841b0a92006418b821e803b00a40108017009e0074059814f0ebe102c1c18776809f00744a1877701c6133c23884d7082e119420d8953056e0a94051877f01320ba43b980070ec20ea41948391008e006401fc8a50cc9007620b841b003a00fa026c5590051005e0108029082e106c3b2897112d21f3c02787bf03261f2c16e804d12861f3400b87c3049601ac03b80710b26260c3cb8095119a00cc3e882470f8201bc0ac407180ee17044a187cd08020d6c18683110c321d1200bc04d0f96107420d801700e21d14019800f012a14bc026841b083a1f2c00b80710e8a00cc00780950f2e250c3e6805100fa133c26b8419035222ec17087c9090a0ea41c886e8802f013c028804d0f9e1f2c16e87bf0326020400b85350f821f3c0c98417054a1214482408192861f34066893e80d71f143e784cf09920ebc281851300d5013e3e7804f0f8a06644b487cb05ba133c20b841d083613244a187cd0a260364281806b03aa093c3a281c7056e01c418685d680d711ac232824b09721bfa027c239009b250c020c7cd07061df201fc2b308e21194044892e805b107420d8033001e135c26c812301390086014841900420cbc460895305d200fa010c029004200b420b82a50f9100b60148969082e106c0148971009e11ac238841708ca106401680e301a20d0441886550ca610f421f86570cb2013425c402d809e11ac23880d1068220c40208081082e106405986550ca610f421f8657005a1962020c04f01a21e2c418847108d60d04043806b082e106c02082b305d620b406982dd082e106432a8653087a11043c383f70bd501063aa808705ba11c4235804f068201ac20b8419061a01044a186550ca6158c416844101a6156a043c417054a20aa010c04f0052133c2358471082e119420c84c905720084043855912d20d0441b89430caa194c21e843f0cae1964289854709721e1c13d4053882e1064029408792d21f2a029c4b50bbd0136043802d8a8e053a010c02900421eac23882b908d6013c1a483410052105c23284190836194c32a802d06520acc32082ed05d60c443ae8759087a10fc20086570cb2151c328402d805202cc23882b908d6013c1a48341009a00b4328404d8102033a016c4d708e20f1c32784190caa105c329841b12e21ef41e7843f0cb6150c32c402189ae11c41e382b908d6013c1a483410c9e0f2c26b8471078e00b415c846b009e0d241a082cf00d6105c20c841b013e0c3418882b3003a0bb401080530ad6155c1ac864f07a2194c32a865b087a0064026875c8043135c1868471078e037407d841708360acc010801d0cb6006402681450e8903761e8864e813f0ae4167806b06ae16fc2b2837b08e211ac02783490682250c2388465013e0ca4320409f81f6027c02788dd0f9a0e0c3bf877c81a3105c15240cf87ee053a063c147016700844a9409f810222644a9408f882e106c174831c811710244bf403f807e20d4199882e810724e4041838d071e1e82041c82d072a1e92021c9530042028a01fc335066e20aa014c7b30052010c203803f0ee2209c1df84d708e20f1c235882306860cd4327403f904e1ecc1df846508e200fc19184d7078e18643f7864280970b942f1403f8052101c0214029904a135c01487890efe1e7c025803f08e20f1c3d984cf104e0e9c4bd403f87160e4401f404b9046135c02587c700ea010c2328471064600a43c4877f0f3e20941fb87b3078e192c25d85430a8a020c2e7882880971194238832300521e2404c89250c961ecc003801900961fbc41383bf0c85021638f872b07961c9a041c41908360e2c1c8896f1041)))) (q (q (ReplayFast.packedGroup 6 0x139c293405f84fe24d202dc35d0bce0cfc4c2891c80a713b412040518136236a026c3bf0622190a01dc4310b7a0ce2019c3f1094900c623d84f3076612aa016c2190bd900ae24984ac803b007419540298826138a013c1170222219a010c8510226210200ec2fb06d9005602e87d31311004e27f84ed04362202008c01f003624da002c47108ca0caa000c015000e01b4034801d00021c5439e804f00a21d743a480030eaa0a8c21780050e821d0c04980fd00220b041a2895a8023000c3aa83950eb50016000806d003a01a439e80510e921c54027875d00061d542178007099e135c23984d9082e10643a1800501b600443a7826f0db209843a8812901860e8c3ad81c50206068c35284210e8d0046000806d003a01a439e80510e921c54027875d00061d542178007082e10640e9874708421bda002c06d00021d0c00e80690e7a01443a48715009e1d740018755085e01940038417083200440e987470842001403888cd0ea2040405d86a4800b0004036801d00d21cf402887490e8e05440038715009e1d7439f809100061d5421782a3002a009c0098751020200141e085550b060afc16080f507ca1d6a009c007009e1d743a384210e7e136420b84c9025209143ad874d0482040c117868e80231d0c0288749009e1d7423984d909921d3c137801100261d4409482450eb608fc11e822b0206183a009c41904c2040436c8611085e016c0178754802301443a4804f0eba1064038875104c2040436c8611119a10bc05e802b0ea9000600e80750022019400382ab082e106420e84c903aa000401688fb0fba00cc0288813119a1fb40468013084220dc3db802100f201c4014878d103615cc11981010b4603e412b880909061012010c07500020074003841d082e07543ee8013084220dc01680510066233403284cf09ae136404e82530356133c26b8419083607d4010896f1166039c1d340298062204a009c075083a007420b81d500021f7401680510fda054401988cd011a23ec40980110052163c2ca857100261e8c018c07902fe1e32009c01100260194491402982a2004c0ad81c71265000620e801d082e07540348007099e1064264804f00021dec3b3842100621dcc01d80290eee014c0f8876f00be091c3b185130eda013408085030e261a9c15d80c10e39017e3b787770ee604d426784d7082e1d841d48391020e04ac34b405380d2000401480310ee6001c00e804f0ef6107420b81d50ece108400a801300ca1da4217804d00a611242ed84b7090214c40e3898080a706a423584730a0212dc29882150032080414f8548809b1ddc3bd84cf082e106426485130eda140c3964029803a0194177802905de00ec0038069000200c43b982a3003a013c3bd841d082e07543b38421002a019420c80e1004a06743b4842f0e2201342d88225061a24f41b5853f0b721de431f83f1058101360a88013128d00ee000803108d611c41a34031803a01a4000806500560b8c00380310bc60e043bb4031899e135c1d380298b5e14ba001c33b005d000601988cd003a0144027841d082e075403284d900520004473806303c607bc001802f01760234003847109ae10643ca87990f361e8445e8151054605d436c83c700a61662017c419083607fa001c01d00660194000806303c600a4466808d00a2013c20e841703aa004400987a90fe61f8c03c8793096e01ac050856d0a2e25e2000c02900662334046801d00a2013c20e841703aa004400a801300ca001c267846b08220cbc19d804d00be20c43d487f30f7a1f8c39d82a300f201c408181510f26147440f863f0a5214ac25b806b014215b42b885b30b0200ec2ca82bd006200bc001815d07260f9c23084230002098c261406b8f26107420b81d50fc608cc4a685ad102d017e20e801d082e07540278033119a0234014832f06760134032806b0206017a035c051000e133c235847309b210643d787ad0f2a1ed415f815100e210bc2dc851d04e21ec436c85350c7e0a3c0ba405f883a007420b81d5009e00cc466808d00520cbc19d804d09b2132426784d709f601440098065000e0aac235806f00e21474035863f00be078c03985e103b60afc21785a680e70cec01988cd099e135c20b869d07ce0f6c34b86a1074602d41ae81c5041a22c2038c12903ea017a037c007082e10643cc88bd08420efc391406b8066233409a80bb025d014e003841708320544210826901e61c8a026c4d90992133c26b84fb003a0144032800708e6105c20c87f10fc21eec3d3882f107a054402682a3084210bc15f86a50e4616d4094826904e203cc36f404f85e2014a026c0fb0202017c0fa881c805300a407e81090f7500a600e8033119a02340288011002a0194003804d00c60cbc19d804f0fe21fac1518395005202c2027c08d002202bc00e80150af615d42cd8585009e20bc1fe813a809f02ac00382a3057a0afc1ca8083107a0bbc029404d883a007420b81d500662334028801303c6013c2be804d0a6a1ebc4bc87ac809f023400880ae809b00740fa81e300661644028841d082e0754009857d0aa614d4027804d0fae25e43f3404f8fca25e43ea404d84c20a52014c57b0b360af200ec07300ee1dac03a87fb003a00a408487fe8053007401988cd011a1ffc1fe813b0b0a15d44ad838b072a00ac3fc401d8066) (ReplayFast.packedGroup 6 0x112c00382ab01a211ac23887cf106e00bc197833d009600da017c41908360374003830f0006106420b844b107a20c419886e0803b001c00880030832105c2a2844b0036005e00382ab01a200bc1c0801c802300442038016806f001c15582d5106e20f43d4830f0b1900be0018419082e023c382870f0e110046008801706c20a6200ec30f1065005e00382ab00850046001800708e2135c20b84190896103c1e38017005e0d74008801b870220ea00bc04f099e135c1d18471078e1dfc041803e8023000c20b8419016a01a41eb83cf0e01000e00180170116004200bc011002e0074001840b1226028c20c841b003624a4235846501d624b4033807b097200f407a81050c8e192404687da803b143c00840178a16004600184cf099200740448011006e144a008c003003a026c0088016809f04fc003404381a20a62020c417083a0764020400380062562020c23b02dd000e0968002803b001c15580d1028d006e1db80f6800704d4084804309b2119409d8017034e04bc001806300de037a001c043026a042409d801703be04bc00382ab08ca006c178801d003e000c02a80408007001c15584650276010c09a81df0212005c00d82f1003a007c0978055008604d4084813b002e077c09789190342013c2a784cf08d6135c2398053027214e405281fb04ce000c06683a3010d04be2a7812e80a704d40298108826b19d409a4149880620ea09ac1350083010400384030f1d051e0038417046104e609c8006827f0e043c7413b92a204d6021863281bf11cc26c826f000e037c1c08814819b001c3c888388087103c26b8471078e14f42a180070556119420c8135008623844be802f019a024447b803e82731ff41c28782826b150c14c412f80321682096c47109ae0f1c00382ab0a86101c068864a80a7136420b841d131a014a095c6770de904a62468736824f131c26583a6824b0e7c1cd412389fe048a08fc0c1023e04ba091c0c111fa231208fc0c1053a228208ec0a9014e237c481411389b6044a08dc1c30ddd044e129824d101e22d2015c02b0d9102be20a80ae822306cc14784c0816b02d4398410b84fe09b201dc2bb007500ce0078032814b029437940bd8502263a050c1970141028e00382ab014502ee05886f90dfa1bfa01cc51b017a02ec00c842d0071042626484cf0a250406084810110a5042643a810b1095041e0af815480db111403640fd887603f2014c519005104160038313061e1d5a06bc2eb01ad02be28a84f504f223a2029c053051501ae19482fd0569009e08b884c8043009c010806b021202ba050c193033202840a9888481fb10d405840db81b621e203ec47f00f903ee24b81ec80af13ac2fd4047853a015a01dc49b007500d601a804681ef03dc45340f987a618ca07ac47108d60d0a06ec2e5059103564558632808f0354023409181ba024432783f10cbd0376333867307ca1972047c08f01b9018603089150c320c5c17d845681e7220c43d84a910fd03a631f863107ce18ba012c20f041a0092073c44d095d038e23d847f0d6d037e13b827481bb1c2c38340cd8cb60f3c32740b38166033206dc10301fe215a06cc34d0c59035e177832481ab12440e8847681a7237439a40c98a76032449340d188ca11c419140cf8c36080c30e40cd90d2220c0898872818f0e1c3c940238046031a064c2ff0c79031e00f83ba818718dc1e1862c817f122c22940bd88ce17fa05dc46311d5023e22284430e050236253808d011e0d3c320402b80561b1a05ac73306421cba058c0b10d021bea059c0b301fa040c43540b390ca042443c40b1888a2522057c10d107d007600e836e8157107423284d909de014a052c6b504061b12051c46508e20c9a050c0a10146065c0c4888a81470284443818d111902860c58199032a2222006c14b06ce17140068168804f008401380fd0206210a010c0a1004e0082050c84510c20474438409f89da106427e8910813703a4044890a813313b42fc402781fe009a04ac12303ed021e04380950d461c6c1f48720812b025422e869a812b0fbc34a40938c2a0fbc1fa864e81230f9c1f5864c811f0d4c1a58656811b19e4322834d0ca1021e04383e307c20f7438c4087810e1a7c1ec8698810f0f7c1ed869280d7218c082884a80bb13b410e827f08d1016e272821904c900ce1be829d08ea0c0c0be898880530864014400f8302003a018c1b70cf900ae222847b09be104c02d849500621b2c28a84f100661b0c17c893107d61834252890d0ba6165c23080d9084a109c44f802b05ae063c0e48351040d00ce01886cb00b6167c35e83c90d820ec401940318a7600c202dc03100b614ec365405b8d7e01743618031088a01d4360805b079a1af202dc4f1083e22741ae805b05560a94035833f075e13a4091830680bb13c401888970d820ec403582ad0556227435e403180ba00c435f405d8d8a0f4c02e86bd0d860bec1e240318d8a00c436083d300ba1af41e486c280bb0f2c362400f89422424161805d053a08040e081bd098a003c05d88ae80b72274152805a81030a74060814b0302128c2d482c5098a0164479407d8406226a03cc1410286009203bc4fd054d01d624986ce802f0bc400b4073883a0882038c223017d01be276823c80db13b42f9406b89be17da034c70d000d019613f829680c7)) (q (ReplayFast.packedGroup 6 0x227c21d84430021000e067861d017a000c31340178a8603e2008c31f0c6d003e04f831f0296021400782a9058d002e29d863e800f18b415d8636800300e41418543061a18fc0178001130e228c49a807900720004005840706be0d8c4c384cb098e228c00c8283061a18fc01783a70b7604741d180b900aa10a4003861300de013c00f82a100a6009401a400b807200044c38935114600641418543061a18fc017848f081e002c1da806b023e0c3431f80390a86006400088a3130e129c20782830016123c49a83b500d60ee4017851b0c2601bc01384290022008415083a10296009422580b101b603ca005c935005e01e2000c30d005e006417f828104e6002c00081b5037600dc03f80b7011100060058039050613fc08e8071008600642a1830d005e129c247851b00360bf418088cf098a00041af801708b60ee405c8127060e03bc1bb80310bca115421b401782f6041a000c043091e146c00d830105fa13140058039050613fc08e8071119e129c186802f0032150c2078523076a000401e80310a0a0e7403580fd0896047c0598612801700e4186863f0a8600bc00c82ff00860a0414184930a36024400b852d0c16002c00e803700460764020839900b6189433786830c520dcc0144023861a00bc01c8019094e18fc141804305fe02442498543002e14b4005801d081e123c28d803700360bf418084c50046230c291828104e60c9406b8941077600c407088cf013a1344030803e806f074448b401d850209cc00e81b50091007628d8051003a007e42d84070702217200ec387080e0e0c449400b91be103c291851b003a0d7c2538543091e00dc05480a709fa007c005803b08ea073c215873880770d24253801b00a20bd4229805b01621964331803b0d0d00760e8801c8087010c17f828104e6006401c82830c7e02242a1828104e6235414e861d0c42189c36e863a808711b400c80390a860c34017848f008a103c19488f905d6008c1dd80e10086011c4504043930a010a022c2ff011600e41af846f05fe0a0413980190506150c186863f092600bc04880170a5a18342cb804500931874002808c808b0d24253848f053a011c03b8131041a011402c84eb017e059c02481dc808b02c444f847b0c6900c60b08031097a05ec215401985fe00e41418543061a18fc0178019130e24d4206840b008a01e60488078808b132c2dd804480f313342498515002e14b4306860b00b6189433786590d060dcc17c802908a206bc313405b80b60dfc31140458996131c09383a301720a940a2804506490066140827300720a0c2a1830d0c7e00bc00c828d00c214cc464866f07d61962030c28d011a187414e808880b724ac31a401980720a0c2a1830d005e102c00c809100de13fc2dd80c10282050c08940198072102c29182810506150c186863f092600bc253805b000a001c30e8019063e01e4058868b112a0c7c03040198502001430e8523087615fc0918077003218dc225860d09f217642e18171012a0922030c54300c202c403cc2b1118e059c03c40618706217a02dc89107061a2c42c403985fe229a017c02f0c7d00d62478061007100be3158035094e00bc2a6828109ce263a017c62b0a3600bc30e8005006a021c273862700b60a0c310405b811e18c444b89870c5e09cc02d408f879618ca043c98b006b0bec28d802f091e150c1418129008a021c1398281006a128431f861d000a023446488d30d0d023630485a50c4e16dc310408b850209cc044c07b0c25021e4c38089010e18fa044c4cd0371021e49a82830a86146c01786270c3a188414782190c7604f431a4085818222ba041c49301cd01ee31f863101e2189a037c0930c2a19cc1f6865c80d306c410180fa80cf0a3c31f4017802e199c279868c80c7055c02b4055926a0a92029c05300aa018c0818383109d018e1c1885480ab0e0c424405380a603fc086838310ed014e2fa8117070621ba028c31b062a006a027c891111e0e1442c404d85261b0a006c00f0019012e31583cd0c61010e0108612800300040924035800200d2020c001063100fe000805080270004009403d8002137201bc001012d00be000832c804f000448d401d8002094200dc00108ed006629688e909ee198200bc4f106a9004600880170232043c0908844802f00440808871022a2142008c011002e009c4364017820604344234011820221f2003c6130522189a002c28f0c4d000e24f8110800325640018001000e0aac20680d08007000420580010006105c20c82990032151420688bf0896005c23884d7078e20dc3ae883d009a1ef2000c00705560074068801b05de004400188b7000e00041c3877c8003001c155801d01a2006c1778011000622dc00d8003000e0aac00e80d105de00441de80e101da031401784170c020b6421d8001000a153c2d08019062e02ac06985cf096e028409b402f800e0aac00e80d100360bbc0088003116e000c0038601018e000c303401b8022000c00382ab082e119420c84c9003604ac00e800507aa0f2c1c0804f0a9e00bc29380410fbe19aa017c003082e10643948085087e1c9200ec01101a9006e00d80110f9e0524319401b8006239400889510c6500460018417083200442a2844b003a101c05d801b000d0076008854507ee007401780030b9d00be0018419082e) (q (ReplayFast.packedGroup 5 0x417f80d48007229c000c0070006000449a80048003150c31d80090a46000405e861a8003007c00485250a4609cc00e8003000e032400580010095002e27084f10d561acc356821906e603c401686130d52002c49580af0d6e1ae4040800c80170f9c1f586b102661aba004c007038e0a142a18007001618ec0e385250a46007c001801d0192039431880e9000a18bc0048075001a257a005c5430c76184c00f800f07de002400588a90c4d002600f801d0bba18340e3801d003e124c00180070a8a001430e801103620022007c6130016071c00e801f0926000c00385450a861b5c378800511520134361811b119206c4004860c8017071c003825e801311fc139859d0b2e018c0e64003803a0c140018020800f002c00a80c9050600742a2854300360024085851b0c7618c431380070c3a019c00c400789c2086c0078637088601d400386030c5d00260058545002a042c0648283003a150c28d801306160c24004863b0c4e18bc011800f002e030a011c61b08fe124c30e801100ce243c22c860d0c6a165c49a816300ad006e00a829d051a002c2a2810b0506007430280198c36232430685970b3a11fc30e801100fa116421d8635118e24d40ab82730036073200ac0c90c7e184c06480150046009400c82730c5e004c03d4019803a008c013828309da150c49a898701c60062013c4f11196177438b829107de1b4c36a88970dad0066278821b00da1b9c3718013079a0062012c0150046184c27685430db61bac00986f101e20f3413989870dc9008e00e828309da15142a1827f04d6026402f8065130e0a3423184790056008c37586e500260f343784023843613c4464860d00da165c37386b709fe01f403480ba802b017400a861309da008c4c3862a80470324139807b00430bfc31540158c2613dc00e849307e614b430685970c1615142a1863b06e2157c2e384ed044e14241cb83790b9a066406582b9015a111c00a848711e20e2200ac19908fa02ec4b3814b002a00aa00ec5450c7100162a280c90a86007c00e86210c6218e431a863b125608a446480e907d618b40728133000a187200fc0c90c7d00762a185450c260324318863f0c4218e431a863b07de24aa00dc1b103661ab200ac4970409001e24c84f10912141c15c85fd0bb210cc0b883a5002a001c31740198de201b4376400f8436003a00bc1330065004606786388007005c31d80030c5a24d400c4003800618b400884eb0033167c31a4011802e18ea001c0d90c5a005c1398003061a14ec06a40038a3618fc00183eb07e218c4317830b06ea01ca001c63b0c7e13c417b847d093a020c30680030b2e) (ReplayFast.packedGroup 0 0xc17f8001124d000e31e80018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13853 : (runProg 6 (evenMask 217) (s13853,get4 s13853 0) p13853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h77 h78 h91 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have good : Claims4 f s13853 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6486,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1181,(R u46 Z2465 46),Z3868⟩,⟨⟨(R u68 Z371 68),(R Z7480 u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1535,(R u53 Z2760 53),(R (R Z4890 u14 14) u78 78)⟩,⟨Z708,(R u117 Z1907 117),Z3052,Z5681⟩,⟨(R u91 Z961 91),(R u46 (R u42 Z2147 42) 46),Z3441,Z6118⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6602,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u121 (R u91 Z1276 91) 121),Z2576,(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R Z461 u2 2) u14 14),(R Z1603 u96 96),(R u117 Z2844 117),Z5036⟩,⟨Z725,Z1969,(R u121 (R u117 Z3149 117) 121),Z5822⟩,⟨(R u68 Z1006 68),Z2224,Z3550,Z6206⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6902,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1338,Z2670,(R (R Z4838 u14 14) u78 78)⟩,⟨(R u91 Z538 91),(R Z1789 u3 3),(R u57 Z2927 57),(R (R Z5238 u32 32) u96 96)⟩,⟨Z791,Z2026,(R u128 Z3301 128),Z5962⟩,⟨(R u117 Z1065 117),Z2321,Z3691,Z6298⟩⟩,⟨⟨⟨(R Z329 u67 67),(R Z7173 u77 77),(R Z329 u67 67),(R Z329 u67 67)⟩,Z1450,(R u53 Z2736 53),(R (R Z4871 u14 14) u78 78)⟩,⟨(R u68 Z581 68),(R u68 Z1848 68),(R u57 (R u42 Z2949 42) 57),(R (R Z5587 u32 32) u96 96)⟩,⟨Z897,Z2070,Z3373,Z6034⟩,⟨Z1127,Z2408,Z3826,(R Z6390 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6510,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1206 u32 32),Z2498,Z3882⟩,⟨⟨(R u68 Z378 68),Z7576,(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2785 117),(R (R Z4896 u14 14) u78 78)⟩,⟨Z712,(R u117 Z1914 117),(R Z3075 u64 64),Z5698⟩,⟨(R u4 Z976 4),(R u42 Z2160 42),Z3471,Z6138⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6622,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1290,Z2607,(R (R Z4823 u14 14) u78 78)⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R u65 Z1700 65),Z2878,(R (R Z5060 u32 32) u96 96)⟩,⟨Z748,(R Z1974 u110 110),Z3230,Z5835⟩,⟨(R u68 Z1013 68),Z2239,Z3596,Z6226⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z6927 u77 77),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,(R u91 Z1388 91),Z2690,(R (R Z4845 u14 14) u78 78)⟩,⟨(R u4 Z551 4),(R Z1814 u67 67),(R u121 Z2932 121),(R (R Z5244 u32 32) u96 96)⟩,⟨(R (R Z807 u78 78) u96 96),Z2030,(R u128 (R Z3312 u96 96) 128),Z5978⟩,⟨Z1077,(R (R Z2347 u77 77) u111 111),Z3735,Z6322⟩⟩,⟨⟨⟨(R u4 Z339 4),Z7200,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1471,(R u117 Z2741 117),(R (R Z4876 u14 14) u78 78)⟩,⟨(R u68 Z589 68),(R u68 Z1857 68),(R u121 Z2976 121),(R (R Z5620 u32 32) u96 96)⟩,⟨(R Z911 u66 66),Z2078,Z3386,Z6050⟩,⟨Z1137,Z2414,Z3830,Z6418⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6538,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1224,Z2507,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z7788 u111 111),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1569,(R u117 Z2789 117),(R (R Z4966 u32 32) u96 96)⟩,⟨Z716,(R u46 Z1939 46),Z3098,Z5738⟩,⟨(R u4 Z984 4),Z2198,Z3489,(R Z6158 u111 111)⟩⟩,⟨⟨⟨(R u1 Z193 1),Z6646,(R u1 Z193 1),(R u1 Z193 1)⟩,Z1304,Z2634,(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R Z515 u3 3),Z1750,(R u128 Z2902 128),(R (R Z5118 u32 32) u96 96)⟩,⟨(R (R Z755 u77 77) u111 111),Z1982,(R Z3234 u64 64),Z5858⟩,⟨(R u53 Z1027 53),(R u42 Z2245 42),Z3639,(R Z6258 u77 77)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R Z6943 u111 111),(R Z302 u3 3),(R Z302 u3 3)⟩,(R u91 Z1392 91),Z2716,(R (R Z4852 u14 14) u78 78)⟩,⟨(R u4 Z560 4),(R u4 Z1827 4),(R u121 Z2937 121),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2040,Z3319,Z5994⟩,⟨Z1110,(R u46 Z2356 46),Z3776,Z6350⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z7304 u77 77) u111 111),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1499 u77 77),(R u117 Z2747 117),(R (R Z4881 u14 14) u78 78)⟩,⟨Z615,(R u68 Z1863 68),(R u57 Z3000 57),(R (R Z5629 u32 32) u96 96)⟩,⟨Z917,(R u57 (R u42 Z2086 42) 57),Z3417,Z6070⟩,⟨Z1160,Z2418,Z3841,(R Z6438 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6570,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u57 Z1242 57),(R u121 (R u117 Z2544 117) 121),(R (R Z4750 u14 14) u78 78)⟩,⟨(R u65 Z422 65),(R u91 Z1591 91),(R u53 Z2817 53),Z5028⟩,⟨Z721,Z1957,(R u57 (R u53 Z3123 53) 57),Z5795⟩,⟨(R u4 Z990 4),Z2212,Z3500,Z6178⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6678 u111 111),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1328,Z2665,(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u91 Z529 91),Z1765,Z2908,(R (R Z5122 u32 32) u96 96)⟩,⟨(R Z780 u14 14),Z1998,(R u128 Z3291 128),Z5869⟩,⟨(R u117 Z1058 117),Z2275,Z3649,(R Z6274 u77 77)⟩⟩,⟨⟨⟨Z321,(R Z7142 u111 111),Z321,Z321⟩,(R u91 Z1424 91),(R u53 Z2728 53),(R (R Z4856 u14 14) u78 78)⟩,⟨(R u4 Z566 4),(R u4 Z1834 4),(R u121 Z2943 121),(R (R Z5516 u32 32) u96 96)⟩,⟨(R Z885 u2 2),Z2055,Z3352,Z6010⟩,⟨Z1119,Z2402,Z3789,Z6370⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7395 u77 77) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1509,Z2753,(R (R Z4885 u14 14) u78 78)⟩,⟨(R Z623 u14 14),(R u53 Z1885 53),(R u57 Z3013 57),(R (R Z5639 u32 32) u96 96)⟩,⟨(R (R Z942 u3 3) u27 27),(R u121 Z2125 121),Z3425,(R Z6090 u111 111)⟩,⟨Z1177,(R u46 Z2455 46),Z3860,Z6466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6494,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1186,(R u46 Z2467 46),Z3875⟩,⟨⟨(R u68 Z372 68),(R Z7486 u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1544,(R u117 Z2780 117),(R (R Z4891 u14 14) u78 78)⟩,⟨Z709,(R u117 Z1909 117),Z3072,Z5693⟩,⟨(R Z966 u67 67),(R u46 (R u42 Z2149 42) 46),Z3446,Z6122⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6606,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u121 (R u91 Z1277 91) 121),Z2580,(R (R Z4793 u14 14) u78 78)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R u1 Z1663 1),(R u117 Z2845 117),Z5041⟩,⟨Z736,(R Z1971 u110 110),(R u128 Z3197 128),Z5823⟩,⟨(R u68 Z1008 68),(R Z2236 u111 111),Z3586,Z6210⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z6914 u111 111),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,(R u91 Z1372 91),Z2671,(R (R Z4841 u14 14) u78 78)⟩,⟨(R Z541 u67 67),Z1803,(R u57 Z2928 57),(R (R Z5239 u32 32) u96 96)⟩,⟨Z793,(R Z2027 u111 111),(R u128 Z3302 128),(R Z5966 u77 77)⟩,⟨(R u117 Z1067 117),(R (R (R Z2344 u77 77) u110 110) u111 111),Z3696,Z6302⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z7185 u77 77) u111 111),(R Z330 u67 67),(R Z330 u67 67)⟩,Z1459,(R u117 Z2737 117),(R (R Z4873 u14 14) u78 78)⟩,⟨(R u68 Z583 68),(R u68 Z1851 68),(R u57 Z2955 57),(R (R Z5592 u32 32) u96 96)⟩,⟨Z899,Z2071,Z3375,(R Z6038 u77 77)⟩,⟨Z1129,Z2411,Z3827,Z6394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6514,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1207 u32 32),(R u128 Z2499 128),Z3883⟩,⟨⟨(R u68 Z379 68),Z7586,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2786 117),(R (R Z4898 u14 14) u78 78)⟩,⟨Z713,(R u117 Z1917 117),(R u128 Z3095 128),Z5699⟩,⟨(R u4 Z978 4),Z2189,Z3472,Z6142⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6630,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1299,Z2608,(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨Z493,Z1712,(R Z2880 u64 64),(R (R Z5075 u32 32) u96 96)⟩,⟨(R Z752 u77 77),(R Z1975 u110 110),Z3231,Z5845⟩,⟨(R u68 Z1015 68),(R Z2240 u111 111),Z3611,(R Z6234 u77 77)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z6929 u77 77) u111 111),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R u91 Z1389 91),Z2713,(R (R Z4847 u14 14) u78 78)⟩,⟨(R u4 Z554 4),(R Z1815 u67 67),(R u121 Z2933 121),(R (R Z5246 u32 32) u96 96)⟩,⟨(R (R Z808 u78 78) u96 96),Z2032,(R u128 (R Z3313 u96 96) 128),Z5982⟩,⟨Z1088,(R u46 (R u42 Z2349 42) 46),Z3741,Z6326⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z7290 u111 111),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1495,(R u117 Z2742 117),(R (R Z4877 u14 14) u78 78)⟩,⟨(R u68 Z590 68),(R u68 Z1859 68),(R u121 Z2977 121),(R (R Z5622 u32 32) u96 96)⟩,⟨(R Z913 u66 66),Z2079,Z3390,Z6054⟩,⟨Z1146,Z2415,Z3835,Z6422⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6546,(R u4 Z153 4),(R u4 Z153 4)⟩,(R Z1229 u96 96),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z398 1),(R Z7809 u111 111),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1573,(R u53 Z2808 53),Z5021⟩,⟨Z718,(R u46 Z1942 46),Z3102,Z5740⟩,⟨(R u4 Z986 4),Z2200,Z3491,Z6162⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6654,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1305,Z2635,(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R Z517 u3 3) u27 27),(R Z1761 u66 66),(R u128 Z2903 128),(R (R Z5119 u32 32) u96 96)⟩,⟨(R (R Z757 u77 77) u111 111),Z1984,(R Z3235 u64 64),Z5860⟩,⟨(R u53 Z1038 53),Z2248,Z3642,(R Z6262 u77 77)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R Z7006 u111 111),(R Z303 u3 3),(R Z303 u3 3)⟩,(R u91 Z1393 91),Z2717,(R (R Z4853 u14 14) u78 78)⟩,⟨(R u4 Z561 4),(R u4 Z1828 4),(R u121 Z2938 121),(R (R Z5510 u32 32) u96 96)⟩,⟨(R u65 Z840 65),Z2044,Z3323,Z5998⟩,⟨Z1113,(R u46 (R u42 Z2359 42) 46),Z3780,Z6358⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z7305 u77 77),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1500,(R u117 Z2748 117),(R (R Z4882 u14 14) u78 78)⟩,⟨Z619,(R u68 Z1864 68),(R u57 Z3002 57),(R (R Z5634 u32 32) u96 96)⟩,⟨(R (R Z938 u3 3) u27 27),(R u57 (R u42 Z2089 42) 57),Z3418,Z6074⟩,⟨Z1161,Z2420,Z3854,Z6442⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6578,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u65 Z428 65),Z1593,(R u53 Z2818 53),Z5029⟩,⟨Z722,Z1962,(R u121 (R u117 Z3136 117) 121),Z5801⟩,⟨(R u68 Z999 68),Z2217,Z3505,Z6182⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6682,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1331,Z2666,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u91 Z531 91),Z1782,(R u57 Z2920 57),(R (R Z5125 u32 32) u96 96)⟩,⟨(R (R Z781 u14 14) u32 32),Z2010,(R u128 Z3293 128),Z5947⟩,⟨(R u117 Z1059 117),(R Z2292 u106 106),Z3651,(R (R Z6282 u77 77) u111 111)⟩⟩,⟨⟨⟨Z322,(R Z7149 u111 111),Z322,Z322⟩,Z1435,(R u53 Z2729 53),(R (R Z4857 u14 14) u78 78)⟩,⟨(R u68 Z574 68),(R u4 Z1836 4),(R u121 Z2944 121),(R (R Z5518 u32 32) u96 96)⟩,⟨(R Z887 u2 2),Z2056,Z3353,(R Z6018 u111 111)⟩,⟨Z1124,Z2404,Z3794,Z6374⟩⟩,⟨⟨⟨(R u68 Z365 68),(R Z7431 u111 111),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1518,(R u53 Z2754 53),(R (R Z4886 u14 14) u78 78)⟩,⟨Z705,(R u117 Z1900 117),(R u121 (R u91 Z3029 91) 121),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u91 Z945 91),(R u121 Z2126 121),Z3427,Z6094⟩,⟨Z1178,(R u46 Z2456 46),Z3861,Z6470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6502,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1192,(R u46 Z2469 46),Z3880⟩,⟨⟨(R u68 Z373 68),Z7501,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2783 117),(R (R Z4894 u14 14) u78 78)⟩,⟨Z710,(R u117 Z1911 117),(R Z3073 u64 64),Z5694⟩,⟨Z970,(R u42 Z2151 42),Z3469,Z6126⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6610,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u121 Z1279 121),Z2581,(R (R Z4796 u14 14) u78 78)⟩,⟨(R (R Z490 u66 66) u106 106),(R u65 Z1689 65),(R u117 Z2848 117),Z5042⟩,⟨Z737,(R Z1972 u110 110),(R u128 Z3199 128),Z5826⟩,⟨(R u68 Z1010 68),(R Z2237 u111 111),Z3591,Z6214⟩⟩,⟨⟨⟨Z270,(R Z6917 u77 77),Z270,Z270⟩,(R u91 Z1373 91),Z2677,(R (R Z4842 u14 14) u78 78)⟩,⟨Z546,Z1805,(R u57 Z2929 57),(R (R Z5240 u32 32) u96 96)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2028 u111 111),(R u128 Z3304 128),Z5970⟩,⟨(R u117 Z1069 117),(R (R (R Z2345 u77 77) u110 110) u111 111),Z3710,Z6306⟩⟩,⟨⟨⟨Z334,(R Z7186 u77 77),Z334,Z334⟩,Z1469,(R u117 Z2738 117),(R (R Z4874 u14 14) u78 78)⟩,⟨(R u68 Z586 68),(R u68 Z1853 68),(R u57 (R u42 Z2956 42) 57),(R (R Z5595 u32 32) u96 96)⟩,⟨Z901,Z2073,Z3382,Z6042⟩,⟨Z1134,Z2412,Z3828,Z6410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6522 u111 111),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1209,(R u128 Z2500 128),Z3884⟩,⟨⟨Z387,Z7641,Z387,Z387⟩,Z1553,(R u117 Z2787 117),(R (R Z4902 u14 14) u78 78)⟩,⟨Z714,Z1924,(R u128 Z3096 128),Z5702⟩,⟨(R u4 Z980 4),Z2194,Z3475,Z6146⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6634,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1300,Z2611,(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨Z506,(R u42 Z1729 42),(R Z2881 u64 64),(R (R Z5102 u32 32) u96 96)⟩,⟨(R (R Z753 u77 77) u111 111),(R Z1976 u110 110),(R Z3232 u64 64),Z5854⟩,⟨(R u68 Z1016 68),(R Z2241 u111 111),Z3613,(R Z6238 u77 77)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6937,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R u91 Z1390 91),Z2714,(R (R Z4850 u14 14) u78 78)⟩,⟨(R u4 Z555 4),Z1818,(R u121 Z2934 121),Z5259⟩,⟨(R Z809 u96 96),Z2033,(R u128 (R Z3315 u96 96) 128),Z5986⟩,⟨Z1098,(R u46 (R u42 Z2353 42) 46),Z3756,Z6330⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z7298 u77 77),(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1496 u77 77),(R u117 Z2744 117),(R (R Z4878 u14 14) u78 78)⟩,⟨(R u68 Z592 68),(R u68 Z1860 68),(R u121 Z2979 121),(R (R Z5626 u32 32) u96 96)⟩,⟨(R Z914 u66 66),Z2081,Z3412,Z6058⟩,⟨Z1151,Z2416,Z3837,Z6426⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6550,(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1233 u96 96),(R u57 (R u53 Z2518 53) 57),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7846 u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1574 u27 27) u32 32),(R u53 Z2809 53),Z5022⟩,⟨Z719,Z1951,(R u57 (R u53 Z3116 53) 57),Z5743⟩,⟨(R u4 Z987 4),Z2207,Z3493,(R Z6170 u77 77)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6662 u111 111),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1325,Z2660,(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨Z523,(R (R Z1762 u66 66) u106 106),Z2904,(R (R Z5120 u32 32) u96 96)⟩,⟨Z758,Z1986,Z3237,Z5864⟩,⟨(R u117 Z1053 117),Z2273,Z3644,(R Z6266 u77 77)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R Z7028 u111 111),(R Z306 u3 3),(R Z306 u3 3)⟩,Z1394,Z2718,(R (R Z4854 u14 14) u78 78)⟩,⟨(R u4 Z563 4),(R u4 Z1831 4),(R u121 Z2939 121),(R (R Z5512 u32 32) u96 96)⟩,⟨Z859,Z2046,Z3327,Z6002⟩,⟨Z1114,(R u46 (R u42 Z2360 42) 46),Z3784,Z6362⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z7367 u77 77) u111 111),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1505,(R u117 Z2751 117),(R (R Z4883 u14 14) u78 78)⟩,⟨(R Z621 u14 14),Z1871,(R u57 Z3010 57),(R (R Z5635 u32 32) u96 96)⟩,⟨(R Z940 u3 3),(R u121 Z2121 121),Z3422,Z6078⟩,⟨Z1163,Z2421,Z3858,Z6450⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R Z6590 u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u121 Z1268 121),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R Z436 u77 77),(R u91 Z1596 91),(R u53 Z2820 53),Z5030⟩,⟨Z723,Z1963,(R u121 (R u117 Z3142 117) 121),Z5804⟩,⟨(R u68 Z1002 68),Z2219,Z3531,Z6186⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z6702 u111 111),(R Z225 u77 77),(R Z225 u77 77)⟩,Z1336,Z2667,(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨Z532,(R Z1787 u3 3),(R u57 Z2921 57),(R (R Z5235 u32 32) u96 96)⟩,⟨(R (R Z782 u14 14) u32 32),(R Z2024 u111 111),(R u128 Z3296 128),Z5954⟩,⟨(R u117 Z1062 117),(R Z2294 u106 106),Z3683,(R Z6286 u77 77)⟩⟩,⟨⟨⟨Z327,(R Z7164 u111 111),Z327,Z327⟩,(R Z1446 u96 96),(R u53 Z2732 53),(R (R Z4858 u14 14) u78 78)⟩,⟨(R u68 Z577 68),(R u4 Z1837 4),(R u121 Z2945 121),(R (R Z5519 u32 32) u96 96)⟩,⟨(R Z888 u2 2),Z2058,Z3355,Z6022⟩,⟨Z1125,Z2405,Z3806,Z6378⟩⟩,⟨⟨⟨(R u68 Z366 68),(R Z7458 u111 111),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1531,(R u53 Z2756 53),(R (R Z4887 u14 14) u78 78)⟩,⟨Z706,(R u117 Z1903 117),(R u121 (R u91 Z3040 91) 121),(R (R Z5643 u32 32) u96 96)⟩,⟨(R u91 Z954 91),(R u121 Z2128 121),Z3428,Z6110⟩,⟨Z1179,(R u46 Z2458 46),Z3862,Z6474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6506,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1203 u32 32),(R u128 Z2497 128),Z3881⟩,⟨⟨(R u68 Z377 68),Z7567,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2784 117),(R (R Z4895 u14 14) u78 78)⟩,⟨Z711,(R u117 Z1913 117),(R Z3074 u64 64),Z5695⟩,⟨(R u4 Z973 4),(R u46 (R u42 Z2154 42) 46),Z3470,Z6130⟩⟩,⟨⟨⟨Z175,(R Z6618 u111 111),Z175,Z175⟩,Z1288,Z2582,(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R u65 Z1698 65),Z2859,Z5044⟩,⟨Z739,Z1973,(R Z3209 u110 110),Z5830⟩,⟨(R u68 Z1012 68),(R Z2238 u111 111),Z3594,(R Z6222 u111 111)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z6923 u77 77),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,(R u91 Z1375 91),Z2683,(R (R Z4844 u14 14) u78 78)⟩,⟨(R u4 Z548 4),(R Z1813 u67 67),(R u121 Z2930 121),(R (R Z5241 u32 32) u96 96)⟩,⟨(R Z806 u78 78),(R Z2029 u111 111),(R u128 Z3307 128),Z5974⟩,⟨Z1076,(R (R Z2346 u77 77) u110 110),Z3719,Z6318⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z7199 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1470,(R u117 Z2740 117),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u68 Z587 68),(R u68 Z1854 68),(R u121 Z2973 121),(R (R Z5619 u32 32) u96 96)⟩,⟨Z903,Z2076,Z3385,Z6046⟩,⟨Z1135,Z2413,Z3829,Z6414⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6526,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1211,(R (R Z2502 u110 110) u111 111),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z7773 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1568,(R u117 Z2788 117),Z4946⟩,⟨Z715,(R u46 Z1935 46),(R u128 Z3097 128),Z5721⟩,⟨(R u4 Z982 4),Z2196,Z3488,Z6150⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z6642 u111 111),(R u1 Z192 1),(R u1 Z192 1)⟩,Z1302,Z2623,(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R Z514 u3 3) u27 27),(R Z1735 u2 2),(R Z2883 u64 64),(R (R Z5116 u32 32) u96 96)⟩,⟨(R (R Z754 u77 77) u111 111),Z1977,(R Z3233 u64 64),Z5855⟩,⟨Z1023,Z2242,Z3620,(R Z6242 u77 77)⟩⟩,⟨⟨⟨Z281,Z6941,Z281,Z281⟩,(R u91 Z1391 91),Z2715,(R (R Z4851 u14 14) u78 78)⟩,⟨(R u4 Z557 4),(R u4 Z1825 4),(R u121 Z2936 121),(R (R Z5327 u32 32) u96 96)⟩,⟨(R (R Z810 u78 78) u96 96),Z2038,Z3317,Z5990⟩,⟨Z1107,(R u46 (R u42 Z2354 42) 46),Z3775,Z6342⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z7302 u77 77),(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1498 u77 77),(R u117 Z2745 117),(R (R Z4880 u14 14) u78 78)⟩,⟨Z595,(R u68 Z1862 68),(R u121 Z2981 121),(R (R Z5628 u32 32) u96 96)⟩,⟨(R Z915 u66 66),Z2082,Z3413,Z6066⟩,⟨Z1158,Z2417,Z3839,Z6430⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6562,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R Z1234 u96 96),(R u121 (R u117 Z2538 117) 121),(R (R Z4743 u14 14) u78 78)⟩,⟨(R u65 Z421 65),(R u91 Z1590 91),(R u53 Z2810 53),Z5023⟩,⟨Z720,Z1954,(R u57 (R u53 Z3122 53) 57),Z5789⟩,⟨(R u4 Z989 4),Z2210,Z3498,Z6174⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6666,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1326,Z2661,(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u91 Z525 91),(R (R Z1763 u66 66) u106 106),(R u128 Z2905 128),(R (R Z5121 u32 32) u96 96)⟩,⟨(R (R Z779 u14 14) u32 32),Z1995,(R Z3263 u111 111),Z5866⟩,⟨(R u117 Z1056 117),Z2274,Z3647,(R Z6270 u77 77)⟩⟩,⟨⟨⟨Z315,(R Z7034 u111 111),Z315,Z315⟩,(R (R Z1415 u27 27) u32 32),(R u53 Z2726 53),(R (R Z4855 u14 14) u78 78)⟩,⟨(R u4 Z564 4),(R u4 Z1833 4),(R u121 Z2942 121),(R (R Z5513 u32 32) u96 96)⟩,⟨Z864,Z2052,Z3351,Z6006⟩,⟨Z1116,(R u46 (R u42 Z2365 42) 46),Z3787,Z6366⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z7389 u77 77) u111 111),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1507,(R u117 Z2752 117),(R (R Z4884 u14 14) u78 78)⟩,⟨(R Z622 u14 14),(R u53 Z1874 53),(R u57 Z3011 57),(R (R Z5638 u32 32) u96 96)⟩,⟨(R (R Z941 u3 3) u27 27),(R u121 Z2123 121),Z3424,Z6082⟩,⟨Z1176,Z2454,Z3859,Z6462⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),Z6594,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u121 (R u91 Z1274 91) 121),Z2560,(R (R Z4773 u14 14) u78 78)⟩,⟨Z440,(R u91 Z1597 91),(R u53 Z2821 53),Z5035⟩,⟨Z724,Z1966,(R u121 (R u117 Z3148 117) 121),Z5818⟩,⟨(R u68 Z1004 68),Z2223,Z3540,Z6202⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z6901 u77 77),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1337,Z2668,(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u91 Z535 91),(R Z1788 u3 3),(R u57 Z2922 57),(R (R Z5236 u32 32) u96 96)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z2025 u111 111),(R u128 Z3298 128),Z5958⟩,⟨(R u117 Z1064 117),(R u46 Z2299 46),Z3689,Z6294⟩⟩,⟨⟨⟨(R Z328 u67 67),(R Z7170 u111 111),(R Z328 u67 67),(R Z328 u67 67)⟩,Z1447,(R u53 Z2735 53),(R (R Z4868 u14 14) u78 78)⟩,⟨(R u68 Z580 68),(R u4 Z1838 4),(R u57 Z2948 57),Z5572⟩,⟨Z891,Z2067,Z3357,Z6030⟩,⟨Z1126,Z2407,Z3823,Z6382⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z7476 u111 111),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1533,(R u53 Z2757 53),(R (R Z4889 u14 14) u78 78)⟩,⟨Z707,(R u117 Z1905 117),(R u121 (R u91 Z3041 91) 121),(R (R Z5647 u32 32) u96 96)⟩,⟨(R u91 Z958 91),(R u42 Z2138 42),Z3430,Z6114⟩,⟨Z1180,Z2461,Z3866,(R Z6482 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13853 ok13853)
