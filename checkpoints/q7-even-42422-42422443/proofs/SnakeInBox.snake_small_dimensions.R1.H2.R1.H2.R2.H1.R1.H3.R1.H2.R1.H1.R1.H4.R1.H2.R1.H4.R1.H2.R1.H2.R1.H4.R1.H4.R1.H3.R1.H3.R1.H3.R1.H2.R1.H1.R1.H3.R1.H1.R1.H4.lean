import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s13873 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1044916484390223892) (lf 155659) (lf 155659)) (lf 33538393350157) (lf 15101296800) (lf 963883575726948396)) (node (node (lf 1140973581) (lf 990876586725834778) (lf 1140973581) (lf 1140973581)) (lf 11584834534455804051498) (lf 16712130775) (lf 14362001484)) (node (node (lf 14564139161) (lf 990888681353740336) (lf 14564139161) (lf 14564139161)) (lf 109964384813188) (lf 3547567) (lf 693631314737446924)) (node (lf 88521357582479) (lf 51133264076821) (lf 1089588) (lf 738668408241160206))) (node (node (node (lf 565253) (lf 6125039690877872898070) (lf 565253) (lf 565253)) (lf 3288719405) (lf 135255433986214) (lf 11677564974)) (node (node (lf 1543675923) (lf 855771894291857440) (lf 1543675923) (lf 1543675923)) (lf 33539064438813) (lf 974943) (lf 14362001492)) (node (node (lf 981886983751221386) (lf 104459913379900) (lf 981886983751221386) (lf 981886983751221386)) (lf 8486466154191170060422) (lf 3227993) (lf 792710506539778060)) (node (lf 123156108132504) (lf 1108004270019068054) (lf 360476) (lf 882783598598979598))) (node (node (node (lf 1253509) (lf 82468741283862) (lf 1253509) (lf 1253509)) (lf 33538930286613) (lf 7449927759) (lf 688180)) (node (node (lf 47830836371475) (lf 6789194542823244169252) (lf 47830836371475) (lf 47830836371475)) (lf 4228341807) (lf 3195157) (lf 5534662810227242549260)) (node (node (lf 51131384602653) (lf 891820483728162884) (lf 51131384602653) (lf 51131384602653)) (lf 15638143177) (lf 3457383) (lf 855760901323079692)) (node (lf 88858040197222780681601030) (lf 1117015867454455960) (lf 2031644) (lf 693635710502256660))) (node (node (node (lf 81000833945388945089052676) (lf 792718203121172506) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 135802505339063) (lf 2007219) (lf 15033876534)) (node (node (lf 2214797335) (lf 891803991993270310) (lf 2214797335) (lf 2214797335)) (lf 516129) (lf 3408175) (lf 7969660049559096819724)) (node (lf 52229017165839) (lf 100949364644899552838074382) (lf 3359103) (lf 675618013457858574)) (node (lf 7046897705) (lf 51132995575837) (lf 113260301500446) (lf 7010510426915794632724)))) (node (node (node (node (lf 548883) (lf 891794096388620308) (lf 548883) (lf 548883)) (lf 1433647) (lf 843875) (lf 688172)) (node (node (lf 2214731789) (lf 738678303845810208) (lf 2214731789) (lf 2214731789)) (lf 11584834533905444192282) (lf 16577650871) (lf 15435874380)) (node (node (lf 50031738724379) (lf 972878680487854136) (lf 50031738724379) (lf 50031738724379)) (lf 56630687899719) (lf 3457357) (lf 7231844329804901122060)) (node (lf 105014032031895) (lf 1761367) (lf 688133) (lf 792711606051405838))) (node (node (node (lf 1613957) (lf 8117288050842128351254) (lf 1613957) (lf 1613957)) (lf 97318457376912) (lf 15638257833) (lf 11677630510)) (node (node (lf 10403111059) (lf 87967238946848) (lf 10403111059) (lf 10403111059)) (lf 33538661785629) (lf 3416479) (lf 2031700)) (node (node (lf 51129505521691) (lf 1044942872669356092) (lf 51129505521691) (lf 51129505521691)) (lf 5973286983) (lf 3440987) (lf 8117396131735627300876)) (node (lf 2617548835) (lf 12691760790363645214744) (lf 12214255644) (lf 972855591146553358))) (node (node (node (lf 1384601) (lf 8117423158830949711894) (lf 1384601) (lf 1384601)) (lf 93091568025198314593337364) (lf 7449731119) (lf 1835060)) (node (node (lf 84023517546404981246148614) (lf 828752495416639524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 105015911309487) (lf 3277079) (lf 639588116927201292)) (node (node (lf 51131384569869) (lf 1044942872669454404) (lf 51131384569869) (lf 51131384569869)) (lf 51132727140421) (lf 3506539) (lf 8117540246923703418892)) (node (lf 127005875364007) (lf 12765570287955624935450) (lf 783713200071098398) (lf 6051252713483388846100))) (node (node (node (lf 1171471) (lf 855768595756974106) (lf 1171471) (lf 1171471)) (lf 9076626847213796245654) (lf 135256306499762) (lf 113262180548666)) (node (node (lf 3825410069) (lf 855780690384879664) (lf 3825410069) (lf 3825410069)) (lf 499745) (lf 3375413) (lf 6493929530858903093260)) (node (lf 52228882915351) (lf 13893157006) (lf 3473791) (lf 675618015739559950)) (node (lf 15637749927) (lf 1835229) (lf 117658348077086) (lf 792714904586289172)))) (node (node (node (node (lf 1597579) (lf 972858889681436692) (lf 1597579) (lf 1597579)) (lf 105015240155303) (lf 13134604253569890156580) (lf 1835052)) (node (node (lf 5436219409) (lf 7010510433512864399392) (lf 5436219409) (lf 5436219409)) (lf 12752216218) (lf 136905641238713) (lf 8043744299713359953998)) (node (node (lf 120407194820747) (lf 7305793459875714990136) (lf 120407194820747) (lf 120407194820747)) (lf 118210990497987) (lf 3244369) (lf 8560009903114404757516)) (node (lf 855771900802187406) (lf 52232641372183) (lf 1089636) (lf 891790796243042318))) (node (node (node (lf 581639) (lf 792716001816215574) (lf 581639) (lf 581639)) (lf 3959873587) (lf 16712016041) (lf 16644423726)) (node (node (lf 14161240211) (lf 855771896439357472) (lf 14161240211) (lf 14161240211)) (lf 516155) (lf 3383707) (lf 14362116182)) (node (node (lf 33537051025421) (lf 120952453726268) (lf 33537051025421) (lf 33537051025421)) (lf 5973352521) (lf 3318163) (lf 76971183144972)) (node (lf 55528894341157) (lf 123709622509769) (lf 1035941170838618140) (lf 6493929535256949604372))) (node (node (node (lf 1006739467) (lf 972859989193064470) (lf 1006739467) (lf 1006739467)) (lf 31339772698647) (lf 974931) (lf 12214435894)) (node (node (lf 118208171548823) (lf 90166262202404) (lf 118208171548823) (lf 118208171548823)) (lf 860289795624386718) (lf 3522845) (lf 5534689831825006821388)) (node (node (lf 18144022454295) (lf 990900775847329862) (lf 18144022454295) (lf 18144022454295)) (lf 12249052440094493458500) (lf 3391859) (lf 5903624714399380570126)) (node (lf 8486322024707362447494) (lf 14765744338) (lf 86868129906718) (lf 8117288049742616723476))) (node (node (node (lf 81605370651179753903570950) (lf 84668704063514) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825655861) (lf 2031861) (lf 15033909306)) (node (node (lf 10805780631) (lf 96763331969072) (lf 10805780631) (lf 10805780631)) (lf 11806195463340117327904) (lf 3359035) (lf 7969669056758351577100)) (node (lf 34636696838159) (lf 5839167571) (lf 1089564) (lf 7010456380421731205134)) (node (lf 12416589993) (lf 6376087583) (lf 126454441230366) (lf 8117396136133673811988)))) (node (node (node (node (lf 7158066364012550996100) (lf 693636810013884438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 96768768655502) (lf 135805324288199) (lf 1116992774823395374)) (node (node (lf 10805715085) (lf 828750296393383968) (lf 10805715085) (lf 10805715085)) (lf 4094124077) (lf 1121531563521933496) (lf 1008926177123582030)) (node (node (lf 837756402512576650) (lf 891817184522125372) (lf 837756402512576650) (lf 837756402512576650)) (lf 127007486173379) (lf 3490133) (lf 747674507984289804)) (node (lf 2214846493) (lf 135804250415303) (lf 3490021404) (lf 78071634296846))) (node (node (node (lf 1630343) (lf 828744798835245078) (lf 1630343) (lf 1630343)) (lf 12550824099) (lf 811051) (lf 136353266909236)) (node (node (lf 83572884127876) (lf 990879885126402080) (lf 83572884127876) (lf 83572884127876)) (lf 516143) (lf 3293449) (lf 126458467762266)) (node (node (lf 33537319477269) (lf 120952588042300) (lf 33537319477269) (lf 33537319477269)) (lf 14564270279) (lf 3457381) (lf 1044912086343712780)) (node (lf 1368103) (lf 136904298930377) (lf 14630469660) (lf 8117243013746342936596))) (node (node (node (lf 10403045515) (lf 8117288053041151606810) (lf 10403045515) (lf 10403045515)) (lf 105015777091763) (lf 679987) (lf 12214501430)) (node (node (lf 7896026202252887867526) (lf 91264834306086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015575691422) (lf 3375405) (lf 6789068428839538032652)) (node (node (lf 18144022421519) (lf 118753564754000) (lf 18144022421519) (lf 18144022421519)) (lf 44535523106831) (lf 3449251) (lf 8117234003248553295886)) (node (lf 3825541159) (lf 1810525) (lf 927828390294700062) (lf 738671706776043540))) (node (node (node (lf 6420178585566483398790) (lf 990876586591518746) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 136351858475176) (lf 7986798679) (lf 1035941170838618188)) (node (node (lf 12416393365) (lf 891809489551409200) (lf 12416393365) (lf 12416393365)) (lf 14161600707) (lf 3506491) (lf 6789095450437302304780)) (node (lf 86441664369572614550798350) (lf 14430134467) (lf 360453) (lf 7010483402019495477262)) (node (lf 3959791659) (lf 6375989279) (lf 426028) (lf 81369229656084))))) (node (node (node (node (node (lf 286731) (lf 855765298430066708) (lf 286731) (lf 286731)) (lf 33538124849165) (lf 15101264032) (lf 1035941170838618156)) (node (node (lf 2214731791) (lf 6125057710773940551712) (lf 2214731791) (lf 2214731791)) (lf 11584834534455804051482) (lf 16712130743) (lf 123159932780620)) (node (node (lf 1269787) (lf 855785088431390776) (lf 1269787) (lf 1269787)) (lf 13222035588) (lf 3342661) (lf 6789122472035066576908)) (node (lf 105014166282391) (lf 48933972254741) (lf 622597) (lf 747675607495917582))) (node (node (node (lf 1155205) (lf 6789122477532624715798) (lf 1155205) (lf 1155205)) (lf 11215841098488869093392) (lf 1908841) (lf 7896134300734210031662)) (node (node (lf 1812127763) (lf 882793492458733600) (lf 1812127763) (lf 1812127763)) (lf 4094074925) (lf 778303) (lf 14630469716)) (node (node (lf 18143888236565) (lf 107757508788284) (lf 18143888236565) (lf 18143888236565)) (lf 8486466157489772093574) (lf 3277145) (lf 828739301277106188)) (node (lf 123156108132496) (lf 1108004270018969750) (lf 11677319196) (lf 8117459183229922230286))) (node (node (node (lf 1253521) (lf 972859988790181910) (lf 1253521) (lf 1253521)) (lf 31339638464533) (lf 7449927727) (lf 14362001460)) (node (node (lf 47832447049751) (lf 792723698397610020) (lf 47832447049751) (lf 47832447049751)) (lf 4228341791) (lf 3162391) (lf 5903597691702104670220)) (node (node (lf 33537050976269) (lf 891820484667686980) (lf 33537050976269) (lf 33537050976269)) (lf 5302231115) (lf 3309929) (lf 882782499087351820)) (node (lf 127004935774371) (lf 1794139) (lf 927828389891768350) (lf 7010456383720266088468))) (node (node (node (lf 79174300680324) (lf 828746997858500634) (lf 79174300680324) (lf 79174300680324)) (lf 105015642742935) (lf 2023635) (lf 12214632502)) (node (node (lf 3825410071) (lf 91265773994022) (lf 3825410071) (lf 3825410071)) (lf 4094107697) (lf 3457327) (lf 8117234002149041668108)) (node (lf 52231030448159) (lf 1695942) (lf 3383707) (lf 7010438366023221690382)) (node (lf 11342766245) (lf 15034196186) (lf 963857187447930910) (lf 6789194534027151147028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 990873288056635412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 26941189316623) (lf 57731139018789) (lf 123159664312364)) (node (node (lf 3288473613) (lf 6494001599448057430048) (lf 3288473613) (lf 3288473613)) (lf 105015911276699) (lf 136905775456473) (lf 2031692)) (node (node (lf 102815008776339) (lf 990893079265771576) (lf 102815008776339) (lf 102815008776339)) (lf 56630687883331) (lf 3490125) (lf 720652911562194956)) (node (lf 105014032031887) (lf 52232775721031) (lf 1089620) (lf 828740400788733966))) (node (node (node (lf 122887) (lf 720658410059857942) (lf 122887) (lf 122887)) (lf 1466419) (lf 136904835915977) (lf 117659421818926)) (node (node (lf 12013723795) (lf 1044923081459990560) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 3449251) (lf 1008926177660452950)) (node (node (lf 15944730714125) (lf 972886377069330492) (lf 15944730714125) (lf 15944730714125)) (lf 5436416069) (lf 3473755) (lf 828739303558807564)) (node (lf 11208532131) (lf 12691760790363645214744) (lf 12482723868) (lf 990869989656068110))) (node (node (node (lf 1646745) (lf 855766398881218582) (lf 1646745) (lf 1646745)) (lf 1499191) (lf 1908913) (lf 2031668)) (node (node (lf 84023517546408279848181766) (lf 7010591500505180471332) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 105015911309471) (lf 3375389) (lf 639588118269378572)) (node (node (lf 85837127663781805736280084) (lf 972885277960503364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535388872717) (lf 3285391) (lf 972854491634925580)) (node (lf 6715398561535624495238) (lf 12765561280206010400794) (lf 6862972508620426952734) (lf 6789122476433113088020))) (node (node (node (lf 25840603750411) (lf 84667764539418) (lf 25840603750411) (lf 25840603750411)) (lf 9076653869361651826838) (lf 7852564565) (lf 12482936890)) (node (node (lf 5972893717) (lf 96762392444976) (lf 5972893717) (lf 5972893717)) (lf 466993) (lf 3424565) (lf 6789077436038792790028)) (node (lf 34636696870927) (lf 12396576851988690042896) (lf 3506559) (lf 5903651735997144842254)) (node (lf 11879653541) (lf 52232909938767) (lf 119857371365406) (lf 828743699323617300)))) (node (node (node (node (lf 1335443) (lf 990873288190951444) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 108203214782563847118798918) (lf 819244)) (node (node (lf 9731956877) (lf 6789194540624220913696) (lf 9731956877) (lf 9731956877)) (lf 12550815898) (lf 136905641107641) (lf 1008923978100293710)) (node (node (lf 120409073901723) (lf 882806688343162936) (lf 120409073901723) (lf 120409073901723)) (lf 118211393167559) (lf 3342673) (lf 738667308729532428)) (node (lf 855771900802154638) (lf 103367511432038939215151174) (lf 2031751) (lf 78070694772750))) (node (node (node (lf 1171591) (lf 7231916392896497319958) (lf 1171591) (lf 1171591)) (lf 12550856883) (lf 1117020816129196200) (lf 12214255668)) (node (node (lf 46732801187861) (lf 882793493264105504) (lf 46732801187861) (lf 46732801187861)) (lf 4228309023) (lf 3178761) (lf 126458199326806)) (node (node (lf 51129237069837) (lf 127550328799292) (lf 51129237069837) (lf 51129237069837)) (lf 7047094345) (lf 3514795) (lf 972854491232043020)) (node (lf 92370051022980) (lf 136904298930391) (lf 13825064988) (lf 6789077440436839301140))) (node (node (node (lf 1812045835) (lf 990874387702579222) (lf 1812045835) (lf 1812045835)) (lf 34638307581975) (lf 974899) (lf 1117005969499996214)) (node (node (lf 118209782210711) (lf 792724797909237798) (lf 118209782210711) (lf 118209782210711)) (lf 105015844192430) (lf 3490079) (lf 5682263784414951669772)) (node (node (lf 18144022454287) (lf 108857960038470) (lf 18144022454287) (lf 18144022454287)) (lf 12249052438445024641036) (lf 3424627) (lf 6789068429939049660430)) (node (lf 1384489) (lf 120960977617050) (lf 10603626526) (lf 720657310548230164))) (node (node (node (lf 113810124972175) (lf 8117423161029972967450) (lf 113810124972175) (lf 113810124972175)) (lf 136901614297257) (lf 974951) (lf 12483067962)) (node (node (lf 12416393367) (lf 8117423173124600873008) (lf 12416393367) (lf 12416393367)) (lf 4765294659) (lf 3391803) (lf 8117243009348296425484)) (node (lf 52228882882575) (lf 6107603027) (lf 229383) (lf 8117261024846317568014)) (node (lf 15637815465) (lf 6376054863) (lf 16644292638) (lf 828743701605318676)))) (node (node (node (node (lf 106501) (lf 7010456384819777716246) (lf 106501) (lf 106501)) (lf 104465417232526) (lf 128108608413863) (lf 100067235512366)) (node (node (lf 11879456909) (lf 7010591498306157215776) (lf 11879456909) (lf 11879456909)) (lf 4094124061) (lf 1121531563521802424) (lf 119860592590926)) (node (node (lf 981871590588432522) (lf 104458973855804) (lf 981871590588432522) (lf 981871590588432522)) (lf 127008023109831) (lf 3424599) (lf 7969741114352389636108)) (node (lf 123705863954585) (lf 119311441649815) (lf 102258474057756) (lf 855762000834707470))) (node (node (node (lf 79791760605869320014184452) (lf 828744801116946454) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12550824083) (lf 614443) (lf 13825065012)) (node (node (lf 10000416900) (lf 87967239110688) (lf 10000416900) (lf 10000416900)) (lf 516127) (lf 3326221) (lf 16644784218)) (node (node (lf 51129505521685) (lf 891817186132803646) (lf 51129505521685) (lf 51129505521685)) (lf 15638012103) (lf 3506533) (lf 855760900383555596)) (node (lf 56628003282983) (lf 136904298930329) (lf 1835036) (lf 675621314274443284))) (node (node (node (lf 1155085) (lf 720660609083113498) (lf 1155085) (lf 1155085)) (lf 101717107957927) (lf 13651122103079349665842) (lf 117659958689846)) (node (node (lf 7896026205551489900678) (lf 972868784883204134) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228325425) (lf 3391789) (lf 666609714691473420)) (node (node (lf 34636831121431) (lf 1044953867785797712) (lf 34636831121431) (lf 34636831121431)) (lf 52232238784527) (lf 3187075) (lf 666610816484802574)) (node (lf 3288670245) (lf 51133398294605) (lf 7896134291938117009438) (lf 7010501419716539875348))) (node (node (node (lf 7600770206283894702214) (lf 84668704227354) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 136351858475160) (lf 7986798647) (lf 13825065036)) (node (node (lf 14563877013) (lf 972874282441506864) (lf 14563877013) (lf 14563877013)) (lf 115462010077379) (lf 3522875) (lf 693631312455745548)) (node (lf 88521357615255) (lf 14430134419) (lf 1089580) (lf 720654011073822734)) (node (lf 3959808043) (lf 123709890961569) (lf 12214255660) (lf 972858889278554132))))) (node (node (node (node (node (lf 548875) (lf 8117423157731438084116) (lf 548875) (lf 548875)) (lf 11068316686594672508940) (lf 123709823844512) (lf 13825065004)) (node (node (lf 3288473615) (lf 6493992592248802672672) (lf 3288473615) (lf 3288473615)) (lf 11584834534455803985946) (lf 16577781975) (lf 14630469708)) (node (node (lf 32437673631771) (lf 882806686598266936) (lf 32437673631771) (lf 32437673631771)) (lf 13423386756) (lf 3260743) (lf 720652910220017676)) (node (lf 105014166282383) (lf 102762974726248130400632900) (lf 1089612) (lf 747675609777618958))) (node (node (node (lf 1220741) (lf 720658407778156566) (lf 1220741) (lf 1220741)) (lf 11879702697) (lf 1621353597059530792) (lf 8486430111093989425198)) (node (node (lf 10134659219) (lf 87966299422752) (lf 10134659219) (lf 10134659219)) (lf 4094074909) (lf 1720439936224313406) (lf 1835092)) (node (node (lf 18143888236557) (lf 990899676335603772) (lf 18143888236557) (lf 18143888236557)) (lf 1646665) (lf 3359067) (lf 828739302619283468)) (node (lf 1008894837821472912) (lf 1108003719927611542) (lf 102258474123292) (lf 891790797853736974))) (node (node (node (lf 1384593) (lf 990874387568099350) (lf 1384593) (lf 1384593)) (lf 33538661720085) (lf 909391) (lf 136354072313908)) (node (node (lf 84022336846697872777953286) (lf 7969786163542802956324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228309039) (lf 3211543) (lf 6493893502061884063756)) (node (node (lf 51129237020685) (lf 972885277557784644) (lf 51129237020685) (lf 51129237020685)) (lf 6107537483) (lf 3391851) (lf 990868890010124300)) (node (lf 127005875314855) (lf 12765570287955625001034) (lf 963857187447603230) (lf 8117261028144852451348))) (node (node (node (lf 9463480452) (lf 8117396139432208695322) (lf 9463480452) (lf 9463480452)) (lf 7010591510958326464662) (lf 2023603) (lf 16644489270)) (node (node (lf 5972893719) (lf 828759092486406192) (lf 5972893719) (lf 5972893719)) (lf 499769) (lf 3244337) (lf 666609716973174796)) (node (lf 17044242358287) (lf 1695886) (lf 3408255) (lf 7305586271203111387150)) (node (lf 11879653543) (lf 15034196186) (lf 10603888670) (lf 792714902304587796)))) (node (node (node (node (lf 1204363) (lf 81370169344020) (lf 1204363) (lf 1204363)) (lf 91277957943850287122169894) (lf 13134604255219359170628) (lf 14362001452)) (node (node (lf 5435957261) (lf 6789149504627947126816) (lf 5435957261) (lf 5435957261)) (lf 12752216242) (lf 136905775456441) (lf 963883575726997582)) (node (node (lf 120407194820755) (lf 101161378480184) (lf 120407194820755) (lf 120407194820755)) (lf 56630687948871) (lf 3440975) (lf 8117288045344570212364)) (node (lf 720663361889681550) (lf 52232775720983) (lf 1835143) (lf 828740403070435342))) (node (node (node (lf 188423) (lf 738672806287671318) (lf 188423) (lf 188423)) (lf 3691421747) (lf 136904835915945) (lf 119858445107246)) (node (node (lf 14161207443) (lf 7231979448788838760480) (lf 14161207443) (lf 14161207443)) (lf 4228341815) (lf 3514795) (lf 119861129461846)) (node (node (lf 33537051025429) (lf 990900775847247932) (lf 33537051025429) (lf 33537051025429)) (lf 5973286981) (lf 3490139) (lf 855760899175579660)) (node (lf 12013854883) (lf 1549287205854838808) (lf 622620) (lf 5903633724897170210836))) (node (node (node (lf 1646761) (lf 891795195900248086) (lf 1646761) (lf 1646761)) (lf 34638441930791) (lf 1900720) (lf 1116994974383554614)) (node (node (lf 118207768879251) (lf 855774093315112996) (lf 118207768879251) (lf 118207768879251)) (lf 105015911243935) (lf 3391773) (lf 8117206980551277395980)) (node (node (lf 85837127663781805736280076) (lf 8560262135479863541828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 51132727140365) (lf 3482023) (lf 990868890144440332)) (node (lf 8486285992611741450374) (lf 12765570287405265141786) (lf 7600842271570151194654) (lf 720657308266528788))) (node (node (node (lf 43433863667727) (lf 972862187813437466) (lf 43433863667727) (lf 43433863667727)) (lf 9076653868811560468630) (lf 7852564533) (lf 117660227125306)) (node (node (lf 3825475609) (lf 972874282441343024) (lf 3825475609) (lf 3825475609)) (lf 466977) (lf 3522869) (lf 675616913946230796)) (node (lf 52228882915343) (lf 1513254010252492816) (lf 3539327) (lf 6789095451536813932558)) (node (lf 12416524453) (lf 6376087639) (lf 15033679902) (lf 7010591491709087449108)))) (node (node (node (node (lf 1597587) (lf 5903651740395191353366) (lf 1597587) (lf 1597587)) (lf 105015240155279) (lf 108203214782563847118798886) (lf 2031660)) (node (node (lf 10805715087) (lf 792721499374354464) (lf 10805715087) (lf 10805715087)) (lf 104466155454618) (lf 136904835801273) (lf 8486466157483194499150)) (node (node (lf 120409073868947) (lf 990893079265935416) (lf 120409073868947) (lf 120409073868947)) (lf 127007486189767) (lf 3391829) (lf 7969732107153134878732)) (node (lf 855771350710796430) (lf 119311441748167) (lf 86864371630108) (lf 972855590743670798))) (node (node (node (lf 1237127) (lf 792716003158392854) (lf 1237127) (lf 1237127)) (lf 12282388643) (lf 909387) (lf 12482723892)) (node (node (lf 83417800140907063963435012) (lf 8117450185926272122912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 516151) (lf 3227913) (lf 16644751446)) (node (node (lf 51131384569883) (lf 990910671452045372) (lf 51131384569883) (lf 51131384569883)) (lf 7047159881) (lf 3375461) (lf 990868890009960460)) (node (lf 92370051022980) (lf 123709622509721) (lf 688156) (lf 675621311992741908))) (node (node (node (lf 9597722763) (lf 720660606801412122) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855654) (lf 811091) (lf 113261912113206)) (node (node (lf 6715326495144419672198) (lf 828753594928267302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015844192414) (lf 3227943) (lf 5903624713299868942348)) (node (node (lf 34636831121435) (lf 972886377472131142) (lf 34636831121435) (lf 34636831121435)) (lf 1695823) (lf 3539315) (lf 666610814203101198)) (node (lf 2751782949) (lf 14765744282) (lf 927828389892030494) (lf 8560009907512451268628))) (node (node (node (lf 113810124955787) (lf 855768597904474138) (lf 113810124955787) (lf 113810124955787)) (lf 136901614297241) (lf 974935) (lf 126456320278586)) (node (node (lf 14563877015) (lf 7969876242132420296752) (lf 14563877015) (lf 14563877015)) (lf 13356277955) (lf 3440955) (lf 675616916227932172)) (node (lf 52231030431767) (lf 6107619411) (lf 1105948) (lf 693632414249074702)) (node (lf 15637881001) (lf 52232641437727) (lf 102258474123308) (lf 855765297222090772)))) (node (node (node (node (lf 172037) (lf 8117261029244364079126) (lf 172037) (lf 172037)) (lf 104465350049934) (lf 135255501365446) (lf 1116994973846683694)) (node (node (lf 11879587985) (lf 8117396142730743578656) (lf 11879587985) (lf 11879587985)) (lf 33539064504365) (lf 1121531562716496056) (lf 13825245262)) (node (node (lf 981886983952621714) (lf 972881979022753852) (lf 981886983952621714) (lf 981886983952621714)) (lf 7896134315035445444742) (lf 3178841) (lf 792710504258076684)) (node (lf 123705863954577) (lf 1108004270019068102) (lf 5100634140) (lf 7305793436785970806798))) (node (node (node (lf 1187975) (lf 855766396733718550) (lf 1187975) (lf 1187975)) (lf 837769598262853778) (lf 1630363544824922154) (lf 117653516222516)) (node (node (lf 10201768068) (lf 990879885260718112) (lf 10201768068) (lf 10201768068)) (lf 34638576148527) (lf 3244303) (lf 1835108)) (node (node (lf 33537319477261) (lf 104459913527358) (lf 33537319477261) (lf 33537319477261)) (lf 14564270277) (lf 3359079) (lf 7969849200743446724620)) (node (lf 56628003266595) (lf 1008925627905540248) (lf 819228) (lf 5903651739295679725588))) (node (node (node (lf 42333143965709) (lf 747682204565684250) (lf 42333143965709) (lf 42333143965709)) (lf 105015777091751) (lf 2023669) (lf 1117012566569861174)) (node (node (lf 1253401) (lf 990883183661121574) (lf 1253401) (lf 1253401)) (lf 516153) (lf 3440941) (lf 7010429357724455305228)) (node (node (lf 52229017165847) (lf 120952588042320) (lf 52229017165847) (lf 52229017165847)) (lf 52232104501263) (lf 3219847) (lf 5682272792713718054926)) (node (lf 7046766629) (lf 51133398294557) (lf 8043708244528061857822) (lf 6789149498030877360148))) (node (node (node (lf 7600842263877932630150) (lf 8117540254620284813338) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1116994424628641944) (lf 7986667575) (lf 688204)) (node (node (lf 12416458905) (lf 96763332132912) (lf 12416458905) (lf 12416458905)) (lf 55531042086981) (lf 3350935) (lf 7010456379322219577356)) (node (lf 88521357615247) (lf 14698569923) (lf 360455) (lf 8117288046444081840142)) (node (lf 33538393350181) (lf 15101296856) (lf 12482723884) (lf 990873288056471572))))) (node (node (node (node (node (lf 286739) (lf 855765299369590804) (lf 286739) (lf 286739)) (lf 11068316684945203691532) (lf 827491) (lf 117653516222508)) (node (node (lf 5435957263) (lf 6789140497428692369440) (lf 5435957263) (lf 5435957263)) (lf 11584825526706189451290) (lf 16577781943) (lf 1835084)) (node (node (lf 50029859676187) (lf 101160438956088) (lf 50029859676187) (lf 50029859676187)) (lf 1630279) (lf 3440973) (lf 7010483400919983849484)) (node (lf 87421577519247) (lf 102762974726246480931749908) (lf 13825531982) (lf 792711603769704462))) (node (node (node (lf 1351813) (lf 7010483406417541988374) (lf 1351813) (lf 1351813)) (lf 11879702673) (lf 16712016103) (lf 113261375242286)) (node (node (lf 10403094675) (lf 990879885126238240) (lf 10403094675) (lf 10403094675)) (lf 4094009373) (lf 3162371) (lf 15435874388)) (node (node (lf 33537319477275) (lf 107758448312380) (lf 33537319477275) (lf 33537319477275)) (lf 5436416071) (lf 3391835) (lf 7969822179145682452492)) (node (lf 123156108083344) (lf 1777753) (lf 426012) (lf 990869989521752078))) (node (node (node (lf 1646737) (lf 82469680807958) (lf 1646737) (lf 1646737)) (lf 93091568025198314593337380) (lf 909359) (lf 14630469684)) (node (node (lf 84023517438318590189256710) (lf 792723700679311396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228243487) (lf 3227927) (lf 6789041407241773760524)) (node (node (lf 51131384569877) (lf 107758448410692) (lf 51131384569877) (lf 51131384569877)) (lf 6107553867) (lf 3457387) (lf 76972122832908)) (node (lf 127005875298467) (lf 12765570287955625000986) (lf 10603560990) (lf 693635712783958036))) (node (node (node (lf 9664831620) (lf 828747000140202010) (lf 9664831620) (lf 9664831620)) (lf 9076653869361651925142) (lf 1728691) (lf 12482871354)) (node (node (lf 2214797333) (lf 828759094768107568) (lf 2214797333) (lf 2214797333)) (lf 499761) (lf 3309873) (lf 8559955859918876213260)) (node (lf 34636696870935) (lf 13893157006) (lf 3441023) (lf 8117243010447808053262)) (node (lf 12416524455) (lf 1810650) (lf 8043744273325080887326) (lf 792714903646765076)))) (node (node (node (node (lf 1335435) (lf 8117540251321749930004) (lf 1335435) (lf 1335435)) (lf 91277957943850287122169870) (lf 13134604255219359170596) (lf 123159932780588)) (node (node (lf 5436088337) (lf 747685503100567584) (lf 5436088337) (lf 5436088337)) (lf 104466155454618) (lf 136905641238745) (lf 13825114190)) (node (node (lf 102815008776331) (lf 8117423177522647384120) (lf 102815008776331) (lf 102815008776331)) (lf 98530627489893313900199942) (lf 3457359) (lf 720652912501719052)) (node (lf 855771900802187414) (lf 48934106488855) (lf 819205) (lf 855761998687207438))) (node (node (node (lf 319495) (lf 747680005542428694) (lf 319495) (lf 319495)) (lf 3959857203) (lf 16712016073) (lf 126455514972206)) (node (node (lf 12013756563) (lf 855771895499833376) (lf 12013756563) (lf 12013756563)) (lf 4228341807) (lf 3547567) (lf 15034138710)) (node (node (lf 51129237069845) (lf 108857959956540) (lf 51129237069845) (lf 51129237069845)) (lf 7047028805) (lf 3539291) (lf 882782497342455820)) (node (lf 97867676287139) (lf 1549287205720621080) (lf 963883575726948380) (lf 6124994653782087483412))) (node (node (node (lf 7379454317793767374980) (lf 82469680971798) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638441930775) (lf 974947) (lf 102266795671606)) (node (node (lf 100615985504407) (lf 972867685371576356) (lf 100615985504407) (lf 100615985504407)) (lf 105015642808479) (lf 3490077) (lf 639588119208902668)) (node (node (lf 1302559) (lf 990899676470018116) (lf 1302559) (lf 1302559)) (lf 51132458639373) (lf 3359091) (lf 5682263785514463297550)) (node (lf 8486322021408760414342) (lf 121510733439131) (lf 95668115193886) (lf 7010483405318030360596))) (node (node (node (lf 81604190059559036492267526) (lf 990876586591354906) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1515577) (lf 7852433461) (lf 119859250413626)) (node (node (lf 5973155865) (lf 990888681219260464) (lf 5973155865) (lf 5973155865)) (lf 401441) (lf 3424567) (lf 7010438364923710062604)) (node (lf 52231030431771) (lf 1513254010118275088) (lf 229381) (lf 693632411967373326)) (node (lf 15637749925) (lf 6376087631) (lf 10604019742) (lf 828743700665794580)))) (node (node (node (node (lf 1597603) (lf 6789095455934860443670) (lf 1597603) (lf 1597603)) (lf 105015105872015) (lf 108203214782563297027211302) (lf 11677368366)) (node (node (lf 11879456911) (lf 792721501656055840) (lf 11879456911) (lf 11879456911)) (lf 4094124085) (lf 1121531563521933528) (lf 117661569302606)) (node (node (lf 120409073868939) (lf 882809985133166652) (lf 120409073868939) (lf 120409073868939)) (lf 118211393151171) (lf 3424597) (lf 738667311011233804)) (node (lf 1318945) (lf 119311441748119) (lf 10603446300) (lf 990869989521588238))) (node (node (node (lf 1368199) (lf 792716004097916950) (lf 1368199) (lf 1368199)) (lf 12282388627) (lf 909355) (lf 622644)) (node (node (lf 83418980732527781374738436) (lf 891800693458386976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243487) (lf 3260681) (lf 15034171482)) (node (node (lf 18143888187405) (lf 118753564753980) (lf 18143888187405) (lf 18143888187405)) (lf 13490512069) (lf 3424613) (lf 76972122669068)) (node (lf 11275640964) (lf 136903762043081) (lf 14362001436) (lf 7010438369321756573716))) (node (node (node (lf 10403029131) (lf 7010483408616565243930) (lf 10403029131) (lf 10403029131)) (lf 93696104730989123407855638) (lf 811059) (lf 136351656345654)) (node (node (lf 7895918115861830975622) (lf 855775192826740774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015844126878) (lf 3260711) (lf 6493920523659648335884)) (node (node (lf 52229017165851) (lf 990900775981645894) (lf 52229017165851) (lf 52229017165851)) (lf 52232238784583) (lf 3252619) (lf 7305577264003856629774)) (node (lf 3288670247) (lf 14698561690) (lf 10603823134) (lf 6493992585651732906004))) (node (node (node (lf 113811198828687) (lf 882790195668746266) (lf 113811198828687) (lf 113811198828687)) (lf 101717040758936) (lf 974903) (lf 16644522042)) (node (node (lf 10805780629) (lf 882802290296651824) (lf 10805780629) (lf 10805780629)) (lf 14161584323) (lf 3473723) (lf 5903651734897633214476)) (node (lf 52231030431759) (lf 14698602707) (lf 10604306462) (lf 720654009731645454)) (node (lf 3154485291) (lf 6376054815) (lf 117653515960364) (lf 882786895388966932)))) (node (node (node (node (lf 303109) (lf 693636812295585814) (lf 303109) (lf 303109)) (lf 1450033) (lf 135255501365414) (lf 102266258800686)) (node (node (lf 792721505079378060) (lf 828750298675085344) (lf 792721505079378060) (lf 792721505079378060)) (lf 33539064504349) (lf 1121530463204868280) (lf 16644685902)) (node (node (lf 981886983952621706) (lf 990896377800671292) (lf 981886983952621706) (lf 981886983952621706)) (lf 8486430125394151096454) (lf 3211609) (lf 7969786150348663422988)) (node (lf 88521290481808) (lf 972895731106496662) (lf 113254932512796) (lf 882783597659455502))) (node (node (node (lf 1253511) (lf 891795194289553430) (lf 1253511) (lf 1253511)) (lf 33538930286629) (lf 909415) (lf 16643686452)) (node (node (lf 47830836387863) (lf 747687702123823140) (lf 47830836387863) (lf 47830836387863)) (lf 4228341815) (lf 3260687) (lf 2031840)) (node (node (lf 51129505521677) (lf 990896377935134782) (lf 51129505521677) (lf 51129505521677)) (lf 15638012101) (lf 3424615) (lf 8117423153333391573004)) (node (lf 56628540203047) (lf 1117012018962432152) (lf 15435874332) (lf 6789095454835348815892))) (node (node (node (lf 42334217805837) (lf 792718200839471130) (lf 42334217805837) (lf 42334217805837)) (lf 105015777091735) (lf 2007251) (lf 119858981978166)) (node (node (lf 1677910037) (lf 91265773830182) (lf 1677910037) (lf 1677910037)) (lf 516145) (lf 3522861) (lf 666609716033650700)) (node (lf 34636831121423) (lf 100949364644900102929465414) (lf 3416479) (lf 5903633721598635327502)) (node (lf 3825606697) (lf 51133398229021) (lf 927828391368441886) (lf 747678906030800916))) (node (node (node (lf 1187857) (lf 972862188216320026) (lf 1187857) (lf 1187857)) (lf 136351858360472) (lf 16712130791) (lf 123159664312396)) (node (node (lf 14563942553) (lf 972874282844225584) (lf 14563942553) (lf 14563942553)) (lf 97926090784102505085681668) (lf 3522881) (lf 8117261023746805940236)) (node (lf 105014166282395) (lf 14698569875) (lf 425989) (lf 720654012013346830)) (node (lf 26941055082509) (lf 123709823844512) (lf 622636) (lf 81370169180180))))))
set_option maxRecDepth 524288 in
private def p13873 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xddc2a2831307620e741cf80a9064515761a5874a8a970bf42a5455b80b201e22acc1f104ed152e1ed854b130d130e2b28527130d12ce26184b28aaf016403d4519815204621c9c4790ad2159c2a0851b096a0e4c21183a70939103620683850a3214ea2aac3450789153e0f580268a9b0d1c1e2454b870a140c29442f585fa1032060c1f70a2d02fe17a8320801702fc060800b09650c9e018832684db08dc1364287868a0a1a2a4c479132d12de22384b6882b102420a4547891225c21cbc463072d150e09d89bc8a7b04e44d94537805a1aaa25ac409096914ce01b89aa8a6307c42ae441381e61522206c407081902d600e80b485ff1024209402180420bfa030c01b00c1032601680c8818f00b406340cb805a032a062c02d018901be015806e80e300ac03841c1805e070205bc01d016d0c3e018830e89b7157c26d44cd8abe133228ac55f0a2912e62b184b88a0b158c29e44d78a96135a25fc54b097d14062a5850489ab155c26a44c78aae131a276c50109d9137e28084de89a3140426845198a661462269c53309a5133e29984ce8a2f15342a344eb8ab213aa281c5590a2d13f627e85028a2713f428944e78a62150a26ec53109cd002e2ad800a88b7155422d44b98a9e116a01dc4b9007512ce259803a881f101c2074411880e1042253c035134d0c8e01a8536817307a426e4025804a02e20e5c0370395073601b81cc839f00dc0e7432180720c8218fc039063d0c7601c831c860700e419141d1806e07420dbc03712c5019601180648177009405d407d806601f2052c0250149035e01a80d681b300d406c40db806a036a03cc03300f101ee019807a80cf008c03340d5806a0352013c027036d06d601381b4805300a4181430180520c02182c02906090dee01489608017129c005432781220c9c1b642f986420be4234437986f20dec00c43af81d600841d7483191a62394128883085df0bbc44c82eb11290bbe17682ef11c9105621f841493970b2410d49c9839226da4e3c9c707e60fe42f449c78bc227161fb8696938700e41cf49c188e612924dfc2eb05de227a13ac47308ea1aca139c27504e518be24083a108be126a24fc447087e18ba24ec49d08ba127a202c99b080926e607f81a693370ee44cd4685937216b433e83dd0d0926f609181370dfd24f607a80f3093520361dd840284db26f400980a9039a09b2139c273009d2026406875b06b2202249dc79b127a0d6449d49bd806a00dc13649bb8eea1d6c09586ce937326e41f083df0d4526e62da83db0b7122fe2418275019e099a1cbc45f072e126a416c8c9105a094445f497b83f625ea4b3c1fb12cd26de213847f083d0f1e1ba83ed078d143e2a6850e936b26cc382812b10a926ce09181370df51d463de875102da1f4a1d7c383075d26c61ca8468847b08f423449af845a09c412a49ad89c613da29fc4810766125a286c53f0ab2143229cc54d0a7112d621f841286db0db425a803a935708440e6451d8a3a130e2ad84c293370eec027455d81fa266a2a8c55f0aa2116a1d7c3af016e147e28f84c18aba13021d7c32d075d1aae05080c68d270fb41f786928d331a641f986aa93531adc34383db0d49269e07a80d4934b1adc1f686ae89df156427749a3854a0a9c2fc455388da15642a9845a92ff268c4bf86ac93470fb41f9869a93430ac415a864e933f07e414c897a933b03fc4cdc09d009d144615f82c10c35078e1d7803b03c6148a25ac5110969148629085118aae1442296c101009d0a1623a83ed06ea0f1c296853309f215ac142811f886e129208ec11f001a04724bfc3ef0d2d146e2ac851a850f04241ef828689f7140427d45418a9a150221ec43d12fe13da4ccc221041d25ee156897a882f102420b4997861a104a4cac1f104fd264e02f82fd06a526460f1803a931f106c21945478a8e10f24c3c345130d263603b83648a4b158c292497d846625f21d1c23305960a3a1cfc3a308c60e7a4c5c1e5042208a2256c4ad0a59149e2af8526895312a429349899302159a284c54d0a11261e1b983db0789261603b82cd0435260e24480d304cd26062ac853e882f0c3420b44b783ee0ae411084a5096e08324bfc54d0a8d25f6165828c92f708c4140497986e20e4a4bbc3770912034c1d2488386ee0e92271c54d09c512de271854d0ad1078e2a584b68367009c0f181b28a93097c13b43d386ee0f4a29bc0d50912035a05ec0250179137620d833b09b906ce0d581b28a0f075c0ed888289bb00dc26e44f1806e079c02744dd839e005c19044b181fa067a22cc0390676013a05cc0a701710f2e04c819e80c7008c0314287850e11641e5420783620aa410344ab896213c42a782810872116a052c0a50175081e1f082fd08d6017c20384110a6e12ac26e8507040e10ec1a9450b80860ef2088c50b087a12b42a4410d821a044400c49758ac613c2254c4a90ac9068e0d183d692e7245c396834b12352596203846d12c925c606983a092df131c2ab84bc92db122423444ff854207e414244af895e13fa4b5c37707a125a62b284f38abe13ca103c05f040d259e117828092cb06c4208492585fa24922a2c37707ad09ee21e85650abe151213cc27b009209e24b1c2330472073a4b0c2f5066e0c022b0c5630ac1257e153805f0299068e1be837f003106860d080430345) (q (ReplayFast.packedGroup 6 0x12040494a8f84760a520d8c2a3036127f619489fc87d70dd41f5854c8097012c0d34a5f854e297a527c137149d010601f8040950311d4540441188d6104217ac46b05e92a360198366819303940644a6794ce025c0c94255846209544bd4a8b8c6e0f842d34a898b6e0f843404a878d5a0f742db436980ee0da205ac0a10169269e2798527134d2a161f483d4875703941d549a7934e0f32534c407088e07ec28b44c38986129227dca8307de29a227cc3f70d5910d627d856d09f212b41ba83ed094a10d41e64a83888a0fbc2524a81888a0fcc2524a7f888e29fa355c6ab09f129fe222862694fb12141d04a7b85ea0dc425c4a798166204a276c37709d909560df84f509de095253bc013023129d60fc83430a2d25b61bb896c94e725d429a4a7182c21e3a537c09500f508de11a823692df25bc038444983ee088422445618ac21362536c05f0e5929ae30882a70b75083e110820e8aa313cc2a84a6989521532533c193031e016403e4a6586760e7a531c1e50451154621c8550847b028406f823c896712cc0634a6182861bda26fc4df0a5d069607f81a4867b0cf4182454b86e6152a40bc173102d297e0fb82210409115e19a8522887310e422b828093a30ecc24089d094bb04ac386441d88fe107226bc1650f55108601b8039084107060e084d7099113061198294835706ac134423d8982031200ac015002e08f24ebc9d70231228e20484410a2d08de11b80188393121c0e482688fef228c09b87f694b7242c07c87fc94b30a6c14c85a0867f004400a811885ef0bdc19f830094af121420f4a03940612c2102c05f040929563fe8735026e229a529c1f1045129463bb882502e622a2079c0a901e5293e0a18145114d0c9e1ab8326949b292c42381610ec1292e0ae81590f31292632582710cc922764f682928e53219444e81250e511b9e09c813d0dcd291e09c813d0db112e625c85348137026c033427d83e209f2522c2c909a5290e023804b033d0c8e1df89fb0645290607a80d6947f02740cf4a3d806a00cc0c94a3b877e03d408082649473015c03249d382260a4a4b1c37d07a10be61bb854682f3111c1fc806d02f2129214fc9d300c90746117829f12c50336117829d0199046e08d81d0801700b400540ab80720be2020c0410155152e235854a8a9311042a4441588e6105229bc0df0a6d12d623984b48a6707942994a3781ee009251ac1370fd502de07580b6946712a4252452d83e214b2518c1eb036927f61c58a3113fa0ea2518c38b06ae0c3a517c09b13a928b604b855a822b068c08a8018873b117c231849a872f0e7c2408397073928ae07b819e89a708cc146417989a605e2514c0950aad134e269856a944f02644ea49558f5225641ac895488fb118c22f849684bf028423e40f381e6097c06a45239322148c1d64a2586f60d8a511c41f0641275e05889d69443012402281a6943f0124022819e835306a40e04a1d8672013a50dc10114190f061fd80ff0781286607f8022942f040413e4a1586760c82509c101092a0d041df4a118132018a503c33d07790186046834b00c111f606f847d140d09b60bd826c941f024c06b426186720c7212cc26104b211a2506c1f504fd282e0c5855a941303d413640238046026402742af852e0abc4b3402985ee00a228fc0170632073205bc0b70a3e0ea2253c0a9094d142e023850a80f30734007807888fb11f405b453d8a7a1b4c09386da940f02840624a058992031a501c045008609fa500c0f10306067a34cc0f701790a0e141814b099e13e21d5c3ab018d139e05380ba881b01cc1b2440b85fa103201dc4e7007503e607c80bc848f11b420582468d271a4c34c49ff83ea09da4c7c33b131d032613b824b075603224fec5010a450e6e07a839b13f70ce41df498f83d2263a4fcc09b00c527de11c828c839710840e5841c93eb03ec01249f38e6e23440ff88f093e302542ad49ef822627b4089829493db119c1eb49eb813a26e2116c48304cd06c60d8822c8a9310242a449e981e2035a4f3c377073927960e3826893c7120c4d549d380ae0a4222dc19b076a100a116c9d3045a116a4f0c5390a5507be0f7802693bf0cfc18240cd83f20a02056c465052502ae009800d019a0de2049c0ad015611a202ac0550126018a4eec09502fa067a27ec2390525137601d84dd0445008601084fd0975001e06280070381276e07e81a693b30cec181426b813226e2132c26b08ca09924ebc0af08d1275602b8062816b02d423e80c693a708b4138824693a30ddc1d049cf8fca1f640ff86da86f30de41d049cd88ce0e8205fc337017d166e14b82a3054a166a4dec215012e08a24b6c23312d926ce07d80bc8997026403344c581e2036a260c0b508fb130426242b3888e1292124c46f04e208b4059824884af0acc12b43ab8a3a0eaa15bc5250995095e061847d04ad09b605480d6823709b40e6800f0235095e138822d04ad083e15b81f7041d26ae1198468881f06c4236840e934f10ec144445388a612924cbc2350399104617e841089db1214234428582120a12224c1bf0419030622480c0843f087c107c06d0892083a22dc4ed08b525c607e827c92c70414141496181e20352469c0fd009d1aae267814c86370c6c1b1456385ee0c022afc0b302950c8e1a0841c839707a40e543138096) (ReplayFast.packedGroup 6 0x2302419c9f70031000e1288002806300b401847c3809a1f0a400c04700860efa3e1c049077d1dae1e783e281eb03d406c46e38a861f1409286e28a7b14f43b587c314c21ef2373c6e70e7204dc40047d5827e04a437d47c983e602223d6c13d0dfd1c36386813110b11c463e487110f5a1b540a487d08f931f2409e813902821b8a3e4ca55027604fc36d47ad828e293c38647118e0a293c3e640e191561f540a18710811f0384047465384e2194a3b2c8c311ca090c3f246c39072240c12988d484b71b0c3e487cb047e1f320d6c25b035900c60188764811f023c3d680e30f9520860ad88068ef7093c129888c802b005418f470b82c21d72365c24d1041039e0a8815b02ba21d2070c0e701c100de01b81e5009d1b0e443824104862222076c833069620d2047c0e901ce037c411408980662132041c0830112023404386c281131c2c040877a8107022404780830d95038607680e10f6522d6127823c85cf0b9c17748b380720cdc027476580561d9206cc0a901b10b4610b82d0816b090405a45a584820914465453d8ed604f429e45998eee21540b288248533166c2d282990b311f0e09681310da91dae4da89428007082c001475f80121f0c0a881570ed1002600487c30ebd00263b5881502e6216a003c50b13710016194800480030ebc1c180010012001a17bc2f708d100161ae8004909f0ecc201400581020012010c0a306620082049c09313d11f0e0a989a68dfb0dc437e440b8846102a0e8c1d112d20f2208fc109023d1bf61f0840a839f1f0c42b81370df906b60d681ce8c1f22cc1a7870a853b0a7430747cf825604943e7484d812e013a3bac7750e9a1b9409787008eeb1dd444081450f8d1dd6095813310251c5e01a803704c91c0e01b81e9009d182e0a1813d0fa50a761f6860a851327cc14481fd04061c82144c8c70e2d031606287071142050c3e740c5851204e406240cd853a033227ac7370ffe04dc4544497924e1ffc1c18936881f07fc39942478902299424b40cd845e103c066842309ee13d424e853909d609bc123451d903e05643ba44bd809a01241de43ad919a240c12187f485130a243fa423b808609da085c23b02160a3a063c7ff04862342062c7cf027a1b72037c1430e05008607283ad0a3a031a003c06106960082001c1d7000e12f4037800100060312406c0fb140d0ace16082b2868b0d141ef83c48f4310fc4e045038a0608da2c7c1f303ca107a2c4c057023115fe15a84fa8af316242bc857e8b070c1c1b145798b1e160c2bc82070add1e7e15a8a80858b066c0ce804e837f0b140df46ab8902279a2b8c5710d5511ee2b8847a8c3315c430c42378ae208da086c571021904562b881148a5b15c429643798ae20de2202c571080909ce2b882728f3b15c44cd477f8ae22672298c5710a61068e2b881a289e315c427844598ae2116200cc5710031013e2b8804e878f111c1e3464d88ca126a0dfc1bf05790afe15f82c50582193215ec2bd13122a022f3c3b307f916460cd880c823f11d408f43c788ea0f1a0d4c1d50351162e0be89f08a1b15c41a081f3133900160b980df01420e440028a048a0326ac4eb44bf8e1a22e41a588b486bf21341ac884e861f00e401988bb0efe0d6445b40718b821aec1ef868a800b12fc2808071000a0c3a17fc2ff0a1a0d7a2c2c57108c6125c1ce81f511a50876132899704cd01de03b82cd043916061f983f90bcd03ce0c480f2818f039406345338ae2013c29681f309310ab6133853304d109561568254841b07ec106425f84be1e7c3d083570f3915ee12282430e4515c62c8858b0b0a15ec2b882070b0100ee235803a848f091c4b24553880e154a463c201118d269e0b6816510551d7e3bf81690ebd221e4438245113125e63e88a5d10b1250e36d87cd024a1f02290c30d12f1102e235840a8a2700e454644bb80aa1da212fc25f128e0d644a1425f86ba0d6c4a041c18706097a062c1c101890ea604b89a686df12ec289836e86d70cc41b585210751069e01f81a6816b037c05a4a0b813228aa4f0c67b07be1a6a136c0f104d926b61ec83fc934f08545054999812a12c24afc1f112bd261e04a8a2a92f70e3c291495f81fa09da4abc09d13b5103e2078a73019907360f481cc900b03c40cf47f787f6068239fc09d14a5136e26d84e0838f005c0e3831e8d5710bc218804e8c3b25743d5835912ad0ce619c83628c33258c08683d48a9707dc4cc44ff806a00e41d24179858e05e223dc039143910d648f873f0286201220bc2a100be1aac27f420d88860832144c1370e59047e1f68375086a269c1448565023d0f2623a83f709490af623c841684ab11ec12a420d857a25ec0df89ad04190ade1a283df07920adc4af44178882105a28bc44705721292284c3dd14f1140e0c780590325114e22182fe8867025c1098a62884b05f451444118fee1cba1edc3e708010e1e1f383fc857f186415f861c86e70e0c3fa4353886611321a8c3d7030e0d92140c4450686145c27b856908a60a0201dc34507b60dcc17e84070822261c2a5852b0a5214e428485170a060bd41a98351087e0e1c0ee8333011a03ac01d43c787da28cc1e3403b80761092208c98713c2104228cc0590a31131e19c83208243016408c40db82fa0d92009c00f00260482003c4c709aa001a06ac0db01aa))) (q (ReplayFast.packedGroup 6 0x107c0f3849c80e711fc210836506c601d418c8315021a070c162836500e60d8c23f842100ea0c640868207038711fc21681c3083d043608681a2840f1e7420141c588fe10b40e240cd853618ac316862105620332084c65b0c36197c160810880e31ad431880710d761ef4084c109078d013602683e70802066c0ce83fd0a26120c2b883b9089a09cc299836508c206040c2822c809b0d9403983630a26120c2c88571089a294c1148a63093220a4026858f144611841a882ac82830504333866b0ce618d410385fc8283050412a86b50282095423a82750d3e268454085650d520a14325427584aa0b3c34f83f305320aba12ac27504aa1a5c32d8681088a0d0c3588407053a183212ac9a108ea09541408445150215a42b284f3053610e453a860906e2184c2358551046217ea140c9a10501095623a86510cfa0a6c1b882550c6d09d616782750d021a843588643040e183213ac27507e60a6c157c2b1124109d64e482750d1e19ec1b8869d08d60bf434e863b09721812140c4750caa1a3c14d837104aa18ea0a0c1410cda19a430f847507e6199c09385fc83f7158c1eb4141855e05041a181fb0c560a6c32182c112ce13dc53486b083f70a0414d81fa850311d431482b115021594142861683f70fcc23a81fb05820acc2b284f308720a020a0c6810c4211d41f9829b028218da157c6270cf6181452f84d912ea0abc31d429d83f210f44cf4249925e24ac1c6883e800f16ec1768007134a0a741d18248853b0bb453583e50539092635786b70d0e0dd41a2852909d609221a0c2cd13dd0bb6003811315090926324866104921a9214bca5f09b61122142c371052d04a61e28129079903361ef8284800f001c35f86710562033212ac23108de092425584e8819b19c432486bd019a1842106c25505d6083214bc46f052d0506160870b12cd049e28b856114bd001e00385ba81f70ae41e340078a16001c1a083e31352049c34980fb0f5a0d3c40680f902820bb439440fb897a03ec09d44bd80aa12f2063c0c71219142e2dd83411509073e0e787cf0e0e048c36e434193ea0d0400383bd87d21b521b4c04f00720da21a0c00706820ef408082e689eb182c27a44bd897a142a14ec9a9147224e414e87348e1f09640c9460b8c161c3c09c86e48a17142c23d83668a0728f428148498f32243442388f10006237a14ec34f00be0a72001c085000507160e2841e90572184390812b0fd10bbe17789329053117c2318498904321a43fa812b0e59207e39187eb0256218a378c85502d220920a8c6f102a222c240ac15510ae05d440a47438eee05b442a47178e2e1d0a389c01d00361b6a2bdc6db0af61c4a405c8f3123e0b8c487479b85761e6a278c4f114451bc60a886f08f371e6c43a816510951a0e440885302ce1a0a401c4830936118413440ef81ca03ac07787b282a30544073881f02c6206a3ebc491091a11a20aac16902de209a0a8c15502a2212a3eac15302a21d820acc79b10960564458471b93be1272207c70502662152156c017055907f60fe88cf081e23b2378c85b02ce20aa11bc23713c9080e39386f104a21c6a0fec1fd0e3e080c46247159212236c128884283fb08040fe87148fa31a3c31486a10cb206fc35344b9880e08bc25c8964816f0e3405b4297845e0a5c2a847cd83fe22223dec631058219da3d5c875100e04ac3a047a780aa0d923b2c34106a51d7e080899489af214c26b88808eb320843dd4341868211323abc7ab02a62202027c225044e013a281c50304cd1d164df88e705da225a2e5c2b10572172a2bfc495089911de23b857e8e1725a415946f7801e29da28ec0330e8903b607686e880131bdc004851d02ba1c2a1cac54507c5065602a89d5032900561ca80148e8708dc133473987c2264a384ca4d14a11bde081875e8b030fbc2c04249854a0922371c49514351aae1d986aa83db07b40da42ff88820bfa341c84910e605a449f467f82ae05843b940d593c60352307c56306f60e922a1c5d707c2179225fc35706b61d5a122c24512ba1d341a5894e869f1a0c1f6867e8283050425f4245848a1d0c1a48746848b0d341a789468283091430741278a86049c42d81411101049e09381351179150e4548871025224e209dc6e30a8604ec3e881270f8904ee09d81350f79150e371854302722132371c6e30f9a04ec3fe46e38a86229c091886e85170a2c16a46d5945e1c4209fc6e3027e1b5437b81450f791b56099812f0da91b363ac86cd02561dca37dc12f0df51b9e38486e702ae057440e470990b220a40b488bc86bb0d744a842e993c216ca173c2e705d10bbe494834b0e710ba617482ee86bb0d743d34245869a0d243844239848a1d9200cc23900311b4e022827681c7038c4574543828e04ec0978854848b09143f1823f0fad04fe2a186e3025204fc36946fb828a051c37d45f5825604bc096873485330a642cdca590b360a9c2fa42e985d20b94449470d824a1c3445347ad93521b8a3a2c0970a651b8e37189788e77202c3a2812b10f11b9e440815110a504ee09d814102521f02058c11901620f42071c73b026e200a001c0e30005049637387d50e6a04944374149826a052437b409f8e06085c04f46e7824e05043d640e18dce0382446ca4b1031221e2d082a38546169a426c12d10b109163b282450482) (q (ReplayFast.packedGroup 6 0x11c4d182e70d32018e1a3881e808f0054173819d0336013402a8699008e289c02683d3002a0b9c0ce819b029e268c0fc83fd089a0d941d88703040e212403b82b305d204bc1ad876e808f01541fd839f089a0d9422c833b00c610a4142401585ce013435f8015008e1204317849b02f6060c230828e808f013435f82e7002a033c4d483e3008209ac4d1834505b500562cd82e7008e2884094804d0d7e010400a80d102f6060c01181b6802b1afc026859b05ce011c5108041090218bc4dc840d012a1134213848f069e05fc10d821d002a220c0e7434f84d60e540fc834785d606421a2c2eb11dd0b8617086c3107a094446b4335872e116424e43338ff21cc409b88a4865f0e5409d4323872a04fa18ac45b0179000e001881e85e313542724229876618ba001c191056608a409586ed0d92000c38c401587320052165c76b074102b605682ca85db0bb409881430f7d0bb636c812d0df107760f081dd11910b86361824f049a20ba0e6c41b03990b6e3f58723028a242a0e2c1c508690b3640981430e990b2e1d0846705250106240804085830d2c1b54075803a006c36c406f80ea291c03742b38f6a1f7c3aa80030fc9094e3d987dd04a61fb2037c06f11310836481820d11d10876244821c855f02140488792855b1c643ef8137111d0aa61cf83a1090a0c7a0eac5071116075444242a5826e1eda14fc4bf0ff10a761cf803906f10a6e22e845f0741069e39a81a710dd0a5e48587f1025a2192142c011063d063e0c7863e84ef0a14039414981a6034413b41258e1a04940a4840e850f0e644d8427b84f60d72142c3ef0503194c31c427b86ae0d6c3d1427581a61224281427184ea09c44ad832f128909d61988274803f007400f87d884ab0cc412a422d845a209211dc489047509d61958333129909ce194832d128109c619683351291095619689228197032c3b0423f805a00ac3b0423b81a627344c1423790da1ccc09587fa805f00bc015878284631b2c4114207920e210447582070f2501be03787ca845b1ed409b86ec84571c143e68894845320643b7800310b908862d287db047e1fb2106c78f107a000c46b420780062362102c0b3031d01de3cb80771089012e3aa81230edd010605e80bb13660102023c047009507e64858863025e1faa0e7c3e31352247c0e2c90b05b623ba0e1c937071e211a0dbc81f03220b6c41041a782561ff20c9c045047506463f2871d0256217a0c7c2710cad05064ed80fd0da504a601e81a6823f04ac407410d88f2148206dc2cb13dd03361c58391108501de477800311b901d63918a3511310136012804d12fa1ad45248279019e192c35d82a507da2432026c00700ea009403b898d009901de06680db00ee043206dc0db0c850436066849f01b618cc15a80cf0c8218dc038864681b70a9406780da8213005c19040db8d0a16441f380bd08021e9c06cc7fd0bea036c43740cd936e109c1b28433089901de166898500ee08940db828c80eb04241e1897f004a01d4166810d019a1834522829f0cb60364340410d859a0dd408f83df021a0d1c1488a45020619441e684a90f3d047e23a8375059a04341f58529148a0a34115811f0aa611dc319411f88ee198a086c2cd0c760a943028a45053e195433d80d9856a29b203ac109078625fc53f80750d2e18ac06c8a870d41036615c860d03ee0d1c06c845108aa09ec54140d9868e153427d852b089e030203ac109004a01d41ee8629078625fc1ef83c305d20d1c23a83750c6e0a9428b82b90aca15b429384af079a04a408185ff0746088406c827105e101d623a810906ea0f0c4bf802500ea0fac27d852f09a20ae430b82a508ee0b8430d83a30206157c314407586ea189c30280750cf5042601280cf12fe04241668647054a043432f82b51241043635d8233059a191c45f80bd0d461a141f38a788213033c32386ad08ea1a6c4bf862d0572145c2b384ef0212197c0df89af0d7206e44db86ba8213033c16582330d7618b415c864712fe22fc05e86a30166201a06cc5fb0c36049c328407580ea0d12067c11313da274a066c6430552183205fc1f9040a13642928975050d01d626f8a5e80e71914138865c804b05044c68025000e050430f82b9088e199c03986750cee187c026864f052e17f2039c66d0c3e111c33582b90cce01c433780730ced01c623a83ed098500960a0898d00ea00940384075804a050403a851105a60a6c066868b06ca0d8c02a80bf12e503361b2836306320c5402a8301019d01d6012800702820334158807506ca0d8c0c28055017e2964067c9730d1501d60cd819d0a26121c1b2836300ea06140c08319062a1c5c16281f509e103360038141004a100c28980cd0f860d941b1833900ea131c00b851f0346062c51d40cd8a26121c191836506c6033c0808075063208dc0864025800e05040c98025009a0ac434281090536033410682310d66047c35c40258282001c2898193004a06740cd80d90ae2036c23e83d681b30fec1ea896302fa131c1b340258282001c158804d05a6063c2c880d9004a0154062418f8322063c0528055039d064e103847f0842064c0e281c30589081e18a842b083907160c9819b033a01cc23f842107f60ee43ce842d038a107c16989a103ce00dc342880a832701cc1ed40d9832603640c841c3885a) (ReplayFast.packedGroup 6 0xd7c3b440118766004429f845f109e127407e854700e500561d98015080500d610c82d8802b004429f83b3093a03f422f8015013a15642a384b0802b1134008c3b3084e10bc00a80d5028e1aac4e880350a8a0c7c08180a90022100c5378119032e03c44b08a3f13961a242eb867b0c4211cc0bc4149857624ea06ac0d5028f0f9c2f341118f421a9a06ac42f060a10c4213842307661aac4e883770a8a005408180a9006a0c7c008801712c604641ec8403014a065c0788425144e25840da80d5147e272c24881470292044430982f50a76133c0a585a30b2a167c25081788297268c0a580b30bf104460a8815307f20d0c2cb805f0af604420a9c1510b66017c2bd863a82a30a9c15141498bca0fe434741478512184c304849705fa0b94489403593a200d4427836501e202542b84015806a10bc2188014806b0ecc01a41418b5216dc2d981bf0b7d04d612f880907062552099c93d141d00d601a89c281a7034c1fb83f90c0103463a880d10eb6054c3e340d182c2055c3a740bf82a2034405f40c5818a16041f683f10bb504462e885c9080e1ce422381f7022104be11780b30505033612480cd0385043e19f8066818b16040874065818a019427a412987e2035e1f785e080cf004400b81a280cb05d4116400d9472015403280670012003402180d6823f17a41f685ea821f1a441fb85dc82170fc427c40bb8176139c077c37f07ad039e1fc89c481c31bc40ab815d103102fe0a880bf102a039c40d40d98eb21f4a069c5c507e6170a068c1631029033e1fc83f70b5d014602887408197118432640618656018205fc15702a9027e108809e815b0b0c0e84061869602341b7806080030cac000408f854202fa044c0a90b11021e198827281031d2408f887c80c7226c12888908097012c3bb40578df61b6c09987c08083077c0ed88c8806f1224134401385da207a001c04d00ae0104001801301fa018c01b83b3033a00e4069818302f615644ff853f08c20a3c2cd882105be064201bc063009a000c009826f0712053c4ed814112ae0254069897d0b3600dc04182f8806f0f8c4d4884512621cd449c8a5b006e1e5a031c04d0006015c00980fd0132276c1d9803901a6020201cc481073e0a6c1d08039048e161202bc003002603f450689950899004e0018013009a018c1d98041092a0cbc043871100ae27e42264087809a004c03183b70006124c1d9848102020f8c1bb808703e214742ac81490e1d021e03180130afe000a041c6e30899018e00180130dc61d7c22640138806000c03181f1009a052400986be80c7100c041804d0026034c02680830026034400189ff0899004e043804d0082004c0318710810f013402080130645020e20186be80a3201c09b88b08027000c026805100ae004c0c989d4810327fc039c5590899004e069848912fa0be4009405180a20134201832e8027004c14e406389020b2a028c0f90005011e395886702561fca01bc53706b60144043896e803f139c2a24015858a213a001c01f002a000c0c1817b0521007e02680150006060c0bd859b014a034c2a283e71342011a001c003002a029400f8189145e13d425180c4803f013400a80a5011204ea00ac083002a013400f803712d6268c3d3868501b100de03980150336000c04e804d01020ec401b801f010608a4047817f04ca02b408980631346065416d40ad802a023c0bf859b015a24342518902815b166c03980150336000c04e804d01020ec401b808f02fe09940be808304520a04056847b03d6033a056c64b040a0a7c3ff408f80e6013400f808304520f4c047897d00c60a5c0fc8135028e1efa047c04d003e0f4c0418073002a066c001809d01020ec401b82290b3607e4031848904d2119c27f83a50a1a295c18f801114221a140d34081803e0ff4039401f809a01cc00a83fb073e00e4047817f003e0c9418883370102042c087883281030134039823b010608a40018389029e166c040890910721fac48280a107060eaa040c59b031e125c2a784a30159007e0268073002a0fec047817f02fa020c1cf8039000602740cd82290712053c162803703a607cc0f589a3144e0b8400f837b04e2033c4848723121a241c3c580ef0102032a067c2dd015b0eb4325408f809a02262a283e681071a6400ac07308020054041811307cd020e02680ad00e500560398401000601cc067859b009a0c54047822907ce28bc037840307620ed4041836906c60d9400a8317031609d2041c3330e2613d402683770712053c044824b091225dc27f860f009e1044533832b0316020c06581d903c20ab407081c70399032e11f899106da13241ad80ca811300541408225044e0d5c1ad847b01121e42067c04d015b0c540c6807780aa14f2039c04d00061afc020862f13d60ef4197401585a60b740624003809a0054173819b033a000c1d9833508621272031c07304ee063c284864a808f1fd4434812f123d000e173800302f6268c052806309960b9a001c2e7002a013402389a300ee25f40568003146e292416d4003802a0b9c4d1804d015a06740cd814f07fa11341d88703052226cc0c28002815b0fec056817f021e27dc1468465053901de02389a3002a0b9c026807702fe28dc0be80cf038a25ac34240cf833a066c0a783fb073e08ec226821b06761c0c15f820c80ef)))) (q (q (ReplayFast.packedGroup 6 0x190c1fb85d2813b1b1c3a981430f15021e05080b680e7051c486406b8272034409181cc8053042c08f400b8806002c0148031812a0d92014c0fd036e067c4c681948017100c07e80f9002a0ff400581b7033e11f4226814f03e2000c01483e707ae09b408985b707e600c412582990ffe24dc42380cd038222cc49340318806002c07e81b712be1132014c0fd033e000c2d9400b880602740ce8095015a00a40058015089a109c4ec8219138e108c07c84730062277c09a85e4806317342ea85df0a2e15a429c82f50bb1002e0148403013a0254056844d0922067400a848d0266109c2bc89d900fe03e400583f90062108c4aa807310120394035808702aa037c0eb8178810f23e44a988e103ae0cc4291406b88820c342a487a5130205c42b383c8801700544e2802908e6100c04e8095015a08642268491033a005424681330af2108c03f800b0d0216bc31181270c01002e3138473058e05442b48541082a114c0dd81bd06120c2c043820b00d6002c41b408782fe1da2014c403013a02540568219089a12440ce8015091a04cc213857913b201fc02280fd01f217c401486250cf216c434a83f708ea049c301402980620fe44aa80731012028407280c105b209640148135010e078c064838f11f2075c47040c187f20522056c40307fa02742268491033a0054246842713b2025402280fd01f206b417b89ff089a109c0d687d7091a097410d80ad079e046a056c2950532071c0a54063815a109c22680ad136e018c0f380c1080602740d140c1815a26dc03181e707b20ee40c7840080c70f6403180ad01821a8c213818a81830f0c34240ad87b202b40bd8684815b018c35380ad002a1a8423c867d0d1e0d0c18683f30182108c4ef89d90a920bfc4c083490ace244416e81108183005403186a107e619f41a180ad0d4e11e4204844d093a0eec1dc804f0c52182428b80c10ad102b634283d900c6005435086a708f205ec34783f3087e0c340c986410b6a01342a180ad057619ac0888a450ad218a4271850f0a8203ba0d1c3d903220ff20c9c06307b205ec34786a7087e0054350830d0cfa0d0c1f984090cb21f4415a879f057a15a430481b90a1e29d41b0866b00d20d0410c822703e212c40c9417b802a0d8c1fe896306720c82031c9ad07b207bc20083b907760f640ce81b70d0a11340d181e502f6018c0df81ae843f28b41ea41ef935a07bc1dd8a3f07b210020f7c1ef002a2a2410f89ad07ee15fc3a241ef843e005454489ad067a0ee41dd8a1f033e26cc22681c3012a284c1b28a8b03de08844d189c7018d08861ec83f7048a0a242ce421f8a86165a0cac73f0899031604b83bb002a113420081b707aa02541b280c4821b100404bc3d907720eec1d38015012e043404b83d907720eec1d380150b6a16dc2d6837107e608842d9804f06ca168c2d085bd00d2111c15c846b05fa152c1c2851509c1025e1dc83bb002a01341f38225043e271c02783650f92025c516819510520f5a112c01507f6113450982e6843f0eec1ec83b9074e005410f810d8b6a16dc2d085ad08ea0dc4110804f0b4612dc2238517057206e42b48567136e138c28d85bf0a96043403483650b650886226840b0b79087e4d983fb074e005402684f50136003422685e90bde175c2f284230df9087616b82d5039209a41b28079842e01e2109c0150b7508460cf80ff07f908364ef844c840f0df417d41cf8912073a040c0810d99061e0c38518834f153c0d341bf8196118423281bf093107ae12981eb0fc209443db41eb849e09343d7414b829624820d3c64b04420eb202bc057034d052e48e891b0fea246448b80eb03b20bcc4fe413f827e211c4388167124104fe0a5886902ea2062040c055000602044c38081014a26cc37383ff0bd902060018775027e02540f58181040e020439d42078f7204ac3794081827e067c07f80d5010108161c1834b0cf907ae3e282050dfd060604a81811009060e0c181ea840b050c0d340d582d203520f5c413008a12c20f2c1eb031d00ce1c48032834b0fec0d2417b83ca063a054c17b015107e640387c702ce1eea0f9c921107a05cc3c7415983e605640ae81610dde01543b1415982b201543a041f39162209c383817300aa1de20f0c2131459037e06f801d005a0ca44bd41db83b605b40b4876283b71dc40b9881a83b30dcc48b41d39486100a0e8c2cd1271073e1d08467006d045608b8114839b04b445441c78576172a077c06d0886114c1b084230876087c226401994822824077401180220062087c011021d019e0088066838b0044162404f8022013a0e1c011143106fe008850c836f00442b841a38022186208ac01102290656008852c804700440114193802210120c8c0110f39063e008877e80c70044298403f807e1dec031403f8462209a01ec6f502ca1b3a019c0070bd900462c68033007a15d401f8011033d00ce019818f0aee0d942c383f90aea0664187418f8aea004602680110b25062e41483d0831321440b287a882ff0e3c3d441798f0a0d644714019815e006408c415784f618720aac78906b223f20a9c1610ea9054622383c8829705bc0b4883c828f218c0b48838827b016438440d180120294068413990b621c409c813d0f8e1c040528055001102a6054896082130cec0e6841b021103561c6802080e7) (q (ReplayFast.packedGroup 6 0x2c2006c4cb0019038e4d18886811b0234160400d829e0032051c4070145034e07180d30f32057c49040e391421ddc0bb88a881a7058c53840cb84b615ec09b8152818f090c3c0404f818e013c15d85ec809f031c15d804e818f000c03782b509a616a2061c11300dd02b602785ec80df000c04f404181fe015a012c09f004a0b5200dc01b003220c438a808b008207fc12a857d09b9006606985fa8027053c1b2805906c6004c20184010032025c19c89fb100204042ad80ad00220c840e4806e815b0cfc522806e8027053c02c858b146e09b450f8a43133227744d180ff0026030c00b81b50e6e15ec05640c3829e004419081c90186109c01040c38d6a030c332408f948a19dc3458299056223a430a82cf00be023c2f9871d0d76007c265800c808701345218305143e06cc265802d00ae010c07880ff089a031c066898f0212106c05c848301962764522821d04cd031e340860d03fa273c02f83830e5d028631e85e30d1a0fe4063403785aa085c01b81c9064101c6022837706ca151424480a0809f17cc00a80e50bae17a423a80e300420eec04b83b90bca013c2e385cf0572111c0fb80710bd6087c1b285e1138e0d0c54084b70ad206e445189b70be1039622680e3884e108c00a85e50bde175c2f485f105ea14d42828549096a160c2f040c58b321f544464039812a00e203fc4d700fe031206cc0d910b21df40b688bc81b319fc3ab40d7821e28541b1409f8b8216ec00a85b700c616ac04f85ad0b7a169c52c822f08da11d406b83fb067a24942da40d7880e16b4005849d084629ec2da40d580161702037c279149226cc03740d380be1942043c14f010d02fe09e8118817b08d40d5401f808a122400a8377029e007c1fc869f06ca1514050c05908e2140200fc01f008a00541bb864b0b820aec0a781990d161aa41f080b310261f4c40380a10782280c02b80bd01e2073a05ec48904c60e8205ac87f102204ac3a540a388da06c2050c3b103a5027e0868402813b025c2014087810e0fe4094869a810f035c2f540018002170203dc44d0676106c0f483528003113404b840300160054218842f073a08340e2859707ce0f5c5138a3704da01ec04380ed000223d41c685b68003000447d834b0e3d021e1fb868080030cb400087e7106a0e0c043400180021b5c3d8834b071a1a02000c001075e0284374407b91fe23f447b872100021fa202ec23305250116022801500a3000c2e04045802a01141bb808307ad01161bb8051008a0f5c145836300ba100c238828680bb01441bb804507ae0d941d483130636287c1a9404580a2017416c840307620ed402782d5089a151451c809f0516045c238803500f613b4022835280bb01441bb805b0a8a170434584cb143e290c13c8389146e015c4d1804301ba03fc389823f14fa0e7c154835306f6005c4c5844b14620bbc325866503ba15ec38a805d08ad02460c782a880a301442f9405b884a0f5a028c2bb12d601441fd8a43143e0ddc53e89710a8a28dc05e835280a301442018a1703ea0ed413e844c80a317cc20180bf13ea014402d80d90122170409b815f02b612ec37a409185ba227a02dc17502c60b744114051817e27d40ac805b0d16170402880e30696024419e88ac8123057415240838152129c201407f82d205b43b340758f1a059441d404984ba0b42019c105025d00b607e80828043002c24e401381fa03c437582e50dd9001e07880f7013a066c00380330b75001e04e819b009203dc07f80070dc2008436f400781ba03fc07b80fd01e2012404e819b000e010c009807f01aa02d439b82410b4d001e08180e500ea039405180d3016a1d1c39083310122001c016401382061c9c00980b50e55039636c86d705c61b6a06ac7270dc21ccc12088b5047a1cf44c5820281a71c9c38f82e30e6502d606a838d0e4a02d4398409d809203c407b80ff0b2e00cc03f86e10dbe0354372407f820601d609682370e62035439b40338da204b4376402d805a1cac37281df003a12ca010c0330041001e1c48006809303c403f80f101fa012404e86eb0d821bd40b786ef137a01d2068c3310a460fd41b6409d82d2059c04e40bd889612740d3409d81fa012439586cf0e8226f4175872080ff05940b686f480eb0bac3744057817a015c001819f012a290c50f8023010628fc2f9807500fe0d94175806d043206cc11c864a80db18c4036869e80ff025403f82eb0d8901fe04a807f13461d5203fc14305d61e1a03ac095013a01d44d1872280eb01fc03a80d101a61fc406fc34d0d15034e0a182da81a324540a287ee80eb000c3fb80d100ea1fbc0a1890681a31f8c0a188e480eb00ac03a89a312121fac486833101d60d6c1b681d7008206cc46a40c983b605d40bb816f0eb903163b981731039011e41582eb008d03060e887ff028a1cda02bc0bd0006067c04a8a43143e008c0418a3f00ae03043fb80030e3612740d08a43002a109c1b2826d0606268c0668681018a180430380d30269031602f872305d61c72060c0030342067c04a80c107660d9403189a3138e24e2060c003016d015e0018a43143e008c0418a3f00ae0f9c00181a10eea03141fe40578182227402b40c180061fdc1ce83d68107000c51f81a1143e020c13f40578b36015a041c083001502c608e8059016102de1fe81a0815b) (ReplayFast.packedGroup 6 0x3fc2c58015093a109c06b8a45000d0036056836306ca00c41838a1f0b8226640c8849d084e16d415d801f0b6e0fdc1b885bf07261e82003ca1f06ca02540c88a1f008a02b40068083000e08244ee899901ba12741b18a250172004c21389a30896285400b81b5003620b2003c661015a16a40cc82bb004619542228007008a196c1e48565099a17ec15380190cca018c0a681030001001e32f85fb015a16a40838007033200a2011c0ad000e16a40cc85fb0046197c0838029856e1942011c5a9015a011400087a70032004a003c3f107ee197c022865a8003000401b8005000e22740114007815a00e4000816902da00cc501800701c606040258a49028d008e00a8028800f001450f8a0301c61d8427e878b014a01ac0da8755018e169a000c001006e01241d383868003227404f8033000202940038a4301e2287c0118183147e011a003c033000206040038033000203c40528039015a00b40b583cb0f5500b60038001014a00cc07883cb1375001e04f8001006613040164001800e02b40008037005e015c341402f800e0004056804f005d001e0568039000200bc02a8007006604ac4c381f8800f1bd40b38740800300e40198037143e014c01e8055012a26f40cf80070262000410085a08003000402b8900807b014c01c8033015a01740968131007901760298049074e00e401b80ad01aa0b9403a405780c6170201ec03d1416015a029c053007202b442381650f31015e3ad81650f75014e0198a1f00aa261c4cc89bd008e01241d3803707fa013e02483a7006626642e0839d07ae0f9a024c0490066287c5218037015a013c1fd81910766063c04a844d0916123c049807e809f00e40198057009e017405280b4809f256401c803300ae1d2c0298049006e035424e806113be252a024c04f0092256202ec039006602b402b8851016a05944c387a8809f00cc5218039015a01240274057943e290c056802300aa03c40c4404f8b82041c35d81fb0d16252c265855c809300e40198037015a0fec2e0810707aa1aea01cc033006e290c50f80390092013c43f83fb0386220443d80df0e01013e02780490d51013e01980391486013c34c87c6809f0e041c1888110ee07ec1f34049807200cc01b887b00c622041fd8021001621fc4338049147e03dc04d87c70e02277c102887680930bac4304039807200dc0568049002a0d9407340498072012c0198037015a0124262804506ca021a024c033143e012c4b88039015a29240244039809e00cc04a819f01fe26640c0839d00720f5c014404f809600dc0278057008a0f9a02bc0ad07ee1ad2027c03700660254108404b80ba0012024c8170ed900ce01b840100660f9a01bc037014a01240348033135201541f180810b75012601983e3034202b401989a901b100de01980ad03420f8c4d486e680672274002402f81921e6a016c0a9151e2582012c05701ee1aa432583f901661d6a00eca4501c90016017806f05ae007401280330162027c020802f146e00b4037811d0b36290c02b80f1144e0304056800507a2117c233846306ee02ac0e482d4800b001401b81730f6a051437640378eaa05143644005926a1cd449687fd0f2e00144224033813e0094020802f0556065c037801d067e047408180ad07b20f3c01b8a3f0752166c50f8a4301e20d94048831d019a1a0433684170c0e105c01985f6806f00dc04f80250082166c037801d00ae03c4066839f143e0d8c2128a37005a1bdc10c8043036a028201bc01d004a01bc08e802f079e027c020802d067e290c02b80f1006e0d94154831c806f0cfc09080af006d00be00e8025146e027c037833f0b36290c02b804101ba03c40178a2706020d5405682bb1242247448d883d0e5a245c1c681d9011900be037809f003a00942cd805701e202b4212802b809e07ca012c02500de007404f859b015a034c090818700aa029c032402580de007404f80ad0b36009404480550e11009604f806f003a009427a859b0dee02b4015822d0e12057401783a90b362254382808b03da01241158889055a075416b82d50412092c11182f1035100be00e809f0b3601bc056802b0e120ea4173402b803a01bc04f80250b36061c079802b05ae0b5413182188057027c00e806f0e2213d437b80ad1462032c324809d0c95009604f859b00de007405680a5014e02fa00ec01d00960f9c00e8299013e01bc05681250276029402a80c4803b0a6403780ad004a01cc00e8a3f01e200ac3b781690ec100ae0b681731031007614c8073013e00b403780ad005e00ac0b6817310c6217c40c81df010a02943e0801d01d221ac1ad836d066201dc436402f853201cc01280b7013e00b403780ad0f161e1c3b781df02d21d8405280f10eaa0074074812b055e1e4c364844d013206dc19381a50f221e5403d802f01a101ce14c8871004a027c14c806f015a1e640b2884700d703c402b4025804a01bc04a809f005a0a6405681a1143e01ac5008073137a292416b82eb011d009605b806f012a069404f802d053202b424e8427036e10c40788039027e01e44018024817701041fe40b7813e010403780b680ff018c03f40778082027a035c299013e01bc056805701e204fa025c09f00de02b405d859b0a7a0154035804b02c2027c03780ad01c21d0c052807681cb000c2d140b182fa))) (q (q (ReplayFast.packedGroup 4 0x169c52282570b5100160078009001a0fec010842f002a001c213830300160e7421881c500b600041368a37015a277c1038005022a112c0088483017a038c06680a101ce125a008c3fb000a00041368a37015a27dc01a80e3004e03340508043019e125a007c009000e005c0618425015a001450185c10d3e038c035802b004a01b41648a49120e0d6c486400d801a030c1ea400d800e002400084251486258c1fe896b01fe098402083bf00c6055c2d940098012213c0048045000a11c44b640098026000c04f834101ca030c03380110012001c20182610802003403e800f07ae118c0e581408027002400380010aae100c200800d812e2002004c00d001202b2006c00d01860632004c403001a00240038401012e27d407388010b82275427a400d801a100c00880f5009a227404f401181b601ba006c0011412100a003c019018600340038402801b003400c80c300e20d8c00889fb01fe1002008c3650032003403888010ab60d8c02c83cf0f8611c400882150672078451d83fb015a0e6c4fd810100aa27d433285c103d600fc09b8012802311343b28419063200442344019801a005e0288000801b005c006810c802f100c006c005000e27bc0c28364800f00340008a27015a001c34580710026017c30a4007801a00041b2899913ba) (ReplayFast.packedGroup 2 0x16cc54085690ace138c277820f0012168a006c00d0b7a16e42e085bb0b5a002c05683f100c600542db83750aaa12b42b584750ade15cc2528437007616d2006c00b057602b2005c09f0b4e16ec00285b9001616dc00685a9003a0e8c08185c100c603ea006c37508ea168405185bc801716ec00a85c08013)) (q (ReplayFast.packedGroup 1 0x68451c87108013139c0004005801200141f3400981761002000c0030001001e00580ad057617040068009000e16ea004c2130b6e027c00580ad0b42) (ReplayFast.packedGroup 0 0xe000400283e8800300240008003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13873 : (runProg 6 (evenMask 217) (s13873,get4 s13873 0) p13873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h90 h96 h104 h106 h111 h118 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u94 := (R (R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96) u126 126)
  have good : Claims4 f s13873 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7135 u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1090,(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z5139 u86 86)⟩,⟨⟨(R u4 Z335 4),(R Z7392 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1469 u61 61),(R u121 Z3028 121),(R (R (R Z5678 u62 62) u102 102) u126 126)⟩,⟨⟨(R u68 Z592 68),(R Z7682 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1762 u106 106) u114 114),Z3620,(R Z6776 u111 111)⟩,⟨Z736,Z2149,(R (R (R Z4306 u62 62) u90 90) u126 126),(R Z6949 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7189,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 Z1184 32),(R (R Z2665 u113 113) u119 119),(R (R (R Z5256 u62 62) u102 102) u126 126)⟩,⟨⟨(R u1 Z389 1),(R Z7444 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1508,(R u64 (R u63 Z3217 63) 64),(R (R (R Z5759 u62 62) u106 106) u126 126)⟩,⟨⟨(R Z650 u78 78),(R (R Z7738 u94 94) u111 111),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1815,Z3727,(R Z6826 u111 111)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z2238 u111 111),(R (R (R (R Z4766 u62 62) u78 78) u86 86) u126 126),(R Z7013 u111 111)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7251 u94 94) u104 104),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1300,(R u53 Z2818 53),(R (R (R (R Z5380 u62 62) u90 90) u106 106) u126 126)⟩,⟨⟨Z506,Z7501,Z506,Z506⟩,(R u63 Z1568 63),Z3413,Z6714⟩,⟨⟨Z668,(R Z7797 u104 104),Z668,Z668⟩,(R u68 Z1864 68),Z3789,(R Z6853 u111 111)⟩,⟨Z938,(R Z2294 u106 106),(R (R (R (R Z4901 u60 60) u62 62) u78 78) u126 126),(R Z7058 u94 94)⟩⟩,⟨⟨⟨Z250,(R Z7340 u111 111),Z250,Z250⟩,Z1374,(R u121 Z2934 121),(R (R (R Z5492 u48 48) u62 62) u126 126)⟩,⟨⟨(R u4 Z551 4),(R Z7615 u111 111),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u64 (R u32 Z1616 32) 64),Z3538,Z6743⟩,⟨Z714,Z2003,Z3880,(R Z6907 u94 94)⟩,⟨(R u4 Z990 4),Z2366,(R (R Z5010 u62 62) u126 126),Z7098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7155 u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1129,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5155 u62 62) u86 86) u106 106) u126 126)⟩,⟨⟨(R u4 Z345 4),(R Z7401 u94 94),(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1473 u61 61),(R u121 Z3041 121),(R (R (R Z5700 u62 62) u102 102) u126 126)⟩,⟨⟨Z609,(R Z7692 u94 94),Z609,Z609⟩,Z1773,Z3675,Z6785⟩,⟨Z743,Z2189,(R (R (R Z4581 u62 62) u106 106) u126 126),(R Z6979 u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7198,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1229 u86 86) u96 96),(R u120 Z2699 120),(R (R (R Z5275 u62 62) u106 106) u126 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z7450 u94 94) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1517,Z3331,(R (R (R (R Z5786 u60 60) u62 62) u106 106) u126 126)⟩,⟨⟨Z656,(R Z7746 u94 94),Z656,Z656⟩,(R u4 Z1827 4),Z3737,Z6835⟩,⟨(R u1 Z814 1),(R Z2264 u48 48),(R (R (R Z4811 u62 62) u78 78) u126 126),(R Z7028 u111 111)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7261,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1311,(R u53 Z2822 53),(R (R (R (R Z5401 u48 48) u62 62) u90 90) u126 126)⟩,⟨⟨Z517,(R Z7512 u94 94),Z517,Z517⟩,Z1590,Z3427,(R Z6721 u94 94)⟩,⟨⟨Z672,(R Z7806 u104 104),Z672,Z672⟩,Z1935,Z3808,Z6874⟩,⟨Z961,(R Z2319 u61 61),(R Z4921 u90 90),Z7068⟩⟩,⟨⟨⟨Z281,(R Z7353 u94 94),Z281,Z281⟩,Z1391,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z5540 u62 62) u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z7643 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u64 (R u32 Z1622 32) 64),Z3563,Z6752⟩,⟨Z718,(R (R (R Z2029 u101 101) u111 111) u119 119),Z3884,(R Z6914 u111 111)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R Z5027 u62 62) u126 126),(R Z7115 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7164 u111 111),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1160,(R Z2585 u54 54),(R (R (R (R Z5176 u48 48) u62 62) u86 86) u126 126)⟩,⟨⟨(R u4 Z353 4),Z7414,(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R (R Z1497 u85 85) u94 94) u125 125),Z3093,Z5717⟩,⟨⟨Z640,Z7705,Z640,Z640⟩,Z1793,Z3691,Z6791⟩,⟨(R Z755 u111 111),Z2207,(R (R (R Z4686 u62 62) u114 114) u126 126),(R Z6994 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7228 u94 94),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u57 Z1248 57),(R u120 Z2710 120),(R (R (R Z5310 u60 60) u62 62) u126 126)⟩,⟨⟨(R u65 Z431 65),(R Z7458 u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u63 (R u32 Z1557 32) 63),Z3341,(R (R (R Z5805 u62 62) u114 114) u126 126)⟩,⟨⟨Z660,(R (R Z7755 u94 94) u104 104),Z660,Z660⟩,(R u4 Z1836 4),Z3756,(R (R Z6842 u94 94) u104 104)⟩,⟨Z882,Z2273,(R Z4854 u78 78),Z7041⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7284 u111 111),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1349,(R u57 Z2921 57),(R (R (R Z5452 u62 62) u102 102) u126 126)⟩,⟨⟨Z526,(R (R Z7528 u94 94) u111 111),Z526,Z526⟩,(R Z1600 u96 96),Z3458,Z6731⟩,⟨⟨Z706,(R Z7819 u104 104),Z706,Z706⟩,(R Z1945 u54 54),Z3835,Z6886⟩,⟨Z968,(R (R (R Z2342 u101 101) u111 111) u125 125),(R (R Z4946 u90 90) u114 114),Z7078⟩⟩,⟨⟨⟨Z303,(R (R Z7359 u94 94) u111 111),Z303,Z303⟩,(R u32 Z1395 32),(R (R (R (R Z2998 u90 90) u106 106) u114 114) u126 126),(R (R (R Z5570 u48 48) u62 62) u126 126)⟩,⟨⟨(R u68 Z577 68),(R (R Z7649 u94 94) u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u32 Z1627 32),Z3589,Z6759⟩,⟨Z722,(R u57 Z2086 57),(R (R (R Z4042 u62 62) u78 78) u126 126),Z6923⟩,⟨(R u68 Z1013 68),(R u63 Z2417 63),(R (R Z5049 u62 62) u126 126),Z7124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7178 u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1178 u85 85) u119 119),Z2647,(R Z5219 u60 60)⟩,⟨⟨(R u68 Z371 68),(R Z7434 u94 94),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1502 32),(R Z3100 u128 128),(R Z5725 u48 48)⟩,⟨⟨(R Z646 u78 78),(R Z7734 u94 94),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1803,Z3713,(R Z6808 u94 94)⟩,⟨(R u32 Z761 32),Z2223,(R (R (R Z4752 u78 78) u86 86) u90 90),(R (R Z6998 u94 94) u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7238 u94 94),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1279 121),(R u53 Z2732 53),(R (R Z5370 u60 60) u90 90)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z7475 u104 104),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u63 (R u32 Z1562 32) 63),Z3357,(R (R Z5830 u62 62) u126 126)⟩,⟨⟨Z664,(R (R Z7763 u94 94) u111 111),Z664,Z664⟩,(R u68 Z1853 68),Z3780,(R Z6846 u94 94)⟩,⟨Z917,Z2285,(R (R (R Z4881 u62 62) u78 78) u126 126),Z7049⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7303,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1368,(R u57 Z2928 57),(R (R (R Z5471 u62 62) u106 106) u126 126)⟩,⟨⟨Z543,(R (R Z7591 u94 94) u104 104),Z543,Z543⟩,(R (R Z1604 u96 96) u127 127),Z3527,Z6737⟩,⟨⟨Z710,(R (R Z7834 u104 104) u111 111),Z710,Z710⟩,Z1984,Z3861,Z6897⟩,⟨(R u4 Z978 4),Z2348,(R Z5002 u106 106),(R Z7085 u94 94)⟩⟩,⟨⟨⟨Z328,(R Z7384 u104 104),Z328,Z328⟩,(R (R Z1442 u90 90) u96 96),(R u57 Z3013 57),(R Z5658 u102 102)⟩,⟨⟨(R u68 Z586 68),(R Z7670 u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u65 Z1700 65),Z3595,Z6768⟩,⟨Z729,(R u121 Z2123 121),(R (R (R Z4181 u62 62) u86 86) u126 126),Z6937⟩,⟨(R u53 Z1032 53),(R u63 Z2421 63),(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),(R (R Z7131 u94 94) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7139 u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1093,(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z5143 u86 86)⟩,⟨⟨(R u4 Z339 4),Z7398,(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1470 u61 61),(R u121 Z3029 121),(R (R Z5680 u48 48) u102 102)⟩,⟨⟨Z599,(R Z7688 u94 94),Z599,Z599⟩,(R (R (R Z1763 u102 102) u106 106) u114 114),Z3641,Z6782⟩,⟨Z737,Z2151,(R (R (R Z4505 u62 62) u102 102) u126 126),(R Z6961 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7191,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1205 u56 56),Z2666,Z5259⟩,⟨⟨(R u1 Z398 1),(R Z7445 u94 94),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1511 32),(R u64 (R u63 Z3221 63) 64),(R (R (R Z5766 u62 62) u106 106) u126 126)⟩,⟨⟨Z653,(R (R Z7742 u94 94) u104 104),Z653,Z653⟩,Z1816,Z3729,(R Z6829 u94 94)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2240 u111 111),(R (R (R Z4782 u62 62) u78 78) u126 126),Z7018⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7252 u94 94),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1302,(R u53 Z2819 53),(R (R (R Z5388 u62 62) u90 90) u126 126)⟩,⟨⟨Z512,(R Z7502 u94 94),Z512,Z512⟩,(R u63 Z1569 63),Z3422,Z6716⟩,⟨⟨Z669,(R Z7800 u111 111),Z669,Z669⟩,(R u53 Z1874 53),Z3799,(R Z6860 u111 111)⟩,⟨Z947,Z2295,(R Z4910 u86 86),Z7059⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R Z7343 u94 94),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1384,(R u121 Z2937 121),(R (R (R Z5497 u62 62) u114 114) u126 126)⟩,⟨⟨(R u4 Z554 4),(R (R Z7620 u104 104) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1617 32),Z3540,Z6744⟩,⟨Z715,(R (R (R (R Z2024 u101 101) u104 104) u111 111) u119 119),Z3881,Z6908⟩,⟨(R u68 Z999 68),(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5012 u106 106),Z7107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7159 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1135,Z2576,(R (R Z5158 u48 48) u86 86)⟩,⟨⟨(R u4 Z346 4),Z7411,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1485,Z3086,(R (R (R (R Z5705 u60 60) u62 62) u102 102) u126 126)⟩,⟨⟨Z637,(R Z7693 u94 94),Z637,Z637⟩,Z1779,Z3677,(R Z6787 u104 104)⟩,⟨Z745,Z2194,(R (R (R Z4582 u62 62) u106 106) u126 126),(R Z6982 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7199 u111 111),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1235,Z2700,(R (R Z5283 u62 62) u126 126)⟩,⟨⟨(R u65 Z427 65),(R Z7451 u94 94),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1553,Z3333,(R Z5789 u48 48)⟩,⟨⟨Z657,(R Z7749 u94 94),Z657,Z657⟩,(R u4 Z1831 4),Z3738,(R Z6836 u111 111)⟩,⟨(R u65 Z840 65),(R Z2266 u60 60),(R (R (R Z4824 u62 62) u78 78) u126 126),(R Z7031 u111 111)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7262 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1341,(R u120 (R u118 Z2898 118) 120),(R (R (R (R Z5415 u60 60) u62 62) u90 90) u126 126)⟩,⟨⟨Z518,Z7513,Z518,Z518⟩,Z1591,Z3451,(R Z6725 u104 104)⟩,⟨⟨Z675,(R Z7809 u111 111),Z675,Z675⟩,Z1937,Z3823,(R Z6875 u111 111)⟩,⟨Z964,(R Z2320 u61 61),Z4923,Z7071⟩⟩,⟨⟨⟨Z295,(R (R Z7356 u94 94) u104 104),Z295,Z295⟩,Z1392,(R u57 Z2954 57),(R (R (R Z5549 u62 62) u106 106) u126 126)⟩,⟨⟨(R u4 Z561 4),(R (R Z7646 u94 94) u104 104),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u64 (R u32 Z1624 32) 64),Z3566,Z6753⟩,⟨Z719,(R Z2052 u48 48),Z3885,Z6917⟩,⟨(R u68 Z1008 68),Z2412,(R (R Z5034 u62 62) u126 126),(R Z7118 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7167 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2634,(R (R (R (R Z5181 u62 62) u86 86) u114 114) u126 126)⟩,⟨⟨(R u68 Z361 68),Z7423,(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R (R Z1498 u85 85) u94 94) u125 125),Z3094,(R Z5718 u48 48)⟩,⟨⟨Z641,(R Z7709 u111 111),Z641,Z641⟩,Z1796,Z3696,(R Z6796 u94 94)⟩,⟨(R Z756 u111 111),Z2210,(R (R (R Z4724 u60 60) u62 62) u126 126),(R (R Z6995 u94 94) u104 104)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7230,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 Z1274 121),(R Z2716 u114 114),(R (R (R Z5325 u62 62) u90 90) u126 126)⟩,⟨⟨Z459,(R Z7462 u104 104),Z459,Z459⟩,(R u32 Z1559 32),Z3351,(R (R Z5809 u62 62) u126 126)⟩,⟨⟨Z661,(R (R Z7757 u94 94) u104 104),Z661,Z661⟩,(R u4 Z1837 4),Z3763,(R Z6843 u94 94)⟩,⟨(R (R Z913 u86 86) u114 114),Z2274,(R (R (R Z4857 u62 62) u78 78) u126 126),Z7042⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7287 u111 111),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1358,(R u57 Z2922 57),(R Z5461 u60 60)⟩,⟨⟨Z538,(R Z7568 u94 94),Z538,Z538⟩,(R (R Z1601 u96 96) u127 127),Z3465,Z6732⟩,⟨⟨Z707,(R (R Z7820 u104 104) u111 111),Z707,Z707⟩,(R Z1949 u54 54),Z3837,Z6890⟩,⟨Z970,(R (R Z2344 u111 111) u125 125),(R (R (R Z4950 u62 62) u90 90) u126 126),(R Z7079 u111 111)⟩⟩,⟨⟨⟨Z316,Z7366,Z316,Z316⟩,Z1429,(R u63 (R u57 Z3010 57) 63),(R (R (R Z5575 u62 62) u114 114) u126 126)⟩,⟨⟨(R u68 Z580 68),Z7656,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u1 Z1663 1),Z3591,Z6760⟩,⟨Z723,(R u57 Z2089 57),(R (R (R Z4043 u62 62) u78 78) u126 126),Z6928⟩,⟨(R u68 Z1015 68),(R u63 Z2418 63),(R (R (R Z5054 u60 60) u62 62) u126 126),(R Z7125 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7179,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1179 u85 85) u119 119),Z2649,(R (R Z5220 u62 62) u126 126)⟩,⟨⟨(R u68 Z372 68),Z7435,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1503 32),(R Z3101 u128 128),(R (R Z5730 u62 62) u126 126)⟩,⟨⟨(R Z647 u78 78),(R (R Z7735 u94 94) u104 104),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1808,Z3719,Z6813⟩,⟨Z791,Z2224,(R (R Z4754 u78 78) u86 86),(R Z7006 u111 111)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7245 u111 111),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u121 Z1280 121),(R u53 Z2735 53),(R (R (R Z5371 u62 62) u90 90) u126 126)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z7476 u104 104) u111 111),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u63 (R u32 Z1563 32) 63),Z3380,(R (R (R Z5835 u60 60) u62 62) u126 126)⟩,⟨⟨Z665,(R Z7779 u111 111),Z665,Z665⟩,(R u68 Z1854 68),Z3782,(R Z6850 u104 104)⟩,⟨Z924,Z2287,(R (R (R (R Z4887 u48 48) u62 62) u78 78) u126 126),(R Z7050 u111 111)⟩⟩,⟨⟨⟨Z228,(R Z7304 u111 111),Z228,Z228⟩,Z1369,(R (R u57 Z2929 57) u61 61),(R (R Z5479 u62 62) u126 126)⟩,⟨⟨Z544,(R Z7592 u94 94),Z544,Z544⟩,(R u32 Z1611 32),Z3528,(R Z6738 u94 94)⟩,⟨⟨Z711,(R Z7835 u104 104),Z711,Z711⟩,Z1986,Z3866,(R Z6898 u111 111)⟩,⟨(R u4 Z982 4),Z2353,Z5003,Z7086⟩⟩,⟨⟨⟨Z329,(R (R Z7385 u104 104) u111 111),Z329,Z329⟩,(R (R Z1443 u90 90) u96 96),(R u57 Z3014 57),(R (R (R Z5661 u62 62) u102 102) u126 126)⟩,⟨⟨(R u68 Z587 68),(R Z7673 u104 104),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1706 u101 101) u113 113),Z3596,(R Z6769 u94 94)⟩,⟨Z732,(R u121 Z2125 121),(R (R (R Z4182 u62 62) u86 86) u126 126),(R Z6940 u104 104)⟩,⟨(R u53 Z1038 53),Z2493,(R (R (R Z5100 u62 62) u86 86) u126 126),(R Z7132 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7141,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1100 u54 54),(R (R Z2506 u104 104) u128 128),(R (R (R Z5146 u62 62) u86 86) u126 126)⟩,⟨⟨(R u4 Z340 4),Z7399,(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1471 u61 61),(R u121 Z3039 121),(R (R (R Z5685 u62 62) u102 102) u126 126)⟩,⟨⟨Z602,(R Z7689 u94 94),Z602,Z602⟩,(R (R (R Z1764 u102 102) u106 106) u114 114),Z3647,(R Z6783 u94 94)⟩,⟨Z739,Z2157,(R (R (R Z4506 u62 62) u102 102) u126 126),(R Z6968 u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7192 u94 94),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u120 Z1215 120),(R (R Z2691 u56 56) u60 60),Z5263⟩,⟨⟨(R u65 Z415 65),(R (R Z7447 u94 94) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1512 32),(R u63 (R Z3237 u61 61) 63),(R (R (R (R Z5772 u48 48) u62 62) u106 106) u126 126)⟩,⟨⟨Z654,(R Z7744 u94 94),Z654,Z654⟩,Z1818,Z3733,(R Z6833 u104 104)⟩,⟨(R Z809 u96 96),(R Z2241 u111 111),(R (R Z4785 u78 78) u90 90),(R Z7019 u111 111)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7253 u94 94),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1305,(R u63 (R u53 Z2820 53) 63),(R (R Z5394 u60 60) u90 90)⟩,⟨⟨Z514,Z7507,Z514,Z514⟩,(R u63 Z1571 63),Z3424,Z6719⟩,⟨⟨Z670,(R Z7803 u104 104),Z670,Z670⟩,(R u53 Z1879 53),Z3803,(R Z6870 u104 104)⟩,⟨Z952,(R Z2316 u61 61),(R Z4912 u86 86),Z7064⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z7349,(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,Z1388,(R u121 Z2938 121),(R (R (R Z5506 u60 60) u62 62) u126 126)⟩,⟨⟨(R u4 Z555 4),(R Z7633 u94 94),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u64 (R u32 Z1619 32) 64),Z3547,(R Z6745 u111 111)⟩,⟨Z716,(R (R (R (R Z2027 u101 101) u104 104) u111 111) u119 119),Z3882,Z6910⟩,⟨(R u68 Z1002 68),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z5019 u62 62) u106 106) u126 126),(R Z7108 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7160 u104 104) u111 111),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1151,(R Z2581 u54 54),(R (R (R Z5163 u62 62) u86 86) u126 126)⟩,⟨⟨(R u4 Z347 4),Z7412,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R (R Z1495 u85 85) u94 94) u125 125),Z3087,(R Z5708 u106 106)⟩,⟨⟨Z638,(R (R Z7694 u94 94) u111 111),Z638,Z638⟩,Z1782,Z3683,Z6789⟩,⟨(R Z753 u111 111),Z2196,(R (R (R Z4668 u48 48) u62 62) u126 126),(R Z6989 u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7205 u94 94),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1239 57),Z2701,(R (R Z5290 u62 62) u126 126)⟩,⟨⟨(R u65 Z428 65),Z7453,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 Z1554 32),Z3337,(R (R Z5794 u62 62) u126 126)⟩,⟨⟨Z658,(R Z7750 u94 94),Z658,Z658⟩,(R u4 Z1833 4),Z3739,(R Z6839 u94 94)⟩,⟨(R u65 Z851 65),(R (R Z2267 u48 48) u60 60),(R (R (R (R Z4847 u62 62) u78 78) u102 102) u126 126),Z7038⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7275 u111 111),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1346,(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),(R Z5428 u60 60)⟩,⟨⟨Z523,(R Z7522 u94 94),Z523,Z523⟩,Z1593,Z3452,Z6727⟩,⟨⟨Z676,Z7810,Z676,Z676⟩,Z1939,Z3830,(R Z6878 u111 111)⟩,⟨Z966,(R Z2321 u61 61),Z4926,(R Z7072 u94 94)⟩⟩,⟨⟨⟨Z301,(R Z7357 u94 94),Z301,Z301⟩,Z1393,(R u57 Z2955 57),(R (R Z5557 u62 62) u126 126)⟩,⟨⟨(R u4 Z563 4),(R Z7647 u94 94),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u64 (R u32 Z1625 32) 64),Z3570,(R Z6754 u94 94)⟩,⟨Z720,(R (R Z2055 u48 48) u56 56),Z3886,Z6921⟩,⟨(R u68 Z1010 68),(R u63 Z2413 63),(R (R (R Z5040 u48 48) u62 62) u126 126),Z7119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7173,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,Z2635,(R (R (R (R Z5190 u60 60) u62 62) u86 86) u126 126)⟩,⟨⟨(R u68 Z365 68),(R Z7424 u94 94),(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1499 u85 85) u125 125),Z3098,Z5720⟩,⟨⟨Z644,(R Z7719 u104 104),Z644,Z644⟩,Z1797,Z3708,Z6801⟩,⟨(R Z757 u111 111),Z2217,(R (R Z4733 u78 78) u86 86),(R Z6996 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7232 u104 104),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 Z1276 121),(R u53 Z2728 53),(R (R (R Z5338 u62 62) u90 90) u126 126)⟩,⟨⟨Z461,Z7464,Z461,Z461⟩,(R u63 (R u32 Z1560 32) 63),Z3353,(R (R (R Z5814 u60 60) u62 62) u126 126)⟩,⟨⟨Z662,(R Z7759 u94 94),Z662,Z662⟩,(R u4 Z1838 4),Z3775,(R Z6844 u94 94)⟩,⟨(R (R Z914 u90 90) u114 114),Z2275,(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R Z7043 u94 94)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7297 u94 94),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1363,(R u57 Z2926 57),(R (R Z5462 u62 62) u126 126)⟩,⟨⟨Z540,(R Z7578 u94 94),Z540,Z540⟩,(R (R Z1602 u96 96) u127 127),Z3501,Z6733⟩,⟨⟨Z708,(R Z7824 u111 111),Z708,Z708⟩,Z1977,Z3841,(R Z6891 u94 94)⟩,⟨(R u4 Z973 4),(R (R (R Z2345 u101 101) u111 111) u125 125),(R Z4991 u102 102),Z7080⟩⟩,⟨⟨⟨Z322,(R Z7367 u111 111),Z322,Z322⟩,Z1430,(R u63 (R u57 Z3011 57) 63),(R (R Z5579 u62 62) u126 126)⟩,⟨⟨(R u68 Z581 68),Z7662,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u65 Z1689 65),Z3593,(R Z6761 u111 111)⟩,⟨Z724,(R u57 Z2095 57),(R (R (R Z4044 u62 62) u78 78) u126 126),(R Z6929 u111 111)⟩,⟨(R u68 Z1016 68),Z2419,(R (R Z5074 u86 86) u90 90),(R Z7128 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7184,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1181 u85 85) u119 119),(R (R Z2660 u113 113) u119 119),(R Z5232 u60 60)⟩,⟨⟨(R u68 Z377 68),Z7440,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1505,(R Z3103 u128 128),(R (R (R Z5741 u62 62) u114 114) u126 126)⟩,⟨⟨(R Z648 u78 78),(R Z7736 u94 94),(R Z648 u78 78),(R Z648 u78 78)⟩,Z1813,Z3725,(R Z6819 u94 94)⟩,⟨Z793,(R Z2236 u111 111),(R (R (R Z4756 u78 78) u86 86) u102 102),Z7009⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7248 u94 94),(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1282 u90 90),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R Z5373 u90 90) u106 106)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z7483 u111 111),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1564,Z3385,(R (R (R (R Z5841 u48 48) u62 62) u114 114) u126 126)⟩,⟨⟨Z666,(R (R Z7784 u104 104) u111 111),Z666,Z666⟩,(R u68 Z1859 68),Z3784,Z6851⟩,⟨Z930,(R Z2290 u106 106),(R (R (R (R Z4892 u62 62) u78 78) u114 114) u126 126),Z7053⟩⟩,⟨⟨⟨Z243,(R Z7322 u94 94),Z243,Z243⟩,Z1372,(R u121 Z2930 121),(R Z5485 u60 60)⟩,⟨⟨Z546,(R Z7593 u94 94),Z546,Z546⟩,(R u64 (R u32 Z1613 32) 64),Z3530,Z6739⟩,⟨⟨Z712,(R (R Z7837 u104 104) u111 111),Z712,Z712⟩,Z1995,Z3868,Z6901⟩,⟨(R u4 Z986 4),Z2355,Z5004,Z7096⟩⟩,⟨⟨⟨Z330,Z7388,Z330,Z330⟩,(R Z1445 u96 96),(R u57 Z3015 57),(R (R (R (R Z5670 u62 62) u102 102) u106 106) u126 126)⟩,⟨⟨(R u68 Z589 68),(R (R Z7675 u104 104) u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1729,Z3613,Z6770⟩,⟨Z733,(R u121 Z2126 121),(R (R (R Z4183 u62 62) u86 86) u126 126),Z6942⟩,⟨Z1087,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z5113 u62 62) u86 86) u126 126),(R Z7133 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7142 u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1101 u54 54),(R u57 (R u53 Z2512 53) 57),(R (R Z5148 u86 86) u106 106)⟩,⟨⟨(R u4 Z341 4),Z7400,(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1472 u61 61),(R u121 Z3040 121),(R (R (R (R Z5691 u48 48) u62 62) u102 102) u126 126)⟩,⟨⟨Z603,(R (R Z7691 u94 94) u104 104),Z603,Z603⟩,Z1765,Z3674,Z6784⟩,⟨Z742,Z2161,(R (R Z4548 u62 62) u126 126),(R Z6972 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7193,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u120 Z1218 120),(R u120 Z2697 120),(R (R Z5266 u62 62) u126 126)⟩,⟨⟨(R u65 Z418 65),(R Z7449 u94 94),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1514 32),Z3317,(R (R (R Z5781 u62 62) u106 106) u126 126)⟩,⟨⟨Z655,(R (R Z7745 u94 94) u111 111),Z655,Z655⟩,(R u4 Z1825 4),Z3735,Z6834⟩,⟨(R (R Z810 u78 78) u96 96),Z2242,(R (R (R (R Z4797 u62 62) u78 78) u90 90) u126 126),(R Z7023 u104 104)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7254 u94 94) u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1310,(R u63 (R u53 Z2821 53) 63),(R (R (R Z5395 u62 62) u90 90) u126 126)⟩,⟨⟨Z515,(R Z7509 u111 111),Z515,Z515⟩,(R u63 Z1573 63),Z3425,Z6720⟩,⟨⟨Z671,(R (R Z7805 u104 104) u111 111),Z671,Z671⟩,(R u53 Z1885 53),Z3806,(R (R Z6871 u104 104) u111 111)⟩,⟨Z958,(R Z2318 u61 61),(R (R (R Z4919 u62 62) u86 86) u126 126),(R Z7065 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z7350 u111 111),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,Z1390,(R u121 Z2944 121),(R (R (R Z5530 u62 62) u102 102) u126 126)⟩,⟨⟨(R u4 Z557 4),(R Z7640 u111 111),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u64 (R u32 Z1621 32) 64),Z3550,Z6746⟩,⟨Z717,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3883,Z6913⟩,⟨(R u68 Z1004 68),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),Z5021,(R Z7112 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7163,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1153,(R Z2582 u54 54),(R (R Z5165 u48 48) u86 86)⟩,⟨⟨(R u4 Z352 4),(R Z7413 u94 94),(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R Z1496 u94 94) u125 125),Z3092,(R (R (R Z5715 u62 62) u106 106) u126 126)⟩,⟨⟨Z639,Z7701,Z639,Z639⟩,Z1787,Z3684,(R Z6790 u111 111)⟩,⟨(R Z754 u111 111),Z2198,(R (R (R Z4685 u62 62) u114 114) u126 126),(R Z6992 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7217 u94 94),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1242 57),(R u120 Z2709 120),(R (R Z5305 u62 62) u126 126)⟩,⟨⟨(R u65 Z430 65),(R Z7455 u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u32 Z1555 32),Z3339,(R (R (R Z5800 u48 48) u62 62) u126 126)⟩,⟨⟨Z659,(R (R Z7751 u94 94) u111 111),Z659,Z659⟩,(R u4 Z1834 4),Z3741,(R Z6840 u94 94)⟩,⟨(R (R Z859 u85 85) u113 113),(R (R Z2268 u48 48) u60 60),(R Z4850 u78 78),Z7040⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7280 u104 104) u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1347,(R u57 Z2920 57),(R (R Z5429 u62 62) u126 126)⟩,⟨⟨Z525,(R Z7526 u94 94),Z525,Z525⟩,Z1596,Z3456,(R Z6728 u111 111)⟩,⟨⟨Z705,(R Z7812 u111 111),Z705,Z705⟩,Z1942,Z3833,Z6885⟩,⟨Z967,Z2328,(R (R Z4935 u62 62) u126 126),Z7073⟩⟩,⟨⟨⟨Z302,(R Z7358 u94 94),Z302,Z302⟩,Z1394,(R u57 Z2956 57),(R (R Z5564 u62 62) u126 126)⟩,⟨⟨(R u4 Z566 4),(R Z7648 u94 94),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u64 (R u32 Z1626 32) 64),Z3575,Z6755⟩,⟨Z721,(R (R Z2056 u48 48) u56 56),(R (R (R Z4041 u62 62) u78 78) u126 126),(R Z6922 u94 94)⟩,⟨(R u68 Z1012 68),(R u63 Z2415 63),(R (R (R Z5045 u62 62) u114 114) u126 126),(R Z7122 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7177,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1172,Z2639,(R (R (R Z5206 u62 62) u90 90) u126 126)⟩,⟨⟨(R u68 Z366 68),(R Z7431 u111 111),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1501 32),(R Z3099 u128 128),(R (R Z5723 u62 62) u126 126)⟩,⟨⟨Z645,(R Z7733 u94 94),Z645,Z645⟩,Z1802,Z3710,(R Z6803 u111 111)⟩,⟨Z758,Z2219,(R (R (R Z4749 u62 62) u78 78) u126 126),(R Z6997 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7235 u111 111),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1277 121),(R u53 Z2729 53),(R (R (R (R Z5361 u62 62) u90 90) u102 102) u126 126)⟩,⟨⟨Z462,(R Z7471 u111 111),Z462,Z462⟩,(R u32 Z1561 32),Z3355,(R (R (R Z5821 u48 48) u62 62) u126 126)⟩,⟨⟨Z663,(R (R Z7760 u94 94) u111 111),Z663,Z663⟩,(R u68 Z1848 68),Z3778,(R (R Z6845 u94 94) u111 111)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2276,(R (R (R Z4874 u62 62) u78 78) u126 126),Z7044⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7298,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1364,(R u57 Z2927 57),(R (R Z5470 u60 60) u106 106)⟩,⟨⟨Z541,(R Z7588 u94 94),Z541,Z541⟩,(R (R Z1603 u96 96) u127 127),Z3503,Z6736⟩,⟨⟨Z709,(R Z7827 u111 111),Z709,Z709⟩,Z1982,Z3854,Z6894⟩,⟨(R u4 Z976 4),(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R (R Z5000 u62 62) u102 102) u126 126),Z7083⟩⟩,⟨⟨⟨Z327,(R Z7374 u111 111),Z327,Z327⟩,(R (R Z1441 u90 90) u96 96),(R u63 (R u57 Z3012 57) 63),(R (R (R Z5584 u60 60) u62 62) u126 126)⟩,⟨⟨(R u68 Z583 68),(R Z7664 u111 111),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u65 Z1694 65),Z3594,Z6764⟩,⟨Z725,(R u121 Z2121 121),(R (R Z4116 u62 62) u126 126),(R Z6936 u94 94)⟩,⟨(R u53 Z1027 53),(R u63 Z2420 63),(R (R Z5079 u86 86) u90 90),(R Z7129 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7185 u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1182,(R (R Z2661 u113 113) u119 119),(R (R Z5233 u62 62) u126 126)⟩,⟨⟨(R Z384 u104 104),(R Z7441 u111 111),(R Z384 u104 104),(R Z384 u104 104)⟩,Z1506,(R Z3104 u128 128),(R (R (R Z5750 u60 60) u62 62) u126 126)⟩,⟨⟨(R Z649 u78 78),(R Z7737 u94 94),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1814,Z3726,Z6824⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2237 u111 111),(R (R Z4757 u78 78) u86 86),(R Z7010 u104 104)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7250 u94 94),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1299,(R u63 (R u53 Z2817 53) 63),(R (R (R Z5379 u60 60) u90 90) u106 106)⟩,⟨⟨Z500,(R Z7491 u94 94),Z500,Z500⟩,(R u63 Z1566 63),Z3386,(R (R (R (R Z5850 u48 48) u60 60) u62 62) u126 126)⟩,⟨⟨Z667,(R Z7791 u111 111),Z667,Z667⟩,(R u68 Z1860 68),Z3787,Z6852⟩,⟨Z935,(R Z2292 u106 106),(R (R (R Z4896 u62 62) u78 78) u126 126),Z7057⟩⟩,⟨⟨⟨Z248,(R Z7333 u94 94),Z248,Z248⟩,Z1373,(R u121 Z2933 121),(R (R Z5486 u62 62) u126 126)⟩,⟨⟨(R u4 Z548 4),(R (R Z7594 u94 94) u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u64 (R u32 Z1615 32) 64),Z3534,(R Z6742 u104 104)⟩,⟨Z713,Z1998,Z3875,Z6902⟩,⟨(R u4 Z987 4),Z2357,(R Z5006 u114 114),(R Z7097 u94 94)⟩⟩,⟨⟨⟨Z334,(R Z7389 u111 111),Z334,Z334⟩,(R (R Z1446 u90 90) u96 96),(R u121 Z3027 121),(R (R Z5673 u48 48) u102 102)⟩,⟨⟨(R u68 Z590 68),(R Z7679 u111 111),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1734,Z3619,Z6775⟩,⟨Z734,(R u121 Z2128 121),(R (R (R Z4305 u62 62) u90 90) u126 126),(R Z6943 u111 111)⟩,⟨Z1088,(R (R Z2503 u111 111) u128 128),(R (R (R (R Z5136 u62 62) u86 86) u102 102) u126 126),(R (R Z7134 u94 94) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13873 ok13873)
