import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2056411) (lf 127555160834096) (lf 90117)) (node (lf 6641602578041397330052) (lf 113260301967438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1022395190134030348) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646761) (lf 3277089) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 1080966174076698682) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 1135026963469008986) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 16845668388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3293529) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 1135026961187028997) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573321) (lf 9371972909123995729972) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 103363488743436) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 8926167047) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 123156980039726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 114359142055956) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 770110) (lf 1204363)) (node (lf 15503581351) (lf 918828890909671468) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 136354475212896) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 15234875406) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3309875) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 963883578881130574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 9298077842039919706156) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 1022435875017654328) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1144039658738401380) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 8486529196882861523002) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734831) (lf 87970459942926) (lf 17114734831) (lf 17114734831))) (node (node (lf 981886983952621714) (lf 12482723845) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399027) (lf 131953475846196) (lf 34638710399027) (lf 34638710399027)) (node (lf 136904298930377) (lf 1117024657037197396) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 96767358402586) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 122887) (lf 3260681) (lf 14496284760) (lf 122887)) (node (lf 15637749927) (lf 95666437783598) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 139654620758136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705543946405) (lf 1022431474689376278) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961593089371192508422) (lf 3309887) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 123154228576340) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364581849158054887438) (lf 9372080991117006307372) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958125) (lf 16845930564) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3375473) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996995749) (lf 1294420) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 8855419052257054507084) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 1044913185855356942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 158336117121048) (lf 14362001415) (lf 158336117121048) (lf 158336117121048)) (node (lf 1126002723126591642) (lf 113263388508236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 137453652033690) (lf 9298239994716249522262) (lf 137453652033690) (lf 137453652033690)) (node (lf 2040055) (lf 96768029491236) (lf 2040055) (lf 2040055)))) (node (node (node (lf 598057) (lf 3277077) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 981883683739484212) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 113260301549646) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022435873407041568) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140973581) (lf 3457359) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688721) (lf 981902375437156438) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 918833285667848244) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 1859678) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3473785) (lf 5972893719) (lf 5972893719)) (node (lf 16577405079) (lf 117659287601196) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215052822) (lf 8043744299713359953998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (node (lf 12685090993) (lf 126457662455886) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034775) (lf 9298194964217533874272) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641238713) (lf 792724800190939174) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548875) (lf 139104664527037) (lf 114361557975096) (lf 548875)) (node (lf 8412526040113757855876) (lf 117658348478550) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042021443) (lf 138552827412566) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510223393) (lf 1022407284762116108) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812045835) (lf 3260709) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059301) (lf 112159112200268) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448843) (lf 1035953269224816740) (lf 5436448843) (lf 5436448843)) (node (lf 132506789404841) (lf 124805710331942) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1144034161046044762) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595473) (lf 9372080995515052818484) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999))) (node (node (lf 1270064574753816586) (lf 1294469) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1515689) (lf 136351119769646) (lf 1515689) (lf 1515689)) (node (lf 66526426882073) (lf 1135026961187029076) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 17114808566) (lf 936856480941473860) (lf 1597587)) (node (lf 3288670247) (lf 981879285692973100) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3522869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1026933973664432206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 8043744281021662281772) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909421) (lf 1022431477239513148) (lf 909421) (lf 909421))) (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 1135039056419192944) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107603027) (lf 963882476215369804) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 7674593210272011567118) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521357615247) (lf 13690830853) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576115755) (lf 112162668904506) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454570648) (lf 1144052852273938516) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16443547829) (lf 891797394923503642) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3195149) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 1026916381478387758) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 927837191353778222) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 16845553686) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113810124972175) (lf 3227973) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 125353386082388) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 963865983540953134) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941675) (lf 15235334214) (lf 1941675) (lf 1941675))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 15302115428) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704818709) (lf 9298167931624653324364) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 108861181181966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805829785) (lf 15033171973) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860077) (lf 123158993305676) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305365) (lf 8486529214475047567450) (lf 6510305365) (lf 6510305365)) (node (lf 16577781975) (lf 846766894060372004) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253511) (lf 3211543) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 1080962875541815348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 1135020366399242318) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3244369) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 1026938371845161046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 1116991671688134708) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 6493893502061884063756) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825475609) (lf 3391869) (lf 3825475609) (lf 3825475609)) (node (lf 135252279705766) (lf 126455380754476) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804250415303) (lf 9371909873022863589454) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 96766955749396) (lf 2023669) (lf 2023669))) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366442483872) (lf 139651802185806) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825498701911) (lf 9371981942711529554020) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 11140579366) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1138821) (lf 139105000063164) (lf 108864268189756) (lf 1138821)) (node (lf 10847144907794660253702) (lf 138549069389948) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 126458467762266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709555343520) (lf 1022425976460066828) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 9597722763) (lf 3309863) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1026932874152804428) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 1135033560538775654) (lf 5167996941) (lf 5167996941)) (node (lf 132506789388489) (lf 124805710594086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (node (lf 11289668610479358230546) (lf 1035953267547095140) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556881) (lf 981886979388637242) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991))) (node (node (lf 120407194820755) (lf 11543814188) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 112162266251316) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 1135030259721961556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131061) (lf 103364159832086) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 106501) (lf 3195139) (lf 118760409858116) (lf 106501)) (node (lf 3825541157) (lf 1080958477495304236) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 131956831289446) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 1044959918052671508) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918813498284261508) (lf 3277113) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349391) (lf 1080977169327194190) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027648652) (lf 9371927868729675431980) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 892971) (lf 12617277500) (lf 892971) (lf 892971))) (node (node (lf 10182981059645284720644) (lf 3457383) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 1144052852743716988) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1080976068271833164) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 6936768483318561112078) (lf 16040714415) (lf 16040714415))) (node (node (lf 720663361889681550) (lf 13825515598) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94905178124558541550600218) (lf 119859250413626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 9298140915524447191126) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 101165807632416) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139271) (lf 3162383) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 1135002772535476270) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1135002774213197870) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 1022425977399590938) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113811198697611) (lf 3162439) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 131950455947348) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405532684431) (lf 8043744282121173909550) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958059) (lf 15235416144) (lf 1958059) (lf 1958059))) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 16912728188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 9150621000632472748108) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 127552879132686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15100813457) (lf 15301640197) (lf 15100813457) (lf 15100813457)) (node (lf 16980091067) (lf 136353133035596) (lf 16980091067) (lf 16980091067)) (node (lf 8389353557) (lf 9298194960918998990938) (lf 8389353557) (lf 8389353557)) (node (lf 66527500640313) (lf 7969876235535350530084) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253509) (lf 3326231) (lf 1253509) (lf 1253509)) (node (lf 24741897609229) (lf 1144013270325116980) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 123155906297940) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 1022424878559035428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3490133) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 1135024762768031830) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192781) (lf 9371909858729212428340) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 81373255860236) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780631) (lf 3539325) (lf 10805780631) (lf 10805780631)) (node (lf 135251876954262) (lf 139649520484396) (lf 135251876954262) (lf 135251876954262)) (node (lf 135804116066455) (lf 9371954909019137376334) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 846758100114833428) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414891845003001860) (lf 17046683653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12349472928) (lf 15301640276) (lf 12349472928) (lf 12349472928)) (node (lf 69825364451407) (lf 9372081021903331885156) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121530463204868280) (lf 8560136023695180660784) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1138823) (lf 69826438225983) (lf 12617236540) (lf 1138823)) (node (lf 15503532199) (lf 139648581034110) (lf 15503532199) (lf 15503532199)) (node (lf 918844288368394372) (lf 139652607492186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709555343520) (lf 9396051980) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10403045515) (lf 3522861) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 1135019265209892940) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 8412553061706957799468) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803273) (lf 15235153968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1117018059967332359) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966728) (lf 8265105217603160948794) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735119) (lf 6125012664882062114830) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930391) (lf 1135032458745249876) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852564565) (lf 10067099670) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1155205) (lf 3383707) (lf 13288325190) (lf 1155205)) (node (lf 7046897705) (lf 810743599364210734) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 136355548954736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 1022401787874983958) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 1144027563976278094) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 9371972904725949218860) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 118753900298302) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 3441003) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025196665124454420) (lf 12080889908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 981902380672499858) (lf 9298122895628379537484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992432) (lf 8560117990604973473806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87421510402190) (lf 688135) (lf 87421510402190) (lf 87421510402190)) (node (lf 1126003273486450858) (lf 131953878499386) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909905947) (lf 9371954913417183887446) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798679) (lf 10738188320) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204817) (lf 3326223) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 927840488210939956) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 927853684028194892) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1022418281220735008) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071952929991475342) (lf 138547391594580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071971074416656526) (lf 9298167915131978907694) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056363) (lf 15235481688) (lf 2056363) (lf 2056363))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 102266124582956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 963883575726997582) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 6789122476433113088020) (lf 958563) (lf 958563))) (node (node (lf 2885984291) (lf 15436128358) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 117661569302606) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389402701) (lf 8855464099248444571744) (lf 8389402701) (lf 8389402701)) (node (lf 113643491687329514818043960) (lf 118758262374436) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1384593) (lf 3277083) (lf 1384593) (lf 1384593)) (node (lf 59926672416781) (lf 963872583764852794) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698520779) (lf 1135024764445753430) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 124805576376356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456911) (lf 3178841) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849681) (lf 1026940570734198874) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 9371954894725486215220) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177933) (lf 7674584201973245181964) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393365) (lf 3441023) (lf 12416393365) (lf 12416393365)) (node (lf 1405154423310975000) (lf 113261375242286) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076770979996205891734) (lf 1008923970718318676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 125906229436579) (lf 94568604278828) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 16912449620) (lf 5033730115) (lf 5033730115)) (node (lf 6510338137) (lf 9372081023002843512934) (lf 6510338137) (lf 6510338137)) (node (lf 1007707) (lf 108863462883376) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 155653) (lf 2056379) (lf 846777889176649784) (lf 155653)) (node (lf 8412490009117514285188) (lf 10603888645) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 126458199326806) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1022398488668962828) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7379454317793767374980) (lf 3326241) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 1135009369605242938) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 1144034162723766362) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659625) (lf 1022413883576811558) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879587985) (lf 3342681) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 1135026961791287386) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 9371981916323250487348) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484301) (lf 9395748876) (lf 16980484301) (lf 16980484301))) (node (node (lf 7969822190145161576596) (lf 117656670355463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 125356003328046) (lf 1515701) (lf 1515701)) (node (lf 66526426882133) (lf 1026940568519524436) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 118757188632596) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 15570108478) (lf 1335435)) (node (lf 8486285992611741450374) (lf 927836090164428844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 16845488142) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 963883579015348302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 963864884029325356) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 1044959920468590648) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1080990363332509798) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 9372062984415078187066) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194319) (lf 8560027918612425900046) (lf 16175194319) (lf 16175194319))) (node (node (lf 981886983952621706) (lf 12483338298) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638710399019) (lf 136351522422836) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930329) (lf 1135039055815114836) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114357) (lf 101165404979226) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 188423) (lf 3293449) (lf 127557845188696) (lf 188423)) (node (lf 11879653541) (lf 963865986695086126) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 1022435872735952918) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961593105863934074886) (lf 3350935) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 123151745449991) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 7600896323561772761134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 1022435875957178438) (lf 1941731) (lf 1941731))) (node (node (lf 1252047977019793414) (lf 3408241) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916265447573) (lf 14362591318) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 9298140910026889052236) (lf 5973385285) (lf 5973385285)) (node (lf 132507191877809) (lf 9529966606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 158336117121040) (lf 14362402902) (lf 158336117121040) (lf 158336117121040)) (node (lf 1548349) (lf 13690896460) (lf 1548349) (lf 1548349)) (node (lf 137453651968154) (lf 8412724223781565628506) (lf 137453651968154) (lf 137453651968154)) (node (lf 17114783975) (lf 828752495550857252) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79791760605869320014184452) (lf 3293461) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1026919680013271092) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 963883580558852174) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1044959918857977888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731791) (lf 3490127) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 1008923973201428566) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 8265060178308352278580) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 2056286) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797333) (lf 3187075) (lf 2214797333) (lf 2214797333)) (node (lf 12013854871) (lf 119858310889516) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038389123694614) (lf 8265105228598277226574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811059) (lf 8560027921910960783380) (lf 811059) (lf 811059))) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (node (lf 12685090977) (lf 131955220676686) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034767) (lf 9372026976508780085344) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905641107641) (lf 96768163708966) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 286739) (lf 139105000128748) (lf 12348801080) (lf 286739)) (node (lf 1368103) (lf 119857371717722) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 139652339056726) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 1022408384273760268) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812062219) (lf 3162407) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 963882479369502796) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1117018062517633124) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 1022424878693253158) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1117015860944044039) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 918836584202731578) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064576834265106) (lf 1294343) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515673) (lf 138550143057966) (lf 1515673) (lf 1515673)) (node (lf 66526963769429) (lf 1026943867054456916) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 6789122477532624715798) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 17114808558) (lf 8560226106682844512324) (lf 1597603)) (node (lf 3825541159) (lf 1008900883457245228) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 3178809) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 1026933973798649934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 9298122878036193493036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 1022435875286089788) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 3359079) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 1144046255673950320) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 981896874993287244) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 747675609777618958) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521357582479) (lf 13691297868) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115739) (lf 113262180548666) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962432152) (lf 8265123247394833252438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1135043461982748852) (lf 10335535130) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1035923580733145134) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 95668115505198) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113811198713999) (lf 3260741) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 126452763508820) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 981880382318870574) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958115) (lf 16845946950) (lf 1958115) (lf 1958115))) (node (node (lf 118208171548823) (lf 3506545) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 15436333158) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 9298185946023162839116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587536) (lf 114358739402766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805829777) (lf 15033475168) (lf 10805829777) (lf 10805829777)) (node (lf 68723570810925) (lf 125358016593996) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305357) (lf 9298185953719744233562) (lf 6510305357) (lf 6510305357)) (node (lf 2023655) (lf 103365099356196) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384583) (lf 3227927) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 1116991672560844852) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1144027565653999694) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3260753) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 1035945570965700694) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434513) (lf 1135006070466052148) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693645) (lf 78074720927756) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 3416479) (lf 5972959257) (lf 5972959257)) (node (lf 135252279705750) (lf 131952938975276) (lf 135252279705750) (lf 135252279705750)) (node (lf 119311441649815) (lf 8265123242996786741326) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 828743699457835028) (lf 2056437) (lf 2056437))) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617973936) (lf 14362001492) (lf 12617973936) (lf 12617973936)) (node (lf 69825498701903) (lf 9298240002412830916708) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521802424) (lf 118758396592166) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1204357) (lf 1139548161054703804) (lf 114361826410556) (lf 1204357)) (node (lf 11342766243) (lf 138549069316103) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943860034904068) (lf 131956025983066) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101264032) (lf 1022431474018287628) (lf 15101264032) (lf 15101264032))) (node (node (lf 10403029131) (lf 3375405) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1035940073407561804) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448837) (lf 1135039058096914544) (lf 5436448837) (lf 5436448837)) (node (lf 132506789388457) (lf 1044959919260631078) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422740499) (lf 3342685) (lf 3422740499) (lf 3422740499)) (node (lf 1482931) (lf 1035953267681312868) (lf 1482931) (lf 1482931)) (node (lf 132505178579089) (lf 1080966172667183162) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735143) (lf 8559955861018387841038) (lf 8523735143) (lf 8523735143))) (node (node (lf 102815008776331) (lf 11543830572) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622745) (lf 113261777895476) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584074776) (lf 1144037459110920276) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 10066837526) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 172037) (lf 3260675) (lf 13154107460) (lf 172037)) (node (lf 7046766629) (lf 1116987274514333740) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 136354877866086) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 9932922900) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7527046280383705464964) (lf 3309881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1117005966212005966) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 909411) (lf 15235252284) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3309929) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1144052852877934716) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1135019264605585484) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 792711606051405838) (lf 1974385) (lf 1974385))) (node (node (lf 87971601793174) (lf 13825531982) (lf 87971601793174) (lf 87971601793174)) (node (lf 94905178115550791936065562) (lf 123157785346106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087627) (lf 9371927891819419615318) (lf 6376087627) (lf 6376087627)) (node (lf 8121147479) (lf 103364830920736) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204807) (lf 3211535) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 1144009971790233646) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 98966650388532) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198828687) (lf 3211591) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 136348368306260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 9298122879135705120814) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859787) (lf 16846028880) (lf 1859787) (lf 1859787))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 17046945918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367650955440) (lf 5903633724897170210836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1008894837821472912) (lf 15301910628) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685058221) (lf 138552156323916) (lf 12685058221) (lf 12685058221)) (node (lf 8389353549) (lf 9298239996915272777818) (lf 8389353549) (lf 8389353549)) (node (lf 13872496543863466164312) (lf 107763145932836) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384581) (lf 3162395) (lf 1384581) (lf 1384581)) (node (lf 33538393350181) (lf 918836587491065914) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 138549069316180) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227529) (lf 882795695173042212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 1144031962022789206) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843418129) (lf 8265123228703135580212) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 6493974566855176880140) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393367) (lf 3359103) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 9298194954321929224270) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056439) (lf 8560136008302017871892) (lf 2056439) (lf 2056439))) (node (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (node (lf 103366442483872) (lf 15435874388) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364418639) (lf 9298240003512342544486) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056315) (lf 103365904662576) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 127555966140476) (lf 1204359)) (node (lf 11745419427) (lf 783720902088310828) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 125359358771296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 16845471756) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3457327) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 1144026464464650316) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 9371783753541599313964) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 16845766704) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 1135032459349426276) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 9298122885732774887482) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735087) (lf 6493947546356924235790) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073868939) (lf 12080685108) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622825) (lf 123157382692916) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509721) (lf 1080990361923141716) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564533) (lf 127553416003606) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1220741) (lf 3178761) (lf 118761215164496) (lf 1220741)) (node (lf 11342766245) (lf 837765197128482862) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 1022407285433204758) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 43433863553039) (lf 3473723) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 117656670355540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104534087) (lf 9298194935630231552044) (lf 52232104534087) (lf 52232104534087)) (node (lf 1007659) (lf 127558583386174) (lf 1007659) (lf 1007659))) (node (node (lf 98966248267908) (lf 3457387) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025198314593222676) (lf 12483543098) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385299) (lf 8265123241897275113548) (lf 5973385299) (lf 5973385299)) (node (lf 111225344864161882050265136) (lf 101164599672846) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1318945) (lf 1106004) (lf 1318945) (lf 1318945)) (node (lf 1126003273486450842) (lf 136351925076026) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909840411) (lf 9371972927815693402198) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114800375) (lf 127554087092256) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 335889) (lf 3178773) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 98964972666932) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 963882481047224396) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 1022420480244023328) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600842271574581174406) (lf 3342663) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 138546787287047) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 8486529190285791756334) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1663147) (lf 16846094424) (lf 1663147) (lf 1663147))) (node (node (lf 1677910037) (lf 3408249) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 112161729380396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1008919572671791182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 720657310548230164) (lf 958515) (lf 958515))) (node (node (lf 3422904355) (lf 15435874311) (lf 3422904355) (lf 3422904355)) (node (lf 1135011022429913260) (lf 119860592590926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389304397) (lf 9298185957018279116896) (lf 8389304397) (lf 8389304397)) (node (lf 136905775456473) (lf 11006623780) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646737) (lf 3178785) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 981886982274367546) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 1144031963700510806) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 1044959919126413348) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940559) (lf 3211609) (lf 14026940559) (lf 14026940559)) (node (lf 11879686313) (lf 1026940570868416602) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461164236816) (lf 8486529193584326639668) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 90169349013516) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877013) (lf 3473791) (lf 14563877013) (lf 14563877013)) (node (lf 1405189058262892568) (lf 11677630510) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1108004270018969750) (lf 1035945568885194836) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056419) (lf 107762072190996) (lf 2056419) (lf 2056419))) (node (node (lf 125905692598437) (lf 95668115906606) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 17046683732) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 9298276037806919712880) (lf 6510338129) (lf 6510338129)) (node (lf 1007675) (lf 114361021104176) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155659) (lf 2072701) (lf 103366441533496) (lf 155659)) (node (lf 8412526037914533249156) (lf 10604290132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 131955757547606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 1022399588180606988) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3178789) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 1144016568860000314) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1026943870946803808) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803303) (lf 1022418281623388198) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (node (lf 16174686377) (lf 1135026961187028999) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 9298276004821570879540) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484269) (lf 8560172032700990390284) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269787) (lf 136348368306183) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 126455514972206) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 1035947767908483156) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1044916484390502420) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 140204511772910) (lf 8560181070686570725444) (lf 1597579)) (node (lf 1384489) (lf 94566926155820) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 139653010145376) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1022405086275698708) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 981897977390645326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 981879282807242796) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 16845832248) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1117019160351539302) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 90169483231246) (lf 16175194287) (lf 16175194287))) (node (node (lf 981886983751221386) (lf 12482723847) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 138550545711156) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 1144046255204073556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549861) (lf 103364428267546) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 319495) (lf 3326217) (lf 15570108510) (lf 319495)) (node (lf 12416524453) (lf 963865986829303854) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 94568603877420) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 124804636852246) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9961593105863866925062) (lf 3547567) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 123154362794068) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 927837186387722286) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056429) (lf 124807858077766) (lf 2056429) (lf 2056429))) (node (node (lf 1252047976952643590) (lf 3441009) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 134702859493557) (lf 14631026778) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385237) (lf 8412724216084984234060) (lf 5973385237) (lf 5973385237)) (node (lf 132507057856721) (lf 107761669537806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1297089471455625232) (lf 14630821978) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 117661435084876) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 9298167939321234718810) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783959) (lf 7231952429390097743908) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 1026919677798285319) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 981897979068366926) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 15235022880) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473615) (lf 3178833) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 1008923970718318599) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412361) (lf 1008905279020630068) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 15571116136) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410069) (lf 3219847) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 123156845821996) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748167) (lf 8412679181188222074958) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 90169885884436) (lf 679987) (lf 679987))) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 136353267253326) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701915) (lf 9372081019704308629600) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 101166210285606) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 107764756545596) (lf 548883)) (node (lf 10846892702916925472774) (lf 131951999623280) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1022420478901846028) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885902347) (lf 3211559) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059277) (lf 981896877879017548) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996997) (lf 1080990365010231398) (lf 5167996997) (lf 5167996997)) (node (lf 136904835915945) (lf 1022425978204897318) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3539291) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1135030260460388448) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 9298077849736501100602) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 118756651761676) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270064576834265098) (lf 1294471) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 2039993) (lf 139649654702126) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 1035951066443415636) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131109) (lf 87970996813846) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 7158066364012550996100) (lf 140204511772910) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1026915281966759980) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 138553766936676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 64328208785445) (lf 81370504740884) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 112711552868493) (lf 3211577) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1035941172919189582) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 9371909854331165917228) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007725) (lf 124807186989116) (lf 1007725) (lf 1007725))) (node (node (lf 10182981044251920580612) (lf 3408231) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 1135043454465704056) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 1008918473160163404) (lf 5839151123) (lf 5839151123)) (node (lf 17114718415) (lf 8560036925811680657422) (lf 17114718415) (lf 17114718415))) (node (node (lf 87421577519247) (lf 13690830855) (lf 87421577519247) (lf 87421577519247)) (node (lf 32439015923739) (lf 12482936890) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843141784) (lf 8412697199984778100822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 90170691190816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 1080959577006932014) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 963865988372807726) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 1022408385213284378) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3293509) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 126452897726548) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1080959575597416494) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056431) (lf 1022435876628267088) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 3359091) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460757) (lf 16107421808) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 9371972922318135263308) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 118756785979406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15100813471) (lf 15033171975) (lf 15100813471) (lf 15100813471)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 8389402715) (lf 9371972930014716657754) (lf 8389402715) (lf 8389402715)) (node (lf 2023639) (lf 11006361636) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1646727) (lf 3277079) (lf 1646727) (lf 1646727)) (node (lf 26941055131685) (lf 1116991671687872519) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 117658348077140) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1022420480512458788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3342673) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1080981567239487574) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 8043744285419708792884) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 6936642381429482881036) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 3441021) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 136350985551916) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415255) (lf 9298140911126400680014) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 101165002326036) (lf 2007267) (lf 2007267))) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12617973920) (lf 14630469716) (lf 12617973920) (lf 12617973920)) (node (lf 52232909938767) (lf 9298276031209849946212) (lf 52232909938767) (lf 52232909938767)) (node (lf 9187586568371679461560) (lf 127554489745446) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 972880879913992252) (lf 1335429)) (node (lf 11745435815) (lf 138549069406332) (lf 11745435815) (lf 11745435815)) (node (lf 125907840311491) (lf 136354072559706) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101198496) (lf 124803965763596) (lf 15101198496) (lf 15101198496))) (node (node (lf 11476770955) (lf 3440941) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 1080976069681348684) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 8412526040109193527340) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 16845684774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 1080989263820882020) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 1135009369000935482) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 120407194820747) (lf 11678031918) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622837) (lf 12080283700) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297449857048) (lf 1035953265466703956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566549) (lf 114359276273686) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 303109) (lf 3326211) (lf 127556503011396) (lf 303109)) (node (lf 3825606697) (lf 1135001673023848492) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 138553901154406) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 15234924564) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918828891447050372) (lf 3359035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1135020364721520718) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 8486529189186280128556) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 16845865020) (lf 909387) (lf 909387))) (node (node (lf 83572884127876) (lf 3359083) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661720085) (lf 11544018988) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 8486466156383682871372) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 8560081961807954444302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87971601793166) (lf 688133) (lf 87971601793166) (lf 87971601793166)) (node (lf 94905178124557991190806554) (lf 125356808634426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087579) (lf 8412724221582542372950) (lf 6376087579) (lf 6376087579)) (node (lf 8523800679) (lf 114359947362336) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335879) (lf 3244303) (lf 335879) (lf 335879)) (node (lf 3959808043) (lf 837768495663366196) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 102265185271866) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 124804905287706) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 6420178585566483398790) (lf 3227975) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071953480082866318) (lf 136347495596039) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 936862535504150670) (lf 8855419035764380090414) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859755) (lf 124809066037336) (lf 1859755) (lf 1859755))) (node (node (lf 14429708439) (lf 3539315) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 95669054717996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 9298239989218691383372) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 6789077440436839301140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1335331) (lf 15301927012) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 139651667968076) (lf 16980091061) (lf 16980091061)) (node (lf 6510256205) (lf 9372081016405773746266) (lf 6510256205) (lf 6510256205)) (node (lf 13872496543863466164280) (lf 8560181053094384680996) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646725) (lf 3195163) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 927843786745823290) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 981902377114878038) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 1022425978070679588) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3424599) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 1008926172224684122) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 9371927873127721943092) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 87970325725196) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563877015) (lf 3383707) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 102266258800686) (lf 66524279119913) (lf 66524279119913)) (node (lf 972895731106496662) (lf 9298239990318203011150) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023651) (lf 103364025614356) (lf 2023651) (lf 2023651))) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 16107044948) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756520526) (lf 9298276032309361573990) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1024123) (lf 11811668016) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529086) (lf 118753564753982) (lf 1335431)) (node (lf 127005338427555) (lf 810742499852582956) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 126458870415456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 936826794463068174) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3244337) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 113258623828046) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 918828887621337132) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1022420481854636088) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1135032459483644004) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 9298140900131284402234) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449731119) (lf 693632412101591054) (lf 7449731119) (lf 7449731119))) (node (node (lf 837756402512576650) (lf 12080021511) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622809) (lf 125356405981236) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 1117019159478976596) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852433461) (lf 6494001596149522546714) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1351813) (lf 3211529) (lf 13959413840) (lf 1351813)) (node (lf 11879653543) (lf 918829990421299246) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022408384944848918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 43433863536651) (lf 3522875) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957880799342247591950) (lf 119855693643860) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232104501263) (lf 9371981911925203976236) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 1022425980218163268) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 3539307) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 13691502668) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 8412697194487219961932) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 8560136005003482988558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 158331889188880) (lf 14362001413) (lf 158331889188880) (lf 158331889188880)) (node (lf 1126003273486385306) (lf 138550948364346) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825607806998102042) (lf 8855473100950141190230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 7231916400593078714404) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 598033) (lf 3195157) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 98961684070407) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 1035940075085283404) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 87967574507552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574514024582) (lf 3408207) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688749) (lf 138547525812308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071970524325265550) (lf 8412553066105004310580) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224444023323630321834) (lf 127558583386206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 3424633) (lf 2214797335) (lf 2214797335)) (node (lf 12416606359) (lf 113261241024556) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151126) (lf 1035941170838667342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 87970862596116) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 123159127523406) (lf 69823216705583) (lf 69823216705583)) (node (lf 1567305452923551820) (lf 9371972933313251541088) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 136905775325369) (lf 127554355527716) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1384601) (lf 3211553) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1026922978548154426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1008926173902405722) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 11006664740) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715085) (lf 3227993) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 1035947769988956250) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573325) (lf 9150611980239078457396) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484325) (lf 8560081960708442816524) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 3539327) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 117659421818926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108003719927611542) (lf 1080981565829988436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 8560181044298291658772) (lf 2056403) (lf 2056403))) (node (node (lf 125906229469349) (lf 112160790323276) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 9372081032898448162936) (lf 6510338081) (lf 6510338081)) (node (lf 2072827) (lf 118759067680816) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286731) (lf 14020088513050675347516) (lf 12348538936) (lf 286731)) (node (lf 8412526040113556504708) (lf 10603888647) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 1022401787203895308) (lf 6510288929) (lf 6510288929))) (node (node (lf 1006739467) (lf 3195173) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 927853682350473292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1135030262003892320) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1022420480646676518) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 3391835) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 1135026961925505114) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573265) (lf 9372062981116543303732) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906480301) (lf 107761535320076) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 1294341) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622837) (lf 131953073193006) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 1080983764853276756) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056518695862450) (lf 9932881940) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 140204511772910) (lf 108864805060676) (lf 1335443)) (node (lf 2751782949) (lf 963864887183458348) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1022407285298987028) (lf 1859747) (lf 1859747))) (node (node (lf 42334217674763) (lf 3473717) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 1008919575154917454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 1080958476085788716) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052578913616040) (lf 1022425979681292348) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 1144040758115811430) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839167571) (lf 9298086866831360507980) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 6936723447322287325198) (lf 17114718439) (lf 17114718439))) (node (node (lf 88521357615255) (lf 12483354682) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064487963) (lf 139650057355316) (lf 33539064487963) (lf 33539064487963)) (node (lf 1008925627905540248) (lf 1135043453861691476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549813) (lf 10335272986) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 981880385204600878) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1135001674701570092) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 1044959918186889238) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 96217938927759) (lf 3195205) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 125353251864660) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 7896134300734210031662) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 1044959921408114758) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 15033679968) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8855446073854818779212) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 8560181040999756775438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1297089471455625232) (lf 14630838362) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 119860458373196) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 9371954915616207143002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089207) (lf 101166076067876) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1187975) (lf 3162391) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1026919680147488820) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1035941174596911182) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 16845635616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3211601) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1026938371710943318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434569) (lf 1026919677798547508) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 5903597691702104670220) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972893717) (lf 3375485) (lf 5972893717) (lf 5972893717)) (node (lf 101167016493206) (lf 125355869110316) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 6936768486617095995412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 12416589985) (lf 138552290541646) (lf 12416589985) (lf 12416589985)) (node (lf 53332690001999) (lf 9298194966416557129828) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531563521933528) (lf 103365233573926) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000128700) (lf 891816086621175868) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 138549069316101) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 125358956118106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101264080) (lf 124803965501452) (lf 15101264080) (lf 15101264080))) (node (node (lf 5033385995) (lf 3227943) (lf 5033385995) (lf 5033385995)) (node (lf 103915728511141) (lf 1008918475643289676) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1117019162029260902) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1022431475763118118) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3195229) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 1144037459580928096) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353741) (lf 963872580610719802) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 9396011020) (lf 7584211023) (lf 7584211023))) (node (node (lf 102815008776339) (lf 11543085061) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 102266661453876) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865689) (lf 1080987063388209236) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 96767089967126) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1089541) (lf 3162371) (lf 8560262135479863541828) (lf 1089541)) (node (lf 3288670245) (lf 1035922481221517356) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 139653278580836) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 774698310208405636) (lf 3227961) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 1080977169192976462) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 8855419034664868462636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 893003) (lf 1044959920737026108) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 1144050653720461432) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1026932871938080844) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 91268994875406) (lf 17114718383) (lf 17114718383))) (node (node (lf 720663361889681550) (lf 13691314252) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454455960) (lf 8486484176279750525014) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 96767761055776) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1116988374025961518) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1035923582410866734) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 124804905025562) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113810124955787) (lf 3342661) (lf 113810124955787) (lf 113810124955787)) (node (lf 792729753094504590) (lf 131950321729620) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 113813078204559) (lf 1135002771931168814) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958091) (lf 1044959922079203408) (lf 1958091) (lf 1958091))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 16644292728) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 8855473095452583051340) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 9530228750) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813465) (lf 15033491552) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 131955086458956) (lf 12685107373) (lf 12685107373)) (node (lf 6107603021) (lf 8855473103149164445786) (lf 6107603021) (lf 6107603021)) (node (lf 2039929) (lf 7674728330355460833316) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1187973) (lf 3293463) (lf 1187973) (lf 1187973)) (node (lf 26941055131661) (lf 1135006071070359604) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 119857371365460) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 124805576114212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3424597) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 1117010364258517078) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 8265105214304626065460) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 7674512144379207122956) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893333) (lf 3473789) (lf 10268893333) (lf 10268893333)) (node (lf 135252279607446) (lf 138550008840236) (lf 135252279607446) (lf 135252279607446)) (node (lf 118211661586583) (lf 9371927887421373104206) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 846758097967349780) (lf 2007251) (lf 2007251))) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12617908384) (lf 15033172052) (lf 12617908384) (lf 12617908384)) (node (lf 69825364451415) (lf 9372063007504822370404) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531562716496056) (lf 101166881374256) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1597573) (lf 69826975096895) (lf 118759872987196) (lf 1597573)) (node (lf 127005338443943) (lf 139648581017726) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840344261) (lf 138553095848026) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709555343520) (lf 1044959917515800588) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 13624254603) (lf 3457325) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 1117004866700378188) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 9371756731943835041836) (lf 5436448781) (lf 5436448781)) (node (lf 136904835899561) (lf 1022418282294476848) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1117018060839911524) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 8043744288718243676218) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 82472901722126) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073901723) (lf 11678048302) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280873) (lf 117659824472116) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509769) (lf 1117018059967332436) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 118757322850326) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 565253) (lf 3416479) (lf 114362497499206) (lf 565253)) (node (lf 7046832169) (lf 1144008872278605868) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 139653412798566) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 16845537300) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828891648401540) (lf 3391803) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1135020364855738446) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 9298185928430976794668) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 114355853721662) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3391851) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 11678236718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 8855401037858544992332) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 96766553096206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87971601760398) (lf 1089620) (lf 87971601760398) (lf 87971601760398)) (node (lf 103916399583387) (lf 126456320278586) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905995) (lf 9298167937122211463254) (lf 52232909905995) (lf 52232909905995)) (node (lf 8523800663) (lf 118757993938976) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139269) (lf 3260687) (lf 139269) (lf 139269)) (node (lf 11745468587) (lf 918833288956182580) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 1135009371282964538) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1044959918455324698) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600770206283894702214) (lf 3260743) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071953480082833550) (lf 138546787287045) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781587041621250719886) (lf 9298140893534214635566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 1044959922616074328) (lf 2056395) (lf 2056395))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 9372081008709192351820) (lf 52232641470535) (lf 52232641470535)) (node (lf 974965) (lf 84672327663636) (lf 974965) (lf 974965))) (node (node (lf 2617548835) (lf 15435874309) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 13825114190) (lf 16980091053) (lf 16980091053)) (node (lf 8389402709) (lf 8486529217773582450784) (lf 8389402709) (lf 8389402709)) (node (lf 13872496543863466033208) (lf 114360215797796) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253521) (lf 3244315) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 102263507550266) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1026938373388664918) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 1022431475628900388) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715087) (lf 3473751) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 1008926172358901850) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 8412724202890844700724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980517101) (lf 7231862344203410636812) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805780629) (lf 3408255) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 112161863598126) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068054) (lf 981902372551442516) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023635) (lf 9932619796) (lf 2023635) (lf 2023635))) (node (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 16643981396) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 107763951239216) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 14496235582) (lf 1597575)) (node (lf 15503515811) (lf 837764097616855084) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 131956428636256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3309873) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 113258758045774) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7896125292435443646508) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 1022431476971077688) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1144039658604183652) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966672) (lf 9298167921729048674362) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194343) (lf 6493974567954688507918) (lf 16175194343) (lf 16175194343))) (node (node (lf 981871590588432522) (lf 12080701492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 1135033558256894036) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980582645) (lf 747682204699901978) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1613957) (lf 3227913) (lf 127557308317776) (lf 1613957)) (node (lf 12416524455) (lf 927837189676056622) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 138555109113976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 1022425977131155478) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961448974183116652550) (lf 3162431) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 119855827861588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 9372062976718496792620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 15235317828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1252013892092182534) (lf 3285391) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716973740181) (lf 13825720398) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933397) (lf 8486484170782192386124) (lf 5704933397) (lf 5704933397)) (node (lf 132507192074449) (lf 103363622961166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297089471455625232) (lf 14362386518) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 137453652033738) (lf 9298194958719975735382) (lf 137453652033738) (lf 137453652033738)) (node (lf 16712130775) (lf 8560081973902582349860) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 598041) (lf 3227925) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 963869285229969460) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 1135019266887614540) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022431475360464928) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3440975) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 139646903238740) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 811102) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3449251) (lf 3825410071) (lf 3825410071)) (node (lf 12416508055) (lf 11543412780) (lf 12416508055) (lf 12416508055)) (node (lf 103367511405016791359471638) (lf 1135020364117213262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 738671706910261268) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 16107217008) (lf 11476967587) (lf 11476967587)) (node (lf 174826577149998) (lf 125358150811726) (lf 174826577149998) (lf 174826577149998)) (node (lf 1567320846489043020) (lf 8855473106447699329120) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 136905641238745) (lf 6936768496512700645414) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1646745) (lf 3244321) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 1026922978682372154) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 1026940572411920474) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404901) (lf 15235055652) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 3277145) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1080983766262743130) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 9298185932829023305780) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676941) (lf 96766418878476) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 95666437472263) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 119858445107246) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 108861583835156) (lf 2056371) (lf 2056371))) (node (node (lf 125906229502117) (lf 113260301951054) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 123159664394326) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 127558583541864) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089211) (lf 11811930160) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p37095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c8e2c6091b8617446c54b218ffe46d43b58773071a1fa434d8699100237343f58c2d164217346ee4b218ffe2c8458f86cd0b4646dc8d685170ea12bee57d8af9010535962f785f11ac9470e53f8a7d23594706443883c9a8b200428985171a8a174c6e1484180c6210447f51bf9b06362c2e9850f1a5d46f641f895711d146ee1818082a3733b4c36b803f007212ac7608e1b092a2a428dbcb1f1642020a8dac7730d9a1dac347874d23670f843f451b181f6020a8d7c20b06d9068e0c080828343068c01081a09acf17c46b351ad860e0c1404151ab85de46a639282d4a34f057c0b6855ca34b14bc2018438a3470dc41b4811d02e6055a8d0c22f03d945ce19183212271209e3ff87c30e4e209a890d173104d23d64af88f4926b1afc39b91211269238e48e88e2a0a71c342f787b720a5467e0838082a33b231445e4931929224c2880c6bf220222ea8cdc973116a20763fb881d0ec20eba8ccd09b12cd465e39c82db05a14656401880d0ee20ee28c9c3d1101d440e30f9102a3231ed4389881aa31f03e406b518d8da61e042e2518b84c244b28c4c4270ca1461e130906790060f4483351858dee20328c1c4ff09ad44f623a84a6a10b1194041504b900645ec1df904b06420c8c89e480f9006203c40887712109460643d887392c621ca8bfc88122fb2104031517b90061b6c1328267209145e643f88af92ae22ba8bbc80307a22042459c919116545d632e86a2a2e71de41dc51718e1a206a8b7c7250ea124ee49d86be904b1c8441251538df611fc8a950fda1fa203a8b6c7c5104944ee401878506420c8c89d85c692d314d40164837906e25a28b5c4e30e7945a618d9112907320e44b38806a2cf098436e516581a613628b1c81b22a3454447a490592ea2412846c80303361214846916290431fdc41051639006099c0cd83bea2c301ec03f81d2a2bf10dc823482b8e4220aa82ec80320b945761338193225941662c0855c8b53200c82c45a58b4a01fc2d4515b82aa06ca8acc8030d3d455e401819720a945563e6815506e115ee0aa85758af61ddc2ba51538e461b728a8c95f12f1453e240847d00594536888914b8fee1ed4389881c8cab187c32a51498c461ca421b87c90ccd451e3ca8ce8a28b090411d8644a287188c3138222a0a7414c40d5141907224d435f513f8d7e259c4ba8934920f25ac483513d890a44ee241802ca27311ec23b802c8a3f147c48351378052067a89ac80307a2449a899c66b0ca544c64978978a25f1894313802ca25b200c18d83c0a2571edc2f9881aa25325ec40d51278e062042892c96912d6250a891d04d128144864ba8940a23f1c3488ec7f71039446e31087a50dfa191288cc0d3222f098416a50cb8c421c048655115839a0fc2889c7cd02aa0daa888d0f512e5443e1b5910d8f0a15f2497c95f125d442e12a82baa213094416e82baa20f25e440d4937926e1afa882c3d72159440e213865491ef24c44a488f6a1e3208c87882baa203252449d50ff86020a8a35ec6b10d7a1cf415884c2a1fb1dbc2df50fb8a4e156a87cc52f0f9a05542be481b8fee206a87bc4df0e6d43d64ba8966a1e7252444d50f1913625244bd50ef8f820e343f650ed86fe018c4588841927e2102875c31f0f0e04841b550e987f610ea32bc04d0cae0b1c111435b807a08ec0ee820486a30d443b8835a815f00e414a80aea1cf058c087812b0382439642e90e392ca21f20c6c52f0b81062e0c680050315438607481bca1bf046c08c8786a1bb0c541dc50db86260daa86cc03b0f4604ea823c7cb208d435e0ee820304021ea41aa50d583ba080a869c04f080211d421c50d1809a095c12c8222a19f078c13450cd88b2116c25350cb9006096c36e50c9801200042a4840ea18f013411f80828267045c09950c5846a0de2861c11702f204ca860c2570e0e42fe23c86dca17b013c22f8082a1773eec39a8fb4a1730a6c85b4347822e0d1c09950b7807202ba85ac3e71fe9221e4b28886a167001c00081ed0dda07c2468c96311a142c62858082a15f03fc05850ad8ffa1bf43d2880ca1570e6c854c39d0105429e2348082a14b1aac3588767075e25444af88b8a147045409c506190024182850c0770b4d427e39884dca13b06440ca802ca0af14bc40090570b8e120c21d509b92ea22d2109c31d0712084c1b45099839205240db50978e62097c10d82d8a12b072c0845093835a0dc2848c5eb2079147e41b89768a33146403d851ea11f05540dc508d8f0a171a845c43100590ef6401825b079e0ef2844c70507ae0a9a82dc61d0f361bb482d50878636200c1e8880d210b1b241dc508382aa15da840c31506b141fe3108642a0fb21ac4ab8854a0f71f343c3507985b609fa83bc80108f21712409c7fd0e0611e4409876f0b8941d61ca8354a0e7118c3f350718f3e41be3fe880ea0c72004831506d9002415a835c7970de20f2c40350699006419e18d83b88d531fdc40f88210eae1aa4403506592ee22de4b588b6a0c714bc830c47f0b7d417e18683aea0bb0c6c13083b8a0b707ac31a505986360eea82bc47f20ab14bc2e350538d7e25dc49bc96b126d41463c586ef100d413e1fd84590f421072826c97512e5412e2e28785077d41262e285350a6e00b2823c6230e56088433344418802110234fc7c710591a7634e80810d3d) (ReplayFast.packedGroup 6 0x13ee27d8039007e1b5c257880111fa220c58185cf15b1220e40085db1105299e4a4892491fb2a6454685d111072a242e98abc907f0e341ab47f38e26194236cc957107e018a366c8ed037e230c44144f989f246f403144fb89f61dac3b98a7f15d21a6c36686d90ea2299c5998aa31aca1a1433486290fe61dfc39987cf1da6399c07888fd0fca3a940b483070106167c0ba817b1c9238dc02180331b5a3b2c2238db706020824740823121d9371603191c103d936de3c986e90c3a0d5c1aa81e7078618c44038db39246257c4b64dad887a00ac17b877f0ee6088c1b648fd9da61dac3b98d651cce03c43e787eb1db6114c0b5860b09f223a44ab88fd0b2a164c2a68dad087a00a41fd8ec10a8e38dc0bc81349b5b3b2c2a88ee289f71dac3b98a7f15d21a6c36686d90ea22a8c6b286850e661f3c2598ed31cce03c46d987eb1db605ac30584fb087e36b407c90a889f73b4c76d845309661df43b9854d0b2623f44ab88e909f636dc6d6857901f236e60b980829b6f121c21d90e9004a3b0424a90af1c3536ce7698db30b3e020c07c8e2309723b8a6d9ced3096610fc76584b51dc535965908b1b0fd523e647c886792c6219a58ec5a301052c6e0be8b1c95471b3436b8049009e135c58d87e51aca36b4551494f92d6253c3b34dad9da63b2c25b8e2295471df4025804f0ee615e45518edb0aaa3b2a6b2c04b1c9134ee21388f68db3299c5998ae914fe35943b9876b1a761fac3a4869b0db242a26d5c1bf19bb337443546d99db63a6c3be87730db21b340258049009a013c7248e231d2a0b4c7658579056a15545224da991f621764b2885c9acb29fc5338ae9166634ec08081050a2e144c6b24d6f992e326e1e38c9a9acb18a476d8e671aca386a0e3c87f038d35962108ec10a8612643038d2c9a7718a44008d650202041428b851308423b8c7608e671c3612642fe8d6f1a75360e2e68d6e9acb1f943a4869b1aca2c6c6c14d658c521f3c6b284211d4a3a6c7608b1b046a00dc041815902ea05ec7248e37021a1524096885d12ca22b41bf4d719b02176c69d4d6f8ba617446964d6589fe2c6c6b24d69821a05026b2c0830b3e3b8c3ff8d651ac7358c2f085e30bca35a26b1cd631ae217b46dc4d638bde17c46b14d6590021ffc6b28dc71ad735ac2f98daa9acb20043ff8d491ac336cc2f38d6e9a9317a42f58d6096672ba434d8a7f0d9a2ccc3a8838d1ac9350e6a18da91a92173c6c84da98b92172c6994d439b8a350c2ea8d88913b0ba41bf88af1139212687188489b07168c6b3c517010535963b9876b0fd61dfc3b98d651ace32dc0414d67820a0fc26b2c77f0ee6355e025804d06e1352e3cd895192be25443b34d2f90aa255c47e4d1f90f621464b1885099ff06fc47e8cdd92ae21fa66cccd91ace36c266cc5ef0be635b2599cb330ee61dac64cc38d0fd52cce64c8b3319b123de3dc855b11ee194266cc7ff100237546d485c91bc92cce53f8ae90d361ffc64c8b330e92168c0418da901fe1ffc4008dd50dae12b42e78d5699332ba43f287490d36299c3148a7f0dae1ccc64c85f70b46336458dc04d1635336604180df01fe03e425684211da6386c7118ec10062125c043844d09f602ac4738cb392ca212264cc801196637145838c9899672ba43f2868514fe33746f08cff0b3e05d46db85ef0f6a1c4c4018d1f05b61fcc3bf877306020bdc6598cd904a60f748d790f099ff2c348d64cdd95d21dcc3bf87e51626326265bc17506d5326653f8ae90e921a6c5908ed30c12399a590c17f163b040c0414b1b8efe1dcc1b44b13809601341b64afb87920f1c50e4ae98ed61dcc555c38d0fd1299e53f877b0ee61b343b58afb14ce1a3c3a6874b0c861fa43228249020e00fc041801d04920e54180820094cf29fc3668b1314ce092434d874c94ff1dcc366876b0d321d2c23387e694cf2c4c57d8aab14fe2c844018eb5060e299a53fcb1315f62aac36c86cd10061d4458d8eb514ce0404153839514fe2ba466e4a7f878e2e72533c39514ce42ac53e83c714c5299e53f83c714cd2c6e4008dcb16362c7404185170a26376c2e58d4a992b04140414b1395f62aac3b9876b0fd21a6c34c8b1296432c6c58e91ac96273a9475a8c9516420f141e38331196e2c4c71b4c958d9a200c53f8a7d238632540414b218efe1b343b58b9d06aa00ec5908b1d010646b464ac751020a0fca590c3c916ce2c4e01d86cd06021d441f9810513aa020a57dcaab0efe1dcc401876b15f61a3c75a839d0fd63a940bf817b06aa38dc1988cff19ba0fcc1e4830119292bee3b9876b0fce06043f44ae987963262555c7730ed60e343f58ae9155605fc7334aab95d21dac3b9838d0fd21a6434d91b5185a399c57d86d70d9a1d4476991b90206020c85e80491d96135c71184b715552ba63b58773071a1fa434286990d361fac8da8c2d10021b345908d650ea23b4c574859923892ba68dc86d70d9a34bc04190bd00922c4c5748ecb09ae109c5554d2f81fe386c76988010dae12b424b8d3d0ba234ba6b2c6990d362bea6a2c5e51b592bee4008d83100217442eb8d4515f52c86590876b0ee60e343f486850d321fac8da8c2d100201c403485a30b3e05d40bd8e491c6e471c6b284ff08423b042a48d83a37e17346c14d65900210fc7718ecb1aca15646d651c79002)) (q (ReplayFast.packedGroup 6 0x217e4ab885e918b255c46a48a9918a22a244cc8c5113123c648e88f09273252449d49239292251a48dc95f12b922964af88a491df257c477491992be248a461c8c31235244e4618912919f230c46749039186240a476c8c311d9236e46188da862324641884933923224ca460c9191181227e48c889e91232464448483192ca20c2487c965121d231e4b288c690eb259443a482f92c620ba45fc963117d222e4b1888a8ecf25543b348a192a61d9a422c94d0ecd1afe49e86be908724e435f431191420c42031c84500c520f64218062907720f403148359076018a007c835001d20ce419800e906320c400751338e16187c89943af8ff60eba1dac7fb07690ece3fd83b2a0a31fd482848238fee208a2dec7f90b7918c630e86308c67187431946358c3a18d2200c04f0801473e02491cea31f01248c74a7f8c4629fa876c4ff21d929c637c8a70a1c71be487144fb8ffa13ea8d2c04f234946ae12b91aa90571ffc41551858ffa4612412c7ff104945b63ff916c8caf08f432b40af81fe02ba8a2c621228943a602790e8a2331cc488c51278ffa449a895c719225541564009054831b20040c650dd9006437286ac23b21a9430e01d90c2826700ec09951df812642e2111c04d044510f6027843c8877013c21d4439809e10e221fc04f087d1106027844090531ffc414482d8ffe20b234fc7ff0d3d080e01e82028b8720042e145c1900217021e0c803078116fe40085be8b8b20042e240b5807202d2058c0390161079631381e4880b18942024139807604e209ac03b0269036602480d881bb012406e46678c46199a851c03b2145055e025815681b7012406d40d58092035206bc04901ad02ce01c80b2816f00e405b4137807604da09dc03b0275191631086448c93188432446658c461992331c6230cc5080601e8200841300f41044205807a0812103c03d040d106e01f841a883300fc20c441f807e107a20ec03f0839108601f84208773200c1dc43bb90060eea1dfc803077d41ae3fa906a8c8f1884323464b8c42192a408c7fd102120363fe880c90171ff440551d38092474a68ec7f51a3934ee01e8d3a8daf1bd436b4e378df638da8c6c8012319450e0269142a09f00fc827427784ee09cc77d482f905e003a8eec0d50136027604e86dca3b710f431284030f0d476636a826704ca1e1c8ebc5310a6600b28eac7130ca5474e07d84c7239d1006200843aa3a31db43ba87e6a39f027406b4ee38c4608847714d1d8ff21fec68e51cd8f421a3c3f351cb8dda07ac13e51c9863645528e3c04f0ae93fa67a182b51fd1190e3d090730c8543460a690d08fe31efc2bb876f0fd51fbe3f787690fe146be30c8b1d8b422c728cdcb1f17a544060ba81730fd543b6391847509b143462cf85749d03355c013811d04460dc269dc06b003a081258fcbf90b9e305a538c72309fe1d4245ec7230a121d42032c83f00c922d645e88c51d0120e63fa88388b8f413448f406580ca004403780710b8e0bdc392875114e238dc1c688b494e30bdc392826105aa0c6c3e0838d225a0dac1f881a703a6141406b45c7907e13ec4f591af007e1b5c8e2919b0b8e28e45318a5514e21ba43c98aa384aa226a4ecc7c115d1226e1ee90ec8b8f13ec4f591af238a226c2e348b587b60faa44dc38d04d60f6c88045c7a33646bc01f86d70b8e292453e8a2d163e0f7444d45c7932a18748cd91af0072019400b803d00e601d445a89a307ba28dc50b87c1071a0c0455182a515b23b2c33486d10db643440e68b2706de2ba438b8155034e06ac3b88785087a2bcc2e387eb09ba2c242bf8ab90a56358c69d48b5a33646bc45a889b13b1471601c803d0786470c57d8a550796287a8e1c301055543b638d8a858fea2a12752c16521d927663cb87f5007e1b5c50d8a1f145a417c3748838913746bc01c803d06020a9476586d5132a1f043fa803f0dae276444d8a7c93b33a944ec51c18ede159c3f54ea58dd21e5c752497392ea25cc8a548b5807e1b5c58f8a3706022a8c7658669116a2c9a8d7c06500e6005403a801700e246ba8dfc61d123e228c31883370cd20dcc3f451bd8f261ba4403c7f5100d46e63118ee2a36b0c0412d82a4a35f1f041c6831b15d20dac8a182230d0a1c7c3a587ef0cc615ac2d385050871466e3dd8824a29b229c44bc949112d440601d803d21eb3f2c7ba83332009438e01c803f0a1e12c2857c4271d8942a6391850509b5417e12a905e9dc71a143de8a7e850b0a1436e489b8e3600fc36b8255061a0ebc45d88bd1292231444d897d22962c443428a7f1db73b2c10582db05753b4e39185050ea13b2e3428ec18e3e1d3274ac1eb1f812a1640390f5233523864a488e094a717bc40d48b58dd218743cb87f5007200fc5428e9514a6095418683af08da22d44ba891f0c5e12342578a9a907320e445a4ea58fea45344034e95950a294c12a830d075e1c5c8804e8192fa452a733c2f715b1392619b8925924a25244534e37807200f417782570549386e13e88959246257c44a483f8f4620fa6f2c6d10ea120fe01d803d062620fa6f0c2c30781376e39185050e95375613082d89b9710347e94dad825243b2599c4ff0e952ba61c6836895b30e341f84aa3807200f43a686d1054929fe38f866491fb1c9417b874c91070e343e087e88daf18843d0868f0c85) (q (ReplayFast.packedGroup 6 0x83299ac6c10d9e12b2999c70724d54cc64678864a65f05fc2d650458e6a4112996c7e50d494cae95781350b5e1e8c86f532988961b62993c31325b94c963e38828a21b1f340aa910d22a94c8e3e5872b0442199293ec70524f94c8624e84a30db90dbe11880350086057c8be436786de1de41b3531f953a17c455e531d8996036298dc93111414c662da8bdaa62f048c3c353158e521f2c3325313821a04b2988c12d254e2522987c3130f0d07860f08204a61b18ec102530b822e04d2984c36106ba1e1a983c3630f0d4a6694c812ca60b18f420e5303821e04b2980c09301614bfe4458884a5fb0fec82f868108394bee04380c101564be66598852a5ef1c0436e828b0c894bd609592a702814bce18f802ca5934b2442a4877822206240a0886b10ed4bc631c841c8423224410852ef811202a4423c18910e6211a976c09101ea035a40ed04d21362072975c7fb25d624e445d897b10394bae3ae876325d34474973d065075d4b9604a810101614b8e23f85c4a117475c95e857302a2422a970c24304094b7e1228202a5bb1f041b45085807e421227cc4530c1603c427c52db8c7a108296cc91b0fa94b5e3cc879b0f1a33a296ac52b0a4e3622969c7b30b0a17842ad4dc38bd217bc6e152d18fae4b3e4228958a59b1d841d752cb81160302964c86b027d4b1e3e58666a58b1c6c12a8a84a587151409652c18de21e5440352bf918621c295ed1d70aed4aee3da914b22621fca95cc7850aed417e22c905ea56f096436e52b5923625e20f6c1d703d936ee14882029b6b38c419a8e7a9a8b36ec6a28db4a56700fc01c84aaa563200c18d907aa55f05ec09d52ad81fa02da955c729043e199a954c12b254f217443452a58e521b72951c0f5016d4a8638d8822a53f08cc8be529d87a216a294dc6eb23b14a664268860a52f1ebc40f52958f82496a949c22106e14a4608e8156a51f2c6c1118023033d47c61c391f0a4b31f0492c528d8e0a4a2e1eb880c9bc31c6c6f052898e521f2421b8662a50f07ac3cd8630a50b0f1c4a651f1862647c2941c383079a0fb2940c3d307dd48ee1e7923aa4ff0e341f6527d8f4e20323ffc6690c610ee61e883b90ffe203293dc7d706e60daa93cc38d0f3e1faa93bc7b112a149d608181d2a4e71e9c938c3d5101949be18e8222a4db095c16a526b84ae1b72934c1eb066d47662068634a1bb0c548ec90dca4cf11cc38e84c4a3eb1ea48fa525f8b32497a932c7c90f0d498e27e847524671ca491952618f7620a292fc7bf24b549762c1855ca4b71e8c92cc3950fd5495e0ff8644a4ab1bc465350a58e3a4292929c6690cc949461309230a49f21144b3517fa2fe06f2926c08100fa16ba82cc52720b141d63d19074a4971b6c153524980f201f40e947ff8d821b243ff43b98ed21dc441686d10771491e359881aa48b0c541aa429d853a1b7290ec5272439490e0ff92418e02192a91fc3c5076548f639886dca477096c1dc523984b648c291bc095216d48d623c85bea46710dc2695231879a4372917c78707fe1062916c727105948ae33484230cc548a62bf87d2a2234444403522783c20802912c3fb0871488e2358662a443199c33182410d4d487e20788cf00c548762c1855aa4371bf43d2880aa433259490bc7d3242b23cc4ac46438d2a190a909c6ff082e41fa908c94f12ed483e1b98352a41b026406a520b8f3e46d423587eaa41320dc4ad52078f1a19b43ea5205849a1a92901c91b1211227e44f883ca40308b436c51ff82f204da8fec261077147ee0f5904881bb026406e42e9907a227c17451f98cda44263759108a3ef13f430a51f583fe0d4a8f9c239045625728f8c7a306a947be4338834a3db026406b51eb8d8e202a8f4c4fd08ea134a8f3c7bb1059479617a82f101051cbe397916ca3c71cbc34f51e18e06202a8eec3d12159475607d80daa3871c0c40651c1820a074a8dfc243041146d63cf87e8a347092c35051a185fe0bec04151898f1e162c3e951218a5e16fa884c40d0c5d43f62c287d2a1e309541da50d78e5a20b2852c2511271135636784d4a0bf0fec21e50578cda1f4a829c5830fa541263cd91be9b6f1fd46db4e818fee414a35ec71d0d7937863fb90f09ad301248ee4b1b863e3a0247bc61f11ed2ba66ab91a292eb2004824496b807a435a356c6ad2149190e310864292cb1ee48c44963900243f23ffc7ff2241257e027905692bb187c8ea49578f9a420a4aac7772381254e4018de0929b1fec82f4949808635a23f9c61f0fe5251e37d91c2927f1bec8da493d84922c6a49dc31b15d124ae01a91a092431c44884434782f20d1a1d8c7fb076118be30e862e825700cc09546518c3e19420f7c03503dd07c601a81f083db00d40f64411806e1042207c037081d02a601880a8815700c40554141808605020a2c0430289050e0218142827f010c09f412f806604ba05fc041017d030602080c0818b010406240c38082030a107c045041d0836022820c826300cc0984413806e104a108c045042104b6019812c8857011c215442d808e10b2214c0470851207e3fb881e8ca7187c329491d92d62482422c975108923ce4ba892a91d725d44794833927e20ca465c93f1195222649f8888909b24fc4264857927e215a46bc93f11d5235649f88d69193255c464488f92ae223a435c95710d5) (ReplayFast.packedGroup 6 0x15bc2b8878680a7011479780471e92388c71080530ade15c498340539e9a501c0dd80451e5e011c7a4805100a601545618b0b0cba3d441af8f3b0fa20dfc45781c69617011479780471e92388c025836506c6476c22d861695cb0d941af87ea95873d340228f2f008e3d245728ac30b062c2c330905f1e8a151c78a92592145198632e86610fcd501e3008f4ea80b0774100540381fe42da7efc2b91fbd4b4e29592d2a8030c6c3e5836aa7d308141ad82470cc94f46325824720fd4e8638382a8a6fb1e349be536b81fe041c255515981ee483289dc7470e861b72846c04b009206e25c2c997132a4e845c3936b16fa45645c68b850bde2dfc59b904b832e44ec8bd4b85a6d62df43db93e917161fd49ca8995132e2dec29385d116fe412c1e183cf16aa1bc496093ef12da1acc389871912a22e145bc830b08fe45ec3e585bf0b8614d429b819b27a22ba2825d3e917162dec2e88b7f132a265c846904b033241a44b4c6db04ca25a42df53ff88f2170a8bdc19722f60f0289dc78522754ff629585bca7b71d4c1f387eea76b42ac041869b0fdd4dae9b5852f27694dae9b593daa6e34dc44ac53fb848a08229fcc71f0d0a1d2a9e4d3c916f51ffe3a981e70ffd4fde374866d241d4fd642b8878a7e71f041b553f18dee20429f7d11110354fb62e48b7a8eab46b43a9c7550d821d4a9f5c6f90a1e1d2a4b2c61f12c94dae9b593e9a7422e1c8bbc6f722ed45663909158a7cb05c40ab47c58f8a20a29f0c79f23c14866387861f0cde4862396c72d0d3d23ce4798966a76f25bc4918736a2771714242913aa7434e845c093e116fe2dec9f28785276d4f9e2978572a7cb2dec9db8995132e14d429b8b37032e0f04132826700594f8e1329068a7c34e845c093bf86764efc5c553df886e1f242b94a538f6e294a9dacb7f276a2dea9edd3db17014f7636c81c6a7b74edc5bd5157a2ae065c36d83c0a7b319c43e953d7865e18c29dbc33b171617442ed93b716fd4ee69dc8b7f277f17445bd536ba6d62e2a9d0d36b17164e845c4879f210d4e869b58b8b06762e041e883b9171a1ebc38693bf103625e448d93a10ce242b45c153a18f5e0cec5c0939527414efe2f493bf16f94e869d087d2a7ab065c1dd53d389d211cc25f53bf8bca17ac5bf8b79166e14bc9df53d1843e00b29e7c3c320d14f363428882a79725e448d87d2a793175c5c053c788f241529e2c25b079e41a29e1c7a903fe4f061e98352a77f065c97153bd84460da29ddc47f09a54dee9bd8630a77314bc5bd85db276f48d45bb53b58ba217245c093a586762e2a9d0c58b16f5203e9bd87d28c671f4c90a865086774e8419d880f16e90cee9d0833b0f4e2dcc40886330e0a0f145aa463386761e9c5b9830d0f4a2e0c5bd93a1224e2ddc206879f17124e9430e876f272a204438286f716aa2e1c12981eb0ce24ed448f8632a7430cec3d28b830c3a1e7c5c487a716e62dec3b79395078620249d283d707a24e845aa8b750dda094c0f593b5123e224c318827d0cd219c433682db170e3b045c253b58ff64e5484d8845076614a40c285c116fd4ece3ea93b1923625121d6c6b9075a253a19dc33b170e4ebe37b880aa75b19fc38f874aa757166c30b53a98e4245b219dd06f23c22ddc372833b17124e541e1880b0e0a1bf45aa8b830ce20f445ba825307aa2dcc18681eb0c6224a444c88a904fa0cdc16d837307e2073459b53a783d622845338630a74b1ec45c287af104e2e329d1c93911414e861ea83d116e60c345ba5073a56a4472739c3e70fd52aae210846520e50cee8f0880b20de1b0436f87050dfa0f0c1ea8b7b16ee2e0c206861d16aa4e545b981eb0c6a247c493892911e222a43e0833b0afe16842cc842116fa149c2a5882d171a1edc55587e5273e39cc7e2832b865621129cfc24704110cee3f3833b1fa31194210433b8fce1fac1b9824d067608242a28fd0a737109c89585f312f6238425f5397884e23da9cad39517061e645bd5395a72e4e545b95397a72e2e2c37e939aa73b1c3437284f10e6d4e6e9cb927317154e6612983aea72f1e545bd53958f3a2dea9c9c70324e54e46334938f85b61ce29c6c7cb0f0d4e2e38687af0ce24da488e513d89fa44f29c4c407095d483e4bd897914ce246c31887d503ce483a9bad37512f54e1e18a908106a605e409a538583fe1c041515383872a1fba9c0c91d12854b6696c8978a6ff19c4318937b0fa94df6338862ea6f724744ad537992364dde39b86050fa54dd64918738a6e71f041c390daa6e3413440d536f8f2e0f1c403536da246206a9b5c5d716f5495e3809256a1bb200c86e5369a2461cda9b3c69b00ca020a9b2c11f02424d8e3ef87db0f0d4d8686f9348a6bf0ae4106535d81c606f29adc43d0872434c95253598242047c3c35357812203d485b80b125da03549aac4750e624cca42cc8db10b14d4e39582d0a6a305d42b58156a69f0434097534d8d821b3c25544b189621b1c25446cd81e21b3427b534b82560de44598862a66311141fb812d2662103a9a4c17702694d1e1669332841f193c107534583ee1c04322534390ce04fa32cc6590ad210f29a0c6c90db612b299fc4690a461d1439f86dca65b1f9423586a30c961f94996933d8dea1a8a99dc7a90c95136e46d887089ab135426d5339820e148a99bc13f0016)))) (q (q (ReplayFast.packedGroup 6 0x536624384f6a9af128405847458e8a1a9aa32c33328c953560bf85ae855711aca6742a185421b2415554d389b610b2a68c0292609533e0bf927ca71b009c111831f271953360d4935686cb0d942c854cb88ca1072a64c1810fca11ac2d554c781fa02c2a62c76906c20d52a61c02907ea055c2a68428a9830fec22c8418a97f128428d54bd88c6169aa5dc0890155529e0b194a6a973111c21454b782ba36ac0a054b5849a020aa59c15f047252c609f837f295f22cc4374d5182b6517c6a85291834e4a42a56c08701c20302a55c6f50e994d669ac8156a2f306f48bc837ea953117421c54a7821a5152a52c09101ea02c2a51c1ad28f152862ac84289433091c85e4a179432285c041549f88ce18342d65463822e518a994c04726515276009801b0105526e008801901050d2686f8134867b0d2419e8786a9331264055549780ee01ec2d7549588ce041428d549387fa106aa48c94f125a195286cc13721b2437a90fc04707ee487a1a5c24d0d450cfe09b833f06961e1aa47c7290cc952360b19302a9170d0c8615489812a025c36e54878c7a106aa42c4b901814c162329304a9070ae405f540584765012a40c87f037951fe25b80c0a8fb0ad405f54498066059c2299448a8f72ed45ce83c7185910ae1fb864f085551e60ba9290a8ef2cfc5a285f116a5511607a90b6a4fb00e407e8082898f131c26686dca337135423a84d3266a1cc4a224d838f66149c3c787d712b223ac2af4d718f16201a1ecc3d924f934ae6c18d2a9a871bd46ed4d2b9a8635c42eb85d91a55360e6c18d428593466c16494750bb62f1aa3acbed059317442e98bc285870b0c16486dca663043c2a49330a8e715540a05471821e0ccc095546f84560de231dc63b06b520f641e946d91660de2a35c07b00f210740158204a53f00d40b0804308ae4a7aa34c15d022236ac09f5467821e059c2a28da9825a36a42c8546584620de2a31c17b0269428603d90a083e3089c0eb81f0a8c309341228644a623056c0869310a8bf4a9c096545d81de4f72a2dc5210a36516637c84aea8af026c16180d8a8ab06fc872812ca14f041c8535453806e113c8be5451811602faa27c34b1c8951365a98e9d96760f7459b4e6b923a24b2714c099225d389e7138e6b1d3a0cd47144e1f81c6387a945c7050eda4a2a6cac66f1b29368619881650255354e0ad8d51821a04fa6a7c6231a9e36842068d530cd635426a7c6710cda353c2068d9aa8970cd40f65449a2fa2184096544781ea511604880d4a83350640de5443807a00e41545441804204d2a1fc08901514b86310862725c150f60bd85aea87704d41aa543988c61072a1bc35506d638ae0b781150269389ea1b8e2b065e389aa1bc331066639b2738c037006a39c2a1ac0e901e2384aa19cbcd0cda2f2aa18c01900ce02c2a17c09101b150b60c0942b88ba16baa14c86d0281509e49c88bb07654e2e370938aa2eb18843119174827705dc09d4da18c42188c6d08d9d9b2e19ac6ce542582c2154ca11c14111f21642a06c117027145d68ba940d284319bc3388c26a83f03848be541d826601a4561541b909206faa0cd34310f5505e31086271631377ea0b8dd70ce2377aa0bc66d0cde3762451d09b114550560ae8140a82702c40108136a8232fcc3368bf0a81f11ac351540d8c42188ca05cc310cda30a2a04c0c909b13b3630486071d99501e310862508394c1e65980a8a4b3266c4cf8082a4af118420d4b138eea1e0c5894ac380762b0a751ce7b1c620ccc75151758c42188c76acc2b187219ac6194e4582f204ea711c6210c462fd45f9866b17e122d623081010942148a44fc3dd116a2532173c89f05cd35ae080851a9a3306540c8912e963309141024b0b902a358c6b54ae59d8a3b542aa8e4495ab0bbc3a64ac3822e024c8974a6d8c42188c532c07f00fa1a8252ec1070a41261638687af2239260e3d49256930317bc2f28d188cbf117c32f40538086014c78b48419082164247fc83d11664312465c6c10d920b52320c333069f04dc78a41c78e0241fa029c0451e5e011c7a4805306be3cec0e387a30f5218e47a6864108be11647a8834f1e8919063d487a3008a3cbc0238f490ae23d1432f8f51069f1f443208ad51e4a151c1a78f148c7305d42b5836388ba16aa0e3c0451e5e0d7c79d8053008e3d248518f1506c63d340ba856b08ba16ac82787a10fbe3d141ad81c71ea10d8e8518f15008a3cbc1af8f3b00a6011c7a486390a8e3d1422c83628c7301147978a5d06663c941ad863b0f423d443e88ad486c7428c78a8053008e3d2482783fb0ae218e41b18f508cbf09048ba46418fa218ac58c457187f610721b2c8cb11fd0d8e02980451e5e0d7c79d87d115aa29b42a383331e8a3c94320841c838f3c94199862b14c9014e0228f2f008e3d24711805302ea15ac22e85ab00960d941b1835f0fd219748ed4053808a3cbc0238f490096388c710805301020d941b1821900aa476a029c0451e5e014c1af8f3a80a70dcc0298f21008a3cbc0238f491c4638840e3807b020a012c1b2836321d601543c391db080614e432f84390adf11fc26c41c786e6014c79081711e9a011479780471e92012c7118e2106ca0d8c57290eb00aa055c0e38083130626142c18980838f014c7908f4f1e9a011c7a4845b1e9617fc0e68ac280ab) (ReplayFast.packedGroup 6 0x86c0f2559f8dd21e4c318559d8b82170c29b959b890a00b2accc535090616faacbc1f503c956563c086dca163144485855938dc219c4533892326fa124c39b50c5a6ea261416f82e112f64314879804500820afaac8c3c916bd43164c2897b14ce4df44bc891b26ea19c43d7958d0fa605b4a2988b12189563e39184d8ab1b19c4ac5d2d91309509e3fd9426a6eb1c3437089850ce24dd2ac4c2512395465e3959323044219a48cb558784b641a276dcedb2371561612b86fb0db9560e823932308be10e2ac0c023004e067aabfc6c12afb1da44164c9d8dd61bb464e557b8dd61b84698496390221b1c4b153b3a7661ce2a78c3c529e155e695a8984aaef0f2c12882dd20d6472c4b8c89912e14446888911c9acf14546b35559839a0fba9ccc30d078a4e62a78c30d04a60ebc45d88b9112e22943cd81eb23960cdc16d837307d536563388d94a923187ca4853678d324d9a1b2c44f06c951560b19454a43f111490f496982be53c219fc179067d099e1338968a69705949a552f78c424bda27cc16b09f1476e02791daaa0705b4aac54b7822252da9c6d1432719529e3d79502a8fb17f4a53539b811651f26c1c5831b054d760b4935c8d771c649cd43ad8d760eb2996c24d2659439e01990e692d708ec4b5459588ae165264ac04b19294f061c193c0a8e30594a3854dd81ce5372a3fc0e728fd5216073948488571144215547382c251caa25c22728954bee07092fa841f08b410752fd88ca4bf2903c7b1240d55d623185aaaaa7117caa95551848e5542986c2472619527e0bf949ea90f1194a4354958c1a52520f6c22703d94df6370937ca64f0e1c99349658e2a259232cc46b0cb14eb637a93aca5e3119497852ab8f964aaa6ddc2431b7547ce3da91f292bb1ed44ae494982b625223f9c7b50fe524ee3e0893a868f00ec1a34b75970a2dd2aafc0f52abd51160489444aae705dc98540538082014a2b8c4590ae150be07a942ea487118ca0352258f52490a362c459244913ee36284faa1d3116487450d5807a4352a9dc73101a60b6218cc3192a7536a60b38da8a7870c4c1c193c2aae31a3cab7c7a1110555b61eb8810aad711ac2d7556988f244820d1c2490345559e20d802501655596234874904961a9aa27c179289d539e20c94e70839558e08080b6aac3119c2d5544fa89e0d22aafc09125da1cc406a555d835a556c398920caab706b48f655598fa20dfaaabc22d0c56075c0f755558f421912a2bc0f901b2515c04e42cd84c60b3404e55538cba10ea96dc46525b5554631e8204a587043c0b392c2aa9f1bec3a7459582da1f442ca554d81fe48b2488c6d10db61372000c00100060622426c84d1221552e36086d1054555261fe8418aa8f425c6068bed0bae305aaa2c7bf0af9550e25094c0aa8303ec06c50a78496429aa9fc0a1013e1b72a9ec10704961d2418454d78202535aa9dc317005954e607d851aaa6f1c8c23a95358df21b72a99c199005932560b88c9486cb0d942075531858603e46b453c186264f02a97c76f0eee1faa63dc45b087531ae63d8c6b0bda320a16bd2cb02224b22002c85110ce0304002813e859f0b5c36882ceaa5b187c3859140aa571a04991552988f21c0c2df876f1019549e12b82ed11960a9aa8ac7c12a2925f64be8820aa4b1e84877552385da0faaa90c315079a41d2a8fc6850fdd542ea8584a6aa3b05c40ab85370b7d5416a828f99168d546e1e48bb2895312a425686ff0ae1546661184792a1d544618d9514aa0b54142eb8f9916a1543607b91ecaa0b3e645a054fd8706436a9b0c77106d549ee07e922d812642da7ccc1cd1f32425ea7e85c90b9a2fe27ccc1cd1f3230340e681c903962004a86950f08f244842df876f0eee1e0429b85352a0a4d84a8895190f2a272c4e78bff005a545c5d9922d184a170c0d481a724f6425c80f85451eed425e1ee9097170149ee0e68c2517fe2f742f9927aa45b435c916882524c22f7460e8c1f184248663dc8583243154660e68beeaa2f1e148bd5515871a0daaa89c6e326dd54460e6950f08f25442a81c78b27dd49ee3bb8785039a30945d98bef17fe2f743ca87b70e32540c610858324f5540e3c281cd2a06544c9f786e90dc6306c3478c1eaa270f0c1e3907517355416a87847922425414a88c1950b85543e5f785db179154360e68c22aa0b169ca82846708c6542e38390b70961542638f8662a4f744ac4bc891b24f5540e3bb876f0fcd3e667cc85d70baa305c5e984792a06541e3bb85be91ef109c33688f6aa07175c0e681c91052540c62155058b4e119c23184a6aa0717542eb8bd308f2540c98585bf0a5e30242c085e920823e1c2d3854908c640caa81c5d50bae4ffc5e94f9997da2fe42ec8bc308f23e62a80c18929ff21cc42d4f998392170c2df930b034e1ddc2978beb29fe3e647c38d51821a3542a7fc5e70bd22f5c86b8bfaa9fb308ca7dc5d117dd528622683f7096a5282989c15b262553e626a905f2982434c39484d8a9ef1064a6083fd09a553d665994baa9e71bd4322421184222362a78c37d29df52bc09f54ed8872523c21e5317824a4c5aa75c49729d3021c07080aaa9cf1bfc322428b85161b72a5cc3f7297153962fd85b50be9538e0eb820ca9c300dc226917ca837506c05554df88ba020aa6ec08b28fd536e22d84cb0871)) (q (ReplayFast.packedGroup 6 0xe0cb6856dd87ba0c4c4b6891b2b9a0dcc5a39239aa1e272c4e78b8108f248e2b6dc7cf2dbe160cb6d96dcadbf5b6c5ff55238df60a929f1c3d32a4548e6acc85c30b7e06540c88777005a48c610d8368a28b1e1497984830b89420691c831b21ae0f341c1925124621da43e593e3077642043648355228a38ac1b356dd8b4a407ab6dd6d32a8d5b663c7858f06ee1f5ab6bc7072dab0bb4152559bab32566c2df56d3aad2543ab68d50516ca0f4c1f656cf8cda2572b10c61f2c4120964128c24ad9b19b494356cb8e26195244dc3c904a61bc444d56c9a0ba4f8c11150d7a78a0c6c1e6896b870653f41b48e2b12d520963e390d70f8a209460f8bdd17fe48644138c1c9baf19c46eb41f98f5207e41ab48ff846a23fa915c7b30b06149c47a891b0ab648ac82956c792361e3c3d8866f24ee14ec3e952c187924b02927c30d249e4dbab62c25705da5712addc6e1127156de10095b72b755b0e07b80d6ad83040c11e8308a1071f342979082a5e70c74979516da2421b3c8b656bb8cd25aeab5fd5632bae1d42b5ec19703195aee9918c1cad732f242068c1aad6f0d043c356b588c2134ab59c57d08ba10022e3c8010a5e1f342e355a3807a00ec1ac45c78f4e4c3a0b7c16f2b4507f64c285c72c2d07e60fe81f9044533de2068cf6ad63034c16756af9fa21084230874aad5b095c37d82ef2b815aae39184ff0e9d5aa638d911c8a6b463429a85c4ad4f41344c256a58f9629fab51c23b04455a8638686e322215a7e338937d2d3b150c3e9569b90021c9486052158cda481c90a895cad3306dc0d99697813203628b3c72522cd5a5680b900d0a8e3dd2ac2c7252b095a4e23185aeac5f15dc2ba85310875587630f84732c41516e45b961c8a6b14d429b962f0db94ace03a803f007201bca2d92b2abdb1be427f95ecad2313fc23a84aaad1b04f4b46568f84165912b46c37321b54aa6086815b25514e260529388ac1755ac235960a9b0704f41b98d828e4f1c9c331568b8f664b3c829526b8e0a4a2c935568988c610821d1c3a312715a1e01f803d0c954976293925cad0b077415256838a1e1be423c84acad03176c5ea567f8fa6150c317567d8cfe4c8a93bc61f24ed59ee3ba831b225a064c6ab818f225d217e42f88e8acf3522405a450b895a142c25756778da61e1ab3ac19727fd59ce3948662ace30c643c347638d721d8c1d7566f8cd24e0ab36c4df0c2159ae09e820b06e14e4610e9390882318ac20856698f424f42b33c4550db159963b785c4acc7174460c5661832e44b2b2fc669080e41fab2ec45509ed576627e95d8acb71ef433156598ee21de43f656578dfe5552b2ac71d1271594e25a86508a7b1f4c29e937caca319a4991564f809a013c3334dfb8e1637eab26c18522b5592e5e79569180959262e88c12ac8f077411156458e1619bc3d88652ac8755a45d756418bb62ea2b1fc0c12c7b347c0df541b811203a4a0d563b8dfe41fa954d2a9027d439687281beac7319bc3d887d4ac6f1bfc32356358e1e1ce2afdc61f2bf5437e86f8138ac670614b1855a1863a5682b18c47f0b8558be131825f005958b623f9164abbb1e6437295dd221158ae376862eac531ec432856278416194a421c91b1085589630f8715127125ae4b58350ac4714bc3c356218e2a4502b0fc02b082a4f42b0ec1850765414e3c79052ac37501418e9154ab9b1e3cae656198e6211fc36e5617881a4df2b0ac0930349584e20e84b0ac2308841b456098ce25822ad7d3232b5e411ab07c73109a5414e3d99052ac1b01fcb05c07d0d4d582637386311252246444c894504fa1adc39c5607a7fe566484e56058dce07ac338937f0c621d8472456038dc219c439b560189c61cdaaffc70f0ce21b8420684e326fa57f69c08736abf71ee44a85253a1e6248c15d87390416494aafcc20b06e60da2afbc9191085565e18b9596abeb118c20c559784b2565aaf9c6c70db60aa26f9c4751be557c601e80390541122e245873cabdf0094014819ca4bb1ecc92e450b8a161072af6c475095942fe37c90be816703fc05955eb8de624e20bcc179261557a623985bca2d71c3c8b54dfb8cde1ce26f9c4fd09b137ae6fd8deb0cda37ca6fac6711be9579e24f84a50db95796491873ca6ff1b849bf55e3a91202c2af0d569033d577e370867126fa57769c08738abb7211448f55d988ea4592aebc0ff016d107e36086cf094d0ff61fe841eabab1c4439c55d38f7a1992ae8d3d12b6e106289bc025226d018e03188ed09ed573e322864908b20fec37f8418ab9b1ecc2c187d6ab97013c21a802cab9308fc11152238b560d8c91155c782ea055aae2c22126a54a4e3e59292ab2b56542df4de98cde37a2ae1c2a7294a0b3aae0c2a7294a49b2adfc04b009206daadec2d1231e0b62addc6a50c8956e62d5817503020d9aadbd3d101021194adb5145a28a088aadbc2010c8956d63d8870b0cde194c90a87d4ab671fe4294894ea4331e3c90c55b181a606d29e8c64b27a20802a1dc6f90e4611d49c3d0ed09a651142b884aaa2cb1cc48b252df84c20f02840c315270e045c84092df06a94e1e18a9387040601f4122943aab5f093422f86a6ab5b0c04ad5c6fb0ea156a60b98156ab4f08843e5932306d219a41b987d4a7231cac16893910cc956963348738ab4704540ab55a184be) (q (ReplayFast.packedGroup 6 0x1d4235cc909121a25448ce86b907655dce2ea8b90aee32e442ed8ba4aedf2e442e78b98aedb30242ed8bc4aed71aac9b753858dfa5a1a12ec30107a648940ff93852a96251c12e94d72b595da633f8646aecf034c84f53b18dc219c49ec93b12ecb1c3c2748736aec71c2c39b57618ce230babafc08b10ed4b3e30e92cf27b14bd608692f4aebb09541d7516b8dca45aab01c70f09d2580ab9ac7c92e695d6e1fd841a95ab1bec3928ad4aeb313a439e57578e1a1cda8fcc71923f1430640086230e564302a11c16128455cf6b9e85beaeab1874375974eaea71bec76957518d9e12baba7c7fb0e36095449c574d8ff6094c373893889e713bc2798840a7b31e349ec526b8ffa49aaba5c5050c295d2612b95c0ae7b1bec18086db0d9e1214b9e82a6a5cb1bec972574796d60f145d057458a0a45ba972c3010542552c972574384ae0a8a972c2a325ca56b2936c0d305da1cc493655b1839a56c2ba0c2f722295cfe12b872505de0b4235ac6b50b795ca62879728ae7b56b428b80b0ae77138c6af57398dee3b4ab9bc4f127155cd621b857c96671c8c37c8b32ae671bdc47e5731839a18528f5c5c10b861dbc8f5572f8e3217cc411572d85260604309572b8d8e1b3c3a657298df245ba149c6132ac21852141c28305261b72b93c50f0ea55c962878614aab30bdcaac4c4f8bb62f3a624cc492512313ab36c7d30e6e15fcb3644158dfe44e40168415094d14f648d878f0c3a14f29c3c475270d5c8e1ea97218f4e41ba935c73124d514f629e8950a4cb188c93256c7ad8e202ab4fc78f2d3d5c2e00d970aae3f21ec0e0571d8df61d32b04c71f2c11203e3c7840d101d5c6e3828810a5671be495957138e3e48aa959c03f00725a449594667ab96199ab85c069026d5c0603b8308880b10c420256fd82fa074ab71c03f007212baa1dc2ed28755b86b718984a4cb14bc93256c78ede16fab5dd6f51309586e33693a78dda4e9a0e1c3d707dd07060e0805903854e4612f9390ac2f0f2c88856098dea5b82af5c4690a3550ee12b93848a7b1e3c338853c901f19c4407937ca7a31fec12991f988de57aa75cc5270b063ae44a851078c3a576c8844de38f1e47e2412c66f0ca119de3d791708b8f1e94325961b27a1147e28f8a52877319dc2e38529104a1e3c5d99067278a0c6c1e891fd2102093c5b28b8117360f441dc90ad18350ee60f586ed0c3a0ee4612871b0f5e0f449f88c1f2c12441a4e4c70d14a5243e17b8a708cef20942e385291bc62ffc2c19325184a243c5cd830d0f9e16943fc878f0cee307c386970b14a60f744bc8b8112365b1cb5d90528cef27344e4873327e2486c1e183d7183619dc5b24de3921e2e6c18689cd13921f342e38529104a1e3c4148c252e02306c6f183c307ae2d9437696ed0ced378e4878b9b061a171c294878f0ff21ebc30e8845123e56cc4ad8de2a4e30c045384de38f5e20943c793f12d3e307a487c82507aa0c4c3d3838306aa38ac1a9836724e218a41ec90d48bbf13fca1d45c7904a20146f196fd0b8e5c4c5ff870d0ce21b84829896112b2299c491904d2c2e4df439c87372256102c07984f711ce243c2ef571988f2129ab8bc30d2d155c4e9928c24ad171e3c293968a8b8f30342e38bb30636455c5a345c7904a3034b7e86290b8e378cb8987af0ce21e3c3e78b9b065226141ee8b81168e420c87c81550afe108ca1683670fa608844b08c1d12621fcab8ac6230d3a3b92b89cc0d22da30922e3c7cd06261e9c1c183d50b8e0d541a9928b1c5643541b657118dc20b74943970f912a472ab39c7cb2ce5531e04994c6ae1b0c3419c570b8f5e261475c9210ae130b6c1b983f0ae0f1e948f05271a4e2306ab82c3dd13095c0e0f59287124a0ce2b80d21b104949c641291d98dfa1e949384de3adfa378c60691d9183e20949f883d117654e1e39184ff270d47668ec8c1f104a5bde1eb93f0a3b3307c41286f724e6202c3b791d891470c3412981eb0766228c19c51d98fee18743c789c9139a2d945cd96f704a61bb40f5852717fe418c5ee87190b7e11b423c91411792247c8ec56ff8e3e1f2c9154de3adfe4c946f156ff905630928b7c2f722dd5bf6412921b1835597e2c185270f1e23bc48d965f0a955bee18687af25d30f7438d825525d1597eb2f9052adf354fc0ce560985ba4dfc1939608865319c437087af0f1e25ec4bc96f514ce246c31883290fa922c646b88b0a20f1fdc9d189510b66441ab7bc3c50ced5bd6338861d0f5e1fdc3c7897b12f2299c48d853d12a15bce06987312de3459436d82d4addf1bac8ec910903ce19a4aa5874caddb1ebc3fb861d0ce24e9a3b3c7f70c3e1c4c9d14677861a094c3d787f70c3a1bb40f588a10ece299c44b88a9233a4a1c8e58281066e0ebc33b867501d60ddc1ee82e8add702e416c56e98766426c48f56e786260e0c1b456e584c60b62b71c977116e4e62b70c67f0e995b7e38e846f22815b760dd83f0acab11ccb2a56db81a606dab68ccdd028520964128c22a2f71b4415344c389be130a412d547104a0c6c4e589cf22f62d1a91cc71b294d209641295472dbe5b6cb688bb307ba48e42ed92c117922d945cd8b81078e4dbc8de86e31836307c310969aa47325b44b3891b209a57348958373168e2f7491c878520c15b465d996db2dbe2094aa396dd2582) (ReplayFast.packedGroup 6 0x246c49797d52ab21dc43b4920684e75f54bfa8b4107721ebcaac87a70ed21d941398c512f865b9c648820b0cda1c4c329892d125e24744bc8de30cee317cb948c9284e71d9413997d52fea2d041dc87af2ab21ba48de94a712de25b4389870d0e32299c48d97d52ab21ea43d183250f121da4b7394fd2d1a38ac2048c492f86323463382f72f7d102637486690cbe567c3ea87d30c5e08c42c6858f0812151c1bc88ab11a210a47bf4765aab25f5413987af07ba1c6c4118977106e46f4bf9466588fe563a1dac38307e50e9e237975484e71e9caac97d516821ffcac687af064a1e245078a1304e623fc64942738ffe1e9cbea955916825fd41dc958d07861ebc192878912d6314438d8255104625ec4bc897711de23d448383b50eca0e9c1398c5f0df2143c1c98c690cca57a4640466588f255a42538c79080e160c92e92a90a9509cebea87af0e36208c4bd8a67168255643d387890ed25bbc6f187992212311c64882730cd21c7cbf18664876b22dc12a97d50f5e1fdcaac861d0f4e1e243b789512b66149c1da8c8118f20614ab485c518be5bd6236975492d71ea43d197c30e4a5eac4b5558d87860f741d08c512dea324c1c197788fff0f0cbea839f2fea2d041dc88152ab20f243ff83a1166a5bd45a6944d0df60c0439297292e911ffebea87af103e25ec5338b410f12556437485db0ba20f0cbfa83b90ede5634bdb87ff0a1e5cf45e357b7afaa2d043d79559103e5a7cb2497d516821ebcaac881f2d3e25e42ed968d2c955636bea87af103e2d04aac969f0bb60f242e897f507722dac5b187a90ede2d6cacc86f90a1e11e483b9775094e5534bdb4de184aa378247fd5f926ea56349c5858d0b1e23fab46d7d50b06149cb4656f5adea19dac01d08118a960061e48bacafff082c11096cf1b3d5ff61c88d86aff749445c255f98f5e19dc95a93d8a40f5b3cafc9206989b4c8c6694c4998923132bfccc5724a23142bfbc71b10355fd6bf897f38f4e2d42bf8c5d716815fae3db8c06872749c41c948218e460bdc3a796e70cbe0b2c26b45df87ba20821c9c7a90bbd0e463d487a30ede1db43b587690df60c04af883f3067a0e441c997eb2a96359c28a874d2c9e1a8ab77c6fb06020f4cb7757ef84a224dabe9d7d317ed1ffe1e983010ffe5faa966c4372e6a48cc9558153229d1ade410881f0d6e4b32bf6c6db099e0b62b35c2db05a9158eb358562acab0954b2a57eb8df6552c3a8430f821e0c3c87857e98ede1da42be57e78a0a58b2bf2c6ed12715f8e1058de092d71dc43b4896aafab1e8cbea8bf6991f19ac64753d5879a4f52bf0c38307d55f7e3b897aea4431ca43d487a30ede1da49ef84370b2e4882bedc70d10415f56bed85d12faa1e8c3b7923518295f56bea97daafbb19ac81557db8f4e1e8c61f57d5afaa1e8c5fb57d9820e1472bebc76f20c15f563d197d38bb62f42be8c66b22115d8e3359762af9f1ea43d195af2f81594eb298736af9b1e9c69557cb92da246c4b789310f621e243b887690ca657e43ea55598f5255645f857c98e4a42fabe3c76f24695f163b490d6af870e0cbe0c7710ed25842911d2930c72411a65bc7a30ee21da49118385196d36761c1871f0f461dc43b481cd22260fc4bcb8305235a359c3438d9d0c2d5efe2828752af7b011c02296caaf7710c42be57b98bae0ee2bdbd4cb0ea55ed61e683baaf671da441457abae7e1bec17782150e9a1d4423486a2aab35eac3d4876f0bb61744607923517950d16aac83452e815ec63d8921712b95ebe1c19112ad1b1e243b488f512361574b4687d6af5b0f7488557ab8f4e1ea461653e387064f8abd4c7190be2206ab4fc97b12f2299c48d969eabbf1b8433895dea5b31ebc96c867691ff03cc47f55df8e72577c4a2854312364f626cec3630cc536566ca8d9c9b33368c6d386711b3137b6337866b1bd95e9e1948676ad3f1ebcb4f57a58b3249e2bd1c45d08794da6386936922e10ba61748235046e1f52bd0c6c1105952d623494b4af3f11fcbb3579d8bd25e6e3db9170af330b6c88a579782920e2c1b557958f5e206abc9c3d723095e3612f9618ade305543e6873101a6423c0db96f12f1a086c10a9791257a15ec2bb809f085e1e1416a893d06d55e460bf808308ba5e3e23384d4af1b44348aa953b0862098c97956f181a61cc408281032de14cde01180270349427e069847f213a10c484f488f90d6223c99b578b810e02fabc4c2952a995e1e3cf880aaf0b3ff47b485471fed5e0e0bb8132a2e711d427f84a6a2cf1be496f878322e6459a91ec261247941e6052907892131be4484572f88e224e2b66c6ed2d995c563109714ac3b1fe4b0e51679006459a208c4510821587e37f961eac332004b0c50bf900242faac7c5052b1d540e11c9502a73703949cd543b87a650ea959c7b72e5d4a6e87192b2a4cb200493247998f324a6ab65c7b52d955a4637c9690acf71b54b3d51098f324422943c6ed250d49e63e09278af031bdc93953f78f264fda907c78d241d5d0e17697429c931bb494381eb1c915dfe37c874caefb5a6407c81b6aef75dec40596c70ed21b3c416577b8d821b1ca83d507105935062e885db1a815de617b83eaaeef119c28d557d8e421f0eabe91e08e4f1f0c39357758a1e12b4258933508ee532c9f5490d88f21c0cb6349098a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc66445b3868a312cbea87af0e3631bc2d9911d07ba600a2d9c1d908125564374861d12f642042d9974f18a91e8e374861d12f617042df819708da5d3c5d644098f4e07643b884091b1217bc5808c7288131e9c63987a703b21dc43b797af1afe17cc8308d5e868b1e9c5fc876903b22b5c5828b410ee21da41c1836904165f54aac86e9055a1ebc3c481cd068a31343d18d870cda1c4c20496cf128a24c44b0966c989b1dc4bd781d90be217bc6ac95d90ba634a2582cd81070617bc86d8c7102aa35e256bcad72f862fcc47fc8ff22952b5e9288bad16822c144b7892312da076440c97d52ab21ba415683832f8610246c68ad72e8217cc6cd8d5d0ce243dcb164b05aab21dbc8de83c30b7e5f1c36386db0d9e564417695c092d719c4b004393a576452c21189790ae6246c914434da6462fca139c72309a5076613981d921022eb20ecc1d904e62decbe1896b17e5076658297d504e60764aac86e9069a1ebc3fb861d064a1e2438d83dd04aa206c862897b2caa2f5c1c98bf4960b1dbc1a6923504e62fb256dc3dd26e92b5e3b897af070635ecbe08cc890430a04075827c8f47332cbe18d8484e75f540ec97b90ede09cc1a692352faa1ebc0ec87a310361c6c38c85d117b657645bf47a9a8da21ba3d1c2732faa55640ec8977106e175c1dc91bd07860e0c0e683ec8b1b1e243b8876f193909b63c487712b4d07663fb97d52ab218743d487a30f4e0c943c4858d15b62b5c4108d5f0e322c146c48473189a36646d186770dc257e496c897b12ee24dc0b68a6712464df431887370e72113c118826d03b213ac6e24c4d8b1a1e9c1a682732faa1dc4626857f198636442c28b00998707342878618989b0d342c687a71042357c5828d8904e65f543d795590f121dc43b497a912f223d448d87d30cd219b46cf8c490e3e3644331842325a62c06bd78d7e904312cc3d3858d15ae2b6c1a684872faa1ebcaac87a90f461e244108d991b4619dc370870d2bf24b644bd897902da299c491891b26fa18c439b8739089e08c407986d911d24ddc27b482187260d322c6c34d04e65f543d787a90f461e9c3b6876b0ed2330c2c686f916022c146b6847509fe54dcbef8db110425a3466b89792fed2c163b7923506992c062c68cc304e65f543d795590f461e9c3b887690e322c041dc9207103625e448d91890cd219b458293d527d61694662968d1b7e31341ee901c998b346cb898bb6960b5564bea8b0107721ebc38c881b12f2246c8c4866d04e61e9c3b887691ba25c4c5824b01869a09cc3d387710ede48d45808b05af5e36c2580c76f04e60d3491a87a7160e2c0c38c97d52ab21dc43b485830a4e23dc6e8871f18921a1c484979723591636661834d04e65f54aac87a70f121dbc3b48cc50e32331c2fb9235039a2c145808dd30cee1b8433895f925b225ec2bf858d0b1e160c53389231b624df431887390aee151c118945d0296054409a8f5a998f09ccbea87af2ab21e9c3b892072bf2206c4bc97af2d1a3702662c2732faa1e8c3b88cc5240e4104bd785a4998b330c1a697d52ab21ea43d187a70ede1da491a8dd31ada19dc33895f912f615fc2c18a671b624df493185770a8e1a747158f8499870d3413997d52ab21e9c7cc85c90772319cb928c3a993b444c1b987d712af15fc4ab434d993a0d341398cc5068a0734bea87af0f4e1dc43b497af07065f14b738cc3222a082c1e182db198e2e2c6688d331a3533463d397d5069a33141398345193a1dc4bd781cd19861da4a7e813d0786331c5c5871b0f5e458c92e4cc7afaa1ebcaac876f0dd217448de94a712da1c6438d968d198e41846684c9d869a09cc662834516f6331413981cd2faa1ebcaac87a70ed21c6c1c197c52dce330c88a820b07860f4c16d8c9d294e3454699c3dd1bc1331691582732faa556430e87a70ee21dbc3b4957b1a661bacbe693d520c234546af8cc508de25ecba789312dce5ffc667557ba4562f0c2ec950e998b5f543d7919110361c6438d8d5d2f863312915d7d50772175c91553ebafbe09ca915d7d507721e9c3ffc5d517a50d36bea87a7069a1ffc91583b927d617546aa53ebafaa0d34bdc922b8ffe0d343d38d311b4617646c747ff8f4e0d3413997d50f5e55643c4876f0cee1b8438686712bf24b644bd837312461cdc39c82db240e34ac83087ff27de0f0c7cc83f2a40f162c1dc434d869a1e9c16447ffae7634ca1a6c273039a5f54aac834d0dd21ffc852cc4f17e91ffe33b870d0ce21ffa1a6c273039a5f54aac87a90f461e9c1a6957b1b46366433b870d0fff57e44bd857f124643dc30b434d84e60734bea95590f4e1e24661834d07a630ec33b86712bf225ec7c387ff14ce151cb154cc387060fb2655c6ed21493286533861d0dd65bbc23790a5188d323662f8de319211ffe4bc891b12f6299c8849053194255a46554273a1021ffc13987a71779319eb4f867690471ba43d7882298931c7c9f54a13aad22cf23ffc27316821da43ff8a1321ae2eda509d7d52ab21ba43d78789104719b44119190941f10c4269496ba32223fe2048978904725ec4bc8a67123659fa3ffd7d52ab209cc5a087af0ede1da4be187ff21ae4184411881b12f25a7c5dc876921ae5f5438f922b2c865902411c7190e36330a3ffcb410ba209ccbe28bb08ecb1dbc3b485728813) (ReplayFast.packedGroup 6 0x5f82648c75b100d31363dc8c4c991b032c40086d3090a59c263cc8012cee1712636c21f258d31a69cc90652565318624080cf09b9317e16e916a98bb1874add4c5b8c3a1ba489f91bc907320e41d94c598c4618843514a85950a31643ad92e698b344743ab8a8498af1b8c4034c558eb60eca190c32104ca0f02628d489015d241618d80cb07060f341a946b5a09a241429585ef0d6a294a626c7152205312e3da93ee988f1c349f74b05812600b2580c8012c452b5e1eb971a956f06cc04c81b6942b1f2c394964f0442034cb169293059e05248534a11819600f401d835691ef358c6b047a781960d4ca2783588ceb0c4cbd7462f8e2a23da205c40b0cea18ba065d7b3019518ce3d984270e2a18ca065c0cb0f4d25ae3d990fc92bf1c3c4b547178afe183a2c7c7170ca10e4630e8caa8197032c1c896810b1d24760ef826887230e442c748ff8df2143cb8c48b1850e500a3d3c0cb17f51e8e3d9921c8b67179c5f4458f81961e9c6214409835254321c8c0cb0ede48d4b314345a41235c2136d08321f211744af41d98f5e2b5a065c26d01960d140ec87a70ede5f7c1c885f308110e46bea839101960d140ec87af2ab21e9c3c4876f0ed2163c2c185e9077248d43d18d27156a2adcb73880f041635d42d98d9d1ae51e8e065876f068a48d41c885db1781163ebef80cb068a1e9c3b78409a46a5db21c9c5db246a2ea21c8c76f20c2032a15fd0f722c909b615f839104da1e9c3b490d72f86315c1ee8c5087230e4c15fc391057d0e4e1c982bf068a5f543d787f72ab218743d3878918be1bac20487192bfe11bc88e8c9312f6328453389392ff25bbc1298c468813032c3d3906318d10e4e3b7923501950afe065876f057e10243d382bf18f2176c1a242bf81960d140ec87a70ede17cc91a82bf20c2316215fc5db16a109b61c983452faa1e9c15f8c790b0609b215fc76f068a032c1c987692dce082c15f80cb068a5f54aac87890ede16cc2c185db081348d462d439381960d14bea95590f4e1dbc3b4839119225b9c10592352d9e39ac646439181960d142ed8a12857f48d42ed8c5c84db5f54aac87a70f121da464883912dcd032e06597d5068a076415f85e5077217bc2f8826d0f5e55643d387890ede1da42c78c69142228546288c79081242046488c570cda0f741c9458f868a174415f40cb868a0afc13687a72f86032c2e88c9081971da4b738215041653f43b88d572ab20d14bea96cf125a24746f181d90bca0ee42f785f10f4e1e243b787690b6615fc2e88c691422317c63c87311be605342b980cb085e020a204c76f2442141496642bf968a09b63b897af057e0d142e8826d17fa07642f785f317b50e4610585b284db5f5415f834503b255643c4858f0e62034c13690ed0722160c2f785e9077214148b284d5084622c42ed8d3f04425fb21c8c58f01a609b487697d52ab20d143b483910a0a459426a804f090211f439897ed0416086c110843d00ea00b40a790db06e648546d785cf1a690e462c780d304da43b4be6426dafaa0afc1a297b90b1e12ccbea82bf07220d14aac83250f1217dcaec826d0f4646f44b7896d14ce248c48d84092faa556469b97cf1bc636f23d1c3c90bb649b464f426dabb217dc25997d5057e0e441a281d90f5e556419287890b0617bc3d1826d079223fc56bd57927b123fe9368cae84db5f5415f95590dd21ebc3c491bd222225b4389870d123609b46e747a38fee1ebc3d183a1237a25bc4b68a671246246c2048d408f47149c2c192cf1a81163ebea82bf07220d140ec87af0fee556419287890b1e160c2f785270f4623fc66a870d27b24b3c4ad8959106e41348de83a1223923fe38d825507ba431460947a3afaa0d140ec85e907720734ba5458f857e0d141c2c5d117f90afe1c881d90f4e1e8c2f797df19b20afc6df838519a60f7447f438583b217bc3d397d5068a17942c783b8857f07642f787a7057e5f0c66942bf8f4e07642f797d5068a17941dc8ad70f5e5564192878904aa0f7488e897b057e43146e042bfa1e60f7412a87a715ae1ca457895590a0a0afc87684d92dea34e215fc7290ee21da405c80c9057e082c53f92c70d1242f41c2814906d92b5e394870d0e36370466985050442411cbf6916491631ebc58046338cda18ca3d1d7d5068a07643d3877107225ebc6d8876907060da4105858319b255643c485b31ba25f043948cd7196e0f7480f45b38cda5ec22c7d5d90b9e34e2204c6e90f5e1c3433885db26fa1ce439b93d92b3e1f54205822f01e6163c27b88b106f10e4684081d90ee20e4420497af1a2d10261a287a70ee25ebc2e88d1a872317bc5d8434583b21dc41a285e50bd20e4463797af1aed0e460ec83450bd217ac1c8876f2fbe41846ac439198c2418c6364345afaa1ebcaac861d0ede0d1420486e9072216cc3d18c4b0e360f7488e897b2e9e11b42df47a38b661da486b8c548b6742045d683910ede5f542049559068a2dec3d7871b0f460f7488e4391afaa1024aac86e9068a076419287890ee216cc56b871b072236040e690811a222a8c12a83dd07920f0c86297fd19490e462d981d90ee217bcbd78390960319b490b87f287231dc40ec83450b662b5c38d97d50812556437483250f1235e40e690811a1e2a8c12a83dd07920f0c8628ca3072235f256bcccb2f5e)) (q (ReplayFast.packedGroup 6 0xe0c65f4db5a82e36d46844dfd8c42188c12684650d450d161a287d49bf309041114df188d631626f4cb131be132fe6de8cbf1bd134967c28d249bd337a45898dbd1be31dd43c1836b06d205c436586210d86188c3a8874d08d2041412093670d4537a66de8cbf07e1371617b83f09a471dd43b687ea9a0f0f4c1f94d018c42189c01e82432376080a65ece690c563a2a65cccb9197a36f465fc7750f060c1417b914306d132e665c8cbd8cd21b0c6de86cb0e9932e61b98de91b7a188431182db1be20e0c1f083011a02341c65e8cb907963aca65eccbf0cda2edc6e28cbc997f32fc6918dc5879637126f8c6691cd537a63b686690c4237c43118df90cda220c6fe4dbd8eda30f46de8669110637a26decee51c521dd43c18dbd06d13e1677a8cc1078a39b27adc6c30eda202a6dece291b793bd66f881eb19813a96199934a9cd71db44414e29987a0e346f497149bef1dd43c1836a9bdf09048a14de98c4637a26e6c5e11b9937a66f486710cd637da6f4c6210c4637a46f74de18e6a3a626e8c66b2bb9373e3108627051e090c1014dc5861a1e6c12981eb2396453419b4dc18fd611ac8d14dbf823a38a26dec7750c42188c3b6869d04821fac23586a09b4f525c6cdc4670a4108be1178c2089871c942614d9984a25c42683c389071a1b0c36a86cb20d20f843a687511a0711a462c4d019a0e34043368d029b2b3104617866d186d364e36486d10e99362606595a321b9355e61b8c410cde30f2682c0e919d3058c0de457b8e4a445a117c3b91b25064e8ae831b22d2064c1dd83e322b5064e0c9818f045d10be7bb8f69056e3c52117c8432cf6472410f87cd0636355c8eb92b102aa572cbf44193a39245a411f96c907a208bc0c9831b22ae10bc2bd8cb58f8a2fea2bdc7c52cc510be3e2822f0326310a117cd8902aa1f34117842f0f2e1e54a7e8ce8885f1f340aa822f1b4e19d43ce8d04845f1e3c3c8878b29fa33aa0c9c31b239245a411f96c907860dcc105915702aa32d411781932b6a10bc9e28c3b100e592492a442f8f6a25bc4b6893112361f5c2bf8d9a832736241178c39196a0c6c8e49169047e36640c996c90786210c3e68d5722ae0554bcb83e31b2a06dc0648083085e15ec2cb95469b2b30fc10581550f9a315c4b78931036e5b2c6cd8cbb084615f48eb821b2d321854a4b422f9b2a45a48e4823f2d920c6c6cc948b1b12210c3e68d5702aa4f1433a979707c20f8ca02822f19f61d4c30a956a845f15347c18ffd0aee3f647cb8fb70066056c4a4822f01de1dbc298804310da36f48be904308861144a7390309b2b0c6c3e6979722d2472411f96c910861f340aa857f0aee0f841f185311b2a36f62ba81b7217a0324aa94d95a2d2472411f831b10861f346ab91570ea6359caa34cfb88ce359c2d74cbb88ce46c265acc35196a0c6c8e49169047e5b241e18d8910860dcc3e68d5702aa4f14bcb83e107c633ec4b6891b18661ebc65d81b699f7201c3788b6899771f5c3ea857f0cd215d43a980fb08b6020a65ac1550f9a53f46188cb522d2472411f96c9078636241b987cd02aa4f14a028c33186a1ebc62b896d12361f5c3ea857f0cd215dc2ba876f2b9d32d66c4869d186230cc8b491c9047e5b2418d8d99291605543d78cb519f619c47cd92a91f1132d68b491c9047e5b2418d8d992916064c1e18d8910860dcc3e68d5702aa4f141f08cbb18ae25b448d87d70faa15fc33892bd0aea32d410d857119b6365416e9784997732ecb028de69b63464489896ca9b5f3eb477a82751f5d36761dc8c209b375b2c21185749b334b7c19082229b130e348b448438636455c4e2884313d6361e2e889b69b0b1b04ba84843a30e08ce11989948b8f0734b4c423384664f144c842338cea45a41c693c5002a472411f8223104e01c4037803f00ea0c6c8ab815504a208cc1e190690d92197c4f590870b8e5fa421b89f3138a278c4d889d30fee1c6c3d784730c3a1bb4421858c8cbf0f2c92c42339b0a19d48b4838d278a00548e4823f044600fc0aa854d07a2419c36485c7210e5fa432f843700de00ec01c802f002200f401f80d900a63cfc7ba8f911f964034780901b01c2056c4a4823308a247ba6c2c015239245a411f82230636455c0aa8f9900de0b24aa392632d31360638086812aa935fe3048607207535f6498895c9af74bcc83d4d798d321a6c0414d7789fa13526bacf4b1ae712f481b4d6da07a40e425b8f4e9ac301b403485a69abb1c8c027804908ea460a35dc46f0d7535663d890569a831c64bca4d3f88ba119c2694d39a2ca3274bb34d37ab324274ace4d358d0a596a699c6f12fdd130e37d82ef23561d4405c84c2943300f450c484d8a8a02ac42685dc9a530c549ea4d2787a247f268dc04b009e15f2558cab1155e00b2688cd111699345e27e84b09a232ee40cb908d13be412a687c707227933663e6831d0f0d335e043963e99ab02c405b86fb2911334e0b0887699a3013ca6f4ccb8db61b24b714cc9862a5ed244ec2351139331e10596ea998b25e4452897b112e299c3768253061a0f143cd81eb250e09f419b8821067218d422882371d491d7e3af85bc99870f2412983dd196f1c6c5424caf87ae449a655c6f12c2d32963bb87852f2d328e136926520aa12148a24ca1a296327e898895c993b116c21e4c9387a6) (q (ReplayFast.packedGroup 6 0x385c701810f011e384432783f700a2017401b8085001e20cc46d8879085610b40c485ed1c2903567038ea71c162b9470b86d50f0638341df81471c1e188c1d28bb71676193c06780d51c21051e7538e0b15ca385c02486231c1e0e944d18bb7167644bc3278151193a3842046ce9901e201646ef84070c42188c313876d007236ec0468e1f1cb639dc02480911d4e3aa48978e8f0216051c3158ecf0316084472981ef1f2e061c7178863066a22cc873946f1d3e4cb476642118c4e18846dd8e77158638bca25826b2a9907be0468e991c3e3a9c3ba878306e1062e078808d0c4e3a643108dbb1cee387c0248039012244bc0858e5b00b222144448861030e4d0c72041879d5200e40c5414781e2189c74c86211b76023473b8e1f1d4e3a3c0248039012244bc0858e5b1d5201640a38885111221840c38e4103173e5c71783350255061e02c9342828f075c02d81ef04d6500a057c887115a0de2046c0e3011a3882047c4cb01a902360468775160a3a643c18ea706e102360248039012244bc74c8ea715ca189c3108dbb00a2037c3c180af011a463c06c82ad12a6023c06a814f0216377c36987810c4638e471d8e3d1c7e35bc0eb83f7041e2edc2e2818711190356311862518f5023e74c809101be023406c82ad015e012401c912f02163a9c57286270c4236ec02c805b1c8e3a4c73d8f971c62051c095885b1116538a046c0af009200e4048912f02163a647538ae50c4e18846dd805100b2017402d8ddf006e1dd4365861b0966132c69080d51d8e391c7498e571cf637fc1fb8f9703ae38c44168ebb0552205c40c81470256216c43088d110e620bc4448429011e023485981f10aae17bc49c862d03160eac45041479c62189c3108dbb1cf60cd475183e11d5d03563138e990c4236ec25984cb01aa3a9c6ef87750d961b543c186231c9a392c728842b03ae193c46c882d0782393c5db889105520f7410740d58c4e3a643108dbb15ca02440248039225e042c05784b3099634843c1876d0eea1e0463c8ea700b6037c6ef84070d9637244168e55055203541568147197a3424215864f0421051e26580490072024489787750f02188463f85ef0bca31dc6428573028e13f465d82eb254537266ef86210c4638ec6b7862b0b6a372272ac091009200e489781bb029e06ca0c3cddf006e188431181d70c5620c40c38dc89a431e0c3b687750f0231e474c8ea700a2377c01b86d50c42188c7488e791caa3b1476e81d707ee18ac327842b1b92234c41883c1030e3482572c4691d8502be74c8091009200e4897810b1d4e016402e80df1bbe02bc06c84b309962b947488e8d07ee156487e814095cb042c02c813f1d320174436886711aa21ec5728ec50bfa0702572c13d1bbe0fdc214842b0ab22b9476e84671d8539b61fb8428815f189c74c86211b7602440248039225e3a9c02d82ad1cda21bc05788911c9a538c7254e6d8216016409f40af9d320ab404880af1d4e189c3108dbb00b621bc46088911cda43fc73794e31d1139b674394e31cd943fe1d283dea1fb21b446a84289d3303bc74c50f7889645f283ed07d1aa54376a7a883aa1af30d45f985d1182143165f58bf3084e2f5a7cbc04b1f2d415e3cd97029d4305a47504e1f81e2387a6c5cd8d0cda362a818c23526950e161c28c089d7f0444a114ddf9d7e415c921860f2062377a721c4cb21d1377e36186cb0e9647447728e431bbe308282bd0571d7d42760ad92f4a10f16d42ac88769d8718843118749234537867728de11da135261ee82a8961735245854e439da23b842ff8ed895cb2b9472185510aa638fa721cec30ab2390a83dc17125212c16025811d1609415e2309406a07705fc0e9503981fa074a818c6210c4a532a80fc1a703a502a697c80a8a03b4fd40c44f9b88ce169a1bec22b06f9348e1f18d229bbf18843118dde9f2f04548974f858c42188ca194ef5a88242da75ec5fd02ba06fa756c07d261537f60248dfc993b188c3128c9c9d5716449038592960b189c312803916093a9e11e82c522853a2e4ad87d29ceb0594a324e7181e206fa734c29b2889396e04880ae9c8b08ac1064d038482340a6f4c2f70d861db41c683f1101637a2714c739224a315a6e0c7750c42188c3b68dc10fd137f601d86270c4a026408b802c9bdf21ec0de4dbd974e36d662183c7177d35be71e8e470c9e38fa65fccbf16e134965fd8c430bae3092684cebd0c5639d266fd18d1a5533061a18e44997f2efc1e48c4285533d6c1544cb991320a0264dc0ff192f526c85b44f988d613e262cc24d1a0513e61258c58855332fc154824d1b7a1ccc36586d50c421b0c311838d07061a8c6818dfd282e117c2358e711982326c8348cb9192e39b47548eab1d4e011c8b787511bde0f9c7438e5b044e13e425a8eac99831b2c36183e10ea132e665f83831a12505c6de86d50c42326c8348d24855332fc65c8dbd0552337c1c18cc11b6a3aba66fccbf197236f436a8cdf070633047579069192d337e65f8dbd0daa1b0c1c183011982505c15142a9997e36f41548cc18d961b0c1f0874c855332fc65c8dbd0daa1e0c3108eaf1c52505c73d82a9283a0efc64d8c971dea342264bcc971add326e36a86c321fd325e1e583c919bd0aa665c8cbf282e39ec75786d50d86385c154827b1982325c8348c9a9c53) (ReplayFast.packedGroup 6 0x5f0406995d926aa0b3c9038a2707c20f2c80b488788be020c3d58879110a005c01e803f110e17a42f785f311a21cac11095832a5654ec06985ab1b3a1b241308df3059e5a1c99d8a7315322a5c52b97c1078e160c1f0901691a3005c01e803f11a226243d0864b0d8e1bfc69c8a86931300f401f8d9d0d4a262432386ff150d234601f86f50dae5a1c6ce876f13122a9491a8a86910f00e401e803f23c62a6c37f96870c8e1dbc3d08b2f110e1a94b48888d246a2c22443c771208e5f0494984231b0521e6442845f0106005c468888710f211fc69c82212a761b24beb968690f31eac43c85db15e121e68f189f30f5617cc43c488d911a17bc2f68ab8911b28045794887911a1eac8f188871662174458448878f56221a4c4c0d3002e00f401f843d1a7242a436388d9ad0e191c3d086a491a3221422f8083002e478c468843d13e6262446c873101a6244416a82db111a17a42f78af515f22bf485487131ba22bfa46cc98923c6117c04189f311b22b84500c5f1154126268f1845f0106221446889f30fee005c21e979f11b22a845738aeb08de103437589891c6e289c5009621123e378c82d8aef107e297a500c24f04a6598453c498995d62b9c5508487007e14743508aed09c65f7246cd1e308be020c44288d113e6121c01c803f0be62ab4554840d11b22abc28e86a10cd640ac24b8f0491b317cc554840d155a005c21e803f1c6e288c46c8551131216ac55986a30cda40ba4c4c03d007e20fc52c895383d63f4a46cc40d007e409a468c01723c64c8c39590470442560cbf680d32a76459416786c92aca27643c285bf2f0e223444385cf161122362e78ae0910f17bc2ed8b02910b117c4c4808290f3176c55a4833a3c627ca417c7cd01960c4c580482d807200fc68b4829881a416a40cc2ed2be11eae3d293848e9b0c4c1c18a108c5b0f5c316463381960c4cad1462d84ae1c14a21445fa3c6117c0268049009618b450b461b809a012c3c2877706e1155e02680490db61b3c16c445f809a0124025845f0aae186c316c2cf06ce0f9c0db461b941217cc5004557809e013402587cd0afa1e141b8445f809e0134024873112220b621a4c0fb069110ae120845f0cba1a821dfc4592eb50d2622d84cb0a390bae0188041283d0aa695780cb069109be0ae941883df33740de41879b3a2fba06ac0d51766061c5d7826f17562eb483185c91761061e06a8bb3030e16045d6418785d62efc06a8bb30bd207bc5dc82a9177657e40c38bb483df03545d9826f1756061c0f78bbd0dee2eb49f883d7270e0eae2ea8ba8830f03540c38bb284df03545d9826f175e0aa45dd8585077e10ac5dc83ab176d0efe06a8bb305d62efc2f582a9177609bc5d785852bf20efa1d5c78905522eec1758bbf04de2ebc3db80d5176616142f58d4112f2246c3e986690fae0dcc47a87710ed21c7c33184230ac204f41b5426f81aa2ecc13783ab01aa2ecc1758bbf0bd61e243b887af1a8225e448d87d706e6444c59d442b81aa2ecc1758bbf0bd61e243da82a9177635044bc891b0fa619b41dfcbb5030f1e940c343ab81aa2ecc1d5826f84de2eea1d5c0d5240e2eb21c9c3331ee50bae06a8bb305d62ec42e48bac85d72eb4beb8bab01aa0aa45dd920710562ee45d985d7177a1e945da916d27621ecc5d742a981aa2ecc137c79f030f2ef42eb8bac81ab032c5c7876901aa2efc0f78bbd0f3e1e94bbd8bad17762ed45d88187177255f42e78ba883df2eb43b781ee81ab1dbc06a8bbb0f3e2ef40f78bac81ab03545d642118ce21c3437487af22e225eca5392d914ce4f5a06ac0d504222ed20c5c5d1176255a4b2040d583162ebc3e780cb171e1da431487ab030e2b5c5dc8b5901aa1bb436787230e4a1c7c8908bab06762edc5d882512d9a587448f418b8ede160c1088bb5031617cc2f78bab20c22ec2108c76f0f4a2ef40f7c5d107262ec20c5c7cf01961e2431495f90f562ee406a87230e3e2eac3198bb6830f1b843388ad716b24a1c48c8a67128a25844148bbf0f5e1c349ec873702a315fc0a3c4df0c1d03563d28bb515ae2d6437680cb171e07ac3fb86f70c3a2eb43b6876b01aa1d443a68ed31212145c334939f17562ea4b578cd522121c64237840d123e3bdc7de826f228103563d28bb515ae2d6437680cb171e07ac37b881107862eb43b6876b05b6314417b977506762ea41288e1b0f31023e84b8c0c811b1b4c36184ae80a305dc0e9400f80ba377c07480e31d320234a1a8e0115ca3a9c70b8e0b011e38441fb864f001e38140288e070222035421684db282903560478e110ab23852028cddf011e38441fb8dfd1c0638542ac94d31291003e074808d1d3250d45728e1701c638047538e0b011e38443278051009236fc00740519bbe1884311803d00a22c42007c08d01d23a640718e011d4e382ca1a8ae51c2e023c708864f0daa1e0c3118e07001e38341df8bb7074a383a028c62b1c11003e007803b1f2e02340748e9901c638047538e0b286a2b9470b808f1c22193c6ef8dcf1c1218ac3ba86cb0daa1e0c31086231c1e0f045db8c89019a20b46a48cda801f03a40468e071d32038c7008ea71c1650d45728e17011e384432780491bbe188431180d51b9e3824315800f162244bc0a78c88801f02340748e9901c638047538e0b1c12075c6ef943515ca)))) (q (q (ReplayFast.packedGroup 6 0x102c3cf87ab00e2004c008801700e601d493c88830d42411c3198a170f0a15ac9a895830b4e56c483081a495cf277c4a9840a95bf082c6be4a9781960e543f44a2d946a1eac5164a5f807a00fc37f864a946300e401f8a21146212c426f975694131c3439c49538dee5e1a411c2612b89117e22f93ee8d6700f401f8a5e8c674c8c11087e525b918b6039807100de01d422f883312de259c491904d232218b4319870d2f36289c12b91968c67102c77196c5146118b64198a2f15d638dcbcd8b228a7b082c8dc440b88161acc419807100de01cc03a845f0c6625bc4b38a67209a464456f8aca88171acc419862d12a61e2c038806f007200fc039807508be18cc4118967209a19dc6a0840b0cd24c8c5918aad2d22176c549440b906618b44a987af0c6625b448d896f14ce1acc3c58a092d3a58aa174c40b1236094c3d787f7061a07ac8e596d90a7a208417446b3906601c4037807300ea117c3198967209a4644039807100de01d422f8953106618b43198967209a350433b896d12361e2c3d786b3152e19a43e98ae70dea59f45658aad2e8a481a573c953106601cc038806f00ea117c3198967209a19dc54b86691a8225b448d8ac716222aa4829915f15cd18ce3168a090de2254c3c58807078641743198ac28d6701cc038806f00ea117c41989530f5e1fdc33b881b1a822a5c5678b230d662abc33487cb04422ae48af96e715022bb4b8b8a68952f00f401f932316462c4437a86469413254c316883300e201bc03980751412289471b8819159e0f0c38686e308be529a504ca0914f329e44c84a098c5a28241e18819143e18cc57d4a09906618b44a9878b0f5e01c4037807300ea117c54b8a090e1a1b8c9f74a09807200f457482571c6e0bb45048a9495d318b42e88039007e28845148a31153311e4a2c4a978bb618b24a9c62d007200f456989531466095c17682a50e0e176c54b495380e201bc039807508be18b43788ad30f2a20cc3fb8039007e254c403896f12ce299c491904d23222c9499182210f9619a4b738a6b250e2c5cb3e8c390e1a5e6c8b891970e6e2bbc3ae824f0d921b6c26f915f228212ac559846f152d254e1e183cb0c6629aa316c95315d218b44c8495395d2254c01c803d153228d4579c2572dad2ba64f587ab12a62ba44e94af1a24e295a574cae915e2449c3198a5695e326dc57489e3106601c4037807300ea117cbd393f113bd2ba64f1883300e201bc01e807300ea0f5457489b71356496422f97a713be5ca42d792071fb12ba61ea89e3106601c4037807300ea07ac52d8a5708be2ba4b948c6714d12ba60f58a5b106601c401c80750b5e481cafc8a6905ee3c3413a8ffc95c700ec01e8f6492a727ac4a989b695bf4c8c11087cb2d8a19a4b738a25250e296a4a9c07300e201bc03a87ab13a610344a98adf24b1254e4f1807300e201bc03a845f0f56274c419803d007e319c4ef8e3712a6264256fc3d50c652b0e835880707922952560c039007e3c4481a8495207d2af642189fe957309848c5831b22be08843e5953b15d12ad62f28676954f17ac6a04aa58bd62a8638c93ee953719bc58843458f160cd41998344951f18746a54a79879e206252fc7a12481282638382a49223034c488953a910f109c87d488584f6287243cca7d0f562a0a39dc7b10cde4622054c08701c202a4bc5445fa3c6117c041887915be221c43c888508be020c504873b157a17bc55d4a5981a61cc416a82cf0db6088469c4a37919645ba515c61d2282224c8e5473b81a6005cb16979f09be10f43e59323044219a4a9d82cf049e095c13082db0e925b9c55d8a7714b6289456785e9061a0f1438686e715821cecad8945b128528264428a2b110f21e422f808314124c7c22f8083002e221451b8155110e00f401f90f908764a4c50b8a58946f282443c845f01062a742f98aba941321e422f808323c62b7a43cc88508be020c00b91e32936527443c8155146e221c52f85af142e10ec87c8a0915722c3c2f18b089413282457a85eb1549297e0aa8887108607340d981a50b32055400b803d007e43e421d929314b31dc489093230d8e1b6c32595c505ee1a9a51bc879110a28ae069908f08be020c421949b293a28ac89081a4945711fc0d248d9807a00fc37f88d8942f4c8c11087e506cd28262f285f1154d221e3e681550aee58bc3c2929290f3221422f8083007200fc8f18879137e221c5049691111a284455c8b090bce23fc5874a11807200fcb4885e90be62a9447f8aa694132a6c2f485ef0be62a3c54697e7150d221e22f8083110a21e444389bf002e478c5048a9b152217bc2f98a8d150e5e7c069843d2646088433486a72a760b3c41f824f04ae098416d8a57144226245394a0988be020c44389bf002e478c504958308721a845088a17145617cc556866b155d28ae595866b164d285e01d803f142e2ae459384271efa15248124a178be626c2508d1b70be62aa2504c88508be020c00b84751a720884665953a940328dc2f48a2a93134a1c1e2970e91a32bcc01c803f2d2222345508ae10bd623fc571488790f2221422f8083007a00fc8f187ab110e2bcc5458af10dfe5a1c323933b0f4219a452f85ab15de234457586a50e2638dcbe5906b144d23463d58af10dfe5a1c3d08aef007a00fc99d8a5f0ed6188400b82212b06) (q (ReplayFast.packedGroup 6 0x2c5c5638333065a1ebc2a3854125a109a64ca871b00ca09443a687ab005e0f441348a6310f20f749cc830d11764ba487987af0f6a0aec58b853d162109a63fb89950e360194128874d07a200e401e803f0dda09a4319899b03d628ac77d848f1fa509a613880150022019413587f7132a1c6c128874d0dee0f4413487fd13361bb401c803d007e07ac5158fc11cfe11b489d84aa8c672654128871b14ae29cc8e583dd103a224a032c02f00ca4fc401c803d128e28d22c6c6f707271e7c4064065805e0e4c51a86fb0b1a0194596458d805e00e401e858d127e2a0a2c6c7af0786265401792e9061a0f4c537439387ae5e0437b83c3132a1c6c50e83d1143e0f7412a830d129a4ba445d87af0f6a43cc5198edb145d0ba61eb95f084b70cbc1c940718f3e4a32017c995005e18cc32f80710e1a096c16e86e3007200fc2588ccb09be1cf44a18837279e315a12dc0710c6600bc32f825b12ee20dc62b83c31065096e0388633005e096c40a82e9144e5e6c8958a01105a288a174c633005e096c174956914510ba6319802f04b61744512402f8c66197c03886e3005e0ba43a6858d111a287a2c6c2e90c6601c4371858d066e29dc33984790ba229ea339c6330e0e5b8a2c6c74d08210cde1e3849085d309c4174874d14710ba613880711476544c4b789230c6600bc50d86e30e1a00e401f82e905b61cf426f84b085d31c1c01c803d19960a92017c6330cbe01c4371870d04e200bc135867d12fe290451d83c904a64b044b7896d14ce225c49188a512361d344fd8a39061a1afc17182e50b1a292417481eb250e19cc19b8dad067116361388a410c66005401e803f0dfe297cb348647149e19a43d7858d20a6290a35fc271007a00fc39c91cb0cd258dc524467d8c66197c03886e30e1a00f401f889b05ba1d3452a8ac32aee25bc53e89230dfe5694323465f8f121e543c98a5f158d096e01c803d04b60f3c9d04633907e26aa248c3dd1085102e3db883a80e301c449943f987961bbc30e81eb07f2416c246849919721afa1fcc3cb0dde247c49491411132124414040718c6609c401e803f0cfa1d3403886d70dea191c2058a5b15a62904512864b0cd22b2c835871b2f9501c63198271148219f43198a250e9a18cc563807100de01cc03a865f04a21c6c1fc87f700e201bc0398075237a316c4b78a67119a123c82d9258919b46f44b7889707f209443778633050207ac52d488d95f62a8a33ec74d0df60fe43778633119a2654446867d073e4714962467d8c6600e401e867c932b09c44ca48cd8c66233222fc7b70bd24fba1fcc63308be1d344998a89144a0fe4466c271007200f452083dd0cfb24fc53b43f987f209c433e86e914b62904563840b1596452c4bb88b70c5a4f1453b467d94b600e401e8797119a19f44bb8837100e0f0caf9929a919b20143d788cc93631c7c69a49338c662b3a468c25b288523361fc806515a5210e12a8cb688bf1d3422f481987922a1222fc819119a18cc13888d1149a117c38d889b12ce2a048268d11141a2bfc4218a5315d923464668271007200fc52d906b12ce41345208a8911365a4453b8a05153a210c8958aba919b1e2c3cb8a6a911b1e5c52d48198c662064567483b8bd2206a40cc80500ca1be45444633900a277c31980650df2176c4d54633903218cc3d789e2903325dc45b88370bb620643a68271147a295c316906b14e64f145104833999641a240cc5d721c63672319c039007e176c40c871b103620cc4fe969113fe17442f58633141520ce2ed88190e36206c33e83dd007200fc4199691135520ce40a8833150e29d455e88d1111a2842419c81504e201bc89585eb1b3a0734b4c815511a22a2a40cc271007200fc5278a3d2d2228fc2e88aa70c66291a33ec271007200fcb54911d147a1c64b488a3e8c6723fc6ce462d87ba4a1222fc271149a00f444d906b15022414534440b807a00fcbb443f98df21bec510427187f209c431989b70816117c2e88a2888bf233401c803d15e5102e33e8271081620cc22f87ad0f6e1ed44998af515c218b457e445f8c66233440c8271136e20ec31986f113620f2c4db8795106601c4037807300ea1c3422f49b184e218cc4db85d114c1233646689339b0e18ca316c38d0c5923361388a8d0c6620fe2ed89b69077174457f48198c662014574840a8cfb18cc2eb89b684e320cc3198271136e00fc2ed85d70a92272c4d59569105a26fc4d885f3206518b62cc97c10fd518ae1c687ee87f320fc20542718c66102c57183f9073e18ac1e4862d04e218aa316c83f04d618cc40283db0cf918ae31989b7007200f44c882571c6e5b54383862b189e00f431980391032095cb6a86df078626dc3ca862d18ad18ae01e803904ae5b54363912087f30fe453c89a287f32b8c31989b704e20fe40f585db0c5519f601d80391dda09d47b382f713bd18ae205862b162a2a543d08a5e8c5718cc402840b007e1b5c03286f915210fe61fc841180e201bc039807524b10fe692889a284e32b8c41986330e1a1bc44db879508161f3c3fb803b007200bc01f8ef11ef638cc13d827504e23dd462b8f6912de0f841f28931124624e47b68f5d14120fe4247823102d203a4315845108222334463893310765ef433e4ae98df20192319c9eb230e18cc4f54ae782aa0d9a319cae70e66) (ReplayFast.packedGroup 6 0x1e6c45149338f1a4dfa471c8012b2923663d7958a91a300dc90f48cd9a9e377a44dc01108d6092c5904893a90a180cb1e488f821a04aa099c177026649440ce488d87fe532a31dc0cb0c7522160ad810d0ab219f4a14402f8bfe00ba358c837116e0c349b786b1075d21e61b88369024256a2426c84d0b9a172456e484d957e175c58348439e16126481645798ed21dbc2bc483f809e012c2979544907748d49ff84792ad21b148d2845b08ba433425886110e0e49ea419c4fd23d21354aaf9334905b00441329532903b094c1e48c55100d1f0e0bd943d0f861efc2d347c382f64caa3ddc2b30452223a1abc0cb06ad1eae67f8eaa8e9b238c4a547278d123b0206dd1d301b6035c290851b01361c94a9a46bf802252d2359d50f18451a9e2ac94b68d4b00c486e467d90ae23540608009085119ce01880e11069197e26580d6871f0e3c96e4633aac602c414c94888a8f00440e791ac8a7b0d9c937836a8957034c3988dd4891f1e2c3cb9146882317cc63a434581d252ea154c17b05510cb63d9858527b10abe237870f097d09e60b680f3108109c61bf94af028509a6373825105ba09f2068c02500520692062c0fb263902f604995e1260102ee0b0814080eb098c06880a280e71ef45db406f84c20b4201fc70505420a9c0ef8204807b004404181a304961fa201dc011020e429c0d187e880731bd43479554805f059c2a98eab11f22522003c2b926be001c06240178022012c6dc40158d0e1d2a008c74d0021004e0378f5080230abc017841104d209c401d803d0026209c03a8015007200445288a3d14961b8c00b8a4f0f623e241a28fdc802b00f401f86492afe191a008c075002a01cc138802f104e088c037801080eb00bc41384ab002a00fc03980750d421a94319865e80df408c15c8fec807300bc4138013055e12ac2478039002e2c943358b16802f005c0174039952619ac5484011802201bc138853d01b23d0400a807304e200bc4138223002201bc29e80d9082200ec01e8f2d1e463c4c159833506663cd479e83e11e71004e25580130ce62c54017882704f230e41578a95002f00e401f8d8523cd004e2558269165219cc58a861d002a0044009853d002e2ac41388a4d005e01cc03a85470bee209c21d86a1164619f461c80bb0f8a2bb205dc7b108221e5c3fa82af002201bc138853d01b200ec01c803d12ca109c4988f091efa3d1c7ea8961065a02f405d83330fb22284295884c8cfb49840174547895614f403780750a42151a339c2af09562a54017807300ea209c46c4547807e00e415784ab09622a52157c53d055e12ac557806f00ea121c28e802f00e6209c55685470ce62acc352866f158119ce255802f104e18cc00a803f0cbf1eecbd096688c6700f401f807300ea1acc38086a50c8d151e29e82af155a12ac557806f00ea121c28e80730d422aa43358ac0855f09c425582af149a138c03780750a7a121c28e802f002e209c21d85471ae640f22a3c271002201bc29e80d91e950abe15784ab13bd0abe157826913d50abe27186e500de01d4255853d090e1474208803b007a00fc3fa8797055e201c2a384991f9e0cd47bc4547807600e401e8eef066a3be2157c4e30dca1c74237806f00ea12ac29e84870a3a00bc008827101b20054039896f12ce2384491873d0e6e19a42a384c11c3a108cb6f8727055e088c794454789c61b9415b82b11d6e5b7a2a0c2dd2b1114f6396802e895720ac017427b9fe63bfc13d8fc0891f09e454d42e98f3649a2017c02f13e509a64db802f13e609a42e7977b138909e6338866d164509a64d58703007e00e425786cf0f85096e37b875084671bb451540658e4614149dd402f891e0194038802f13c501964c8899500ca1d3412d8269091e08cc12886ed03d612ac29e426994d20b7450e425b8e9a266c037806504e201cc184802f007600f412d8a331f823da4199838d1fdd096e032848f046601bc1388073061200f474a42338f56274a017c48f04b60f44017870511a100be017848f04b60f44039806500ea1eac3e786a70f5e1d344ca871b04e201bc184826913a600e401e878d0dc219c47df93b31dfa3fc41978884805f09a424782db05d2096c0328995005e09c416e8a2d0c3a1b843389067253a093c0c289f90466065c5138a290d6a3a0423889411461096e039806500ea123c3d587cf0d4e1ebc3a68995005e00ec01e826904b60b6c16e82e9145a287c50e878d0ce20f7415d958b065e0cc47b1426980ca277a12dc48f0f561d3413483d713a601cc0328075091e1eac3e786a70f5e265438d803b0f1a1b8433893750e724ecc1ee894514aa246412d863084d301944ca802f04e201bc039830904d228b456d8a1e84d301cc0328075091e1eac3e786a7132a00bc134887914c60f74b704269807a19c49ba8fbf07ba07ac52a4065805e27ac1348065132a00bc01c9781095609e413a8f0107a2266c0f5887907ba3c0a13cc06504d212acbc0899504a200e401e8efb04f2266c29ec03d1f960f443d589950e36274c4d1853d07ba0c3440e82bb0f3e1eb4824453d932a268cb7d89e2895700e401e827684d309a41e193f1091f00bc4f54269805e09a44f542bb861a4ba2134c74d00ca00ec01e803f0f5609a42c691851d623f2c7ba900d0f120aec0f58a5b081a2bc215dc7f714c6))) (q (ReplayFast.packedGroup 6 0x91c5ca83331fad2cb61d58b40915b486c5f846278c4e4f841d5907107a222b46854b29809601341b34b078f7e0e34441815515521a5c29e4627875641c41ea93e119c10eae83883d527c20eac5c885d50c4d2c0e2e78c0e8757189c2ea83ab27c222b2555d07107aa01c4104939f073646d21d5c62727c241c41e883aa8c8719a49ce4627a0e20f4431397a51765189ebd2907107aa2e6c58193e10f7e41c41ea83d10786254c038879f0ffa273c596852f15561bf43218b0924f20e3444186270b3e1a5cae88b29004a120caf7897495572f2418682530f7e1e7c60d8aab03d62c1c206909b124a0ecc1b98185236a41b49cf8519162e3f3a596cbc90b9e3032546c79f24f20e3444181550b3a167c1b38a8d1657013412080829653020c0e587bf02aa2b64517853c960701c490d8b6712a61e7c44197a50cd22dac5b285c916c647848b68b0316e244249c0939c88430efcb5a8420964f1ef48da450783520fba280c5070a02020a592cb250bca17a46764b2599e617bc6774b2399f233d42f08cf0964317bc2f88bd8963b13c42708be2962f307c5e484e317b922b618688ac924b0ba4492905a962b2d9c1e28b9c962301ec0408308961f034c4654b0ba01e0e947d448ad9606254c3cf888324362c2a171c253078a1f3c0f58989209220b449f82e3213605941d9837f115a21749814b0b8f3e202c36f8bcf0cd21f0412983c50f9e2f2c0f5898920924a1c416893f05c60b9484d892902ca0ecc44c837f050253d445640738dce07ac824854f00e52c261c68aa8960f1bb48fd4b05a4363532581c07116b523de6b188f695ff05d429e4afd810201f42d348f7961623dc6e34afb86ce285c12086a095f35684a9e4af58392072c5394af39c562bba578cfc920060ccc7b74aefa64e43545754203862e080a576c1d1039e2bb453985a10c1a1d52576c1d1039e28ec539851527b50ec612a83dd07612bae189838706ad153e335928686471ecc497891b24ee19442a787d2831f0c8c0c783ba95d31e3448c891b0c621f540f3837306a52b8eaf2897a95731cac130822123162ae4ade809905b12b86123824d06ad2b6e69c86db1442086ca9d4a8f861a2a3a569c669041625723a2c74515b12abe1108aae959f4b5c67e879d1b2d2b2e0878ea48f771eeca404ac7806203ac8be41c5838a33744fe448b8dca248c24589388b2705842c988f901752b0e07694ba95831ebc2f2881a8d630f1c3584abf8e1a294cac9897a957b04440c44abb8c421e843c34315879a0c52559c31306a52ac60bd94bc955f1ca4963843301a60b64131825f14a200b40a79292955b0f749504aa98f7a1a04551c7a10fd12a5622d84cb2a7116362c686f715292a761ea8ba095372db45d1939917752a563de86851d960f848da4a9382da20f2548c12706e60d52546c0c9039606da11dc23b2c8d297ebcb9099019e29423bec50928111a2610c86892d491d16bcb8a2289031f2c394964f229210dc944821f04822a342b9877d1462120491984dd08d203ec04d80831ad24cfc86886ff0e8915ce94491490482087c21b87cb0e52593c52f85732e6a054c0ba8a2114ee1372546c15518c228c42be40cd82aa411c110872b252610d452880cd2dc92a2e0e581c901052a2616e95d48ff31fe4b9740358f2e00d20cec09303392a1e230851c950b2594898912a95071f041c687eb0ee21fbc0e68ad92f2e28f430b4a818f7e1e8464c45478dea14146ed8ed30d22151c9d58a2294fb1efc9f34a7b8fca0fca01ac03500660f1cb864a798e0e200423c92b7149100460088f9694ef004465d4a75802233ea539c0111af129be0088c8c94d700446684a69802235ea531c011194529860088d36942b004450a4a5f80224b3252dc011213d1d56008875494af00448b34a5580225e42333c0110ccd1056008841494a300449794a4f8022566a526c011228914d60088534949700448254a498022581a523c0112161290e0088d669483004464a431980220c620d1c011034528fe008951684cf00441334a3d8022429a51dc011276928e60088d18946b00448454a3380224af2518c01123ad28be00891e4945b00448d04a2b802246ba514c0111639289e0088d64944b0044590493d802224f2511c01123592886008914e943f004489c4975802225d250ec011218d286e00890bc805b004401640838022020a508c0112155283640188010341282e78082751f95281662691312565280600896f093ff0044233919e93fb057c09f499b8dda266a4c8c0cb132104ce08b8132805f114c017481d8de22072137c11104dd0fe63fa83f893f703a475e4315862a36224fcc7f51a65257e370895e91ef17dc47b49f3acc6310a416c6ed20ad027e04f882c93d71df415442af89c60aba4f1c80324792626129898893bf05c480f46278c4e33623ffc5d70ffd228e1e288a2911f056c447465f81f6197a3e3c4451cd901d62408074844f089ca7145318f8e53f2202c5310809274e070978a9397032c92249c581964f021a9c0cb06a50d66065835886ab032c1aa49bf835245623b5c0cb26190cfe3b5876d0ede1da419f49b785e2085416749ab81964fda4d1c0cb241d266e3c896ec932b095cae14991862650da4bfc6f92ee91d9e3da876692971e44b024947819636da4a1c7f723f124fe3cd8e489147) (q (ReplayFast.packedGroup 6 0x1fa26cbc54909262f0a6c4cf690a923fda6c3ca2d07b5361614a95d69b07119c2914d7da30206226bdc0f9007935e634680829ae742ec7d74d6f858a0d9a1a0c341244d322e09b90d9004242dc046419f833e28846454c818bae17246404d69ab3244da6b3d24306a31b0c36984a684070d5410183509acb0c4c1aa4d6386320d526a7c4632a91352e0408d4a9a9b01ec03b85aa9a9701f42d5429788c60ffca734285852e0a12546c24b151935265cd8c23078e2eca69bcc3f17760f1c5d14d35848607841ad92dc9a670a1c14c86dc9a43542c0584d198d8e492a677c6c122f5323e3c8894f1d150a76399829c963b33bc6474b178e662c5c58e84e917810a76a108ed485130a2414e4d178e0e12b2688c253284d081e0ef8206853f1b843c6937b27b10a2e14f828a9a131b8c9db8d089a1737b46fa8de69a131e5c62b4cf582d245e2647ccf51ea6057c7ac44d39442134a645c09909b132266478c8b0cde3222647c671191d33fe078845527b933be0b18cee99fb0574b6881bc817f021c87080bf10fa0b749834cfb86664aa267cc04d047a020a670cce1184133d60b2816302b63e2a546c049151933ce026808299e3090c124835099b7336c78f80e11de517762da85dc952f1f0454b4cef82d205747aa4ced809203d40414ce18cde375a66ec24304920d5a66dc0e901c63ba266cc6091ff53346371878b1c51332e237942699871cacb27410981ba042204ec263013a0b4a65ec04f08b2020a65dc111284932e6304903e86b301341ac47bb82ba1eea65bc0e501d63b9a054c2b7015104c60b190e502610d6618c802d03ba0d62658c0c110a237ba656c04721ed32a60458188994704042914c9d8016391264ac6f922e5324638087a120fd232e47e82f711952c962f485e118312c8e5928b228ee71dfc3b9836a90b3219c6a94835896e537442c87c689c303b441a86d910a2212ca5684e10155323608a9348990b0a440594c7f9fca08a47f74c7b86620cd47e140bf837a347c05f4c7982ea29aa63bc2392ccd31d60ad87a91aa524fe18683c513125c2449f4885897a2212634c447096a2212630c54909322f0a421c843092e124c7834c5b9ada12e425a8f4898ab08c411a8fc084f709ec505c27714152cc636c885529592c9e2f28bfc960f1c549cb4afb8b4231521d7c3c904a61bc464883ae95f3184c30786bf82fa041435f4aabad6628ca40cc25310312a7606596b694ef1bc46614a1f8db61b44a8348b9809229da097c15f021a0cc409748ad8926113407684f711d2239c4648cb3219252623cfc1df0401164e08884531d7e481c2c94657847200cc0b293288c7b1284080846102ee535cab19431010600940fd92568a83040423094be8a3b041c3a484690a390a0e0ee8657009a119431e90d50506287ca4943ab823a56a21c7c17f0b4d0cae3fa924e85c701f4b80407180e2479c360978680e301c457d407385b60fc2038caf905c62a741d5907107a20f0c4a980710f3e15045df8b59175e0cac5db861f00e60c2c93c88830b4219a490d86a1160e08541c740738f6e149c3fb879f0f3a211448f8073112b486c5da432ba0e20f442a08bbf07562ebc3db82e30a4e1fdc3cf91e1175201c45ac8af90f3a2a741c683d50ffa188c3de8aa90fd6437c5558bb52d1218740f588ad081a3d847e2832b123d15063cf91e105c62be43ce8a9d071a0eac03887fb061a15045b88b6116b6149c3db889516d21ef455491b516ce19a488348958f6e149c30f8845123e486cbe88b668ff307ac8e588950f3115061298af9061a1fec3cf91e105c61e7454e83ab20e20f0c405921b0d921fe45ea8c0b185e1034293861d20b6247c494884511321ee42a091cb186e2cc419d47f9a436094c54e86e715f20c343fd879f23c20b8c1d5907107861c343fc8c01178a18740f58799123e426c8a083b308de11c40c28bd92c622ff23fcca9d0e1a486c3738af9061a1e7c8f082e30f3a41c41e185270f6e49e43e088830b462c9c5e589d50ff2187c613868d1452074445c8c6917be140430a48b983a20e341ee83f105ea0cea3fcc2530ff6254445088b912861fe41d98bdf2c66303a593c30d0ff6316a57ccb270f3e0e343e082e320e20f54038880b24361c0c55588832ede2e6c4cf8af916712c9e3cf82e320e20f5440587032ee52bee93c838d0f82482c1d585a702ea05fc3cf888312a601f4850807115b20c2490d8afa85c741c41ea8b9505c601c45af42e3a0e20f441718bac915b4a1c2a78669164e2eda171c8ad153a0e343e086e10f3e46d433482e298ab168c517911495f3073453083f115f2185254ec95317ea41c44a98a9d18aa254c90d8c2898ab1e74630830d0ff60eac83883c312a601c43cf861d187a2dac60287c10dda47ec2938c5498c3254c83883d11771316e30e884523f531563db884496630b6cae24b2f97fe17bc6064b2d965a17942f48ca8965b32c42f08cac960f2dd45dc8b591b322ed20c1c1c903052a3607c808292d32adc0d246278c7a4e7a1d5d7a5071a0eac3138bee85c70c3417146278756254c5fa87bf0f3e1fac2cf907107aa4abc8da920b165a189c1d5895309e22ca45978b2d0c4e121c3df89530f3e1f3c0aa8a8d160e146455590091f023e547eb8231021a0ccc4b44b2f89e2121c51783f10396148c04190091f02) (ReplayFast.packedGroup 6 0x3b2c53886d70b3e0f0c3478dd11c1f26cc4ea89dd139e1c642f586e918950ffe41f86f91d9629c436b87bf00e2167c2ce83c307fe0f4c4f78dd10ea62b542898a110fd22f9c06a8c23174a30d45c585eb061a1ed4706c3dd155a4194bae43ff907e1efc03883db01960e543f486f909f602fe1ff859f105e02fa586ca7307ff144c1ff434189f61e8437a834128c22c326bdc7df1af5382e8e08ad887ff1d443df82a907fe107a6e8c6fb0d1e29cc28980ad2b5a4d34368946b054935ee3df95110ace4ac241fc03d17ea00f441f8ce18bae307a41fc071007a30ea36bc0711a490d0601c87a10dae0d0491740bf907e29ca01ec0bf007a1ccc1f083e51b8235ec31086230e663994b8a8ed119c2180c7704d7b8e66370423385af02ea37da142c6e1276500f6142803d017e0f9403884cd030d11de23b84ac9a9f53a497c89d2991301246bd4c6f8dc6124223bc4772c250a1605f803d050a36146e895471a9e4482266c4cd1f6a17f481e44cd8bf618247dc4285aad2551a01ec733017e119c52e933907ca322401e84cd00e20f442d7807d0ffa11d448682850341133605f873308ce31bc52e4285820e06dc26680d3050a0c22704c0710b5d00f605f817508ce041c2d7817519f2012c2b683e1007a369e3b8836899131ccc05f846714ba0f9499c84750966121c0838e090ffa486c9f08da70e062b5c94485af05c61cc4161828d036a3222704c0bf08ce1ccc52e906d2a8d37761998fc09ae73fa415982b71e5d31d67f78f8f18ea3da2696cc21077234b2216c3f7088a10b2526c5c5090a293267dcf5d1f623e3467d8fac991332246b94dcf90ce21ec6824dada88a48b40dc4d739e224bec7a84aa382225052424c84921c102fe7048d73017e11aca6a40bf9ae6382405f8dad0e66582c90d95472ad22a8a6e1c0fd207535ce6d68e09292e02fc81d8d731bba061a6d6ce0908ce16bc0bf818107e1369e90d960a99af418c6954cb980e2541265bca5106d5321e07181be912703c444948798f0a21e250aca152645296e52d906c990303a4a5b477d8e461df2544c6e7151131f637197648ce7010433944118be2104204dc09b1b8531ce0ad934e94fb05dc81c49eb8b3229f223ec77713d5101623e840498e31c44929403b88ce00ea4d5c7b113551a9607486a484231e441084535900214d2333c7c90ccd31be831954695ef2d145a985e5168d2b865d68bb30bae2ef2537d7f1168d11ee23d8c8718fa1744638447b990231bc2e68c728633020c18c8ae0851b522414640bf817e330405f83e3017e0604537956b0b5e50b422184671b3a35cc0198163030e182466c8cb9206e03bc11b847a94df02fc3e28a6f009216743f28a1100e20e5406380fb1ae61f94aa396bd1bba2c9a537c0bf07c61cd60aa81b688f7011c8bf40bf95ee3d6c3fe80bf00e2525c1f8817f0b5e0f5c2338463246e42dc956841f08f61c0c36e40bf94de02fc0c68d2b0e6a0f549574a6f94de1cd405f818d0962118caa387fd02f616bc3df82a92486023239ac73515ef02fc57b4b0d8f421a5c3f44af7831a551a39aca6f0e66486c6e784b100e2582c6d6873494df1ccc1f881051b06119c0bf85af27c23e62426c4d50ad606e241fc84d158a2c342e88af6817f02fc0d483f083e72cac16840bf8f8a02fcab481f3298e0fc20f9c0bf20c61cccab485192242353c363852f032207cc41f880b07e21da40d3817f285615f241fc7330a3237420f9d1210db61b1cacc96bd0a5e16742cf883f0f7e5e1c5278a6f07b60a940f99095010502fe7049497017e48b458ecad72a8d02fe70494971b4e02fc0bf85af00da020452a40bf9c12369c05f814b0ad65e3c2d740bf9b4e3824aa39463163a32dc25987332436582c9448cd7053a02fc7dd4da78e663824aa3921b2c16518c6d38dcf096236b42f18b1720513826038950515b1366e07d8d9a8007000ca0a45e39c12178c5f485e517b5178e2f185eb183138266128bdd0be230326eec5fd1bb91cd681a87351fed2af60458abc9c0f03bc7034cd79fde3ebc0b48cb71dfe3cdc7ff8faf0bfa335a703c23519e938163048e709c0758c48e785c29c0311ac3ed85aa851b0a3485b4ddda07a41147ff4dcfa436118c6e796889b5b36746308dac9b9b57f43184dc38596433a590cdc316422f6c2f98bfc9b87302c60c85ed17d135166a28dc31b9a37726ffd2ed288e5294a22847524d5379e88f91231411343ea528d0f28892cbe36086c905a12c9e61186e31bcd2c965938c25164a302a593cb2f164a2c9a6fec3bd246e0f022b0c7b7103645442b04df58f6e0aea6f7d36d0e7937b637086e716cd379e6128b8118462ecc19b8b9a9aeb0cc45c74d6d81f6483262dcc5b1aea35b26f1c77106d9192e0fb864a9bb72f5c5f385d117b536e607380f31e6d02fe7a880bf1e212a8e30a8db8953b03ac0768ffa87ff0e1c5758a9d07fe2a8a66dc6e30dca2f4a551d439260a2a8a65bccb719b5375e23384b089af0efca4984d69bab35447b44dd190862f0c3ff8bc88e6b1cd48164dcf89621c0c90d84ad08ee10726e4c38517d5371e5a285d116810a36383828d0db921264248344996f03bc65b4dbf84f62cd2153c707054d36ee07f803c9b732d4459e85d9168d36de12292269b5b3bfc78887351e1536767b48f890e6a3e021a1c0cb0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca457a87ee9d2319bc6684e8d8dc61e2c3868c5727de25bc4b68931123619bc3f985510fa539ee06590ef264e19a4b134e3d8a4e4c6a195c797065535be715835699930f7416e8de693230f4c4c840d981b21692652c3bd199238f264bc35f059d2c3639282ef2b552bfe1ee8b0d1299085e10b935294bf297c9594aad955a419471440d9a4c2036252fd065076123de47b90188fb703fc1488c9681b339ecadf8e8d1ade1f6c23587e50496036417b868515fe288a06ccd6f0fca3a343ed8e911cf605d40d9807707da092cadf80d92db60c241e78a5f194a418406840d99cf606cc06c81b69d2335bc23585a69adf0e347468e7b2b7e01c46b7830107da2a5c1ed8a4b2a8d35be0388d6f2a8d036604c80d89adf3a3473d95bf00e2292c1f68a9707b60bb459340d981f206b46b780d89d1b0e347464e8f82ea169a746ce7b07e13a2e2ac90109d130adc15c8fe084330864a4746cf8d8e1b3c3a547798ef21fa2743c0711f3139ee73d8f989d031dbc3bb87e89cf701c42d24e7990021b1c36784792bc539de11582351fc51dae0ef876a9ce30c04b8e4e6f848a0802736c07f00ee1482348c6930d22020a72dc4612a91395e044808b1dd5287650e94ec9cab1a146fc4e53863a4fca728c4ff0e4652ac92b4de38f82378c3f54e4f88ca2caa55ec65f004a536a471c3312061203655e93f5259506560ca876d0d862034aa3819504cf1b0c36586d30daa238a0cacd311c8a06542d49547032a06641334e4d8e364fba325ce511849065669881952a8e54642e14195832a551a1acd4fb181907d61c6951e832b34c47278a61032a0c5c0fa930b0d6611e465285be83eb0e0c1aa41959a62393c0ca8e3f14c25664a068e4d0d6611e42df876f03ea2fbcb4a83590dfe192c6928e5197fe17cc5ee464baf1a2c9a1acce51030d07d63bb876f08f21be40c387e72a5e473434d839d299635fc25341959c9e06440ca8a612b32192c18b959703ea0d640bc83528c97393c53082591a621acc23c87070b7e1dbc72981f70c96105c1518ca51459394e0c384790b7e5664a068d491ca65a545f74e538ede3946a6590ee9c9f34c45a34e4da02a50347b8854517dd392e33889a29c931e34338870d0cee4b644bd837312464e3c1f44e4580e2061a68fcd1f2595192e380864a9c830e0c0fa8ab29c7f308ca8d8b649c7b308c5cd83cb16c938ee3e09510964f2c9c60f4e3985220fa241cc797061a20e2719c581180d35167198bf6965b351459181eb165938de667858b1c6716145f54e2fa80a1e7ca9d45098a061422714c3dd21e138865de8ba5078a2dba70fd747177138763b493609c371b8c3738b6e9c2f29dc5b04e1588f211fc28c4e13974230ec1e38bb89c231f0455d4e0f8f8214f2706c22106cd382e065930e9963038c658426784ce41a26fbc3831321216642c887a8a6b1c9429a4dd9a4b61de483a491db0022d7a169c6dd2912247210ec21d05a5375e3a483f29ba30e2c1c480829b4b0f241e58b8e9b471ebc9b887d49b3f1e343ea4d919db2181c732451f8e1a147c2de4a8f8c3a1fec18695db20b50e663fd8a8e86830e641a04d7f8a2614340414d7b846e45f26afcd7f1f6e18147da4d479002454a698cd311a8d35560fa87a69a8f3ee430390409a6317e42fe8fb69a2b308c5e48b9b176630945c086ef066d344e5a48b4f0cda2d2a675c6c70d9e1d4205ac0b50bae176469840b59aaa17546d14097a88a02d4ab1809709b1333e5fb85c91829096e391825a999b333415982b71e31333678e82b51f3d329e6ef84990926384a625d39920ca4a5a06dc0fb01b507ce12b8ad50e4a07ca56ec6f115912b4638c94a6959b11ac233874e9593094c41c44dd8e461372562c46b08ce1d4a54fc4631bad29760aa821506cd251e1c483f0817f01c405f483f8da628e482a459f9bb210346a3459d8fca37da05fc0bf0da64484aa340bf8b3a167c05f8947107e00f460f497da33a25f210fc21f005920fe2ce859f017e29743df883f1446012ca884a5d80e202fcaa3859d07ca418c52e84cc907f1f1441f80bf0b3e16744a3c3e106072ca451142f985e60be404142fd85fa0c0c041483f80e202fc2cf859d007a20fc01e85d7187520fe6d28da31a262b445178a2d199a29dc653477d8fee1ed490891908a13142404146d78df25aaa1cbc77d0d8e22f21a0c397010502fe3e2883f017e167c1a087530326382a1a0cd7b017f1efc41f84fb0552167405f86d7072a0f4c1a08a9f15921efc06587e90cd22fc418989468daf01c436b883f07860f6c54f86fb1d96167c5628ad5113d2b1637d8ecb158a227a564c07117f12a7e05f8a9f0bae543a54fc071153e308a562c69b0df645bc45c91aa953f01c43ff43ff975a2dec53b8b5e817f20fc3df86d707fe2a7c06583950fd21be427d8071017d2a7e038859f07860f6c56e8a9f15aa220c3d08ac4913f2e545d68bf3113e2dea562cb95175a2fc45bd86e9066d2a7e37c8ecb14e21a3c6e88ac5153e2b2456687190bd61ba43c98c4a95bb1be47658a7100e236446758d151abe2b746cf830d0bd637443da8ad51c1a333a586d06515590ffe41f87bf1c22032c1ca87e90d1e0ffc3ca86f91d9629c436b84fb0b3e0f0c7078b0c9c230ffc708838d0f7e1fa43b891130bae2d1a708c07107b60ffc3ca883f0df2) (ReplayFast.packedGroup 6 0x119c2d381750b39167ea318cde816b1b0c3658a6d0e9e377c20383511dae5e1c6f080b50b3e363a536ced705a602fc36586c308d61d4453685a69da318247684ed785a6188c31280bf2f461b2c36987810d865e1c76b85bf23ce188c16490d71b9213f459090af1bb53bbe2a48e229daf1b0c1698ddf080e1b2c3a883511dae37843f283f09daf377c3108bf5185210345e740bf8b3202fa2cfcddf0c42167a74bc22b04523a5a750c6071dad39666ef86212d722fba4d7c9d5137610344d74c9999323a847304cc199821fa264cc16d02d63962169c7750eda3262145c28b05a5362e61083b91b153bb600d806902692ace86d8ab306ce1f2cb514ee987062aca1abc31321b60d5c1b34ee787aa541273bd2a718e50d5e3e5964706ad31fe73b8c7e9a33040c184437199de0a8468c90cb04090dae1b8836a917f22fc1ef4ee1a02e18148094edbacca202a76ac753267a1d42766c02304013b1e3a887531d8b1c7c3514ec38b4a0652760c85d025d3afe311880108fe4a9275ec07900fa504a75dc7cd06d93ade866843a9d5f03f4b7e4d4982ae009c08f93bc998f35246634e938f5e41cc3eb4e7b82aa1f340c99083266e28ca73cc22d1959393689392ac807f42b401f4cb78f9a32da71fcd731fea3f8c15c8f368fe316643f84df5817e1fc26f2cff91e6e3fdc41a8fa098eb1b246f247ed98ea1fb47b44df386663fba0f1c1e32d091f4632e8df884e31f441384a5b8fa252ca41fc83f2f1a296a6a4c2b31a9114f63e6853c9bd7057c1384de9a85a43e26eec6d31cf137360168a312f7528ce2ba804f1465343e258841f1a1e37ca2bbc7690ede15da001c04310f621fc43380030db135e607d8d789b031f346c04d7989961482240c62309011a2e3458d789b03055495c911298f731ec7af832f1ed5352615b8f269a2f091c1004d158c16164a685c4531081148622d8520998f3f7c7984cc38302169a652c7252d5932460f586ed0501323e8be8c4790da27f2443c7b9110d06463c28525084e1ee447a892f0321307612987fb2c4104e6a0681390a6e41da4bec3dd12fa5d72606c5f71a492f7621196729793065cb184bb38afe43ba3f6cddd1fdd1a563d086951922118c3f64b338dc2373228fc52b0a3d025e391944521da025a269c50109a5087e3e59673291e10cc10f4b278e1e19bcb2947158a1e1be425644c58e2a109c4708931098a331c6264af385b619a4b1a4add8e56596a568d5a104360a3c84982ce84ff1b9c16e825104fd0a7e338829e8efb187c3be4ac984aa0f749754aaf8ce224fa10ec25f04391a366858dea84331ef4346821888432ccc82943fd87fa1082550c78b0fa5295e3e58a5692231ec4328c70b0cde5914328820b0846244252fc20b264d295e6618aae94730ae49334303839a1d141c68ad90b4616841814a158cd22a5a4c8c7af2d51237e1ee8a5e8d73433421f46ab92ce41348c8896f124624c43da8651096a5d5a325c5270655158e1868c8e89871f0494a82a923e10ef6acc9582815b02b468b435983fe36020fac38d26e6264457941918ac63132047d325011d036639495d2811f391404780d91a52064206ccbb303ea2d946118c2501b229dc5c040d986b2308c0fa8b650de238fc4e78c2501b23a4c2848c210c962b445ee4359984607d45b286f11c7e06440658c2517fe1edc06c8c1f0e1a0d6459294a72f36311c610897b0f2643bc4988c1b0d0239ec60e435983ea2d945d98c23184a307c53b8b810de238fc5ff87b706b2192c623879517dd0d6640081910626032c6118c2517fe1edcbcf962d142a116c60e91db1d1a1f0461041f583220f4c4e780d91f3206520c8cc23184a2ffc3db89cf17361e5c0c881f5194a0ef45b286f106b22c946068c470ba6307c5e48a571c9a2e021accc23173606440fa8ca5077a2d943788797184a2ffc3db96310d7107d60c88c23173635240fa8b65098658c41ac44c38de230945ff87970f6e1ae20facc2517fe308c5cd8bb3061a35243cb87b70fee03645648a39164a303457f852b170249b45ee871908e607d461094a72d8a1aac3be8c1c83eb2ffc0fa84c3183a57ec46f4a3995922e6c5d98d49100228e459384791702061c6f49584947330945ff8c23173635240c887970f6e2f24b1886ef0d73192c5508bdc832306440cb808e832306146118b9b0f2e2ecc6a4830d03222b745b24191984a2ffc6118b9b17660c346a48191030a1e5c3db89cf15922c9c5c0926d0c962f7451c8c0d0a5611cc35c85bc947328e4b4d4b27984a37d45ff4ac99846307c3718b268323308c5e48191032e174c606419198462f24377818517361e5c4e78bb31a920c342e98c0d032228e468a8ac916c934566118bc90ba630343778b2710023454ac2973f0436155a593cc2517fe308c5cd8d490f2e1edc60f8b270e1a49b432593ee9d530f441dd877123090dc6ae48370947f19c49434557890a120c2ab461b8c3628fa2abc55700593a9e0f389049d4b065c8468a4a9d47405c7c8855320311dae391979325160f5c73892e50ed6351a56dcaaf15b53a7e17b916f208e088454a82ce8d731fec35c47458f820e343f587ef16521dc434c8af50e892cce3348b329d330884b7346878e3e1f2c343954f08b65422284c2f701a65bcc4db90990a113a562f98db1884e36c2749c38d1cce)) (q (ReplayFast.packedGroup 6 0x25ea445c15f28de0ae44558867111632744fe437b82be53bc1bd4ab387062aca683c3951a0d36966b98ff49b2f1bc44034d91a32e309a28fc4730a3d363e3618c0b0f6631026c6d06b1b6628fa3bac7b11d1919f63ba8e20896f039c25b867c9b17058408689490a8a517a69ec5970b36288a635c1750c7216ac139846b0d9d2aa6a549010949720040bd82a9261611f470086cf0b8907e61c687c11002292c15483db06264c9c0fa8aa903f1318e51783f094431f040658d0126e510466358d3d18d610442f78c62941f2884507802c9b0b103427c4b0d961a359e62c91d3235535960b193dc8ebb0f74ba7875d223d0c3e187934a98db1ca491993df086e31b42998a209ab75d046ad916e9ac3141430b4d5b8a2e14546e841c385da070a6aac0992a81351eb5389409a0f0c046834d3d88223192261c0fb23d9003e00784c29a67003cbe44d2d801e3552691c00f1a65346e0078d469a1f003c705428b801e0a2a681c00f2df10a36007828c9a03003c9ac4cf7801e578a672c00f2cf10a260078288813b003c04e4283801e0a0a53cc00f14f1338e00795e68c67003c3194cdf801e53324f1c00f13c5036e00780da99ab003c984447d801e11f23e1c00f0f8520be007882e8553003c1544cc3801e3352628c00f18a13306007953094d3003c5344b01801e2c023d3c00f0f4d32de007969a994f003ca9f4c99801e4d5264ac00f2c31322e00790be98b3003cac242cd801e0b32589c00f28ad2b96007944e9597003ca4444c7801e131a161c00f05852b260079316867b003c19e4055801e0152555c00f26ad2a3e007935a94f7003c9a34a6d801e4cca519c00f26c9272e0079362932b003c990497d801e43aa36ec00f0db91e1e007878691a31b8cbab48cd8f622c9a43cc7cd06d120e60a98a32904b25bc498966f1033297c4ae47f18df24fe2296c52d28911f9e40d91910f6e300a3ddc6e30dde2f3a3d5c77b16a51e6e18995a68f070094015848312e90f361e689ca8f0344ac59f477b968617bc5a247759b4a2d641e38b568edb2ebc1e38b96833f56040cf474f92760e348c587ef064239523a5c7b10e16209236ac61f0cde158a0f1c1e304451b4e5dd83dd17111b2e3ca878b17ed1b0e3d797ea8d730e0c6b2469d8e1a1c645f1468d965232da312c4fd1a1d188e3f88df48a3f17bc28f4621878e20e22cfc71b1591167638d897c8883110435c450d9ca21d4a27cc79b151d07160ae81c486fb057c1be44e181de1eea24dc77710f10876395821c86a30f4c72042978ede0a5a1a1c49b1cb50b4e02084e084cf346c55540b582d61eaa051cb2f132902363788818802308c4565400f8022003c7ad9504802300440078ddf080e0d44306850f016900467ad8a6c801f3994008808d001e1db41339547275e45d2007cddf080e0b4c1a880a308ce0234008943d001e00446ef924d0b5e14340ba8e311c8e1524a3e8edc85a702342ce80110c42188c6c582d30baa13e41a1459d81460234008876d0b4a525c926850d1cc6167476797771b06418c9d78d2a8b3b00446ef84930c1234b2286c0111be113e6310862328210d0e0088bf685a73e140088bd08147023400886230c42028c6c88d8a8147028c04680111cc63a840c340a3811a00446ef84070c42188c312869d0146121c1a8850d192a2b9462c8d030876364464c82d318420ee46c68d5b1d920fdc4688427001e0d9473040a3811a3d6c6c886b2811b3d6c04686130146143c53640a39bbe101c36986c30c46189427c913d1d6e1dd40088ddf0f02028c2a48e3502f60d0cab044f98da61e042df80110b39023604686cb0d861d2c6ef840706a2004427c859d8b3a5c5227cc613011a377c203835100221b4c8c691211a9a0d4c9808ee5194e3e12046c0110c261b2c31086c30c4613e4046459d80221884311868d1c4623342ed85d11a7902d66ef80b5014700440514353afa630fa1a1ce2b0af9068e083846703450b4e74b8e83046a3a12059cbb716d20f2461a40a39c465c52046c7510d3900460468b13011a01a400d801107c60e54a0b899f026e02ca046c0a300220b4c306808d0d860e4ca8242d3814600443ba876d0fce1afc3f54295846a2a4a05ac5431db10236008808d02fe02fc051860d1f35028e36197871bbe101c1a88a6c811b348c008c38d162602343ba876d071a1fa457282d308d6370400880b5052a4b84051817b1445028e6ef840706a2389c0518ed11c4a365c72f42958f060d541a9817b1a0102d604687750eda0e343f482d308d637042d18a2281673acc71a83351cfd028e6ef862119ca33dc671408d9cd6004453d82d280230b4c6ef84070eea1b4c3bd86c3016a1d3c0bd801106a202349b58ae5052a0d0c645401180221b0cbc3874f0b3e0b4a008c74f0eea1db466082d30e9e05ec3ba876d016a168464480b328c61b5436980a3002216723a7c0b505a61dd43b6874f1ace2b948d94a6d8da61e044d7c5bf05911d3e05a82d3017e1dd4361876d2f0e1d3c6b08a6d0fd2060401d89ae94db1d3c3619787016a2b944d7ce591b0a1ffc6538bc28e9f0b4c05a85a10b4626bc511874e935f377c31089ae8e9f377c310862323463b947778e34816716842d187750eda0a546dd8019016502d616980b508ce3b5c05f87750eda1d3c66187e88e9f0b4c05f8ed7016a) (q (ReplayFast.packedGroup 6 0x55cc7b485451ffa118c00683fb06821534a7c94a8868300247fb857124360fecab98f690a8a3ff47ff8f37001a3fec25c8db90bee3a6c4a4886910da21c465988d7118653acb2e85f51dfe40042d885d10cb24bc41c28b5103262b24b0a4009880e55cc6c495731ed200347fd85f71d3615b40048cdf115a3bfa004c00d1ff615b41a0844d0bee3cdc6dc84f711d223944648851081e0024060456d89661024288cf37083b12e47ff4365a53253aa1a0c487092a0d0a006c5f70c1a3ffc7fe81610aa60d047fb8543089e32ec7d09423001a0d9424384990687531c77f43419ffe18347fe85530682362c7b4434186860fec3068ffd1ffe04142fb8177197a1074ab98e4329b63e841a08cbb08ae15c43419000883b3ffc3068ffd0aa6058479b95731f4216d4baf44118942531a1a1cfff0c1a3ff42fb8ff9089210447b495731ffe18347fe813d0aea154c7d085b50686170c5fe44118aa615140868da887573ebc30a80171f4204447d78fff0b6a0eac77f89fb011235f21d5cfa11ffe3ebc09e83ab083a4ffc27e81b3264a104220ec5f71f5e3e84a348faf01c6529479b43ab8bee153455188672e3d0d7654e8089092e211c05543418a9a3ff42a18ff71c563e3c7ff86130c1e15d4ab995431f423bfc2da808919a506f67158f8e82f33e8400bc01700ab17f47ff4017adba015400b817916720d04a458f69037a24d49548f8e82f35b740bc8f6929160d060dd83ee82f306ecb6e801700aa05e430a8fff06821f847c7815512690d060b1805508ce5b740c08017037a24d47c7909d111e156442e8ff910fa013c0df80df12fe0d046a541bd81963a6c2a681bc82f33a6c5cd808f019615340bc8f69037b42747c785670ada0c4c3c34055adba3ff402a8f8f1ffe154c6c581791ed101567fe8607002e5b740dd8e9b075615340de80cb062601547fc8449016a184c5a340b59ffa181c0dd81ad0c263cdc07180b4837b184c5cd4017adba06ec19290c31ed2005c7fe86070a8a1fc200bce9b002e03a40718eff1e6e2aac0d6841c802f26cc2a696dd064a430c7b48163006606f443d888110ce25247c7856b1ff2005c112824d195a400200bd6dd06be3ffc2fe90c303760d748aa8b471ad2165c30a80171682144420c8d8893675b7449a841d883a3e3a4bfc0f101c63fec45c8f36883b5b74192841c926b0d7ca518ff51fc63cdc16782b906051fc63098bee87570eac309808e8fc35b7420ed0c31ed2354c7b4816310d2219c42e887b262638146c48ffb1ffe10744fd8f371dfe0264a6b47db88a240021b8cff3064a0cd41b88e6f1f811c56243849525b63fda0b5ce9b02d605a40ae81631ffa3fbc7c78f69022a05bc19fc36106ba0cfc2b3878682033a6c08084a11985129e0be8fef02e23e3c0bf8ffd02ee3da403e80fd1ffe15142a9897112920ccc4348fc110ba04be639812f064a3fcc85c829b1d99107e1268a1a883b17f4643436d84a20b7463842f98e4a290c17c875081ff07440e7808280731be423a872314e22b2c6919402803f007c01c868f12fd007e07f841d01fe3574026801f00961f0401c868f0cd2143c3f893e10b325324a1c836d11fe0c2c18d8d1d13de270c4ee89d5137626cc3c9893481ff00e4287841f0d3628ac07f8ad8883f2bb4253890900721a3c287801f2996107a20ec38d0839129e3e080390d321a6c2538a270e2a1664a648b288e2b1f0473984a780721f7c3f08aed083b012c0268de28073143c37c97270d9e1c54253803900da007c20e87db0f42539a01ccaed00711f6e034806b00da1f6a01cd7270a1e1b3c38a86f9094e18642d185a116e601ac00f94390fb600e25b9d7270a1e18642d185a105fa1b3c38a86f9094e03fc51482432aaa107401294028b2315142c84041810e0104074803105a64f725aad07d290529fe2bf8aa092e339dc4a4427d8de2365c4b8827c94c7012c8e3433d95761e8432481c72cb20cf46db4a17878a0aea356c7b90d59266e30e97e4931319fc53f940529e509b60aa8a63210609b43b88a172445252e3858e908a5b0c341e287910e1a1edc33881eb1312252c4cd882d053e2ccc11a82e50a59087eb39804f043d2cde717940504865ac2559c78b0f5e5a82541c7af1c962612344d191186111968f0850f12121e944bf841f0ea61c7ca658465004a1a8c03c90b68cbf1a2417b916f208e57141108e9f04c60b3c6bf865f03920e2c6e24a4b878a5bea51cc6f70ffa478489389090f4a31444bf494f9486288c3a848dda436309a356c4270c3e1fec2958473129e52449d188dd14721ab2455c8ab182524d630f87b91c7a2592455c5c917e91b563d886d4874718743388934860703245c0830327da2dfa1a8c7a523850cee1a886b91c562aca181c1f917160c0c4868b76860703245c085d516f507e69e480c9966e4e9406493b916f903260649325171903260e693a506762dd49ca89970f6e4efc5bf80c9170e1b8c38681f917120c0c5bc85f327de0f0c1e483c71c922d545b993c3170507e60e6927f15062b640fc85a30b4228b2181cb7b274a07348fb85db16ed03269df8b7f039a15349d2833b170a2dd49ca899706065c945c48b7707462de4332850500ca1c8c0648d6118d61174ad68dd11a96292c1f6835707b50e8e37787b70ff611bc38c85f31a82408476f93ef0746) (ReplayFast.packedGroup 6 0x43c0458ffd258653fc0b541679ed2110c233846108b63ff47fb97851ff2059c1fb84bd0aa210a4469885d0259067e123900082d73e84099cfff01af16d40c4405f817e0e3a005cc8d1ed2017c1f18fef02ca002c7d0803302e2012c00480d703a606ac7ff80531e6e36e425c92cb10aa22bc63b90010682020c8428a1b08d637947fc85511ff9035e6468f6900be0f8c7f7816500163e8426f8033001201ec07b80fd0396144479b8e571dfe4bec5a38b3f090e125427884ed1fee2d3416988bd0e46315431f84d680bf002c7d08ff31fea0e942d48c8d1ed2002c7d0810f00123ffc9928b3b177e05544c0820c801700244ef80f71e6e05c40d3851120723bfc1a192fa8013002c0048ffd02ce04cc7b440098016017c7d781691fde00247c781631ed23a6c05ac3610551017e0e680b51f423ffc2da860d1ff6002c02f815900123e3c2fb80d70a9a06342b58ff9096a17d4632891510662314a5c94c32bea3fda06bc0b51f423ffc2da800b02b200247c7815702424c942e0877b190502d605a8faf001600247c795731ed2059c7fe860d1ffe035c2b581a70f8a159c0cf854d06ba16c4a3b40b581ae15340048f8f023a002c02f8e9b02d2058c0b580b51fde0cfc7b440d780123e3c83d8017802e3eba005c0d71f5e05e42fb80d71f5e002c10b83651e6d085e0718d1f190d002e0058ffd042e3ffc2da818501ae3ebc0048f8f0bee0d8c1d58f370116321c25e887b1ff221cc9a8810b03110eae07d8e0316890d8e1b1836580123e3c0058ffd01ae085c0ba894711710d8e0c280d70369085e30a80d780163ff40048f8f0c1a3fec7ff80d70ad63fe425a8217034e06ac0c6884d26323e8210bc00b1ffa18347fd8fff00123e3c06b856b1ff212d422380470ace165c02585f7042e16d47d09573033e3da420480331e6e36e41a184f700c6239c1128cb3299e53ac77f421780163ff40048f8f01ae15ac2a6821706ba3e820cfc11d0096135483080f72aba067a1aec60d1ff63ffc7fc84b5088e00247c781750bee17d448a8917118a12dca5c94c31e6e3fdc07b955b233657d210bc00b1ffa18347fd8fff00123e3c06b856b1ff212d422385970a9a05d40c2818d29ca319448a8833118a52e410b40d780163ff47ff860d1ff600247c7907b1f4216d40998f69021e035c106c1ab1e6e36e404584b903e3407406041eda5be0c0a005c0091f1e002c0b9ce2b1ed102f62348b2a801715fc30980bd0a8a15fc0048f8f009617dc7ff860f15f2400422b81730a9a519c2c88fa1120223ec0d3889110ba0d7c7fa8fe3045a04b4005820d26be0ab46b68f3682e7400422b810500123e3c2fb907b1f424b0c08785b528ce216c2a888731ff2116c0b981ab06c505ce0b993e500520d8450e40bd8afe07b49618fa103e200247c781a720f60474307810506ba02f477f435d8c1e3ffc0048f8f034e41ec6b4932506ba13f4ab4947686bb31847fb846108310d0e2438497068507c62bf861283db15fc3098fef06ba3bfc2a285f710ca240c2ca900110c222240048f8f02e203f41b2871708d229045958225048e3f8c7e08045066607c4a2981ed0c523fdc13584a12acd0d967f7835d1dfe00247c785450bee2194481891310b621cc02e85910a9a41ec7d0810f0bee3ffc2da85dd090e52941b1cca91e6d0d762a285f710ca240c2ca885d10fa218c45980091f1e1c5c1ae805d01d203842c88faf1e6e15340d58abd1ffe15447fc435da00200247c785f7037e3ebc2348a410683091c73a8fc0843308e46564217a98606f620c8ff681af00247c7907b1ffe4f94010812101ae3cdc25c8b3f25c64c943d540d781ee4c9406b92e30f5504ce0de800980120eaa02cd4631f41003642c81be8013003430781331ed205dc0048fa1022200347fd85f71ffe16d41ae8eff01fa0d047fc845d14d6085c02c854d06c60864a5243639f4216d479b8db91019086622e90d314d6024410c8d20842f03f47fd84b309723cdc04894a5288a50bc12b821721d21004a8540598222539448a891710d6235c42b814100be016496584f71e6e121ca5243418222111c25a855929ca245448b886b11ae12dc0a08f3700b25364a52413380123e840068ffb1ffe04cc7fc84b50ab2539495f8948826700247d08111001a3fec09985451ffa3ffc2da835d1dfe03f40bf81271b12056c53582190a9a2524baf887710e23cdc04288c329ca12cc0e680d684330fec2318363087a0864362413382b600247d08111025a2194489800d1ff617dc7ff93110bba156424384931ff20266a608ff6801300347fd80091fee0d0404c8f371b7204ccab98f6902b604342b683651dfe531c7ff8c691ff220ec6ed921b0ae104ce09981fbaae63da2099c4b3001a3fec04c8db91e6e0d040048ff7008617dc74d803302b604341b28eff01fa49eca6384a7093e129424384d91aee1b4422c83fb197a2a3c112854d00c625c42b8845503f640047e0841f1be502661a0800d1ff617dc74d81a919be26fc20480991dfe12cc0998a9d1ed2056c08684cf1ff2111c24b84f710be04b2267ce9b19be102426780091fee116400684a929810d060048ff7001a3a6cab98f690a8a3ff423183410352337c4df84090e6253dc23a84a910650d06ab98f691ffe00247fb800d1ff63cdc6dc8c691ff2530424380091fee)))) (q (q (ReplayFast.packedGroup 6 0x360421f84b301850016ab980048007002c7c7855300063fbc0be80052f060d1ca458ee8805f15fc0478eab14c6110c04140059fea06a479b800b1f1e154c2bf800100123da4086802f1ff604140b3808319e6298c7f182cf05722912001c00b1f1e05840048deb0286481c43788b306f20c94bc18dd48003089419f837300023ff40b680030682002c7c78fff0aa61fb4138819e8007000c7568fa0800301f404080090b5e000c7d0833f28c63da40008f8f021a089402a4001800200242b58afc8007000c19f8009000a01047d7800b1f1e057c088805d011e15340a08871120602647fe85931d563fec2278364813301047d7800b001201740478005030a0264000405d80823ebc0058005030a000402e8fff0bf23ff404cc569067e0dcc1128e9b03720fac73482a90fd9017602e8ffd0bf23ffa02ec0411f5e002c7c7811100120cfc1128081265e01563e78f8f02be52c2020c055000a000c02e84a11fee00dc0208f3701c6014c19f816900020894004808f27ba153422794b71ffa15ac7c7405d80823cdc19f81691ff6022c4498ffe80830cfc0b481bb000a000c0008373044a01e40048e9b288a1c1c0038ffb00ba0104a1784d1051a0fca02ec0f10012127c7fb8609006e11344e693dc8083034c000833f06e6020474d8a6d14f61cac573843e800f024424e8d7918b20312002c003090e0cfc77f80051f5e05a44244005800a3bfc0448003090e000419f800900163e3c7ff811113fa21a465988750156062454e85b11af2132c41585e2800b3bfc000833f044a3cdc0028faf00163e3c0af8111000e0bac623400780163e3c0af80e1000e3fec20e82d6800f00240038ff70ae2486ca824007841a1f6a002cf3700a63bfc0018487030a000419f822500f20204004816925f6506c35284b309ca3fec29086f90e4e10fc9e393a90bc63ffa001c001067e01e40408009000a014c79b805d1f5e05a4001851b09663ffc2fe821680073ebc0718169044a01f403c80811ff6001c02080b10006008425992cb10aa1b6401981351ed101067d780411dfd000e7fd8faf02d2022c00480b1004a10e42a680031f1e15ac7ff8ffd1abe52146978eaa8007038c0b4800326b901760028f3700a6000419f822500f202040048e9b00163e3c0af811100ba3bfc058802502d63fec6dc81bd087215340a0886d29c202620decffb1b720cfc0058f8f02be3cdc25982d682d7328c6b584c91985017619f800b1f1e057c03c800900020894040803101c201747fd851b09665304a568ff710aa08343ed86d880bb0384018833f00163e3c0af8001044a323c003c44d01310016000833f044a01f400494a5152a3bfc7fd8031153a00147d7800b1f1e010c0af811113fa21bc43688b329c245f41bf8ff708a61f3cb498ffc800b00040048a951ff60cfc112807d00f201ac00286031ffd0016a52816900122a5477f8a9d00623feca0d81bf139a125443f93dd18ee3fdc2779001077e1a4460f40019ff2001c0028fa100023ebc005805d1dfe52941a1405d800a3e84018833f1ff200047d7800b1f1e04440b5886d11aa057c003807901020024113805d153a146c2598fff0ab210a43e383f50379089e023822500f202040048cad22fa40042248445088e3ff47fb8ffb2d121a4c291416b801627f47c740019ff2011c19f822502d2000477f803101d205ac7fd844722fd05ae040806b00f201f4112833f1ff2001c0028fa100023bfc0748031008e00242918fff02d6400412386911f82089c22484451ffa5a247fb422781d200c40b480091d364f748be860110c23ff4a38822682d70cfc0b48047044a112c8bf4001800e01e4000816b15ae02da0b5c0091a55000619f8169000a3e840038ff9008e089404080090b6258c46b58ffb19b2111c0788e0527ba21ec4398000800b0d8c0038ff900fa01e400493011dfe05ac7d78005089211142258ffd1fee4004b4986972d1105ae77f8f8f001203a40b58cfd1f1d0d0619f83732dba3eba003c33f06e60d04003436589423fda1b1c33f06e60d0600583f0800f001c00b81b282d715342aa8afd1ff9001e19f8f8f02be3fe4112816b1e6e0d8c7d08ff51ffe156425e814310de21b4448885711aa52b400387c71dfe3f8c7fb824108220d0425b8ffa86c73e3c088833f13fa21bc459818502be089403e808100120dfca8287cf0e06202c2d7876f030e3ff42bc90771c6d0d0e79b808b067e3e3c0af90871ffd05ae19f8f8f02be121c7fc807d00f200240d48fff1f421564088814310d221c443a88c306863fec0b58eff020212747fb85c326623da458e8ef482d73e84044816a86870d0ca72435d822227f2002c33f00163e3c0af822503523cdc7ff80e10ce612f400243439ff212d47ff41018012150445a872302010d06800800908aa11442258ffb1fee3fe42a088b507f6143219fc3891fdd0b4e2a98ffe844f1f0c7b4420d80fa00248e0807d010204145958fe300163e3c1068111021a3e847b481a92f063cdc7fa8325111508360058f8f00fa02040828b2b1fc6091c7e081d70062057c1128043027e21bc43488911166089c73a8379055a3da41929783026e3e8401080891fea20c415c83f71e6e03147fc400b82e232340058ffb020a00244ef91c103563cdc7ff8f691f42043c0b3820d1c123e62106cf691f42) (ReplayFast.packedGroup 6 0x16147f5416b8de212440fc416798fa1d34157415d8e1e5d620a2d06d0336066423f88010e461bd436e89e3013e09942188a0f1ada13720a1c7af2796261209bd289229209043e487292c9e4aac2b980310a66166c2694133a51245241208a63029a1404636412f92d206ca080c651125e251406981011bf6093cb3541018c3e1c2c3378651125a24bc49b894508da0afa075d2071c6503163908c8a8187095435640ab88fe19943918cc11da5026638f8a3880c334f4b95912080b70f145a98b3b0b3a0c0a02ccacb00e9015645f887a80972bac020d25b09f60aa2018d15f090100763e691970442411c395939104c610d43338a5102a64a4a005c08f168d00260058f2100d2006c00e806b006204dc78a899f00123cfc19a8f25040234ec85689ef078e4f144d3400980123cec0268f2f00963c5c1f08f4309c20002018c00907063cea005c0091e7601341f38001059e35cc4cb4009809a3cbc0258f1702be08ac004800b1dda3c543d48948802f057c41e400b80d2006c00e806b064a002c7928201002e0a6c79f8331069d005e0358325003a002c7928201001201340258f2f04563c5c0af804f1e92014c7758031002e3c544a4833110da3cfc147800101d62b1c65684451ea255447a2400b864a002a00bc3252e15002e034801b0c8100260278f4900963c5c2ac8f4e800b023c53e4003808a4802000c0090002000c7d780051ed2005c7fe817723823fec3028b46800b000c7d780090002492400b8ffd00163e3c0208ff300aa3bfc5a3800500b20c941988fef2dfa42d406f80f71e6e021c5aa8fe303ba50141b88cef2a4e1a7ca264059824e2ce484e8dd90b0a2d3a02ac0411fe600040018faf0012005c7fe800b1f1e3abc7f78331021a27f41bd8869240e3b02020c0031f5e002c7c7810d024e00cc00080092492005c7fe83e31fde296c4fe8b29200221bc434886d1166217473a8fc1008201dc02a812f21725e14012930480ab00cc00080031f5e00241f1800b1652005c7fe8f8f021a3fbc52d900113fa21b443788b31cea3f04020916124923a6c77f80551ff6016479b80db09963ffc2ba8553168501660018faf00163e3c0868fef1fea27f44368857024e002404380e116aa52b44e98fe309660ab40ee8e6d04761cfc32d960906ae4fa202ac00100063ebc1f1800b1fde3e3c0868ff513fa21bc4598e751f8221b442b88691966230400b8ffd14b64004019816100863a6c22980ed22fa31fc0ee80551e6e01647d08409137e1cc415682cb07be0e7c0d0847f192a0a2431b90d480b31c545614055810e51fc4e98ff9055a1f42020c8570002000c7d7800922c249240058f8f002e3ff40b080432382074c93e8ffb01be03dc77f84531e6e45f4043947f13a631fc7fc82ad03ba1f4200bc01700063ebc0bf8001001247047fd85fb1ffd00be5358662802f00040048b46800705e400b818500063ff40008009168e17242ea85d7168a2cf45a893c727c2169200bc001168100161508dbe800700040048607168d00060018faf02f2001479b80411ff6000c7d780171dfe03a402c8cb300023ff40178f8f02ba00240888345090e2a547fc81ef28e501060008ffd00063ebc0178f8f0012010200bc01700023ff401782d31f1d005e02a8871120600047fe80031f5e00bc7c7815d0012005c7d08d151ff604047fb844f0c0e3aaa02cc86900ab00047fe80031f5e00bc7c7815d05a6050a000c0031f5e015466c80031f5e00bc7c780051e6e000445c817b03023da47f7810d1aa621bc43488671166217443d8e751b4234147e08ff31cd23bfa02ac02f1f1e001479b800100aa3fec45c817b03023da46a9802f1f1e3da40868fef000a3cdc07d80031f5e21a442e8da11fe6016402d80e91dfe04040308fa11b125232030c02f23be1fb202cc02f1f1e043400181c51f5d01560018faf005e3e3c0ae80f100b23da402a8dab12910156004805480b33ffc02c817b00063ebc0178f8f02ba00240308eff1902506c2a6849515623fda030c02f1f1e001479b80031f5e000407a8ced14d6118c7fc8ff70ab2528426d8aa2805f05cc7ff80031f5e0024093802f01e203a47fd8eff020201847fe97850c022fba030c0031f5e00040ba897e805f00bc0018ce91f5d00be0028f37035a3e8443e885d005e001479b81ad1f42000c7d7885d291a3ffc000800902ea22e47fd86030772308404780bf07dd017642c8ce8802f000c00b400580063ebc002817880ab1534047404182ba182c229808f0a9a050c47c8eaa800b000c0028185017206c2002ce2b00063ebc7b480e3000a33a2017d2c31ff900160458f69021e21ec439813280073ffc0058f8f0002000c7fe817f000a3e84088802f1e6e012407b88b914d6020c7fd8ff908c615647fb94a111b621c40a2402f800a002c05c81b8800b07ec0d48f37000a3fec25c8db900063ff40058f8f0002056c0868c691ff2013c22e94cf1dfe4b24a5640059fea06a479b80031ffa05fc0058f8f000204142338a6b19e6020c7fc8fe3059e156415c910d1489000e004800b1f1e000c7d080051ff604142a981c9022202ec438890302c200042fc802e800b154c2ff85928007002c7c785530afe06a479b800300b60184002807f02ee05f47b48fef18fe2524442823918aa21b47fc900103ba215c3e8865d055a)) (q (ReplayFast.packedGroup 6 0x259c8268a7716760fe4ab88b4f0f5e206c84086f50e3e198ca0289890c8e1dbc1fd94c118922bdc2e0809f19150fe69928b5300822cd40a8830300b62d4453b8b3b2d4a1c7c128871b015625bc44b8b4921aa241459c83cb07f2472c59e82db2efd05460a88b4b264605445a58041166a016c5a880ab12da246c4b78a67264a2d4c33486850cfe2d3c5a4878b0f5e4a1c3cd8b3887274c9457b850528ed0546992815100b62d445a980ab12ce41345a384812321096e2f59063167d054617b861f00b62d440208b350156259c826896f12624c945a99729167a46440a88505167e51dc3c089431686093c29791a923a616fa0a8c2f722de1d4c5698b2e80830104181825704b60e4c5a686fb02a21c9499295ad0a0a359c400947687270104181805b16a202ac4b3904d264a2d4c1c9914b2d8a2d2a1c9d32516a61c3402d8b510dc601041818257015625bc49191971696127c5a483930cd219bcab78b4e8727016c5a880ab12de248c9928b530e1a010418182570dc6465c5a582ed12620e4c4ae449f80b62d44055896f12464c945a9870d00820c0c12b86e3232e2d2c176825b102e24c4899866b0727082c35582d10e622cfa020d3c51676096c02d8b510156259c84d904d12de4c945a9862d07ba2ce40208b4d0dc61d74b5487610f6e38a45a185bb105e2d12020d32516a6016c5a880ab12ce41349e28b3b07ba26445a787c1213618b459c83d300821ae212dc05b16a202ac4b3904d264a2d4c8c88b4b278a2cec06e96c50605037638d85de80b74c945a980dd168e016c59f85eb04b60c0cb918b3900e22d3c3d7849f166a129459d83d1072512961e28afe893f0f5c1c9cb41264a2d4c06e8b4700b62cfc0388b4f154e25ec49185d5167a470c9f887a5169a580c5a4405b84b60c0c06e8b472e462ce49928b530726127c59d830d00b62cd403883d7169e1ebc5568185168217245a288130baa2cf202dd7231672127c59d830d264a096c1c9805a893f0e4cb9191dd16922ce49e29067166a081c0f58fda872703745a3932516a62bdc2f4839284b703745a3932516a6096c240c5eb15ee17a459f8393a0c62d0a12dc393166a03745a3932516a601c45a7825b167e1c64553897b124612045a686e709d21cdc334866f09274c8c5a54481a64a2d4c06e8b4700e22d3c12d8b3f154e25e448d87af2e6619a48c48b4084b74c9406e8b5309021bdcb9982f704b619a445e84290a060db45a58dc52322074c0b8897b15be0d9a240c731264a461c03880dd168e2d4c5a787af2e462ce43c88b3b07262cd412983c5061a1ff45a6917112f625e44bb8a67123622dc51f83b31692061437e805908a22d2c39d8b4088a3411cad3843304e105465a3932516a617ac0a8439385da0e4c12b90891bfe0b521c9d32516a603745a38731167e17ac3928b4d0e0a0f5c1c990ad169e2d046338b4882a32bdc64a8b3e81bb01c49928b53169e1ebc06e8b4d0dee486c40883c322ee2cec56b8b352e462ce45a481eb16824c945a982bb06065cccb94939f1fa2372c59e40dd969e037490d8b4881bb4c945a9870d0f5e5c8c59c879115ae2cd433881eb053e054459940ab94de371c5a08451169a20042408b490dea02ac59f85db167a143cb9493ff1076037462d448188a22d345a086290bb62cf4acc850f11fe50e430744518dc62d043ca85db100e2cf45a085d1168a4ffc91a81250eee1e14acc8801078612045a4849308a22cea249c3c3078e0f2459c8b3503fe1e9a240cb410ba22d1423c83c30c52120459d819d0792142c3838b34890317445a28451813e41a221ed45d19fe1cf20a2c2550c410026004814480c30024030401d8012007207fc00901fd033600480cc862b002418a42f980120be2136c00904d910c60048d5a8853002432f441f8012318a20ec009129d10660048a4c882b00243c141a38012068a204c0090d7d10060048ec287eb002441f43df80121a2a1dfc0091b990eae0048a8a86f70024284437980121a421b8c0090a690656004819486db00246e842fd80120bf218cc00906310d960048d6286c700246dd43578012361a1aac00915f50d3e0048500868f0024576434580122bd21a1c00914f10d060048546867f002456d409f8012027a16bc00913fd0b4e00494ce8597002444d403b801200ea15fc00914e90ad60048a72855f002453442ab80122982150c00914010a3e0048754851b002452a428980121052138c00914a109960048a4e844f002452442178012291a106c00914850806004927c83f7002415541f9801228f20f7c009147507160048a34837b002451841bb801228ba0dcc009145906c60048a2a834b0024514419f801228920cdc009127906660048a2282f300244ba402d801200b2041c009010505ce0048a1080db5b9c11d8d6e80d71b9c1b6406995d22512033d3b71ae1013e1548354809b1c346f740498bd25e74344401b95c6261200cc5ed0a56156a004c17900ce01b4034806b003200244f7932516520e0c92c89f7134e013402483e707c60b3c856830313aa0f74a788ad713250066004919313dd00264c6908d0332273c4c680091d4a17344e3400982f226340cc804f009a006c00c8049034a43e459483e7071a05cc0048001059e0ad40fc4199931a07340bcd5bf131905ce4e189e700d2013403689cf0b5a) (q (ReplayFast.packedGroup 6 0x2fdc02f8bf90f1601dc3d7859b0b2e15fc0dc80e717ea1bec7698bd70e3244744bc891b0fa619a409bc75300c2143ca3a40e78f1607640a18ab317e219a44c18b95078e02ae9e28bac80bf01dc02f8008813f1e443d78caa80ef00240e6859b0b2e064c39a8bad07ba0c0c0dd9115018e0db202fc1550f9a1ff42a682a91eee4c447c94041886e04da017ce3b12760e343e0831b278a200c017804100be0fc411e805b0fde54bca9e81f90e922aec1108a6480bf04140b880bd0c56119c306805e808300bc49d838d278a41741f5953d047a0102017c077005e074465c402f813e38ec03b893b071a1f0418d8803005e462c10a80e6805f4f1449d838d1c76027c03b817100e20c6cb6083eb005e0204120862b017e41ec2d383c11bfa073436d951d015500be04f8e3b00ee05c449d838d0f820c6c401825b07820c84368822307be00bc315425b8f82039e4ef907b034a25543f787eb157610ac3b2409f80ee01fe1a38cb880ef38ec49d838d0f8201c41f683f1047a01dc03f862b017e027c6e28307034a29ac4d882231a920c840cb9546813f185404f40aba6820b2204fc38d07da01fc31580bf12760fc411e8e3b00e24f148508309231651e4752954680ff01dc49d838d07e208f41f68e3b0636200c03f80bf08d6272c51981570376186c04f8681044600ac29c409f871a0fb41f8807700fe11ac71d8803146602fc0ab831b1396186c49d823d278a326c038888d09620b2203fc38d07e224ec9e2807700fe08f40388619013e393c184918b245a357c25886b2813f200c3e0831b071a54bc55d83f100ee01fc9e2866925060fb41e182f50c32357c1818c1b17362d946cc8c1e80ff0c1c15a407792760e341f8823d07da38ec3e0807106364f1403f80772f2e05d488087ef0c321e8404f874f1b8a547c3a083b7251e322c6af86b2813f08f418482210d41016e0ba82d6808318ac1c68467033e0fb2004c98b130e4c945a9805b16a202ac4b7896d12ce225c8798923123641340208b350de200245a6870d013e2d2c0a8857f04e6096c181825105ba29dc39e8b3b08aa1f2c401831b055209a45a7878b0f5e19dc3eb867b06e60da41e6820b16720af41e583770972039c598827e84d3054404f8b4b00b62d449928b5304b60c0c3e58041166a29dc59d8803055209a4a908b3884d3016c5a880ab264a2d4c0048b4d04b60c0c0208b3514ee2cec18d8803013e2d2c3e582730cd205444b78897079655dc1348b4903ce1e8455d82970c91096e139866904b509ce04f8b4b00122d3402d8b5100822cd4055896f12462a241819323264a2d4c02d8b51015625bc4918009169a010459a86f114120b6c54483030e1a027c5a587cb04422ae416796e7272251141ed8d171415054604f8b4b00122d3402d8b5100822cd4055896f1246299c0a887bd04e619a43408a8916920c0c9438e99167109ce0a8805b16a200245a68041166a096c1819383167255dca928b4884b7027c2494151813e2d2c02d8b51264a2d4c0048b4d0156259c826896d123623d45a787af130a05445a187811682414c2c185272b9a19a412d8bdd0abd096e1b9809f16964c9409e9323280251320a8d32516a600245a6805b16a202ac4b3904d169e19dc04f8b4b0e1a010459a86f112de248c0a8801d0605054604f8b4b0f92016c5a8932516a600245a68041166a02ac4b7892305ba2a243349289167e51dc2f5916b27ce2d1c41d8b3c813f4c945a98009169a1c3402d8b5100822cd437880ab12ce41344b6891b12de248c498898713161ed48c8809f169e1e2cb1c8b270cde1d2c6fd8aa123e605b439b82e5089215442ff80630bb6210204fc09f02a2166402d932516a62d440558967209a464457b825b168d054604f87bf00b62d440048b4d0156010459a896f14ce054459d83151672153c5408b4882a34c945a9805b16a202ac4b3904d00122d348c887b50c3e1c340208b350de225bc129974d08da209459c832b0c4214942db81850b8a2d1204fd32516a6016c5a880ab0f6a187c0208b350de22d0c5a08527013e054459d832b104a2ce20a8c09f264a2d4c02d8b51015625bc498862b15a624ea04fc05b16a22d0c055932516a6259c82691910bd22d1c3bd87810b46027c0a88e3b167505465a1932516a6016c5a880ab12ce41348c8877b1682149c40087b50c3e010459a86f10656288459c409fab8e51e429b92e280134c945a9809f1696016c5a880ab12ce41348a583f90cd2016c5a880ab12ce4c945a9815106061c6c0208b350de209443fb809f1696187c8a087b5209a25bc498944d232209cc32a820b12762d3c68980091a862cfca3b878108de284c5a1400980b62d440558967209a4c945a98b4715ee2a9c2f48b3f00122d0a139c05b16a202ac4b3932516a60544181871b00822cd437882510fee027c5a5861f228211b421184bb167e13741398d6d0b860e4a1fcc3f900b62d440558967264a2d4c04f897316950fe69928b53013e2d2c02d8b51015625bc498895d041605443f987b512ce41344b6891b289a0c6c49d8b4f0f162a848c887d50aa20dcc43c8b42813f0544181805b16a2010459a86f10156259c826896f14ce4c945a9809f0cd21a1433f8b4f16921e2c4c892870c6251347538b38813f5a943e5932516a60544181871b00822cd402d8b510156) (ReplayFast.packedGroup 6 0x79c079829f1266114c14a429797fe059e0b3897b052e0c0c17c82ae852f0a5c5d79193055d0a5e15783dd02ce25ec49190f300e2301c14b8b610dce0b744908a8902ba37ec105866917b24c54601429780e2301c65783d7178a5cdc8568c0082cf0a5c88f86c302ce01c4604416780120a5cbed88150bee2c947528baf02ce0c54181429782ce0c0c00488150bee0f745d782971d4a2c9214bd1710d8601c4157416780121c3418c87e722e20a5c52b9323208e08843ab86c318122f64334868108464c9c27485cd02ce30045cb8bfd178a2ccc86081eb16c10c6600488150bee2c942f58bd92f3e11fc52b8d390806418218ac6e307ba29dc19b911f22962d845cb87ad0d86300c1ac81f4852f295c5ec8aa7052d0be617c8c03062a248c498870d273a1fcc5e28423195e2d8437383190e6e2f6426f84752c1d0be649182f92646190c5e243198dce5d9418ac66f052d0be638187fd00121cac17c84790dba097c15542f991c2002438688150bee2ff45928a57208e2f6421193d2856b2f142ea8bea855f30242eb8bea852f01c4603422f85de095ca91409997f6026403882ae81330c545df8ba705f22fec14b8099056a2dc204cc5b113e618a42e48b53045e073404c8d95127d0c568c9831485f30be418ac2af17f50be68c982f8860f4c8c3e595af1c1a457c52b960d2f8225f40ab42f9977e2fec14b85b1174e30f417c89f285ff073456c862b05fe0bec0d242f996a60be42e48c2485f34f846208671195e2dc40e6893e857b01c45d142b5852e32bc157c5b113e50a963388cd0852f2fec2e78bd4851f094c18688a3076622ec533854920b509f623a89e284f31c343d78671157e314c6228a07140607ac4998b33053e05b41ba84f284e742045d142698f1e1e443c68ce684b713a43da85eb26d109566f49082848314ac2f7877c83d32e542e48b9881d7061c0758d4483cb1cc4176974883a31e3433886e10f5e25ec4bc8a671246246c1cc937d0c625d5c50493d91b3e14ac22781e904f106ee18980cb02de531468041a19ce211a4ad6419d8f9a343a0ccc8f5110d062e334866f069904de1b68dc4802b1c7c28a801482670f24129827c823b1b84338878d0e1a1ebc1898ee91346079c33b829f0bfe2cca084cc750812364a068c5e912d64ad48c840c9924659b2050c437008204cc2ba409fad02310a03bcea50011013e027806183260022027c5970b3616640278061008200240e681550e6a185407d85c680c306ec82392232b8a159421a87710efe098c157405f97aa2ea45ad8a7717a5013e2cd85970b32017c0cc804f0e4a01841068ed480c31c9410a8389165e0fc43068750809f017c2cd85970332013c147860d128e0832027c04f0012017c2cd859703324452027c061009e0f8c8ad800880c3017c2cd859703320fac1f7824d01fd013e02781a1039a017c2cd859703320fc402793371bf20684068805f0b2e16641a5834108764432027c04f00ee1e3c02f859b0b2e06649d4857f00c255a42978669013e028437a83410d260de407f82f9041a10740648ceb0e1217140c283ef07860fc41b987cd1636042487c8155084610ec015836b061604745df8c37026e2f545f482550c3e1bbc665411d8f5e1f644b0895b126222dc2c783b1176d04260ce81088143017c04f80610b2e1664a07834b00f2091c297956900c2166c2cb8199031a56642df946326021b1c36d80a119d60a9418c860d07b6375a04fc52f00c2166c2cb81990b325ce4bc091eb275e486c56b95990b7e1da43b8940f273e10ec36d80a1048215f40f2811d005901de02f859b0b2e06649d4859918662eec620861f0e2601dc5e8809f03165ce4bc0896323d62f945d1921b15ae0f0c0c2846f061a30ac5b686eb1a21062e2cc807706a5027e2cc807717a2013c2e78c1480ef16642cd85970332013cab48c150ba230fc56b846480bf013c2cc805f187230cc5dd809f2ad23054294818b0f8a166461f8c390dc6187c5dd8c410f6a0cac03b8ba283171fec619861f264a4e4c8f08c4124362b5c5d187890f6a30ac14e8b6d061a4e9a04fc59900be2eec3fd8c3918661c2c30f804f17a21b9404f85cf24362b5c60a8c2b053a2db429785bf2212094c23695f6813f16641a940778b3230fc027882f0ba2305202fc04f00be01dc61d8c4f2ad2592203bc05f17721fec61887b10c3e013c3c780772ad24e4c609921b15ae2e842948c2916d60c34b0d407780be013c5dc8c310f622f3cb91921b15ae2e846148b6b1c3e0c34336882d081a14fc27c405f809e15fc02f8077013e30d49928c370f5e062c5e6880f11b9062e9928c370f5e1fec02785990afe55a49c98c1124362e7c2948c27053a18742b141378f8a310a073d32517a9027e3d8870b0cde013c3c7857f0fa62584498865304161d2c211910d001101de2bf80d5177a2edc3d891e11752203c44a405f809e062c402804f00be435cab485db1799017e027857f0f621c2c3378aa10bb617444b0895b126220dc329951304161f3402f96e71731017eab4882f1721013e65a859917ee1ebc2bf807700be2fe43c580e716be07443e987d70cd20dcc09b8bf50e1a2acc337809f078660045f98b950626200c3e4804e83a3256c4ac88b7106e413483583af13222e54bfd8bac826f166c2cb819900be04dc5fc40e78b32))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc46885db084619a456e90c484674c94103c20700e208cc5fb85cf12c6305213ad193177508ce103834d06a608cc856972320de204456b86c9232603541ba8b15064108ce10390ad100a0bd41a682330baa2fc2119c5d506b2580a103c071100a0d341a983150f4a081c17a823307a20f5c06a85d506ea2fc2119c5d517ed081e992831510121e9406583c30ffa0d34237870f06a61b94243823307a20f5c06a83930b3e002418181cd06ea2d9c5ce8253061a0ba414b86d1040e248c9e88ce522d6386413a8e7c86eb1fec237870f0dca57fc1d1825316bd08ce18a87a5019601c41a6846f0e1e0f0c1e883d704650c561e18071069a11bc3878353264a0f441eb83d506ea202c90d86c904660c845ac8b8f062a2ed2190c46f0e1e1b941c9859f00120c8418143938ff62dc45d38c2f04a61874afb8a3e864307341908b71174e2abc617432188de1b94174825316ce57fc5af42e98ff61c3c1d18b9d061a0a5c49196251b210a5e45d890b12f60eccb26832084672eec5b68ba318561fec129830d18ba08cc45382db05d20dcc14b43759c8a121c3998519069a0d4c2ea909106e34c945fd4359928241345538bfa86ab420c004434d869a2f9c1ac834d17ce0d4c9928be907262eac1aa8b5d06e20c0c1ee938b220a2f7a1b8c35516ba4c945f4834d17ce0d4c372848706e25d5c4a2892f07ae0bb4b62837501450d56992839317562fa43fb835506a61b94129801b06060dc41cc975717b62504238904d2a5a19dc5f09477019a2c8200dc3dd05ba006a1ccd32517d21ebc1a986e506e25d5c4a2891b00122f5c3c790530fa62f64297895687270d348c98be686eb082cb228be086ab1c341aa43718cd219bc9918be086a7138c1a684e317ce0d4c1acc07117c90d569928be886a7138c5f3835317b6173c5eb435389c6121c5eb8b172ef62fa43d784df24362f7c38b880e869b176c5eb434b978231345e6434195ee0a842f14337af7a4c8c4ed427d8dfe09f2190d12b09661c3440a806904c2462cb30818516422ff440d84730ebd0bd67228c2285e34c8c61a42afa6462f32127c70b276507f661780991831070e18c81a5975e01a460281a5049e070c5b081fd0d865e045cb830d078a4ba4145c30304bb0dec004422f94ae002210dc71b060507f603881a4838701a460296f7034b01a46028c09034a1be40e1830103fa007c9388ecb17fe2f6460187190bd61ed440d8977106e086c3b691bd2ae2300210dc01f2a0a341a0fec1c300d230140d286f918122ebc60386c30f1607f418183dd132225ec4bc897714ce1ac45cb93c307a60c4c4e28c0103ce187437489ab15d218d4ba78c030cd2101c236871f189212bc1908801051507f665b97290641070e5b08baf18120f240b58069180a069437c972917fe07f4603878b1b2e259c8268aa7038600220fec3c902d60bdc47e86990d3600241d58ad8834b30240348c05175e2f140d28c010c3a1e4c12e830304362d841e48d9712de24c417b81fd071a3b8c1f58c0307b6285440c41fd85ee094c1e48d9712de250c5ec896d1236301c36181fd0e26300cae2826308a1086e0348c05178a097418182ef0df61c940d2973f23565d2410a821b294a0f4c102822e84bb1bbc0348c05175e29dc19b8b61172e09746038d07068e17645ff425d8dde2ebc19b8b9714ee2d841ee81a518021e4c4c889c512f6079c5339755091a18d20d2c069180a069438d8713060659f460141a58dde01a46028baf034a19a4347867f180e1b0c60182af060629dc19b8b6104ba2e5a157c6ef0c3e07f45b0943b2e7e2e5c105936f11e6194a0fec78b0792365c004896f27a2070e1bd8bd8834b1bd40d288fd0605069653b833716c2260c5cb406980d22e5c5d781a506060f740e18c09055e0f0c0389127180e42b45e28beb03fa3002157c2bb00e21b0a0e1c069034a0c0c5d786e30eda1242034c1a506062ebcb9180691c2e30220d2cbaf0386301c0d2972300d230245b0839500120c4c4ec816704422ffc5f58c0306aa209496041a582ce2ffc5cb81c3180e2ebc0388c090dc6544c4b78923071a0a5c16d82f505e228240d286690c550a5e88a80088387002414b8341172e059c5ff82af175e07341a58c0903862d8449f921b18010d2e5cb816717fe2ebc3d7870d0eda544c684896d09be246c53f861086830a5c0b38bff055e2ebc386972300d230245b083c907060024bcc8cd0852f0a5c1a093c516c10d069288b97232630243d7870d079641ac4b7896d1262246c157878b19a2342455087d505b6137c2bf83730c22462c411907b18065a3c1b3431b964257643d543158f2219c40f58b32849f5e045cb8bd9102a0c5418186f7049e0ad62188008849f1c6440a8bff06420c6c4bb88b7056a0c54181830d0dee11e41a08d3306e22d841278185247d0d0665b83d906062e5c18a9135175d0c5618a800886432ff45ff85c917d50c6e2f58aa70fce16346034319a64a302a18acc0b07ba01c4603831517fe17ac6258ad716c10c5660580711b1e12cc1568beb062a2ff459085cf094a2f146578b60862b073403891eb052618546aa9098855f19a43379323180501a617c8c07102a363c1e983132786300437082af0ce201a217cc3d30f8237da157d72318121b8c192870d102a26f44e08c071b1e19c44e288d10e72) (ReplayFast.packedGroup 6 0x17f480c408588ce3a3a001c0531f6640642fe80f700a63ecc07d901702ea02140c390a115fa169c63c844308ce11ac808901301e2000a042c0fb202e05d407b80db00a63ecc077845d0c721f3c3e0808529924bf43ef8151200a403480981691c0e11343668ff3092a0d8c780408581f6405c0298fb3012203bc31c8a9721463dd40b181bf10f621f4428885d021602141fd80c18a924032042d35101ee036ca5497a3043e021406780c11e7d042e0298fb31eea058c54b87c108ba03dc75a80290216047c09094ed02562aec08a835b21e903be07d90172022055c8099011088e011c0298fb3012205d407b8eb501de16acaba846b201a406c01b812d27ba05a40b190051eea0d84572412d847208b409640ef80a63ecc048817501ee1f3c2d087c1000653243ef900502d2381c0df8ff310f62a341b1885101de3c02001c0531f662a5c8518f7502c606fc001887e82af014c7d9809101f6405c0ba80f72ac2054480d844b02ae058c7ba8a97214505460ba80f72ac21f3c02981511f65055e07d901700a63ecc0df887f02ea03dcab087cf00a63ecc0018151a99207e48028e070001000e80d8a9721463dd40198657000604b2048c0f10122404a07dc0530afe184c2bf818701f615147ba40d98d8a417c82792fd0cc2036207dd295214503be06d94ad1e7d038e07482831e01024607780e901c605447f98f011e7e13f404840db82ca036c0aa80fa81b7014c30980da81f7055c0b284b3203215ac80884bd1e7e130c8ea80fb1c061cbca3b4165801212cc80c8165035a3cfc25c84bd2026404422d843f0872209cacc8b2082cb036c2fb80531f6638ac7ba816309663e94087815702a206fca2a887b10e63dd47d2810f203215242da900d0312021404494d71e01055e02980db2032404c30b84b5202249fc31c40db81b6002404780db2032179c2f5831881b7014c7d9901902aa036c80b8601168d036e0aa84b320323ad42b59011096a12f48098f3f08ce036a0a8ceb501de03a40718ff31e023cfca52942f093a128c161412d825a4012029c15702aa014c0a8415780a6405c80c907b1f4a055c9f2816f02423dd42e085450439055e83d8fa500a6405c80c81ab1e7e022c6468fa51eea043c96185b52a01014e02981cd2032055c83d8fa50b6a05c49f2816f0052047c0908f750b823ad45f68549201a118ca1c8e110b55055e0278052822b1f8c66a405380a603de0aa800880a7014c83d817102ae06ac07b93491ee903de07b80fd022a045e57e828c822b03f499288f71bba171457e85a50ede07ec44140f79f4a043c79f808b0b5240640ee8f0080a741ec7d2817120323ad408a8f7502ca063c0dd805301ee40ea029cf0100523cfc02994ad096612f455440539e023cfc0708053004e2154429811719664014a1f83e704d639bc13d418fa0f63e940b28f010112042c80c81ab031e3cfc0eec0e10172070c2f385e103e105960a78dc2822f00cc1b98165022e1b6422185a6822f40141158235047208c40ee8fe71fe6406c7e581172019083e22e87e50fba0d7c66a840329d90776802823103ba3f2a07ac15902be020c1c4900481234a8c135809101ea3ad4642828705323f2c263942f0a3a0ab417782c520362a1c1a48fe7201a40440eb955725fe083a141ceb501e203bc07190131fe63cfca5294450e0e127414384c7058650ba0eed0051d6a08ac11a82391fce3fcc80d94d1050504b61af8fe6822f045c09683e72009045e1659017020618ec1218eb502ee045408b811b143207e47c88fa5271a404480982c50aaa20d479f412d8596405c0b68373089e042c010802903ba101c1218f7506ca5a54a028205052218a478084990826233c432812c85eb0fdc222840e833f090c0cf42f189425292174c4670c1a0e3a169c7bd0f9216aa119d47309b61554216421d8b6a2fb20efc23d033d00ae23182cb2aa2189c123802b03be0b4c1539486817302e400596d305e902e6722954680d301a41198b1f0ba6176c5f640ab8cd219bc1784069846601a45fc807700d2175417a83150dca0d4c05c823300d230fc1a6870f264a310c23785d52bfe30b40558b6f177a006c1818c0924320ef461a40ab85ea310c055912b062a3022055c2f5188630fc3d789e913da1c3c4bd89791246246c39b86690cde19ec33c8983186a2e94b6c93c5177a5b1418183dd2e9e002421e81cd1cb901a605c834d06a61b9410e82e900d20c844bd8977124620dc4af88d10bb619a45f88983172a4dbc05543218bb2061c89580091d4a0ac40e1406986420cf4895807700d10cf64bd8977124620dc2ed905116be0f2c48e8c5f2ff62e52190c5d9030e0c56158800885d302e424397d2843b4c9417440b9a64a08cc18a80b90bb602e40048233090e1ccc10e42b1839a0a5e0278612843b1ffc7cc82f50c2618542d097d915b102e63fb800904660d34237870f06a62fe42e98bed06b225ec470892301722fac2f986bb052e2fcc18186bd18ba2c245f840b98dca1c3c4bd89230e7a0b6c468866911c2174c5f688010fee11bc24387bf0a5e0c842f58bef0b3227ac21194c109820cf405c8bf118ba5d8c1588bf3055608741814359a2562fac1c681551ca60aaa190c46f0e1e25ec47085d9097e2fbc21189ea862b310c174c5db17f50a5e1a6846f0e1e0d4c4bd88e11246)) (q (ReplayFast.packedGroup 6 0x2b62040c5db172901f61c6801300e2020403c807d0d3607bcb958e81017e169c00f89ae80ff0e34009807f07e5012e3e0804a81c3176c5d640df8ee21de2006c3d3001900fe1ec803e81b7283468140c18542296205dc78d1ab101666538058816b1e1420c40af84d22b3a048c3eb00220fb2044c31d15a1021e3fd856280eb06f4133405d8eee0642028c7c103e9011e17e81f280770a8419f40138f8255c40fa838d00220fb4017830100e20f6a008d32507ce0f9401280111c3a41bca8240119c56017401280b9034e0f94001801100260f9c01d8dbd02aa070c2f48fab20423e1c80583a51ae900ee1f286b8802705c401283e50206074c0d385a88023464c012805d0172069c1f383e500a2011c856801105da46fc02b814f02aa56840e18b250aae17a42f3952902f22fa49568074802301441f383e5008e42b4008824306b600ac01d401180ba0c0c02881a70112009405c83e707ca011c03890ad0006015c0088013251a021c06a4013860606ac70f96c11a32092c00980910bd205540b34091aec23102044c3e707ca011c856800306020bdc8c28ea9237e0c0c06a8011010f0e941ee8f571f460cc45d3405d82e2009493a40119eee401c7e680111f4d015e7d58f87201600447ed4051804a040c02883e50356428c065927307b21b043648ee907ca42b412190d505b200ea023ccf1008d014ebc0813a808f42b41ec820280770f9494691851a3100de63d8af0806719f4001402b8ed2369a014cb5f0bb62d6a006cee9070638e2003c7bf017e1faa002c22b03ae0cbc057892a8007001c80b80051eea00342a280031f2200149888f74801b001c0018ea2800f001c0148fb3012217dc0018f91000a3dd40ad800c8053001c012c1cd0011001e0028f7500063e446a880051eea001c23180c0800f001c80980031f2200147ba810d02b600940bf838f0b5e15343e7814110de21b4459802b200a00a41be8fe703be000411a83808057000c7c880051eea056c019804303361f94000901b01e611546bd4029864a000c7c880051eea056c0198043200a43d40cf800101e608d48be94e108aa4034015901a804b001c8098fb301e20092003c0071f4a00a47d980031f22038c137402988ce05fc08285af02e64014233810502fe020c0018f91000a3dd408685af0f9e4aa487a94b3048e406a003c037007640342088f010052001c2a680031f2200147ba810d02b6011c243814110d232cca748f3f035255a423d404799ae525201dc0070a9a00147ba80031f2215249884037800e15340028f7500063e447d99311006e00ec78084a1018100ee0018f91000a3dd4086815b1b9e050201bc0070a9a000c7c880051eea04340ad814110ce21ec7d9802908ce00dc6828f00806f335c6b54029a0e2001c2a690ad08ce00147ba80031f2216bc9268181213a43d4192835b03c23aea012c0031f22001402e8f74800f40641748fb30bfa02e2002c03b010e000c7c88111007600148098105000e009423380f5027d00960018f91202e3a8c05d400790de22cc003901700760014809810502ee119c041822500063e4407a8053293e1f3c0b9837f2009001e4348875004a3cfc01b900d089e150c00380031f2217dc65d9018800f231c43a800520263ad40148f01288a5294003848705ea4042014c0031f220444014403780063e44088800520260bc47808029811206242da9018804b000c7c8811100760014809810502ee022c014805701c203947808ff303f200dc80684610942535c04192ad1d7a00944c1841a806f0014809803b02ee07e480d886f116621a40018f91006e3f9c023901108b6066ca819004808f193c119403780760014809810502ee000c7c880431d6a33e411e845b20220fdc11988310c9a075411182c70582265431940298116000c7c8816110da215c434811100760014809810502ee010ca2882ad00523fcc0fc901b253e3f2c121808308c2116c8069011006e0fdc1198e79106219347f381d5044500a60018f9102c2215c01d8005202604140bb804327363f9c05e901b08ae08dc94f945305d63f2c806863d1e01001605a8fa5000a40642da847d0b82014c01d817700063e4475a934902760aa45f680292e42011c7458384800b001480b84531e0203b424b84df1dc202d47d294bb109e23b427b84b300063e44425886b0222014ca3990110d8a403425885431785001626f8ee100a600ec0a38004816b55cc01d4087aae63e92029c03b1d6a4d2408d819d027500ee7d98eb5203200ec2fb86030c02404c80b84670f8500ee0298b4700763ad45f783b91842023c3df82a880a700ec0018f911f660244029854d28c652dc7d240539f66024401d901902f6000c7c88fb31d6a04d4a3182a900523e9402386a72021011e22e82d32f4500ee30980b88007000c029861301b602e2001c17501ee000c2d580db00a63ecc75a844308c61174233846b201a4044809901b006e011c078812d27ba05a40b19005016a3dd2001c0db000600ec2d08bee8077036c07b80531f663ad401d835f0fca05cc3f183871fce406c06f820f2146011411690111eea112c0198d6480771f043e780db0006014c7d9900502d2381c7f9803b01961e848518bef1eea02440988d3521e900ee0ba80531f66406401d8c8906c6404c79f8f01010e224a06dc0531f66) (q (ReplayFast.packedGroup 6 0x1ee1f780538f9e01ec01280b900220f8c00190ad0706005405591850dee0424029807f232a03541e280b1048a044c10440b180060a8c5af836d0b162b147ec83351f0502ae3e7807b004a004405c8383002a1e441f190ad00020dcc1c480ab0e1a02c401f8e4d14162d9c3388da30bca17a45b1800904aa059a01fc7fd0e0a00fc657954b01fa33da058c3e3215a02c2055c38900f600441c183e3215a02ac058c209163200fc01180fd224e02c2055c02500f602e41c180150f220f8c001837323262ee470f87052e862fd4181858b0e360f74749407b871201ec1d5800880f7048440a802502224f141f18003070605f400883890226384c38680150f2202e41b9807b22c202ac3348a1b1b46179408190f9182d02ae01291610f5e04449e28121177a0f8c001838300220e240898e130e1a00543c88373025604b46168701026202ac18183dd1d26481c5fc4131977a1c3405c88152046368c1ee85e50bd6040c1818c1707ea2f9a096c67112660cd47c4412b870604ea090c111278a0f8c001838300220e240898e1302760482089c3e3000205f408486fb02260a8c10081a10d0e1c8c392823b060650bc6b941218f5e009408893c5070600541f18003078e03543c8801101720dcc09096fd06da04ac096846708c2071ca3d82110ce217e4821412d802a0f1c06a80b91b3a0cd4499947b242617645d4412b8e1a02e440a866908d6368c2f2810321062ec2090c1cb001104460888105802200041c483c30706005433e812120d216a4082905d0f3e26fc181842f056e0cd47924125ab5e30c2090c00307120e0c9e29069020a1e7c7bb83351f99047e1678e3f0605046e29385e90ef9024e23f88010dfe4ffc91a913d106613f425695990126049420b8a8f051253e412f944682333bc41998efa813b098c04e82cd05a9045618e923082270f8c677971d081256b2088c3e3000504365e38bd51782147c5e7410b853a502c61c4105a18647fc08c83ba820702e40e185e9181903ee198801481eb06d400440218042009c3e6883881df1f3488740d98cd20206544830280730c6c5924015972a00545cc852901022e3c9928ba700722e4c2f884730e321fdc2e8976f174a4f845d187af1a821e3c4bd8977120e16f41d68caf16ae486c4cd8b9c808310dc0208574807300e45c7808181b2464c5d24039807200540f44039817200e45c884fd009b5cc40044039817202045d2803917421b9400a8b9908e24c945d3870d0fee01c456b921b17462d5c5ce8253157e0e8c5cb84df009e183a01cc72300722e4408180b90a0a013201cc0390ffa2e9400a8b9901de03c62e680b881df13fc391804dab5a1c8c282804d174a03665ca80150ba22e62026d3af0dee254c51c87a500fa5abc4218b90807300545cc80391722173c5ca4039807257b200ac015017203bc07a4015802a41843b7801501b21f3c23f9063009a2e8439185050c1e185469f817f0b55013606c8015172a418c5cb858301ea1e2c9928ba7100a1ebc38686e3009a03c48888ea5055607640a1867d173a19a49a240f5a64a2e9c06c87af002a2e9483090630ede2e5c5ca93af0b062e84486921b1722203c5ce40d9974603640388ba481b3005440280d901ea2e5206cc80501f6013600a906308fe20045ca85db172213f4312883308b253e455584a8802b01345d282bd01b22e4400a80b9020717545ca410184e21e1a00ac04d174a03645c8806917421bdc9d787690f121e945ca8b9d0202120c18a840d0dd618749928ba70f5e01a45d08b9308de1c643fb8b970be6149c2c1862f173e005421c95090cd2442448f8927209a23ac8a0884511e24acc92e83a90226076c188854b10c6223a080c0d9172201345d2806917421bdcb6340d9809a24345d2404d809a2e5cab48081172101360808b93009a2e544029771264a2e9c2f9801f174635042c1897911ea221cb7f8b9e809b4c945d38b930e3226645d080690dc62e44ab48b970f6e17cc895897911de23d448d80d917461e2ca538b950272149c829858324ba1e8cae691a70206152c447810d10c2086427588e30099040e2a48f8681b34c945d38ba1172601a45c89569172e44ac4bc88f512f6248c87985f30f6e11e437188050e3226644ce8b9502721e5429393ef005e2e3cacc867d0e0e040c860830307ba036421281050aba3e1c0ad888f10c2042c504910b0e7a13ac73c410b85be0b848be41058be615147c340d98a4e156c2bf85450a863dfc06c8f7a82074c945d38b93225625e447a85f3173e3adc21388870a8a3dfa080c0ef017103ee5ca80b90bae2e92078c7b70fee1b8c2e88b9900123a940788b8f17460f741818a570e6204045cf40f19d4a03c207acba50bae02e42ed81cd23ee2e42078cb8f07ba0c0c9368071071a0f6c04840ef8bae2e52071cd31017102de5e98069187501fe03d8079020a040c763407daac6575c05b96bf0ea601ec03c8ec48097374cb248bec800f012c009802f071a01c400383db07e60d1ca82400780fa001c181404b80fa032c9e6804a80fb13ecab8802f071a1f04038807d01220f6c94a82a915dd00ce1ed803280970c4c025823b13b101f627d8ad51cce0d14586400780fe0e3400982ad0df63b2c03e80e3068e001c3a28ac50755001e70781710f8235240e9800701fa078c01540e38026) (ReplayFast.packedGroup 6 0x185203cc0210dee55b401d919301aa029403c808b0132008437b80cb002a1e94243807100fa02a40f58a4b0606029c00440a9817217545af40a5811600ec04c80a9014a0352054c03b0f4a2fc403c808b013202e401080cb002a121c2e48c0f0ed62d9c525828a80f3008437b808b0076032c00a87a5090e0264038919301aa02a4181973322de11a4af5807908521a8a054c0b90f5e1c6c52582bb07ba0f0c88e897b14ce02a42ea83a717e102a62438bdf17ae2d743cc81e725c902961e8807b80f60242010c0a500761e940108c2917ea1034375861d019600543b8876f01321fdc830869d17c62b5c2378b6b20b6247c8a0825304a203546938302814b00840588bf4804300ec3d280cb0ede1da40458099102a1ff410380a9017241848c980d5015e5c14181800924da1cc4ad880a500424cdc653804f038902be045803b0196005404c8815040e1dbc3d280a920c202bc1948b02815f464c06a808b019600543d2809917e22fb44dc89b503a1014e41781c28077486c01d80af275e026440a8207090e014c2e78bf4815f464c04c88150076081c045928d10164ebc5b586c717c630a45dc8253224218744a181a512f617cc6a040a789660bdc0698b37117a01fc77d8f2502b207240538cb11b5d02ae129830d0c3a1e443d787f71a224e8c49c85b9225100eeb91809900e200ec0c3808b015217549d78bf481531ebc38685d517e219c49ce89451282246c826832d27b22b040b3857f06aa2fb201dd28d10160086045801501321ebc37b802118522fd45b5840d016241848c9852509f22ee2010c6f70d8201c4057808b002a121c04c80a520c6464c1fe8405004200ec5da8b590ce210340f59035273e3f4a01dc6df061a00ec5b38c0f04a611c429480a10ece309a01dc70d0ce2577419482db2e0a0c0c58780088043418c8c9804f011602642fb8071015e00545f88b5f175a2fb40508021078a09e401d889e814b01c4045801501321ff48c981a5014a26e45f88b5f0a5a2eb2052c0150f5e1fdc2938583101e2ed458a86d50576309c1838302813301c48c98099264a5c8c0548207177e00545fd80a51816363c29380ab251a202c5b886fd1b0a30ba055c76f0f4a41840fe40a5a64a029405c8bfb23262efc0459723002a0c343c887fb015202641039063014207f460c8c370f4a11c4294861f0f621c2c94688a12e9a2dc2052d3250149016639487cb00b2295c8af9047044210cc24d810081534c9461e9723264a2fec90d81fd185e026420686eb0c3a464c9928bbf2e46005418687fb0dee2b5c40893af16e20f0c3b7825310522494830891f06e62fa42378c1d2dbe30dcbe08302814b02642ea8bfa81334c9405280991609029604c9707185d026604c932523262efa04cd3250152039cbc080990dee005460c830d27e211e41e183d71db62dc40c28253076622ec533889720b6324420380a5153102a60738c3d015230649c98098815302a46578b70815311e49c987fb01161e3430e8071002a0c3451f80a9123e06142e293c70a4a363c42240a9861a28fc12983c52dd1022e04587031022022c8c9807127262e8c1e183d70156061400480a9017247840e687690ee25e5c8ad8292815302a40388cce816b00fc8ad40ab97762db45fb91e10f4a0a3c61540a98116464c038939317461c0c89391e108f20f0c1eb876f0f4a41dc0c280d516da30ac129830d076622ec533889720b64e24648408b80e209d4045807115ae2db2045d72300e24c94620808b182a2fdc4f289e101521bcc129826b073e2e8c18683c50f3a486c6158829081a07ac3fc8cc5123e24a449282db21362264454837315360ecc41083390da60f740048185025209b488a889d03865e7461040a980e22f42045c07117ee01c42e78bd080a72f1c0348c12807f022c0488e870116000c3e28011015602a433a811f047e064c02990ad06b600fa055c08b0f8a3a1c00885070b52000c0548ad70cea014e69b80531b7902a60458e8700221f14001800100ae072c6d680a90cea041413b90ad27f502a6001810516e201ec5b6408f871a0242045c3e300ae188c0e681c91b0250ac077407f859e02a4465405782aa073404781ab0022015c167808b034e01fc18180ab264a2c9405e8ea5016a1ddc0e183690bd20f8c5df83a5198d02f60478b251d4a4b8c07240ab999a3e7415c8f1a80ff015c0d58011059e022c03f8302815302f451b405781fa428c06b83e3011606ac0d38011000202ac7a78057280a0a6c13580a91e1d02ae0088001039a05540479325011606ac0d381cb164a3a9420a81c3015617a40608bfb0606160415b81171e9903f60e68ee701ad03960e180ab8bd216ca045c0110356022c05583031b4a035e1af8090815702440d58011192d022e04580fd002206ac1f1801521460f5c8038f7706663f34a0282cf0155022e9928011039a069c0d583e301fa040c851800120423e9c7a18f770bc60394045810f09664b2c429887501ad040e85180150b623a941ed826b0002401c7d38f431eee0ccc08780e51f9a4bbc14d8f0281fb073477340ab9b4a0c0a03fce891e560acc799407b87064fc403d82db002a1e4485687cf06e601fc38d87130e1a0494181407f8156449c3d7807f17ea2f3c4b180b18b9e304a055d127215a2fc45e585cf12c6303a03fc6710509)))) (q (q (ReplayFast.packedGroup 6 0x2efc135815701ce1e2c6cb896f12460b7409981e70e223344334894b186e0a9461786e7251201a45f4805f02ba1bfc05c80a50c8903de13581570e220b740738cd10cd2252c61b813d01ee059e0e18d8f0a4e160c92e855f084612d4b398be882cb03f461e8a771771058e0898b6b16e231bc5ac406d81961f04441806d0d0201420b0c6b112ee0f1c35b91990d51056e5b181130ba22d7a04fc09f17f5005e115801682b30c0c38893250012056408b8a771776064c6038d8f04e6045c37383cb0f2e4fbc2f78ea5182905669928c4080db0e0c189806d29f9030e1e38797061a030a06dd06b0143175c5af408381b659045e14031814200c2019c46b0302020a00ec01d0065027e00e809e82af007465f404b803a012a05bc01d016d017e00e805e82a3007433e40b3803a02ca0a3c01d1b79050600e8cda827f0074709413b803a386a09cc01d15c104de00e8dda826b00746e44131803a0d5a096c01d1a6d04ae00e90d6825300746da4125803a3492091c01d2a8d048600e89f2823f007496a411d803a0b2208dc01d13d1045e00e8c3e822b007460b4113803a2dba088c01d1811043e00e8bbc821300745fc4105803a30d2081c01d17cd040600e8bd281fb007461d40ef803a27b2073c01d1885039600e83da81b7007468640d7803a30b2062c30d0fea25e44bb8951106e5daa04acc75012a22c2060ca1f018902f67878d4f1e9d02c600e8bfd0b9a3022057cbc100d22f8a053c01d2a09010e23f80a6802f010c00b40ab8d2a0812054c3171a5901ee03d8c38814f170c2df853701b5028e1288897091609fa04ec7f7209a491c422407d8f6201f204ccbf500d22f0a045c70d1a8e1cda03fcd4d0c3101f6337824e80e30634033c07100cd01ee0348bd080f30e0c048407387060c4c3e5961080e31e1418e812304c9019e3e68b00808f1b8c033403b82de1ae2010c20b15cd0076010801d2726005200ec01d0606022c04c87af00760f0c15d8073004100ee8938021803a0c0c010808b01321ebc01d9781002a2b5c5ad9193142e2ea201dc02101162f3c01d86711796011c8828b5a808f00845e7808b007619c45e5801d060602640238ba907ba5b848ec8b90808f00845e7803b011619c48ee8bca8077022c04c8021179e007418187af00762d6c16e86e71bce0f748c98ba88077022c04c8021179e007418187af07ae4f145d483dd2e0a25e41ec90ad1236000c00a8bcb1786367c19396ba803b008404c808b007602e400e804716b60f5c38296c505da07940518ca5179a2f041058bcf0cde327c55340478132008400e808b00f200543c8803b0172002402386f72e660bdc2148669179a1c4c0688bc5007e0a841f88bc100b30dcc2f58da2808f008400e808b00f2005404c8791007602e43d78bcf0e1a1b9c0238071178e2ad44bc805926f101c60458021003a02645e780470dce1c3401d80b900f20054004879100b21cdc26f962d162d01663d789451282246c82687d30bf219da023c6690cde0aba00ed193008e1c0c04c803b00b219a400e916f121e10a4234851317ae2fcc09b8a85038600fc004401d808e00745fa4059808e0074b998bf4808f00740458079002a1e4404c803b0172011cb999323177230c418685c9182655a408d81a4808f011c135801d0e06022c03c8015013200ec05c87af0ffa19a48c4896112b2299c8269287154e01c45f18c290b9211d43d2961f1826002402c95691a7101c6045803b01720264553870322de243c234851317be04dc1bc81c9167d011e00e87030116026401d80b90f5e1ff4038918912b24134553807b2e6645bc48784690a262d7409b804703922c3203dcb6b19322f8a038c01d00e219a4b99932316d6042c1eb8350803b022c04c803b01721ebc657801d00fa25e403d891b23121cec334932316d101f601d80b90132205404586772f3a070cab4834080f71b9c399808b00f2005404c803b017200843d7807112f625e44bb88971262246c45b91892db21cec334867b0cf24c8c19b810b13ae2edc88d830d04a60f140f383b310424374140401d813232bc0458079002a1e443d78b5f003a01ec4bc891b03161f4a03dc0990e1a00ec05c808b15825e7403d81c2803b022c01d80b90b0a070c04c8caf0e0601e400a807100f62ad44bd897914ce28fc5f887a51236007203dd56917d90076373870d0e6600543c88ab512f6248c00e807b06e658e45f9407b8f9a0454adb8a5d001101e601d93932f020f540458099017200845e7811d215a2f2a01dc099011600ec1ea807a8077008401d8073230e2ea2039d19301aa478201dcad72436022c00a803b0f22008404c8009039a01cc5e78c2916d65d1caec890d0dda1a745f18c1308e602aa039c0731236022c04c921b0f5e01c430a861308ce15fc02785ab0fa65cb40ba8e0d053901ce04c870d15ae486c6f68071128a185430984df009e1cf4b96807280771bdc15a4021813200ec010807900fe45dc06a93f1078601f437b80cb002a1e948f596c7030a11b404e82b5060502960278576813b0f744a688bb2eaa2f7c46f8315180101fe01093f10116026401d919301aa01f403c80210dee032c00a87af102a1ff41e180a515fe0c0cb9982f722de1c942348517086204dc04e81cf2d8601fa052d47705622c8203ec07900421bdc76985050022) (q (ReplayFast.packedGroup 6 0xfca056c39b073a0e5410b8151015a06c2038c10f01aa01c405940a981e6009405c404d81e602e402680f30172043c27e80c8811703dc045809ba64a2efa045c00901e602e40458bab2bb213f418180b51772026c5ac82dd039a18440278d4b1a9a0c24000409b9776026c05a8bb9008a005418980a9176a2eb40458bab0786043c0689225130647d420b9204816b03cc07080b8815318a45d6800901e602e40458bab09fa043c2e8862517620734acc94390c21022e5dd87af0136043c07980b9011602d204dc009021e2eec3c580f3017203540548bab09fa03043968c57177e25b44b381cd0f5e246c82686110afe013c55093d9038619a43378bb5139258ec9098bb70dfe2ec4a7c8ebf262a03b404d40c181e602e405ac0e1177102a608780f3017202a40608bb88153043c5dd878b18ae259c992904d177e44ac05a81c28107043c07980b901522ec42e980e1010502a607980b9015203de064810e81e717dc09c40e1821e030605980a9815203045df40a980862eacab481c32d0611e4400810f003e2eec3c580d501e644ac4bc897711ea246c41b80a91b2e46f45ac8bb5175a160c82988870cd22edc38f92f6815355a40e18bad021e007c5dd878b0f6e0f0c2e885830a4e2ec447f840700862eac895897911de246c2a580a901f61f5a021d6830df21c8c070804281e75a0c2f98bab00121c8c070c343012d02a6189810f0f1623fc2038bad0b0657342938a910a95022e022801506261b8c03580cb0786022c5d8882f038644ac4bc8e4b12362ed437f8bad2b9a2a44b2f40538f5e011400a83c30d72049c18986e300d6032c1e4808116be25e472585d116ce2d8c37f965f00a50236022808c80d70504022801507861ccc054810f016e0c4c77486b91c5614c407387af00421ca403987cb06065c141ee897b1c9601ac06b81ff022502a6022801507861ccc3c580a900d202bc04c8083135226b438783c916b63ba435c93c303ce38ac5e585310ce22f5459987af09d6139c49995df052a0a7a054c0e103861ecc06483c9008a00541e180a90bb6160c5ad8ee92786079c14f8bca8153047440080c90792011400a83c316be41843bb80a905560022070d06302390206002970500e60c0a022c081078e0114064c0e117510116192815101020f1c0228bb701922eac076cbad01a31ca438385d117620d0c02140c9864a05443838081078e01145db88270252035405a81c3225617cc4bc821112362ed45d695cd0662597a05ad56901672ec4045c5d117590206087830d008a04141928151264a039cb6283032e0a25dc45b8e29030a020405a80088103043c1928151008a041418693252d8a0c0c073970512f20f743d787fb022201f648d8791064a042429395cd1d72254419892af1c5901662e48108808b193402280210252043c186866f021e187c3fd87c502125a2c0884045a64a0f1c4d289a10dc60c940a88791078604a402c804506e60242022d5b500fa0acc16d830304ae011202cc6e30fea1ec4337870b0f2226146508de7011623640a1805912f208a430280f306ee0c9c1918d0a80b31fd43378791130a23640a189790a760c9c93b40458cde56d4b1c92d904162584168893112461cc44668baa806b1b8c3d8866f0e16201c023896f12da03cc49888a512365914b148aa12c720114114844702da0b9c01a89a08043041402c80090042043c040819302210206010810f0cde1c3454281031d4a0454529824112f60c2c498892324762444040811280b31e3c08440218012032409d839f0cde02cc05c80d1034a1c3401f802107ba0c0c176926d07e2016408140218cde23646508373004103261cf866f016602e406881a504b6040c0048155007e0a8405a8ab7060639ec1ee857f028502ce059800902761b8406b93c3002a0c340a086df01920f0c337839f0e1a1fdc07683032e0a0f744bc88d919420c8c1b9820b15ce0692076c1cd05da5d0c93683e903ee040c1b982271b4617c408a40c98cde0e7c3d780b30dc204ec06b93c3002a0aec181800924da040c54282b1034902ce004866f073e1c340e680b3128a25e46fd87372e0a0b6c26f83032de61844081804f2256070a059c66f0f5e1c34497891b2c8a58a43e9820b084644340e18551103603244bd4005873e1ebc39986e30f16001407680b3100e259c82684910606002407b8be101a61cc41509099136e070cbce89c9017230441a7856e81ef201c4b3904d22562a940d282b1017102ce1cf87cf07860f1c059801527860c4c0858ae9184d03b6371878b12da544c403808d802a0f0c03c40058dc61e2c3378005128a25b44bc8dfb11a2544c403867705b600541e185fb001202e40e683b4800b19bc371870d0f5e1e2c48c892f12365914b1497bd154258e4115844902da0dcc07680f71566023404583c3078e001407980152b3e2a4c189898f23ea274207bc78b123658e41b9892f2c8a082c337839f0e1a1fdc1b3800902aa070c19183a10ee903b63c5891b2c720dcc4979645041619bc371839f0f5e1c343fb8de719a20e841b38009064605540d240a586062eb453b810880bf2fec5df826b02ae039c3c58d970dce1c4416e896f12461cf444b827f01da25b448d88f519a219ec33c8669129630dc09989f513e203dc02f81c302ce57340af836f10da20f41ae814480bf) (ReplayFast.packedGroup 6 0x2f6c3898d3327de1bbc5e040298f2e17341e3973f04161c942f482570f6e44ac2ec8aa512f61abc49884c5069632dc6084021801e007cb9f820b003202e42f4800924da040cb628db10209007e00c80b9001e0134004926d0d3a102c4bb8837003e005401096c500390086a89808a803f4f8c0074019801e0134004801700320024936869d039a5b140068015061a00741e38797003e2f8c61885f30efa090429292351825007e3db86e3000a4fbc2f98be4803b03f400dc021022d003612b82ed07a600341534019801e0134004926d002e1a740e682ed016e01ec05787bb0be65b14a53800507860ed409f40178df610c2007c00f005200e400b801900361edc00f801d01f9007e01c80170036007c0264039801e006400d87b7264a01343fd803906061c6c1ee96a912f625dc45b8043005229dc0ac82dd020201ac3b180a2805300a4089404382ca2daa01cc00f003200e485280fc8073003c00c801b009a00e40398043000a0082021c11717ee01ec2e8800900e2305201cc13b001e006400d87b7009a00540a880e51d6200e408b864b17ed00e618687b70ff600e419580050012149c52b80988073042401096512d15003e00c801b0f6e013400780fd0212149c01c81170042160c021830300e64c8c00a815101ca19a475880868087160c3c7801b0e1a044c02683dd2e0a5b8474981d9028625e44bb801501ae19ec45b80cb0dfe0c3cb2f40398032003c07e801b02261edc00b801d803a032c09d804d00a2220c18186691991003e00c801b002e003c5af80ad17ea0ffc378870d001257645eb85f3294e01445fb400f8036005c0268039001e007e53b80510605003e01c8017009a1534992801b0f6e00643ca85d1003e014400e8801264a0c0c0b183c3001d00e600b804d0a9a4c9400d87b700321e542e8801f2b3200e45b58b6d000a010c181805302c5010e40095832bb2024c1834039809a1534992801b0f6e1e542e8801f002e094c53b86f125820c0c4b3904d22564ffc00481852bb218845f18be50102005200fcc1316c61c343718a7707924fbc01c83028033006c00b804d000e007c0219729060600641ff8a770ba22d8a00cd72906061edc1ee96a912f2246c28781170212108400c4043823a007e003801b009a1fec00f80430226045c084810104a61bcc02e81030be644ac237897b12f25894b7f810480bb007c02180170202141403280972982210a021c017003a006c026802914ee0c0c1c197410011007e400801700361edc0269729003e143cb41804311fe0c0c04a801919c60f7453b83ff0e3e5aa45b68b5d0b062da44bc85f30331006e00b9325009a039c5b881570de2094c00d8c3d000e31043c58d9712de25b444b891b17f6027c82996630a1e5a0c33490790ea5006e9928b7101ce013400d92c117f5006e00b801b003a032c9928b7112de248c441805101b1006e026932516e2094c0ab80170bee1fec620805f0606006cb2880e718821e2c6cb896d1236011e8298bfa8037039c620878b1b2e25b448d896f1262259c2a68d8f0e661bc44fa89f11aae30dc55087d512ca1c2c4a596452a5a16242c3822b008e0b942448062802f4c94092805d0142026c02680170d9602ca00bc0b90bd2026c02e801d064a0284026811b022e03f433b80210e1a04ec4bd897900e643cc49188f512360c0c05283dd1512248400d925d2b9a19e427a801680bb02e499280bb01ce026c07e979d12f624c48798a6701de046c3e780a1009a017406b8cc5016a0054082932700e6082c18183dd1241017602680b9014202ec99280e7013603f42f4805d01820f74181952b020a02a4185877d0a4e0422054d32501ce5e744bc88f50bd21edc054951481831f04bce8977116e25e447a85e90f6e4e6400a94fd015304f405440bb80ba0134050809b264a02cc09240b58f72153c8998a5f002902ce1e48d9712ce413437880b90f6e05ac552979d009208bc5f140a9a0b2042202ec09b00ba03f499280e701725e744bc88f50bd21d5c08490590f3a04f49b9801480bb1d6402680a104a6026c05c93250ff61bc43cb8795002a02a418183710bd2048c5fa870d2f3a25ec4bc8977127222dc41b846d103a0614b1885c517ae01740398bf281531e5402683c90eb61d5c9748bfa814302e405081128137153499280070172169405483c301360652056c91d021102a6053854d264a001c6c780b9015204245fb83ff16be1e2c3788aa504ba2f5a054c0b9014e001c2a680eb0bae002405c85e90a9a4c940038d8f009a045c054897922560374081837b060502a63c785270bd223d448d96ff20b25734082813d06e61df405d8e1d061a035c95486f52cbd029e992812480a30e3404880e5252a2a5c02885a10b461a5c07f841e8047001c0e6974b0556185414980232a82426200cd72906060f743db81130206045c2f992b312f625e447a8019022a2004b4188ff021202546718583110e1c7c08240198ff611cc1c8800901ae07349d68619020a15fc213801880db07341c68ad9012201b4098409b8bee029a045c5d717e9020e417812280e311fc83195991a71013604d808b0f8201340388ba900d2020c5dc407181e602e4045804d175601c40e185f30f6e1c6408780a901aa007c5dc86e32f3625ec4918bad0f2a17449f78bb1078611e405687e915e6))) (q (ReplayFast.packedGroup 6 0x16030801d0dc600c4005804d264a003c01a8c15000a19d4189807306063a7401b849116c60f0c020403580a200d4004405181e2007618a80b900620072027c02f002d012e0ac8b6c80834f0c5418c0e804b0034130912d034e00340da8185036e09848f18031055a184c30a817520d20104012821509560b3c59080692f1202f2012c217069e0092020c04100a1010e16e923916e101060218066807b010401e40498082011401ec36d007100ee2478806806300c44178077001500c6018800880570024b18819700e2002a013c01300410096034806b1789005e00b800a803f19d4005c009001a007c072802702aa1f340d98ab71cf6013c005803d009200ac01283bf025e0964031402b82aa06cc55b8e7b017e013c015803a8093012401d87cd02aa0a8406680c70112012c03a805d00a60db43b9401f804e007c1f74071905e0032036c30305ba044a001cd61000501ae399810c800f001c00140138026000a033c57b0005019663a800280c7346c001405f872e000a02ecacd0005016e39982e280b31ccc58840579056000a029cc59000501461068002807300e4001404b8e4a000a024c6fb0005011e2828002808b145c001404385e6000a020c515000500fe3a98002807700fc39a403980264452019c24d006500de1e4816a8007000c5fa40319d4a0032001c03101fa176c2e8804b189e0024b3a80032c9500d60e68297001900c667080fc8057525cb4b401fa64a004401582970172004c091801f224100ae048824900560032016c12117f500ae009801120ba561c01783090802041c03f40138022004c0168187099a004c008802d0016061c0158d30805b0044ba5801105ee00244158297001a3a945908031005a15fc181830100264574a0180350df22a7c25684772b7211b436793ad041619a409b812b02b604d438e861f189a2c1c49689f9023d00d60048011052e0034752811c806300b400482f7060a0044282805b2ef900b60088009052e0034941880305ee0c1430c8d610e8e1d0c1068b13071605240c1940d035d00a60148c18805700440d183ec804f00fc0064025863e009c3e6803106d5008e33a800c803b016408a4019805e0032005d3250012008c00c800b00261692005c023002200d40d99789036e03e400c802d00160f8426684671b06366c01281f908ea00742d68e810b7e090c3e780df2cae518c121822519ba33ec0158cf501d23c3c08c8b22806b006400580111a62021426640238046002a012c0251cd900b61e7800c8057402c5968fc6804b034c171400b8016006600c80b880470044698401d820e0c2402d96da80330044698803d003222ac1f0801d00120bdc18280112efa010429e401d860a004c05c80110012052c07182bf0999006600c852f07c200742e28415090a1a3200fce150999007600c83e11c3a019a00cc01902aa2d1a00cc7cd029a054c8908011090a120c0168d31099a084c16b400d801a070a00bc00d0386497c041400f801a070c33a8b52801b003499281250007005c00f800d264a005c61e801d1882003c1e9808d0005005e992800d01ce1534007804d06020094ba98be9002e0c0c38e802318322c840158c370186006400a402ba64a003c18080250046003460c80e70e3e2424014c5d317a9008e0128009002e15340114017801e009400b8008804b0034053401f801a4c9461e801d002a00943348d57003e4c9400680e7009a1b8c0a28009030a0734014806917aa2fec9ff8120805303d40d980cf029e087a012d325001a039c02680152a2625b448d801d008e310200fc00d264a051c00a80e7003a31043c5800f04d60c0cb628c37006a252a00ec00d264a04940128613071a16842d1841f00da0022006c7b7001e01340068007071a007400f830b062600541e392e906060bb4b62800924da445434e83c70f2e1edc05c804908be0314371852717e9007e00687c1001e007c2f480b90012073417f979715b207e430a401f801a003c026801f07ba5454004830300ae0bb456c401f803a00343e0838d0f6e003c026881f02c225ec00a90f307a64c9c105802929fa015c1f482ed0436007a014c54d001a013400e8161002a003c1e9803b26e50076006800f009a007400480150f820e343db802925ba0d9c015831d027a0524851805700720c0c1ee82bb07860fa401b82fb015606e201cc00701fa1c3493696c5020604142f98a85084e19a45d985608053005418687b70416023c1e192e9060649b4b6281031d2a041200fc2db05da5eb4181401d801a0be4007400d801a003c00f801d0f6e0134006830307ba1c6c88e8977116e003c00a82bb250a0f0c096804501fa0c04010c02507dd0076006800f003a007e1e9833a803b02e42f487b7009a003418183dd0e3644744bb88b712f21fec00a830d15fe4a1403e812c80330f4c03c400d801e0bb412b800d00325b1400e81052e7e082c5028ca1020619a468d97530dae045405c85cb02010066007801924da002200cc04d001e003400c80b90012003c17687b7009a073400b869d223a25dc35892810029006617685e902c2324c00a400d801e1534026800924da006405c85e9003e1bec8d58021005200541e98ca52d8a003422081a91616175c86240298042007c00c80b9001e0134004926d2d8a1e5c2e683c70bd2095c3db802917c2) (q (ReplayFast.packedGroup 4 0x4464037822117c10066008800d12ee20dc00c908100290066008800d278a005c06d80b8802f00c400b8011001a4f140ad401780020044006803906e6001401383c3009e0734941848f0d861bc4018803b12da259c48d904d002e2ff460a912b00321f5a00bc001000a004400680270786073494186f1009e00ec4b3904d12da246c01c8373091e1b0cbd4801b180e2f6400b87d680374134008800d000a14ac2f786b514a602740c2871b061607b200ccbdb002f15fc00140118012064c00f8008800b000402b8031005900060008009000a0034007cea502450006002800d002e4f1400c800f00b2016c000801c801f0064002800d278a00d4015800e8003005c00c80350056001499281cd00221eac0008021078600da00cc005001a00bc00d8005001a006482e401b806a00ac00293250f56073406980252db500661e18035000a00349e2813b24a2005401593250032006c0738c4116e23634014827d185d006e002800d264a363c928870d103625dc41b803b1572006a01ac035001100de002800d278a04ec99283030096010c0364035800a00349928ea51642073400b93c50032003c002800d278a016402d801d8b56184a00cc005001a07342fb839f055a40847dc80550381005e0028018801f0c0c00082dd02b500160028017005e) (ReplayFast.packedGroup 3 0x480010046002a000c001001e004c0018049007d000e002800f00620454001810308e600040038117039a4a0c00a8791264a039c15881110bde00e41b986c3002619a4006804500ca1864896857f030a1f6490193fc801b003c0e68001007200cc01e8618800700040078039039a004c023800300be00cc01f40058012004400693c5002e02e400c8b61000a0f2c00a8d2901610016008800d009e4f1400c8b610de2301c3c58001002600143618017017220545528bd917924464592923906050066008800d0002004c0028017017217a400c840b232244ac384871b0606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37095 : (runProg 6 (evenMask 217) (s37095,get4 s37095 0) p37095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h91 h95 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u117 Z3148 117) 121),(R (R Z7687 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z911,(R Z4080 u15 15),Z911,Z911⟩,⟨(R u65 Z1698 65),(R (R Z4870 u14 14) u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z5954,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z173 68),Z3472,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,Z4406,Z1101,Z1101⟩,⟨(R u117 Z1913 117),(R Z5034 u15 15),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,(R (R Z6400 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z3730,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),Z4641,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2061,Z5407,Z2061,Z2061⟩,⟨(R u117 Z2786 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3935 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R (R Z4777 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2942 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z4142,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1764 u106 106),(R (R Z4886 u14 14) u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3560,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,Z4518,Z1123,Z1123⟩,⟨Z1963,Z5136,Z1963,Z1963⟩,⟨Z2715,Z6514,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z428 65),Z3776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z4692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z5572,Z2081,Z2081⟩,⟨(R u117 Z2834 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z3993 u14 14) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1448,(R (R Z4795 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2285,(R Z5783 u106 106),Z2285,Z2285⟩,⟨(R u121 Z2974 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3355,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4214 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R (R Z4902 u14 14) u78 78),Z1817,Z1817⟩,⟨Z2606,Z6210,Z2606,Z2606⟩⟩,⟨⟨(R Z303 u15 15),Z3611,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1156,(R Z4562 u106 106),Z1156,Z1156⟩,⟨Z2000,Z5192,Z2000,Z2000⟩,⟨(R u117 Z2737 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3826,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1319,(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),Z1319,Z1319⟩,⟨Z2145,Z5683,Z2145,Z2145⟩,⟨Z2892,(R Z7007 u95 95),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4015 u14 14) u78 78),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1499 u95 95),(R (R Z4838 u14 14) u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5812,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3417,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z4282,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R (R Z5002 u15 15) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6330,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z335 4),Z3684,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1192,Z4590,Z1192,Z1192⟩,⟨Z2032,(R Z5353 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2754 53),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3862,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),(R (R Z4759 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2214,Z5717,Z2214,Z2214⟩,⟨(R u57 Z2922 57),Z7087,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4037 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1643 96),(R (R Z4854 u14 14) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3093,(R Z7575 u111 111),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3202,(R (R Z7722 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z916,(R Z4088 u15 15),Z916,Z916⟩,⟨Z1720,(R (R Z4874 u14 14) u78 78),Z1720,Z1720⟩,⟨(R u46 Z2469 46),Z5974,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3493,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1107,(R Z4474 u106 106),Z1107,Z1107⟩,⟨(R u46 Z1926 46),(R Z5042 u15 15),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2699,(R Z6414 u95 95),Z2699,Z2699⟩⟩,⟨⟨Z384,Z3737,Z384,Z384⟩,⟨Z1231,Z4646,Z1231,Z1231⟩,⟨Z2066,Z5417,Z2066,Z2066⟩,⟨Z2806,Z6867,Z2806,Z2806⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z3974 u14 14) u15 15) u78 78),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4781 u14 14) u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2252,(R Z5766 u106 106),Z2252,Z2252⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z7805 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4158,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R Z4890 u14 14) u78 78),Z1787,Z1787⟩,⟨Z2560,Z6126,Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3570,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1127,Z4530,Z1127,Z1127⟩,⟨(R Z1972 u110 110),Z5157,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2721 53),Z6546,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z456,Z3783,Z456,Z456⟩,⟨Z1290,Z4714,Z1290,Z1290⟩,⟨(R u57 Z2089 57),(R Z5663 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z6965,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z733,(R (R Z4001 u14 14) u78 78),Z733,Z733⟩,⟨Z1458,(R (R Z4814 u14 14) u78 78),Z1458,Z1458⟩,⟨(R Z2291 u106 106),(R Z5788 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2981 121),(R Z7380 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3373,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4230,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z4926 u15 15),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,(R (R Z6232 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨Z316,Z3635,Z316,Z316⟩,⟨Z1165,(R Z4568 u106 106),Z1165,Z1165⟩,⟨Z2009,(R Z5268 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2741 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3830,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1329,(R (R (R Z4745 u14 14) u15 15) u78 78),Z1329,Z1329⟩,⟨(R u46 Z2154 46),Z5691,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2904,(R (R Z7021 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4021 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1509,(R (R Z4842 u14 14) u78 78),Z1509,Z1509⟩,⟨(R u46 Z2349 46),Z5823,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3039 121),(R Z7522 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3424,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,Z4298,Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R Z5010 u15 15),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3691,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),Z4600,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2038,(R Z5379 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2758 53),Z6719,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z4763 u14 14) u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u121 Z2930 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z879,(R (R Z4041 u14 14) u78 78),Z879,Z879⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z4858 u14 14) u78 78),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2407,Z5856,Z2407,Z2407⟩,⟨(R Z3100 u128 128),(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3208 u110 110) u128 128),(R (R Z7753 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R Z4114 u15 15),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1735,(R (R Z4878 u14 14) u78 78),Z1735,Z1735⟩,⟨(R (R Z2502 u110 110) u111 111),Z6002,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3505,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1114,Z4490,Z1114,Z1114⟩,⟨(R u46 Z1933 46),(R Z5049 u15 15),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2704,(R Z6438 u111 111),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z398 1),Z3746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1256 u27 27),Z4674,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2071,(R Z5543 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2810 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z638,(R (R Z3978 u14 14) u78 78),Z638,Z638⟩,⟨(R u96 Z1431 96),(R (R Z4787 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2264,(R Z5772 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2950 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3319,(R (R Z7811 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4174,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R (R Z4894 u14 14) u78 78),Z1802,Z1802⟩,⟨Z2582,Z6162,Z2582,Z2582⟩⟩,⟨⟨(R Z276 u78 78),Z3585,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1132,Z4540,Z1132,Z1132⟩,⟨(R Z1976 u110 110),Z5171,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2725 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3789,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1300,Z4730,Z1300,Z1300⟩,⟨(R u121 Z2123 121),(R Z5668 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z6972,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4006 u14 14) u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1471,(R (R Z4818 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2295,Z5794,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3382,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),Z4246,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z4935 u15 15),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6266,Z2634,Z2634⟩⟩,⟨⟨Z323,Z3642,Z323,Z323⟩,⟨(R Z1177 u95 95),(R Z4576 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2022,Z5277,Z2022,Z2022⟩,⟨(R u117 Z2745 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z532,Z3837,Z532,Z532⟩,⟨Z1335,(R (R (R Z4749 u14 14) u15 15) u78 78),Z1335,Z1335⟩,⟨Z2194,Z5699,Z2194,Z2194⟩,⟨(R Z2909 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4025 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1530 96),(R (R Z4846 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2354 46),Z5830,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3072,Z7541,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3430,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1082,Z4310,Z1082,Z1082⟩,⟨(R u53 Z1879 53),(R (R Z5014 u15 15) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,Z6370,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z352 4),Z3713,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),Z4614,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2044,Z5389,Z2044,Z2044⟩,⟨(R u53 Z2762 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3879,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z4767 u14 14) u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2235,Z5737,Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R Z7134 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z888,(R (R Z4045 u14 14) u78 78),Z888,Z888⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R Z4862 u14 14) u78 78) u106 106),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2415,Z5862,Z2415,Z2415⟩,⟨(R Z3104 u128 128),Z7650,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3231,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z952 91),(R Z4120 u15 15),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1760 u106 106),(R (R Z4882 u14 14) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6025 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3534,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z4506,Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z5109,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2709,(R (R Z6490 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z421 65),Z3756,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z4683,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2077,Z5552,Z2077,Z2077⟩,⟨(R u53 Z2820 53),Z6919,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z644,(R (R Z3985 u14 14) u78 78),Z644,Z644⟩,⟨Z1436,(R (R Z4791 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2274,(R Z5777 u106 106),Z2274,Z2274⟩,⟨(R u57 Z2954 57),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3341,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4190,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R (R Z4898 u14 14) u78 78),Z1813,Z1813⟩,⟨Z2600,Z6170,Z2600,Z2600⟩⟩,⟨⟨Z281,Z3593,Z281,Z281⟩,⟨Z1146,Z4550,Z1146,Z1146⟩,⟨Z1986,Z5182,Z1986,Z1986⟩,⟨(R u53 Z2732 53),(R Z6581 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3805,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1313,(R (R (R Z4735 u14 14) u15 15) u78 78),Z1313,Z1313⟩,⟨(R Z2131 u106 106),Z5678,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2881 u64 64),Z6990,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R (R Z4011 u14 14) u78 78) u106 106),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R Z1495 u95 95),(R (R Z4822 u14 14) u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2308,Z5801,Z2308,Z2308⟩,⟨(R u57 Z3013 57),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3390,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z4270,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R Z4991 u15 15),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z6306,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3649,Z330,Z330⟩,⟨(R Z1181 u95 95),(R Z4582 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2027 u111 111),Z5296,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2750 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z546,Z3858,Z546,Z546⟩,⟨Z1339,(R (R Z4754 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2207,(R Z5708 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z7071,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4030 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1544,(R (R Z4850 u14 14) u78 78),Z1544,Z1544⟩,⟨(R u46 Z2362 46),Z5839,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3076,(R (R Z7560 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3446,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1092,Z4386,Z1092,Z1092⟩,⟨(R u117 Z1905 117),(R Z5027 u15 15),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,(R Z6390 u111 111),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z366 68),Z3725,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1218,Z4626,Z1218,Z1218⟩,⟨Z2055,Z5402,Z2055,Z2055⟩,⟨(R u117 Z2782 117),Z6800,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3883,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4773 u14 14) u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2239,(R Z5754 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2938 121),Z7146,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z899,(R Z4050 u15 15),Z899,Z899⟩,⟨(R u1 Z1666 1),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2455 46),Z5868,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u117 Z3149 117) 121),(R Z7688 u95 95),(R u1 Z5 1)⟩,⟨Z913,(R (R Z4081 u15 15) u106 106),Z913,Z913⟩,⟨(R u65 Z1700 65),(R (R Z4871 u14 14) u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5958,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z174 68),Z3475,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,Z4414,Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z5035 u15 15),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2696,Z6402,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z377 68),Z3732,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,Z4642,Z1224,Z1224⟩,⟨Z2062,Z5411,Z2062,Z2062⟩,⟨(R u117 Z2787 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z595,Z3939,Z595,Z595⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4778 u14 14) u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2245,(R Z5762 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2943 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z29 65)⟩,⟨Z966,Z4146,Z966,Z966⟩,⟨Z1765,(R (R Z4887 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3563,Z225,Z225⟩,⟨Z1124,Z4520,Z1124,Z1124⟩,⟨Z1966,(R Z5148 u106 106),Z1966,Z1966⟩,⟨Z2716,Z6526,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z430 65),Z3778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z4694,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z5585,Z2082,Z2082⟩,⟨(R u117 Z2835 117),Z6957,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z3994 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1449,(R (R Z4796 u14 14) u78 78),Z1449,Z1449⟩,⟨Z2287,(R Z5784 u106 106),Z2287,Z2287⟩,⟨(R u121 Z2976 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3357,(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4218,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R (R Z4903 u14 14) u78 78),Z1818,Z1818⟩,⟨Z2607,Z6214,Z2607,Z2607⟩⟩,⟨⟨(R Z306 u15 15),Z3613,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1158,(R Z4563 u106 106),Z1158,Z1158⟩,⟨Z2001,Z5224,Z2001,Z2001⟩,⟨(R u117 Z2738 117),Z6634,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3827,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1326,(R (R (R Z4742 u14 14) u15 15) u78 78),Z1326,Z1326⟩,⟨(R u46 Z2147 46),Z5685,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2895,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4016 u14 14) u78 78),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1500,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1500,Z1500⟩,⟨(R (R Z2345 u110 110) u111 111),Z5817,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 Z3036 121),(R Z7513 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3418,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5003 u15 15),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6342,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z339 4),Z3686,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,Z4594,Z1195,Z1195⟩,⟨Z2033,Z5356,Z2033,Z2033⟩,⟨(R u53 Z2755 53),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),(R (R Z4760 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2215,Z5718,Z2215,Z2215⟩,⟨(R u57 Z2927 57),Z7093,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4038 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1644 96),(R (R Z4855 u14 14) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2403,Z5849,Z2403,Z2403⟩,⟨Z3094,(R (R Z7577 u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u110 110) u128 128),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z15 1)⟩,⟨Z917,(R Z4090 u15 15),Z917,Z917⟩,⟨Z1726,(R (R Z4875 u14 14) u78 78),Z1726,Z1726⟩,⟨Z2472,Z5978,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z186 1),Z3498,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,Z4478,Z1108,Z1108⟩,⟨Z1928,(R Z5044 u15 15),Z1928,Z1928⟩,⟨Z2700,Z6418,Z2700,Z2700⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1235,Z4663,Z1235,Z1235⟩,⟨Z2067,(R Z5522 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2807 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z3975 u14 14) u15 15) u78 78),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4782 u14 14) u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2254,(R Z5768 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2947 57),Z7191,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3261 u95 95) u111 111) u128 128),Z7806,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4162,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R (R Z4891 u14 14) u78 78),Z1788,Z1788⟩,⟨Z2576,Z6130,Z2576,Z2576⟩⟩,⟨⟨(R Z250 u14 14),Z3581,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1128,Z4532,Z1128,Z1128⟩,⟨Z1973,Z5163,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6550,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3784,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1291,Z4718,Z1291,Z1291⟩,⟨(R u57 Z2095 57),(R Z5664 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),(R Z6968 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z736,(R (R Z4002 u14 14) u78 78),Z736,Z736⟩,⟨Z1459,(R (R Z4815 u14 14) u78 78),Z1459,Z1459⟩,⟨(R Z2292 u106 106),Z5789,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z2998 u106 106),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3375,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4234,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z4927 u15 15) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6238,Z2611,Z2611⟩⟩,⟨⟨Z317,Z3637,Z317,Z317⟩,⟨Z1167,(R Z4570 u106 106),Z1167,Z1167⟩,⟨Z2010,(R Z5269 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2742 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z526,Z3831,Z526,Z526⟩,⟨Z1330,(R (R (R Z4746 u14 14) u15 15) u78 78),Z1330,Z1330⟩,⟨Z2160,Z5696,Z2160,Z2160⟩,⟨(R Z2906 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4022 u14 14) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1518,(R (R Z4843 u14 14) u78 78),Z1518,Z1518⟩,⟨(R u46 Z2350 46),Z5826,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3425,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,Z4302,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z5011 u15 15),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3692,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1209,Z4602,Z1209,Z1209⟩,⟨Z2040,(R Z5380 u106 106),Z2040,Z2040⟩,⟨(R u53 Z2759 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z4764 u14 14) u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2224,Z5725,Z2224,Z2224⟩,⟨(R u121 Z2931 121),(R Z7119 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z882,(R (R Z4042 u14 14) u78 78),Z882,Z882⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z4859 u14 14) u78 78) u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2409,Z5858,Z2409,Z2409⟩,⟨(R Z3101 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3209 u110 110),(R (R Z7758 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z945 91),(R Z4115 u15 15),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1738,(R (R Z4879 u14 14) u78 78),Z1738,Z1738⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6006,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3527,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1115,Z4494,Z1115,Z1115⟩,⟨(R u46 Z1935 46),(R Z5052 u15 15),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2705,Z6442,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z401 1),Z3749,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4676,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2072,(R Z5547 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2817 53),Z6899,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z639,(R (R Z3980 u14 14) u78 78),Z639,Z639⟩,⟨(R u96 Z1432 96),(R (R Z4788 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2267,(R Z5773 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3323,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4178,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,(R (R Z4895 u14 14) u78 78),Z1803,Z1803⟩,⟨Z2584,(R (R Z6165 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨Z277,Z3586,Z277,Z277⟩,⟨Z1134,Z4542,Z1134,Z1134⟩,⟨Z1977,Z5176,Z1977,Z1977⟩,⟨(R u53 Z2726 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3799,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,Z4732,Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z5670 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R Z6979 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z4008 u14 14) u78 78),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1472,(R (R Z4819 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u46 Z2297 46),Z5795,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z3002 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3384,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z4250,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z4942 u15 15) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6270,Z2635,Z2635⟩⟩,⟨⟨Z327,Z3644,Z327,Z327⟩,⟨Z1178,(R Z4578 u106 106),Z1178,Z1178⟩,⟨(R Z2024 u111 111),Z5283,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2747 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3839,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1336,(R (R (R Z4750 u14 14) u15 15) u78 78),Z1336,Z1336⟩,⟨Z2196,Z5702,Z2196,Z2196⟩,⟨(R Z2910 u128 128),Z7038,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4026 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1537 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2356 46),Z5833,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3073 u64 64),(R (R Z7545 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3441,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1087,Z4374,Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R (R Z5019 u15 15) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2678,Z6371,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z353 4),Z3716,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1215,Z4618,Z1215,Z1215⟩,⟨Z2046,Z5390,Z2046,Z2046⟩,⟨(R u53 Z2763 53),Z6781,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R (R Z4768 u14 14) u78 78),Z1394,Z1394⟩,⟨(R Z2236 u111 111),Z5745,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2935 121),Z7135,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z891,(R (R Z4046 u14 14) u78 78),Z891,Z891⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z4863 u14 14) u78 78) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2418,Z5864,Z2418,Z2418⟩,⟨Z3105,(R (R Z7651 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R (R Z7768 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),Z4122,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1761,(R (R Z4883 u14 14) u78 78),Z1761,Z1761⟩,⟨Z2507,(R (R Z6028 u64 64) u128 128),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3540,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z4510,Z1119,Z1119⟩,⟨Z1951,Z5114,Z1951,Z1951⟩,⟨Z2710,(R (R Z6492 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z422 65),Z3757,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4686,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2078,Z5557,Z2078,Z2078⟩,⟨(R u53 Z2821 53),Z6920,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z645,(R (R Z3986 u14 14) u78 78),Z645,Z645⟩,⟨(R u96 Z1438 96),(R (R Z4792 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2275,(R Z5779 u106 106),Z2275,Z2275⟩,⟨(R u57 Z2955 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3351,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4198,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R (R Z4899 u14 14) u78 78),Z1814,Z1814⟩,⟨Z2601,Z6178,Z2601,Z2601⟩⟩,⟨⟨Z291,Z3594,Z291,Z291⟩,⟨Z1151,(R Z4554 u106 106),Z1151,Z1151⟩,⟨Z1988,Z5185,Z1988,Z1988⟩,⟨(R u53 Z2734 53),(R Z6594 u95 95),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3806,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1314,(R (R (R Z4737 u14 14) u15 15) u78 78),Z1314,Z1314⟩,⟨(R u46 Z2137 46),Z5680,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2882,(R (R Z6991 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z758,(R (R (R Z4012 u14 14) u78 78) u106 106),Z758,Z758⟩,⟨(R Z1496 u95 95),(R (R Z4823 u14 14) u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2310,Z5806,Z2310,Z2310⟩,⟨(R u121 Z3026 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3412,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z4274 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R Z4993 u15 15),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z6310,Z2648,Z2648⟩⟩,⟨⟨Z332,Z3651,Z332,Z332⟩,⟨Z1182,(R Z4583 u106 106),Z1182,Z1182⟩,⟨(R Z2028 u111 111),Z5298,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2751 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3859,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R (R Z4756 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2210,(R Z5710 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2918 57),(R Z7079 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4031 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1551 u78 78),(R (R Z4851 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2365 46),Z5841,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3086,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3469,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,Z4390,Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R Z5028 u15 15),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z6394,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z367 68),Z3726,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),Z4628,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2056,Z5403,Z2056,Z2056⟩,⟨(R u117 Z2783 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3884,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z4774 u14 14) u78 78) u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2240 u111 111),(R Z5756 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2939 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z903,(R Z4054 u15 15),Z903,Z903⟩,⟨(R u65 Z1689 65),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2456 46),Z5869,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7677 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3158,(R (R Z7696 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z914,(R (R Z4082 u15 15) u106 106),Z914,Z914⟩,⟨Z1706,(R (R Z4872 u14 14) u78 78),Z1706,Z1706⟩,⟨(R u46 Z2465 46),Z5962,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z175,Z3488,Z175,Z175⟩,⟨Z1104,Z4418,Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R Z5036 u15 15),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2697,Z6406,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z378 68),Z3733,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),Z4643,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2064,Z5415,Z2064,Z2064⟩,⟨(R u117 Z2788 117),Z6861,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,⟨(R u91 Z1423 91),(R (R Z4779 u14 14) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2248,(R Z5763 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R Z7170 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3258 u111 111) u128 128),Z7801,(R u65 Z30 65)⟩,⟨Z970,(R Z4150 u106 106),Z970,Z970⟩,⟨Z1770,(R (R Z4888 u14 14) u78 78),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3566,Z228,Z228⟩,⟨Z1125,Z4522,Z1125,Z1125⟩,⟨Z1969,(R Z5149 u106 106),Z1969,Z1969⟩,⟨Z2717,(R (R Z6532 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z4698,Z1288,Z1288⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z3995 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1450,(R (R Z4797 u14 14) u78 78),Z1450,Z1450⟩,⟨(R Z2289 u106 106),(R Z5785 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2977 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3359,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4220,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R Z4911 u15 15) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,(R Z6222 u111 111),Z2608,Z2608⟩⟩,⟨⟨(R Z307 u15 15),Z3620,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1161,(R Z4564 u106 106),Z1161,Z1161⟩,⟨Z2003,(R Z5258 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2739 117),(R Z6642 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3828,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1327,(R (R (R Z4743 u14 14) u15 15) u78 78),Z1327,Z1327⟩,⟨(R u46 Z2149 46),Z5687,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2897,(R (R Z7015 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4018 u14 14) u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1505,(R (R Z4840 u14 14) u78 78),Z1505,Z1505⟩,⟨(R Z2346 u110 110),Z5821,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3037 121),Z7514,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3420,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),Z4291,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5004 u15 15),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,(R (R Z6346 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z340 4),Z3689,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1198,Z4595,Z1198,Z1198⟩,⟨Z2035,(R Z5375 u106 106),Z2035,Z2035⟩,⟨(R u53 Z2756 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),(R (R Z4761 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2217,Z5719,Z2217,Z2217⟩,⟨(R u57 Z2928 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z859,(R (R Z4039 u14 14) u78 78),Z859,Z859⟩,⟨(R u96 Z1646 96),(R (R Z4856 u14 14) u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3098,(R (R Z7587 u64 64) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3206 u128 128),(R (R Z7747 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4106 u15 15),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1729,(R (R Z4876 u14 14) u78 78),Z1729,Z1729⟩,⟨Z2498,Z5990,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z192 1),Z3500,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1110,Z4482,Z1110,Z1110⟩,⟨(R u46 Z1929 46),(R Z5047 u15 15),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2701,Z6422,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z4668,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,Z5530,Z2068,Z2068⟩,⟨(R u53 Z2808 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z3976 u14 14) u15 15) u78 78),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z4783 u14 14) u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2256,(R Z5769 u106 106),Z2256,Z2256⟩,⟨(R u57 Z2948 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3263 u95 95) u111 111),(R (R Z7807 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4166,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R (R Z4892 u14 14) u78 78),Z1789,Z1789⟩,⟨Z2580,(R Z6133 u95 95),Z2580,Z2580⟩⟩,⟨⟨Z270,Z3582,Z270,Z270⟩,⟨Z1129,Z4534,Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z5164,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2723 53),(R Z6558 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3786,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1296,Z4722,Z1296,Z1296⟩,⟨(R u57 Z2099 57),(R Z5665 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2846 117),Z6969,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z742,(R (R Z4003 u14 14) u78 78),Z742,Z742⟩,⟨Z1464,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1464,Z1464⟩,⟨Z2293,Z5790,Z2293,Z2293⟩,⟨Z2999,(R (R Z7410 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3376,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4238,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R Z4928 u15 15),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z6242,Z2613,Z2613⟩⟩,⟨⟨Z321,Z3639,Z321,Z321⟩,⟨Z1174,(R Z4572 u106 106),Z1174,Z1174⟩,⟨Z2013,(R Z5273 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2743 117),Z6654,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3833,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1333,(R (R (R Z4747 u14 14) u15 15) u78 78),Z1333,Z1333⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨(R Z2907 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4023 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1527 96),(R (R Z4844 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2351 46),Z5827,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3427,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1077,Z4303,Z1077,Z1077⟩,⟨Z1871,(R (R Z5012 u15 15) u106 106),Z1871,Z1871⟩,⟨Z2668,Z6362,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3696,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1210 96),Z4606,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2041,Z5382,Z2041,Z2041⟩,⟨(R u53 Z2760 53),Z6738,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),(R (R Z4765 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2225,Z5730,Z2225,Z2225⟩,⟨(R u121 Z2932 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z885,(R (R Z4043 u14 14) u78 78),Z885,Z885⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z4860 u14 14) u78 78) u106 106),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2412,Z5860,Z2412,Z2412⟩,⟨Z3102,(R (R Z7632 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z7760 u111 111),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R Z4116 u15 15),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1744,(R (R Z4880 u14 14) u78 78),Z1744,Z1744⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z6018 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3530,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z4498,Z1116,Z1116⟩,⟨Z1937,Z5082,Z1937,Z1937⟩,⟨Z2706,(R (R Z6448 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z415 65),Z3753,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z4678,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,(R Z5549 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z640,(R (R Z3982 u14 14) u78 78),Z640,Z640⟩,⟨(R u96 Z1433 96),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2268,(R Z5774 u106 106),Z2268,Z2268⟩,⟨(R u57 Z2952 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3327,(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4182,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R Z4896 u14 14) u78 78),Z1805,Z1805⟩,⟨Z2585,(R (R Z6166 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R Z279 u78 78),Z3589,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,Z4546,Z1135,Z1135⟩,⟨Z1982,Z5178,Z1982,Z1982⟩,⟨(R u53 Z2728 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3801,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1305,(R (R (R Z4733 u14 14) u15 15) u78 78),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z5675,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z6980,Z2878,Z2878⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R (R Z4009 u14 14) u78 78) u106 106),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1473,(R (R Z4820 u14 14) u78 78),Z1473,Z1473⟩,⟨(R u46 Z2299 46),Z5796,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3010 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3385,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z4258,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R (R Z4969 u15 15) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,(R Z6282 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z328,Z3645,Z328,Z328⟩,⟨(R Z1179 u95 95),(R Z4579 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2025 u111 111),Z5288,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2748 117),(R Z6678 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3841,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1337,(R (R Z4751 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2198,Z5703,Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z7042,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4028 u14 14) u78 78),Z811,Z811⟩,⟨(R u96 Z1539 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2359 46),Z5837,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3074 u64 64),Z7550,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3443,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,Z4378,Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5021 u15 15),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6374,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3719,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),Z4622,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2050,Z5396,Z2050,Z2050⟩,⟨(R u117 Z2780 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R (R Z4770 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2237 u111 111),Z5748,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2936 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z895,(R (R Z4047 u14 14) u78 78),Z895,Z895⟩,⟨Z1659,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1659,Z1659⟩,⟨(R Z2423 u15 15),Z5866,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3233 u64 64),(R (R Z7788 u95 95) u111 111),(R u65 Z26 65)⟩,⟨Z956,Z4126,Z956,Z956⟩,⟨(R Z1762 u106 106),(R (R Z4884 u14 14) u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6077,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3547,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1120,(R Z4514 u106 106),Z1120,Z1120⟩,⟨Z1954,(R Z5128 u106 106),Z1954,Z1954⟩,⟨Z2713,Z6494,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4688,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2079,Z5564,Z2079,Z2079⟩,⟨(R u53 Z2822 53),(R Z6923 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z3987 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1439 96),(R (R Z4793 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,(R Z5780 u106 106),Z2276,Z2276⟩,⟨(R u57 Z2956 57),Z7320,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3352,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4206,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R Z4900 u14 14) u78 78),Z1815,Z1815⟩,⟨Z2602,Z6182,Z2602,Z2602⟩⟩,⟨⟨Z297,Z3596,Z297,Z297⟩,⟨Z1152,(R Z4558 u106 106),Z1152,Z1152⟩,⟨Z1995,Z5186,Z1995,Z1995⟩,⟨(R u53 Z2735 53),Z6602,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z3809,Z493,Z493⟩,⟨Z1316,(R (R (R Z4739 u14 14) u15 15) u78 78),Z1316,Z1316⟩,⟨Z2138,Z5681,Z2138,Z2138⟩,⟨(R Z2883 u64 64),Z6999,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4013 u14 14) u78 78),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1497 u95 95),(R (R Z4824 u14 14) u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2321,Z5807,Z2321,Z2321⟩,⟨(R u121 Z3027 121),Z7504,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3413,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z4275 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R Z4997 u15 15),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,(R Z6313 u95 95),Z2649,Z2649⟩⟩,⟨⟨Z333,Z3682,Z333,Z333⟩,⟨Z1186,(R Z4584 u106 106),Z1186,Z1186⟩,⟨(R Z2029 u111 111),Z5334,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2752 117),(R Z6702 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3860,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),(R (R Z4757 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2212,(R Z5712 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2920 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4032 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R Z4852 u14 14) u78 78),Z1568,Z1568⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5842,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3088,(R (R Z7566 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3470,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,Z4398,Z1098,Z1098⟩,⟨(R u117 Z1909 117),(R Z5029 u15 15),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,(R (R Z6397 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z371 68),Z3727,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1221,Z4630,Z1221,Z1221⟩,⟨Z2058,Z5405,Z2058,Z2058⟩,⟨(R u117 Z2784 117),Z6827,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3886,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),(R (R Z4775 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2241 u111 111),(R Z5757 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2940 121),Z7156,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z905,(R Z4074 u15 15),Z905,Z905⟩,⟨(R u65 Z1692 65),(R (R Z4868 u14 14) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2458 46),Z5872,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3180 u64 64),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u1 Z13 1)⟩,⟨Z915,(R (R Z4083 u15 15) u106 106),Z915,Z915⟩,⟨Z1712,(R (R Z4873 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u46 Z2467 46),Z5966,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3489,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,Z4470,Z1105,Z1105⟩,⟨Z1924,(R Z5040 u15 15),Z1924,Z1924⟩,⟨Z2698,Z6410,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z379 68),Z3735,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),Z4644,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2065,Z5416,Z2065,Z2065⟩,⟨(R u117 Z2789 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,(R (R (R Z3973 u14 14) u15 15) u78 78),Z619,Z619⟩,⟨(R u91 Z1424 91),(R (R Z4780 u14 14) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2250,(R Z5764 u106 106),Z2250,Z2250⟩,⟨(R u121 Z2945 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3259 u95 95) u128 128),(R (R Z7802 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4154,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R (R Z4889 u14 14) u78 78),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6114,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z238,Z3568,Z238,Z238⟩,⟨Z1126,Z4526,Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R Z5153 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2718,Z6542,Z2718,Z2718⟩⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,⟨Z1289,Z4706,Z1289,Z1289⟩,⟨(R u57 Z2086 57),Z5661,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6961,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z732,(R (R Z3996 u14 14) u78 78),Z732,Z732⟩,⟨Z1453,(R (R Z4798 u14 14) u78 78),Z1453,Z1453⟩,⟨(R Z2290 u106 106),(R Z5786 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2979 121),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3372,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4222,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z4919 u15 15),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,Z6226,Z2609,Z2609⟩⟩,⟨⟨Z315,Z3633,Z315,Z315⟩,⟨Z1162,(R Z4566 u106 106),Z1162,Z1162⟩,⟨Z2007,Z5259,Z2007,Z2007⟩,⟨(R u117 Z2740 117),Z6646,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,Z3829,Z523,Z523⟩,⟨Z1328,(R (R (R Z4744 u14 14) u15 15) u78 78),Z1328,Z1328⟩,⟨Z2151,Z5689,Z2151,Z2151⟩,⟨Z2901,Z7020,Z2901,Z2901⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4020 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1507,(R (R Z4841 u14 14) u78 78),Z1507,Z1507⟩,⟨(R Z2347 u111 111),Z5822,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3422,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z4292,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5007 u15 15),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,(R (R Z6348 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3690,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z4598,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2036,(R Z5376 u106 106),Z2036,Z2036⟩,⟨(R u53 Z2757 53),Z6716,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z4762 u14 14) u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨(R u57 Z2929 57),Z7108,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,(R (R Z4040 u14 14) u78 78),Z864,Z864⟩,⟨(R u96 Z1649 96),(R (R Z4857 u14 14) u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2406,Z5855,Z2406,Z2406⟩,⟨(R Z3099 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u110 110) u128 128),(R Z7751 u111 111),(R u1 Z18 1)⟩,⟨Z940,(R Z4113 u15 15),Z940,Z940⟩,⟨Z1734,(R (R Z4877 u14 14) u78 78),Z1734,Z1734⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5994 u95 95),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3501,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1113,Z4486,Z1113,Z1113⟩,⟨Z1931,(R Z5048 u15 15),Z1931,Z1931⟩,⟨Z2703,Z6426,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),Z3743,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z4670,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2070,(R Z5542 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2809 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z637,(R (R Z3977 u14 14) u78 78),Z637,Z637⟩,⟨(R u91 Z1429 91),(R (R Z4785 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2258,(R Z5770 u106 106),Z2258,Z2258⟩,⟨(R u57 Z2949 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7810,Z35⟩,⟨(R u4 Z982 4),Z4170,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1796,(R (R Z4893 u14 14) u78 78),Z1796,Z1796⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨(R Z275 u78 78),Z3583,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1130,Z4538,Z1130,Z1130⟩,⟨(R Z1975 u110 110),Z5168,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2724 53),Z6562,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3787,Z464,Z464⟩,⟨Z1299,Z4726,Z1299,Z1299⟩,⟨(R u121 Z2121 121),(R Z5666 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4004 u14 14) u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1469,(R (R Z4817 u14 14) u78 78),Z1469,Z1469⟩,⟨(R Z2294 u106 106),Z5791,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3380,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4242,Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R Z4932 u15 15),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,(R Z6258 u95 95),Z2623,Z2623⟩⟩,⟨⟨Z322,Z3641,Z322,Z322⟩,⟨(R Z1176 u95 95),(R Z4574 u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2016,(R Z5275 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2744 117),Z6666,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3835,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1334,(R (R (R Z4748 u14 14) u15 15) u78 78),Z1334,Z1334⟩,⟨Z2191,Z5698,Z2191,Z2191⟩,⟨Z2908,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4024 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1528 96),(R (R Z4845 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2353 46),Z5828,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3428,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1079,Z4306,Z1079,Z1079⟩,⟨(R u53 Z1874 53),(R (R Z5013 u15 15) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,(R Z6366 u95 95),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3710,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,Z4610,Z1212,Z1212⟩,⟨Z2042,Z5383,Z2042,Z2042⟩,⟨(R u53 Z2761 53),Z6742,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z4766 u14 14) u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2230,Z5731,Z2230,Z2230⟩,⟨(R u121 Z2933 121),(R Z7128 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z887,(R (R Z4044 u14 14) u78 78),Z887,Z887⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z4861 u14 14) u78 78) u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2413,Z5861,Z2413,Z2413⟩,⟨(R Z3103 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3230,(R (R Z7762 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z950,(R Z4118 u15 15),Z950,Z950⟩,⟨Z1750,(R (R Z4881 u14 14) u78 78),Z1750,Z1750⟩,⟨(R (R Z2505 u111 111) u128 128),Z6022,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3531,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1117,Z4502,Z1117,Z1117⟩,⟨(R u46 Z1939 46),Z5087,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2707,Z6450,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z418 65),Z3754,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z4682,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,Z5551,Z2076,Z2076⟩,⟨(R u53 Z2819 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z641,(R (R Z3984 u14 14) u78 78),Z641,Z641⟩,⟨Z1435,(R (R Z4790 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2273,(R Z5776 u106 106),Z2273,Z2273⟩,⟨(R u57 Z2953 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3331,(R (R Z7822 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z4186,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R (R Z4897 u14 14) u78 78),Z1808,Z1808⟩,⟨Z2599,(R (R Z6168 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R Z280 u78 78),Z3591,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,Z4548,Z1137,Z1137⟩,⟨Z1984,Z5181,Z1984,Z1984⟩,⟨(R u53 Z2729 53),(R Z6577 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3803,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R (R (R Z4734 u14 14) u15 15) u78 78),Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z5676,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1481,(R (R Z4821 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2306,Z5800,Z2306,Z2306⟩,⟨(R u57 Z3011 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3386,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1053 117),Z4266,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),(R Z4977 u15 15),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6286,Z2646,Z2646⟩⟩,⟨⟨Z329,Z3647,Z329,Z329⟩,⟨(R Z1180 u95 95),(R Z4581 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2026,Z5290,Z2026,Z2026⟩,⟨(R u117 Z2749 117),Z6682,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z541,Z3854,Z541,Z541⟩,⟨Z1338,(R (R Z4752 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2200,Z5707,Z2200,Z2200⟩,⟨(R u57 Z2914 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4029 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1541 96),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 Z2360 46),Z5838,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3075 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3445,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,(R Z4382 u106 106),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z5023 u15 15),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,Z6378,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z365 68),Z3721,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),Z4624,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,Z5397,Z2052,Z2052⟩,⟨(R u117 Z2781 117),Z6798,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3882,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,(R (R Z4772 u14 14) u78 78),Z1410,Z1410⟩,⟨(R Z2238 u111 111),(R Z5753 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2937 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z897,(R (R Z4048 u14 14) u78 78),Z897,Z897⟩,⟨(R u1 Z1663 1),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5867,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),Z4134,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1763 u106 106),(R (R Z4885 u14 14) u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3550,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1121,(R Z4516 u106 106),Z1121,Z1121⟩,⟨Z1957,Z5129,Z1957,Z1957⟩,⟨Z2714,Z6510,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4690,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2080,Z5570,Z2080,Z2080⟩,⟨(R u117 Z2833 117),Z6934,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z3988 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1447,(R (R Z4794 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2278,(R Z5781 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2973 121),(R Z7323 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3353,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4210,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R (R Z4901 u14 14) u78 78),Z1816,Z1816⟩,⟨Z2605,Z6206,Z2605,Z2605⟩⟩,⟨⟨(R Z302 u15 15),Z3606,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1155,(R Z4560 u106 106),Z1155,Z1155⟩,⟨Z1998,Z5191,Z1998,Z1998⟩,⟨(R u53 Z2736 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3823,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1317,(R (R (R Z4740 u14 14) u15 15) u78 78),Z1317,Z1317⟩,⟨(R u46 Z2143 46),Z5682,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2891,(R (R Z7000 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4014 u14 14) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1498,(R (R Z4825 u14 14) u78 78),Z1498,Z1498⟩,⟨(R (R Z2342 u110 110) u111 111),Z5809,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 Z3028 121),Z7510,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3415,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z4278,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R Z5000 u15 15),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6326,Z2658,Z2658⟩⟩,⟨⟨Z334,Z3683,Z334,Z334⟩,⟨Z1189,(R Z4586 u106 106),Z1189,Z1189⟩,⟨Z2030,Z5339,Z2030,Z2030⟩,⟨Z2753,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),Z3861,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1375 91),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2213,(R Z5715 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2921 57),(R Z7086 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4034 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z4853 u14 14) u78 78),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5843,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3092,Z7568,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3471,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,Z4400,Z1100,Z1100⟩,⟨(R u117 Z1911 117),(R Z5030 u15 15),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2693,(R (R Z6398 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z372 68),Z3729,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),Z4634,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2059,Z5406,Z2059,Z2059⟩,⟨(R u117 Z2785 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3907,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4776 u14 14) u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2941 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z908,(R Z4078 u15 15),Z908,Z908⟩,⟨(R u65 Z1694 65),(R (R Z4869 u14 14) u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z5947,Z2459,Z2459⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37095 ok37095)
