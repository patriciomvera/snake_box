import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s27567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 9298086856935755857978) (lf 11879653541) (lf 11879653541)) (node (lf 14832738501) (lf 1044959920737026108) (lf 14832738501) (lf 14832738501)) (node (lf 974965) (lf 1153030369411907652) (lf 974965) (lf 974965))) (node (node (lf 1138699) (lf 12483354682) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 136355548954736) (lf 105015240155279) (lf 105015240155279)) (node (lf 16577650839) (lf 990895281510252556) (lf 16577650839) (lf 16577650839)) (lf 141303956283577)) (node (node (lf 945840594210685075) (lf 1117018059967332359) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 2039993) (lf 1135033558256894048) (lf 2039993) (lf 2039993)) (node (lf 57731139018789) (lf 990895282047123476) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 125907840311491) (lf 1022407285701640218) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 1153018272367902752) (lf 1958115) (lf 1958115)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 13825114190) (lf 12550758563) (lf 12550758563)) (node (lf 16040714383) (lf 127558584336488) (lf 16040714383) (lf 16040714383)) (lf 2023635)) (node (node (lf 81000833945388945089052676) (lf 14630469639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 9371981929517390020684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762043081) (lf 1153006176531857422) (lf 136903762043081) (lf 136903762043081)) (lf 1007675)) (node (node (lf 1677910037) (lf 927843783054671900) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065261226) (lf 1022418279878557708) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 108203214782563847118798886) (lf 7969822184643240591382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157)) (node (node (lf 1318945) (lf 8855274920576303972398) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1022424878290599968) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 990888686051000356) (lf 8389501005) (lf 8389501005)) (lf 3359055))) (node (node (node (lf 1351813) (lf 8926167068) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 16912449620) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 990873291277369356) (lf 6107619411) (lf 6107619411)) (lf 2072821)) (node (node (lf 9961593105863866925062) (lf 16912449541) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443220153) (lf 1026938369496236116) (lf 16443220153) (lf 16443220153)) (node (lf 14698569883) (lf 990895281644470286) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196)) (node (node (lf 14563877013) (lf 1117005965339246620) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 1022418280012775438) (lf 138551150198956) (lf 138551150198956)) (node (lf 108807751456828358694338600) (lf 6936768489915630878746) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211553)) (node (node (lf 11611185315) (lf 9150512897748741242926) (lf 11611185315) (lf 11611185315)) (node (lf 15638012103) (lf 124809335046180) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 1153025969352065062) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 1106053) (lf 981879285692973100) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 139652607492186) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 7010483400919983849484) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 10805715085) (lf 117656804655190) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 1117024657037197396) (lf 12819161239) (lf 12819161239)) (node (lf 17114521807) (lf 990876590349172756) (lf 17114521807) (lf 17114521807)) (lf 17114718399)) (node (node (lf 120409073868939) (lf 138546787385372) (lf 120409073868939) (lf 120409073868939)) (node (lf 5570601027) (lf 1022435872601735188) (lf 5570601027) (lf 5570601027)) (node (lf 9150666052579047833768) (lf 1153029267081691162) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 9298239972726016966702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1044959919931719728) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 990896383974686776) (lf 16040714415) (lf 16040714415)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 9298122885732774887482) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 1022425980218163268) (lf 121509793800333) (lf 121509793800333)) (lf 974947)) (node (node (lf 9597722763) (lf 13691297868) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 1153029266142167052) (lf 53332287348821) (lf 53332287348821)) (lf 141303956185273)) (node (node (lf 10182981044251920580612) (lf 1135039056553410672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 9298240003512342544486) (lf 16711622809) (lf 16711622809)) (node (lf 107598678058756990325784612) (lf 1153029266679037972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227913)) (node (node (lf 12819112079) (lf 126455380754476) (lf 12819112079) (lf 12819112079)) (node (lf 1026930679425286276) (lf 1022420479841370138) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 1153022670414479392) (lf 1859755) (lf 1859755)) (lf 3260741))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 126457662455886) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932169) (lf 140753059471464) (lf 16174932169) (lf 16174932169)) (lf 1126035163149254866)) (node (node (lf 112711552868493) (lf 1106016) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 1117005965339295822) (lf 132503030849681) (lf 132503030849681)) (node (lf 136354006220952) (lf 7969714093854136991758) (lf 136354006220952) (lf 136354006220952)) (lf 2056379)) (node (node (lf 2214797333) (lf 13825064988) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998013082) (lf 1022435872064864268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805189808295) (lf 1153024868766679062) (lf 135805189808295) (lf 135805189808295)) (lf 3326229)) (node (node (lf 1297089471455625232) (lf 113261375242286) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 138003474546720) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980517101) (lf 990895283120865316) (lf 16980517101) (lf 16980517101)) (lf 3391829))) (node (node (node (lf 319495) (lf 125353386082332) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 990874390789013516) (lf 14698569923) (lf 14698569923)) (lf 8121147495)) (node (node (lf 7600842263877932630150) (lf 17046683655) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443023509) (lf 1144031961552699476) (lf 16443023509) (lf 16443023509)) (node (lf 138553297944780) (lf 1153029266276384782) (lf 138553297944780) (lf 138553297944780)) (lf 2089087)) (node (node (lf 1269787) (lf 131948912214044) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1022435872199081998) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 6936804518712649908250) (lf 136904835916005) (lf 136904835916005)) (lf 3227941)) (node (node (lf 15369347237) (lf 1035923578652622894) (lf 15369347237) (lf 15369347237)) (node (lf 1777865) (lf 1022420480646676518) (lf 1777865) (lf 1777865)) (node (lf 8523735119) (lf 990895283926171696) (lf 8523735119) (lf 8523735119)) (lf 3490139))) (node (node (node (lf 1646727) (lf 11677319173) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 16643981408) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419007622332438) (lf 7231862344203410636812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 66528440164409)) (node (node (lf 1319057) (lf 1035945571099918422) (lf 1319057) (lf 1319057)) (node (lf 135252682408086) (lf 8486529212276024311894) (lf 135252682408086) (lf 135252682408086)) (node (lf 139652608213198) (lf 7010483405318030360596) (lf 139652608213198) (lf 139652608213198)) (lf 141304358969585)) (node (node (lf 33537319477275) (lf 1080990361923141660) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 1022401787874983958) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 140752253567002) (lf 892971) (lf 892971)) (lf 3277113)) (node (node (lf 3825541159) (lf 12482936890) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 140754334122032) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171696) (lf 1153025970828460092) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 119860458373196) (lf 3959808043) (lf 3959808043)) (node (lf 1504262753983479878) (lf 140752723673156) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 811059)) (node (node (lf 10403045515) (lf 1089620) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1035940071327039564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348761) (lf 140752253452300) (lf 53332287348761) (lf 53332287348761)) (lf 9445854497302812360888)) (node (node (lf 1252013892092182534) (lf 11543085084) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33539064422427) (lf 1022395190134030348) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229124) (lf 5903651740395191353366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195149)) (node (node (lf 1269911) (lf 139649520484396) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 1044959918455324698) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 1153024869437767712) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 139651802185806) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955221430472) (lf 7010402336126691033100) (lf 131955221430472) (lf 131955221430472)) (lf 8121131093)) (node (node (lf 918828891447050372) (lf 15435874309) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 1026933971449806926) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 1153011674090078222) (lf 1794139) (lf 1794139)) (lf 1711436586065756220)) (node (node (lf 5972959257) (lf 786460) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860061) (lf 140752723214348) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 6789122479731647971354) (lf 1908841) (lf 1908841)) (lf 3277079)) (node (node (lf 11208532131) (lf 11677728814) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1022408385884373028) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 140752253648932) (lf 15906676941) (lf 15906676941)) (lf 3359063))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 6789095450437302304780) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 3288473615) (lf 1035941172919189582) (lf 3288473615) (lf 3288473615)) (node (lf 134152767963284) (lf 138546787385428) (lf 134152767963284) (lf 134152767963284)) (node (lf 138553297944780) (lf 140752253468686) (lf 138553297944780) (lf 138553297944780)) (lf 1720444884832075838)) (node (node (lf 10404368996933625331722) (lf 1035945568885194780) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551866543) (lf 1022399588717477908) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835899593) (lf 7231970438291049119770) (lf 136904835899593) (lf 136904835899593)) (lf 3227943)) (node (node (lf 88859811084653856798556166) (lf 9150548926545760272430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 124809335062566) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 1153029268558086192) (lf 17114734831) (lf 17114734831)) (lf 3408225))) (node (node (node (lf 1646725) (lf 95666572099630) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 131956697071716) (lf 34637770711055) (lf 34637770711055)) (node (lf 16577667287) (lf 6936768482219049484300) (lf 16577667287) (lf 16577667287)) (lf 13872496543863466033208)) (node (node (lf 1812111379) (lf 1035947769988956250) (lf 1812111379) (lf 1812111379)) (node (lf 171527639466008) (lf 9298276023513268551766) (lf 171527639466008) (lf 171527639466008)) (node (lf 1859683) (lf 990882087907393556) (lf 1859683) (lf 1859683)) (lf 141304291885304)) (node (node (lf 18143888187405) (lf 1135039055815114780) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1022418280549646358) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 7969741125347505913888) (lf 811083) (lf 811083)) (lf 3473723)) (node (node (lf 7046766629) (lf 125356808634426) (lf 7046766629) (lf 7046766629)) (node (lf 1495237412451287052) (lf 124809335210040) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194289) (lf 1153030368875036732) (lf 16175194289) (lf 16175194289)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 131955086458956) (lf 11611234443) (lf 11611234443)) (node (lf 1695943) (lf 140752723689542) (lf 1695943) (lf 1695943)) (lf 2007267)) (node (node (lf 7453250302387237781643) (lf 14362386518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 8855464088253328293964) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769369) (lf 1153002877996924942) (lf 66526963769369) (lf 66526963769369)) (lf 9445854496202495295672)) (node (node (lf 1237139) (lf 1135001672419213340) (lf 1237139) (lf 1237139)) (node (lf 94905178115550791936065562) (lf 1022405085738827788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074083391570215076) (lf 7969714098252183502870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244303)) (node (node (lf 1237135) (lf 1135001672419639340) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 1022408385615937568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 990910676015448096) (lf 7584194605) (lf 7584194605)) (lf 3375437))) (node (node (node (lf 303109) (lf 229381) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 15301640276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955087179920) (lf 5903624713299868942348) (lf 131955087179920) (lf 131955087179920)) (lf 16980582645)) (node (node (lf 9961448974183116652550) (lf 16107217008) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840803) (lf 9298239990318203011150) (lf 3959840803) (lf 3959840803)) (node (lf 12765696388194831515674) (lf 990888684574605326) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304224522429)) (node (node (lf 12416393367) (lf 16643981340) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 1022405085873045518) (lf 12685107373) (lf 12685107373)) (node (lf 57731273498665) (lf 1153009475872096282) (lf 57731273498665) (lf 57731273498665)) (lf 3244315)) (node (node (lf 1351717) (lf 139649654702126) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1022421580024102948) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 1153018272770555942) (lf 15906480301) (lf 15906480301)) (lf 3490135))) (node (node (node (lf 335889) (lf 11543085061) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 126458467762266) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974708232082422267924) (lf 1153006176397639692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2040055)) (node (node (lf 9731956877) (lf 131950321729620) (lf 9731956877) (lf 9731956877)) (node (lf 16577454265) (lf 1117018059967332436) (lf 16577454265) (lf 16577454265)) (node (lf 1794263) (lf 1153003977911222292) (lf 1794263) (lf 1794263)) (lf 17249067247)) (node (node (lf 12550627467) (lf 1080983764853276700) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 1022418280415428628) (lf 2089151) (lf 2089151)) (node (lf 9150666052579048063176) (lf 990896381961420826) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457325)) (node (node (lf 11745419427) (lf 1080959575597514798) (lf 11745419427) (lf 11745419427)) (node (lf 6107521035) (lf 1022420481317765168) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 1044956071641022512) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 1384601) (lf 1135002772669693998) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 131956831289446) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134423) (lf 990893082486964236) (lf 14430134423) (lf 14430134423)) (lf 141303956299961)) (node (node (lf 14161191059) (lf 1144034161046044762) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262794264) (lf 9298239996915272777818) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1892579) (lf 990888684977258516) (lf 1892579) (lf 1892579)) (lf 3195139)) (node (node (lf 10478020865789331144716) (lf 102266124582956) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55531042086981) (lf 124809334931478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 6936768493214165762080) (lf 1958125) (lf 1958125)) (lf 3244349)) (node (node (lf 11342766245) (lf 138550948364346) (lf 11342766245) (lf 11342766245)) (node (lf 1495254455082844172) (lf 1022424880169648188) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 141303419314353) (lf 140752253845564) (lf 141303419314353) (lf 141303419314353)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 102261024522298) (lf 12416524453) (lf 12416524453)) (node (lf 13758931085) (lf 140752723607612) (lf 13758931085) (lf 13758931085)) (node (lf 958563) (lf 140752253911108) (lf 958563) (lf 958563))) (node (node (lf 1006739467) (lf 1080966174210916410) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 138554572243056) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 1153024868095590412) (lf 135804116066455) (lf 135804116066455)) (lf 136905641238713)) (node (node (lf 1220629) (lf 1080990363332509798) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 9150621013826612281444) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076773038304280644) (lf 1153024868632461332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3383707)) (node (node (lf 10805764239) (lf 119858310889516) (lf 10805764239) (lf 10805764239)) (node (lf 125907840344261) (lf 1022408385213284378) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 6936804522011184791584) (lf 1958091) (lf 1958091)) (lf 3547567))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 13893198023) (lf 17181671523) (lf 13893198023) (lf 13893198023)) (lf 2056419)) (node (node (lf 81000834017453136398098436) (lf 786437) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 963883575726997582) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043033) (lf 6125039686479826386958) (lf 136903762043033) (lf 136903762043033)) (lf 2072827)) (node (node (lf 2214797335) (lf 102260219002908) (lf 2214797335) (lf 2214797335)) (node (lf 1126004373065261210) (lf 1022420478901846028) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 108203214782563297027211302) (lf 990893083158052886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925)) (node (node (lf 53328528777241) (lf 9150422825756193669166) (lf 53328528777241) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 1022425977802244128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 8560081973902582349860) (lf 8389500973) (lf 8389500973)) (lf 3408207))) (node (node (node (lf 1613957) (lf 117656804573212) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 17046683732) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1153002877862707212) (lf 14698602707) (lf 14698602707)) (lf 2007269)) (node (node (lf 96216999387275) (lf 16912523388) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416491669) (lf 1035945568885194836) (lf 12416491669) (lf 12416491669)) (node (lf 14698504347) (lf 1153024868229808142) (lf 14698504347) (lf 14698504347)) (lf 9445872513900345000124)) (node (node (lf 12416458905) (lf 117653516222492) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 1022420479036063758) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487591464) (lf 7969786158045244817434) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244321)) (node (node (lf 15369281699) (lf 9298086850338686091310) (lf 15369281699) (lf 15369281699)) (node (lf 1646789) (lf 1044959919126413348) (lf 1646789) (lf 1646789)) (node (lf 7584210991) (lf 990893084902883376) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 1187975) (lf 1026915281966759980) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 15301640288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104419557713788998) (lf 7969714092754625363980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023655)) (node (node (lf 11879456909) (lf 1026938371710943318) (lf 11879456909) (lf 11879456909)) (node (lf 16577454247) (lf 1026938369496318038) (lf 16577454247) (lf 16577454247)) (node (lf 1761487) (lf 1153006176934510612) (lf 1761487) (lf 1761487)) (lf 9445881521099734106302)) (node (node (lf 981886983751221386) (lf 1035953265466703900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 124809334915092) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052578913616040) (lf 990910675612794906) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178809)) (node (node (lf 1384489) (lf 9298276001523035996206) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 140749300326448) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 990910677626060856) (lf 1974385) (lf 1974385)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 113263388508236) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 1022435875822960708) (lf 130306960629901) (lf 130306960629901)) (lf 974931)) (node (node (lf 10403029131) (lf 13825064965) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 139654889193596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882133) (lf 990910674673270796) (lf 66526426882133) (lf 66526426882133)) (lf 141303956054201)) (node (node (lf 10182981046451145187332) (lf 1144046255808168048) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 9298276032309361573990) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 990910675210141716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260681)) (node (node (lf 1319055) (lf 131952938975276) (lf 1319055) (lf 1319055)) (node (lf 1026932878448541828) (lf 1022424877887946778) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056363) (lf 7010609512704666730528) (lf 2056363) (lf 2056363)) (lf 3342661))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 131955220676686) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174932113) (lf 5903597691702104670220) (lf 16174932113) (lf 16174932113)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 15301640197) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8855401038958056620110) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117012018962432152) (lf 990879888481452046) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2072701)) (node (node (lf 3825410069) (lf 688156) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 124809334849548) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 1153040261929697302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162391)) (node (node (lf 10805772432) (lf 11677630510) (lf 10805772432) (lf 10805772432)) (node (lf 8486466157489704943750) (lf 1044959918857977888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 1153024869706203172) (lf 16175177933) (lf 16175177933)) (lf 3424597))) (node (node (node (lf 581639) (lf 126452763508764) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 126458199326806) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1153003977374351372) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 103366442385556) (lf 119853210615892) (lf 103366442385556) (lf 103366442385556)) (node (lf 14832845004) (lf 990900779202691086) (lf 14832845004) (lf 14832845004)) (lf 1720444884832141422)) (node (node (lf 50031738724379) (lf 136347495596060) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 1044959917650018318) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 990893083426488346) (lf 136905372803303) (lf 136905372803303)) (lf 3309861)) (node (node (lf 8412490009117514285188) (lf 1080959575597416494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1908937) (lf 1022421580158320678) (lf 1908937) (lf 1908937)) (node (lf 8523735087) (lf 1153024870511509552) (lf 8523735087) (lf 8523735087)) (lf 3539291))) (node (node (node (lf 1187973) (lf 11678031918) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 16912449632) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384979) (lf 1153011673955860492) (lf 14564384979) (lf 14564384979)) (lf 66527500640313)) (node (node (lf 1450129) (lf 1135024762768031830) (lf 1450129) (lf 1450129)) (node (lf 135252279607446) (lf 9150611998930776129622) (lf 135252279607446) (lf 135252279607446)) (node (lf 23623114840) (lf 7969714097152671875092) (lf 23623114840) (lf 23623114840)) (lf 141304224751857)) (node (node (lf 15944730714125) (lf 1117019159478976540) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1022405086409916438) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 990882088712699936) (lf 909411) (lf 909411)) (lf 3309881)) (node (node (lf 7046766631) (lf 117660227125306) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1022420481854636088) (lf 14698504331) (lf 14698504331)) (node (lf 132507192074417) (lf 990899682778054716) (lf 132507192074417) (lf 132507192074417)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 13690994764) (lf 11745468587) (lf 11745468587)) (node (lf 1504262753983479822) (lf 1022435875957178438) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 679987)) (node (node (lf 11476787339) (lf 688135) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 1117004865827668044) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 6124985643284297842702) (lf 66526963769429) (lf 66526963769429)) (lf 9445854497302812229816)) (node (node (lf 10256777027746147745798) (lf 94563637493788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115755) (lf 1022398488668962828) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003074085041039229092) (lf 990876590483390486) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 1269903) (lf 9371873825534146887724) (lf 1269903) (lf 1269903)) (node (lf 56630687899719) (lf 140752723329050) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 990896382364074016) (lf 7584194661) (lf 7584194661)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 14362001492) (lf 59927477723149) (lf 59927477723149)) (node (lf 113263389507728) (lf 990869992742436876) (lf 113263389507728) (lf 113263389507728)) (lf 8389566565)) (node (node (lf 918828891648401540) (lf 15436128358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961229026328720) (lf 1135020364117311566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558312547387064394) (lf 990883187016384526) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1711436586065690684)) (node (node (lf 5973155865) (lf 15301640220) (lf 5973155865) (lf 5973155865)) (node (lf 68723570745373) (lf 140754333827084) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243941) (lf 6936696432321592819738) (lf 62129454243941) (lf 62129454243941)) (lf 3293463)) (node (node (lf 11476967587) (lf 131953073193006) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 1022413883442593828) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 6789194543922755797030) (lf 15906676909) (lf 15906676909)) (lf 3408215))) (node (node (node (lf 1630343) (lf 138547391594524) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308436063486623812) (lf 6936669403027247153164) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114800375)) (node (node (lf 2214731789) (lf 117653516222469) (lf 2214731789) (lf 2214731789)) (node (lf 134153036398740) (lf 139646433230932) (lf 134153036398740) (lf 134153036398740)) (node (lf 16913244364) (lf 1153049057485979662) (lf 16913244364) (lf 16913244364)) (lf 14093884496544902529086)) (node (node (lf 10404369013426299748362) (lf 1117010363385823260) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325179) (lf 1022401787740766228) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 7969840201240773361690) (lf 136904835899561) (lf 136904835899561)) (lf 3260711)) (node (node (lf 10847144904496058220550) (lf 9298122879135705120814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107537483) (lf 1044959919260631078) (lf 6107537483) (lf 6107537483)) (node (lf 16175194319) (lf 1153030368069730352) (lf 16175194319) (lf 16175194319)) (lf 3440993))) (node (node (node (lf 1253521) (lf 1035923580867362862) (lf 1253521) (lf 1253521)) (node (lf 61027123585039) (lf 136354743648356) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564384919) (lf 990888684440387596) (lf 14564384919) (lf 14564384919)) (lf 113643491687329514818043960)) (node (node (lf 1812127763) (lf 1080983766396960858) (lf 1812127763) (lf 1812127763)) (node (lf 171531867463720) (lf 1026940568519573594) (lf 171531867463720) (lf 171531867463720)) (node (lf 827491) (lf 1153011674492731412) (lf 827491) (lf 827491)) (lf 141304291885296)) (node (node (lf 33537319477269) (lf 1144046255204073500) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042021443) (lf 1022420479572934678) (lf 55531042021443) (lf 55531042021443)) (node (lf 811051) (lf 8560036935707285307424) (lf 811051) (lf 811051)) (lf 3506491)) (node (node (lf 3825606697) (lf 126456320278586) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 138003474743352) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248952557) (lf 990910677894496316) (lf 17248952557) (lf 17248952557)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 136353133035596) (lf 11745452195) (lf 11745452195)) (node (lf 13893165199) (lf 124809335472216) (lf 13893165199) (lf 13893165199)) (lf 2007251)) (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 9150611993433217990732) (lf 62125695672337) (lf 62125695672337)) (node (lf 103971162662587912732344344) (lf 7305586271203111387150) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1024123)) (node (node (lf 14429642899) (lf 11677319196) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 1022407284762116108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892455) (lf 990879889018322966) (lf 1892455) (lf 1892455)) (lf 3260687)) (node (node (lf 1564823) (lf 102266258800686) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 1022413883174158368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 1153040262600785952) (lf 8389501029) (lf 8389501029)) (lf 3391821))) (node (node (node (lf 565253) (lf 1089564) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 15435874388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (lf 16712114405)) (node (node (lf 9961593089371192508422) (lf 16107233392) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 9298276019115222040654) (lf 3959840787) (lf 3959840787)) (node (lf 14832853203) (lf 1153018271159943182) (lf 14832853203) (lf 14832853203)) (lf 139104664395965)) (node (node (lf 14563877015) (lf 16912449564) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 1022407284896333838) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642343) (lf 990882088310046746) (lf 66528037642343) (lf 66528037642343)) (lf 3375389)) (node (node (lf 10773096719422698307588) (lf 9150503890549486485550) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 1022424878559035428) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999)) (lf 3178841))) (node (node (node (lf 598033) (lf 11543814188) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 131956025983066) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 6493974566855176880140) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783975)) (node (node (lf 10805715087) (lf 136348368306260) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 1080990361923141716) (lf 12416508055) (lf 12416508055)) (node (lf 17114554575) (lf 5903651739295679725588) (lf 17114554575) (lf 17114554575)) (lf 141304358887615)) (node (node (lf 14698111115) (lf 125351037239324) (lf 14698111115) (lf 14698111115)) (node (lf 17114325167) (lf 1022420479438716948) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579048063144) (lf 1153025968546758682) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457327)) (node (node (lf 127005338427555) (lf 1135002771931267118) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1022424879364341808) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 140752253747248) (lf 16040911023) (lf 16040911023)) (lf 3375461))) (node (node (node (lf 1646745) (lf 1144009971924451374) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 136354877866086) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211661586583) (lf 1153022669072302092) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456473)) (node (node (lf 10403111059) (lf 1035953267547095140) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262794264) (lf 1035953265466703968) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859779) (lf 1153018271562596372) (lf 1859779) (lf 1859779)) (lf 3227907)) (node (node (lf 10805797015) (lf 112161729380396) (lf 10805797015) (lf 10805797015)) (node (lf 97926090784102505085681668) (lf 1044959918186889238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941731) (lf 7969786161343779700768) (lf 1941731) (lf 1941731)) (lf 3277117)) (node (node (lf 11879653543) (lf 139650460008506) (lf 11879653543) (lf 11879653543)) (node (lf 14832738507) (lf 1022435875286089788) (lf 14832738507) (lf 14832738507)) (node (lf 16175145137) (lf 1153049060572987452) (lf 16175145137) (lf 16175145137)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 8855401027962940342330) (lf 15637749925) (lf 15637749925)) (node (lf 14832738445) (lf 140754334220348) (lf 14832738445) (lf 14832738445)) (node (lf 958547) (lf 140752253927494) (lf 958547) (lf 958547))) (node (node (lf 1812045835) (lf 1135009369739460666) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 139654083887216) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076770979996205891734) (lf 990896381021896716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641107641)) (node (node (lf 10182728842672787832836) (lf 1135033558861054054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 9371981942711529554020) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280612) (lf 990896381558767636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178761)) (node (node (lf 12819112087) (lf 11543511084) (lf 12819112087) (lf 12819112087)) (node (lf 918844288368394372) (lf 1022413882771505178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 7969822190140798730272) (lf 1958059) (lf 1958059)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 13825212494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893165199) (lf 17181728988) (lf 13893165199) (lf 13893165199)) (lf 2056403)) (node (node (lf 95117487743115) (lf 1089632) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914660876304) (lf 113256140800078) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136354006221000) (lf 6493974567954688507918) (lf 136354006221000) (lf 136354006221000)) (lf 2089211)) (node (node (lf 3825410071) (lf 1144016568389681180) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 1022424876948422668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407277777063) (lf 7231970436092025864214) (lf 131407277777063) (lf 131407277777063)) (lf 3277077)) (node (node (lf 53328528777233) (lf 9297996778346138517550) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486430125394151096454) (lf 1022435873407041568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 1153018272636338212) (lf 7315497005) (lf 7315497005)) (lf 3457359))) (node (node (node (lf 122887) (lf 119855693643804) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 119861129461846) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 5682272791614206427148) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 11745239183) (lf 17046683653) (lf 11745239183) (lf 11745239183)) (node (lf 16443187349) (lf 1080981565829988436) (lf 16443187349) (lf 16443187349)) (node (lf 9224362949183415074970) (lf 990896381156114446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445872513899808129212)) (node (node (lf 14563942553) (lf 125351037141020) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 1022424877082640398) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205353373736) (lf 990888685379911706) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277089)) (node (node (lf 11611218085) (lf 963865983540953134) (lf 11611218085) (lf 11611218085)) (node (lf 14564270277) (lf 140752723410980) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 8560118009296671146032) (lf 8523735143) (lf 8523735143)) (lf 3440987))) (node (node (node (lf 1253511) (lf 1116987274514333740) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 15435874400) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 990879888347234316) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023639)) (node (node (lf 1187981) (lf 1026938371845161046) (lf 1187981) (lf 1187981)) (node (lf 104465954029718) (lf 1035945568885276758) (lf 104465954029718) (lf 104465954029718)) (node (lf 2089175) (lf 6493974571253223391252) (lf 2089175) (lf 2089175)) (lf 141304359002361)) (node (node (lf 18143888236565) (lf 1080989262411497500) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 909421) (lf 1153040262198132762) (lf 909421) (lf 909421)) (lf 3211577)) (node (node (lf 2751782949) (lf 112162668904506) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 140752723509296) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171752) (lf 140752253812792) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 13690896460) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 124809335308356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899)) (node (node (lf 11476770955) (lf 13825515598) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 7896134317226884448332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 1153040261258608652) (lf 53332287348809) (lf 53332287348809)) (lf 136904835801273)) (node (node (lf 83572884127876) (lf 1135043454465704056) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638710399003) (lf 9372063008604333998182) (lf 34638710399003) (lf 34638710399003)) (node (lf 130307766132901) (lf 1153040261795479572) (lf 130307766132901) (lf 130307766132901)) (lf 3293449)) (node (node (lf 1564833) (lf 136350985551916) (lf 1564833) (lf 1564833)) (node (lf 1026932878649892996) (lf 124809334964250) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 7969840204539308245024) (lf 1663147) (lf 1663147)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 136353267253326) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915785) (lf 6124958620587021942796) (lf 16174915785) (lf 16174915785)) (lf 8389599349)) (node (node (lf 918813498284261508) (lf 15301910628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 9150548944137946316878) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117012018962432152) (lf 8560009904213916385294) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1711436586065756268)) (node (node (lf 5972893717) (lf 14362001436) (lf 5972893717) (lf 5972893717)) (node (lf 33539064438813) (lf 138003474382860) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266394278) (lf 140752253534230) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211543)) (node (node (lf 1335331) (lf 117659421818926) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 140752723378208) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 990899681167441956) (lf 16175177901) (lf 16175177901)) (lf 3473749))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 131955757547606) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380672499858) (lf 5903651734897633214476) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800679)) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 134153036562596) (lf 1135026961187029076) (lf 134153036562596) (lf 134153036562596)) (node (lf 16913244378) (lf 1153030365788028942) (lf 16913244378) (lf 16913244378)) (lf 14093884496544902529086)) (node (node (lf 50031738707979) (lf 139646433132572) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 140752723230734) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803301) (lf 1153022670011826202) (lf 136905372803301) (lf 136905372803301)) (lf 3162407)) (node (node (lf 1368103) (lf 1116988373153251374) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1022424878693253158) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 990896383437815856) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 1253509) (lf 11678048302) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 17046683744) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 7010510422517748121612) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466164312)) (node (node (lf 1204243) (lf 1135024762902249558) (lf 1204243) (lf 1204243)) (node (lf 135252682260630) (lf 9150621006130030886998) (lf 135252682260630) (lf 135252682260630)) (node (lf 193520556769312) (lf 990879888884105236) (lf 193520556769312) (lf 193520556769312)) (lf 1157564759124410608)) (node (node (lf 33537051025429) (lf 1135033558256893980) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 1022407285433204758) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 1153011675298037792) (lf 909387) (lf 909387)) (lf 3359035)) (node (node (lf 3288670245) (lf 119859250413626) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1022424879901212728) (lf 1679437) (lf 1679437)) (node (lf 17248952559) (lf 1153029269363392572) (lf 17248952559) (lf 17248952559)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 125358016593996) (lf 11611234467) (lf 11611234467)) (node (lf 1695947) (lf 124809335324742) (lf 1695947) (lf 1695947)) (lf 111830139851395718072385586)) (node (node (lf 11476885643) (lf 1106004) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 8043744298613848326220) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426865737) (lf 7010429358823966933006) (lf 66526426865737) (lf 66526426865737)) (lf 9187586568371679461560)) (node (node (lf 1252047977019793414) (lf 1035922479140667420) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124558541550665770) (lf 1022399588180606988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 1153006177068728342) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162383)) (node (node (lf 1564827) (lf 1144008871808499756) (lf 1564827) (lf 1564827)) (node (lf 56630151012419) (lf 140754333941786) (lf 56630151012419) (lf 56630151012419)) (node (lf 8389533805) (lf 990899680899006496) (lf 8389533805) (lf 8389533805)) (lf 3293511))) (node (node (node (lf 106501) (lf 1105925) (lf 106501) (lf 106501)) (node (lf 90673421184014633310388236) (lf 14630469716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 131955221430416) (lf 1152999579327774732) (lf 131955221430416) (lf 131955221430416)) (lf 8389566549)) (node (node (lf 1171471) (lf 15436144742) (lf 1171471) (lf 1171471)) (node (lf 1080961229026295952) (lf 9150611994532729618510) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547387064346) (lf 1153012773601722382) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 141304224653533)) (node (node (lf 10268893333) (lf 15435874332) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656064114732) (lf 1022398488803180558) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66527500755045) (lf 7969714100451206758426) (lf 66527500755045) (lf 66527500755045)) (lf 3326231)) (node (node (lf 11476983971) (lf 136351119769646) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1022418281489170468) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 990888686185218086) (lf 16980484301) (lf 16980484301)) (lf 3424599))) (node (node (node (lf 139271) (lf 138547525812252) (lf 139271) (lf 139271)) (node (lf 130303739076749) (lf 14630518874) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 7969687071156861091852) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130791)) (node (node (lf 3288473613) (lf 125353251864660) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 1035953265466703956) (lf 12819308711) (lf 12819308711)) (node (lf 14698602703) (lf 5903633724897170210836) (lf 14698602703) (lf 14698602703)) (lf 17249067255)) (node (node (lf 12550627475) (lf 1144031961552699420) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1022405086275698708) (lf 1564847) (lf 1564847)) (node (lf 136905372803273) (lf 990895282449776666) (lf 136905372803273) (lf 136905372803273)) (lf 3309863)) (node (node (lf 10847144907794660253702) (lf 9371909855430677545006) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107553867) (lf 140752723427366) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 990910677089189936) (lf 16175194287) (lf 16175194287)) (lf 3473761))) (node (node (node (lf 1384593) (lf 1080959577141149742) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 138553766936676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1153018271025725452) (lf 119311441649815) (lf 119311441649815)) (lf 13872496542763149099064)) (node (node (lf 10134659219) (lf 1135026961791287386) (lf 10134659219) (lf 10134659219)) (node (lf 171531867463704) (lf 1135026961187078234) (lf 171531867463704) (lf 171531867463704)) (node (lf 843875) (lf 7010510426915794632724) (lf 843875) (lf 843875)) (lf 141304291852528)) (node (node (lf 33537319477261) (lf 1144050653250650140) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505183301) (lf 1022424877619511318) (lf 55530505183301) (lf 55530505183301)) (node (lf 614443) (lf 1153012774809681952) (lf 614443) (lf 614443)) (lf 3522875)) (node (node (lf 7046832169) (lf 131953878499386) (lf 7046832169) (lf 7046832169)) (node (lf 1495254455082893324) (lf 1044959920468590648) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16175177905) (lf 1153040264479834172) (lf 16175177905) (lf 16175177905)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 138552156323916) (lf 12550791339) (lf 12550791339)) (node (lf 1958095) (lf 1044959922616074328) (lf 1958095) (lf 1958095)) (lf 2056439)) (node (node (lf 42334217805837) (lf 14630469637) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 8855473095452583051340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103972048106303450790821912) (lf 1153003977508569102) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1040507)) (node (node (lf 1761431) (lf 1116988373152940060) (lf 1761431) (lf 1761431)) (node (lf 105016045559963) (lf 1022408384273760268) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273252903) (lf 1153009475603660822) (lf 57731273252903) (lf 57731273252903)) (lf 3293455)) (node (node (lf 1564815) (lf 7600896323561772761134) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 1022418281220735008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1044956070567280672) (lf 7315693645) (lf 7315693645)) (lf 3457357))) (node (node (node (lf 1155205) (lf 229383) (lf 1155205) (lf 1155205)) (node (lf 103915728511147) (lf 16107044948) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 6936642381429482881036) (lf 5839167571) (lf 5839167571)) (lf 2040053)) (node (node (lf 81605370723237347941498886) (lf 16643981317) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685090981) (lf 981902372551442516) (lf 12685090981) (lf 12685090981)) (node (lf 14832853195) (lf 990893082621181966) (lf 14832853195) (lf 14832853195)) (lf 139104127525053)) (node (node (lf 10805780629) (lf 17046683676) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021037) (lf 1022408384407977998) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642341) (lf 1153011674895384602) (lf 66528037642341) (lf 66528037642341)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 927837187193028654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646791) (lf 1022425978070679588) (lf 1646791) (lf 1646791)) (node (lf 7584211047) (lf 1153024869840420902) (lf 7584211047) (lf 7584211047)) (lf 3211609))) (node (node (node (lf 598057) (lf 11543830572) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 136354072559706) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486509076) (lf 6789122472035066576908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783959)) (node (node (lf 11879456911) (lf 136347495596039) (lf 11879456911) (lf 11879456911)) (node (lf 16577405095) (lf 1117019159478976596) (lf 16577405095) (lf 16577405095)) (node (lf 1794255) (lf 6493947549655459119124) (lf 1794255) (lf 1794255)) (lf 17249067199)) (node (node (lf 14698373275) (lf 126450683084828) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1022424877485293588) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 7305793443383040573466) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178801)) (node (node (lf 15503515811) (lf 9150611976940543574062) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 124809335144496) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 1153049059767681072) (lf 17114718415) (lf 17114718415)) (lf 3391845))) (node (node (node (lf 1646761) (lf 12482723845) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 138553901154406) (lf 97318524477583) (lf 97318524477583)) (node (lf 16577650887) (lf 7010609501709550452748) (lf 16577650887) (lf 16577650887)) (lf 136905775456441)) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 1080989262411497568) (lf 1515689) (lf 1515689)) (node (lf 1859747) (lf 990893083023835156) (lf 1859747) (lf 1859747)) (lf 3326211)) (node (node (lf 10805797007) (lf 113261241024556) (lf 10805797007) (lf 10805797007)) (node (lf 97926681079912863791333380) (lf 140752723296278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 990888685782564896) (lf 2056429) (lf 2056429)) (lf 3162431)) (node (node (lf 12416524455) (lf 8855364999165921312826) (lf 12416524455) (lf 12416524455)) (node (lf 13758980237) (lf 124809335242812) (lf 13758980237) (lf 13758980237)) (node (lf 17248952497) (lf 140752253861950) (lf 17248952497) (lf 17248952497)) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 9150548933142830039098) (lf 12416589993) (lf 12416589993)) (node (lf 15906480269) (lf 1022424880303865918) (lf 15906480269) (lf 15906480269)) (node (lf 958515) (lf 140752254074968) (lf 958515) (lf 958515))) (node (node (lf 1812062219) (lf 13690830853) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 138555109113976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 990899679556829196) (lf 1777753) (lf 1777753)) (lf 141303956185305)) (node (node (lf 83418980732527781374738436) (lf 1135039056419192944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622825) (lf 9372063007504822370404) (lf 16711622825) (lf 16711622825)) (node (lf 107598382910851810972958756) (lf 990899680093700116) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3211529)) (node (node (lf 1319063) (lf 125355869110316) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 1022418280818081818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 990893083829141536) (lf 1859787) (lf 1859787)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 125358150811726) (lf 1417261) (lf 1417261)) (node (lf 16174932173) (lf 17181925596) (lf 16174932173) (lf 16174932173)) (lf 1859795)) (node (node (lf 112711552835723) (lf 786439) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849709) (lf 1080977167783460942) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311374549144) (lf 6789122473134578204686) (lf 119311374549144) (lf 119311374549144)) (lf 2056411)) (node (node (lf 5972893719) (lf 13690830876) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486385306) (lf 1022425976460066828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 128108608413863) (lf 990895282181341206) (lf 128108608413863) (lf 128108608413863)) (lf 3293461)) (node (node (lf 1297054836503805968) (lf 112161863598126) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466154191170060422) (lf 124809335013408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 990893084097576996) (lf 16175177957) (lf 16175177957)) (lf 3375445))) (node (node (node (lf 188423) (lf 125351036682247) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 14362083414) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 5903633720499123699724) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 13892968591) (lf 17046741118) (lf 13892968591) (lf 13892968591)) (node (lf 12684927125) (lf 1117010363385823316) (lf 12684927125) (lf 12684927125)) (node (lf 139103053766861) (lf 1153025967741452302) (lf 139103053766861) (lf 139103053766861)) (lf 9335178535360133824700)) (node (node (lf 14564139161) (lf 126450682986524) (lf 14564139161) (lf 14564139161)) (node (lf 174826577149998) (lf 1022425976594284558) (lf 174826577149998) (lf 174826577149998)) (node (lf 132506789404901) (lf 1153018271965249562) (lf 132506789404901) (lf 132506789404901)) (lf 3195173)) (node (node (lf 15369314469) (lf 95663954755630) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 1022413883576811558) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 1153022671488221232) (lf 7449927759) (lf 7449927759)) (lf 3473755))) (node (node (node (lf 1384583) (lf 1135001673023848492) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 16107044960) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511405016791359471638) (lf 1153009474932572172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2039929)) (node (node (lf 11879587985) (lf 1035945570965700694) (lf 11879587985) (lf 11879587985)) (node (lf 135252682408102) (lf 1135024762163822678) (lf 135252682408102) (lf 135252682408102)) (node (lf 2089167) (lf 6936696429023057936404) (lf 2089167) (lf 2089167)) (lf 141304359002353)) (node (node (lf 18143888236557) (lf 1117018059967332380) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 140752723279892) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 1044956070164627482) (lf 893003) (lf 893003)) (lf 3227961)) (node (node (lf 3288670247) (lf 113262180548666) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 140749300523056) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 990896384243122236) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 1044959921273897028) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 13624254603) (lf 688133) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1026932871938080844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769431) (lf 1044956069225103372) (lf 66526963769431) (lf 66526963769431)) (lf 9445854497302812360920)) (node (node (lf 1237015) (lf 1144052852877934716) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 9372081028500401651824) (lf 33539064487963) (lf 33539064487963)) (node (lf 128108474179749) (lf 140752253517844) (lf 128108474179749) (lf 128108474179749)) (lf 3326217)) (node (node (lf 12819062935) (lf 138550008840236) (lf 12819062935) (lf 12819062935)) (node (lf 1630279) (lf 138003474497562) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 990895282852429856) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 138552290541646) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174915729) (lf 6493893502061884063756) (lf 16174915729) (lf 16174915729)) (lf 8121131109)) (node (node (lf 7527046280383705464964) (lf 15301927012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 9298122896727891165262) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136354006106264) (lf 1153009475066789902) (lf 136354006106264) (lf 136354006106264)) (lf 14020088513050675347516)) (node (node (lf 3825475609) (lf 14630469660) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 1044959917515800588) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 6493974574551758274586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227927)) (node (node (lf 2617548835) (lf 119858445107246) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 140754333990944) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 990910676283883556) (lf 16980484325) (lf 16980484325)) (lf 3490133))) (node (node (node (lf 1237127) (lf 136348368306204) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 136353804124246) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369477) (lf 6493947545257412608012) (lf 48933972369477) (lf 48933972369477)) (lf 8523800663)) (node (node (lf 2214731791) (lf 1026933973664432206) (lf 2214731791) (lf 2214731791)) (node (lf 134153036562580) (lf 125351037239380) (lf 134153036562580) (lf 134153036562580)) (node (lf 138553297944780) (lf 1153040261392826382) (lf 138553297944780) (lf 138553297944780)) (lf 1720444884832141374)) (node (node (lf 10404224881745549475850) (lf 1026938369496236060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12819325103) (lf 140754333843470) (lf 12819325103) (lf 12819325103)) (node (lf 132506789388489) (lf 7010609509406131847194) (lf 132506789388489) (lf 132506789388489)) (lf 3211559)) (node (node (lf 10846892702916925472774) (lf 8855401021365870575662) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1153025970023153712) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 1384581) (lf 927837189810274350) (lf 1384581) (lf 1384581)) (node (lf 34637770743823) (lf 126459138850916) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564384967) (lf 1153012773467504652) (lf 14564384967) (lf 14564384967)) (lf 13872496543863466164280)) (node (node (lf 1543675923) (lf 119855827910746) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9298239994716249522262) (lf 1515577) (lf 1515577)) (node (lf 23623114784) (lf 1153009475469443092) (lf 23623114784) (lf 23623114784)) (lf 1157564759124410608)) (node (node (lf 33537051025421) (lf 1117024657037197340) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355)) (lf 3391803)) (node (node (lf 3825541157) (lf 12483035194) (lf 3825541157) (lf 3825541157)) (node (lf 1495254455082893380) (lf 1022435875017654328) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 141303419363505) (lf 990900782289698876) (lf 141303419363505) (lf 141303419363505)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 126457528238156) (lf 12550774955) (lf 12550774955)) (node (lf 13893197967) (lf 1044959921408114758) (lf 13893197967) (lf 13893197967)) (lf 2023669)) (node (node (lf 13624369291) (lf 14362001413) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 8486529206778466173004) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769417) (lf 990873291411587086) (lf 66526963769417) (lf 66526963769417)) (lf 9445854497302006923448)) (node (node (lf 1253527) (lf 1116987273641295900) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550600218) (lf 1022401787203895308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003056068993060733092) (lf 6789122477532624715798) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211535)) (node (node (lf 12819030159) (lf 981879283209945132) (lf 12819030159) (lf 12819030159)) (node (lf 56630687948871) (lf 1022407286104293408) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 1153029267484344352) (lf 7584194637) (lf 7584194637)) (lf 3342663))) (node (node (node (lf 172037) (lf 94566925828124) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 786516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131955221397648) (lf 5682263784414951669772) (lf 131955221397648) (lf 131955221397648)) (lf 7852564565)) (node (node (lf 43433863553039) (lf 16107044869) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961228892078224) (lf 9150621001731984375886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1558312547386998810) (lf 7969786151448175050766) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 141304224653501)) (node (node (lf 10805780631) (lf 16107044892) (lf 10805780631) (lf 10805780631)) (node (lf 1423205656064000028) (lf 1022399588314824718) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 57731273498697) (lf 990879889286758426) (lf 57731273498697) (lf 57731273498697)) (lf 3162395)) (node (node (lf 1017906985415508131) (lf 138550143057966) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7047028805) (lf 1022420480512458788) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 8560081975002093977638) (lf 16980484269) (lf 16980484269)) (lf 3473751))) (node (node (node (lf 204817) (lf 139646903238684) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 125358956118106) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308436063486623764) (lf 990876589812301836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712130775)) (node (node (lf 3288604689) (lf 126452763508820) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 1080989262411497556) (lf 12819308695) (lf 12819308695)) (node (lf 17114554583) (lf 7969669061156398088212) (lf 17114554583) (lf 17114554583)) (lf 141304358953151)) (node (node (lf 14698111123) (lf 1026940568519524380) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 1022407285298987028) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803241) (lf 1153024869035114522) (lf 136905372803241) (lf 136905372803241)) (lf 3440941)) (node (node (lf 11745435815) (lf 1035923578652721198) (lf 11745435815) (lf 11745435815)) (node (lf 6107521091) (lf 1022418282294476848) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 1153040263674527792) (lf 17114718439) (lf 17114718439)) (lf 3490145))) (node (node (node (lf 1646737) (lf 1116988374160179246) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 139653278580836) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134471) (lf 6936804511016068513804) (lf 14430134471) (lf 14430134471)) (lf 141303956299993)) (node (node (lf 10403094675) (lf 1135026961925505114) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262794264) (lf 8486529214475047567450) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1876195) (lf 6936768486617095995412) (lf 1876195) (lf 1876195)) (lf 141304157634800)) (node (node (lf 33537050976269) (lf 95669054717996) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042054213) (lf 1022425977131155478) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133264657432618) (lf 6789194540624220913696) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3195197)) (node (node (lf 7046897705) (lf 136351925076026) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 140752723574840) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248952553) (lf 1044956072446328892) (lf 17248952553) (lf 17248952553)) (lf 3506539)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 139651667968076) (lf 11745452171) (lf 11745452171)) (node (lf 1695887) (lf 140752723837016) (lf 1695887) (lf 1695887)) (lf 2023651)) (node (node (lf 80999653353768227677749252) (lf 14630821978) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126824) (lf 9150621000632472748108) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103972048137830297584074776) (lf 990876589946519566) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1007707)) (node (node (lf 1253401) (lf 12482723868) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1022413881831981068) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798918) (lf 1153018271696814102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773)) (node (node (lf 855771900466610318) (lf 7896044228741662457902) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127007486173379) (lf 1022420480244023328) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 140752253616160) (lf 7315693613) (lf 7315693613)) (lf 3490125))) (node (node (node (lf 1220741) (lf 1105948) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 16643981396) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 16980549861)) (node (node (lf 9961593105863934074886) (lf 16644087928) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12685090965) (lf 117654187327572) (lf 12685090965) (lf 12685090965)) (node (lf 14832853147) (lf 1153022669206519822) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345131228)) (node (node (lf 12416393365) (lf 1080977167783411740) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 1022413881966198798) (lf 16980091053) (lf 16980091053)) (node (lf 66527500738601) (lf 1153012774407028762) (lf 66527500738601) (lf 66527500738601)) (lf 3178785)) (node (node (lf 10773348921001831055364) (lf 8855364992568851546158) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 1022435873675477028) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 990896382766727206) (lf 8523751535) (lf 8523751535)) (lf 3277145))) (node (node (node (lf 79791760605869320014184452) (lf 94566926155820) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 138553095848026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 6936696424625011425292) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 1187983) (lf 138547391594580) (lf 1187983) (lf 1187983)) (node (lf 16577405079) (lf 1135033558256894036) (lf 16577405079) (lf 16577405079)) (node (lf 2089179) (lf 6936669407425293664276) (lf 2089179) (lf 2089179)) (lf 17114783983)) (node (node (lf 120409073868947) (lf 131948912312348) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1022425976996937748) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 990899680496353306) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244337)) (node (node (lf 15503581351) (lf 9150620984139798331438) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 138003474677808) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 1153024871048380472) (lf 17114718383) (lf 17114718383)) (lf 3424613))) (node (node (node (lf 7379454317793767374980) (lf 12483338298) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 139653412798566) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430036119) (lf 7969840193544191967244) (lf 14430036119) (lf 14430036119)) (lf 136905775325369)) (node (node (lf 14161240211) (lf 1117018060839911524) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 1080990361923141728) (lf 1515673) (lf 1515673)) (node (lf 1876069) (lf 7010609506107596963860) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 12819112091) (lf 11543412780) (lf 12819112091) (lf 12819112091)) (node (lf 97926681115941660810297348) (lf 1022405086678351898) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941675) (lf 8560081971703559094304) (lf 1941675) (lf 1941675)) (lf 3309887)) (node (node (lf 15637749927) (lf 9150512904345811009594) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 138003474776124) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464107210014896) (lf 990900782826569796) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p27567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3e0a281aa9e9b05940b88c5686070c0c03f4f4b8cb2155c18186909e930de46838d5f02d6321a7a3c659060a045c1744f459c1e1f6a76dc211068a3d1240ecedb10393d162e58d338d3634ca236c61b08da1a4a7a1c6330b361abe34d86ae9e8313e47954f3f8ca63cb279ec6531d511d6640187589e770f547084f3982d62dfa358c69b0d613cae2a586551e553cde6778c6702d634e279ac54b0b9e17fa737c441096934ce357876d9cde1db23d2c8030f49317e6298c5f02d634ca629c16502e2314a799c03d00820a9c109825c9e6318f401f804106020b4278dc1e517a50ca613c82810651028e02f8f1b01453cbe035806f055d3cb62e886e29e57173c29647c18f8220a43e784ea9ce739cc1f74f298c9e39d2793c4f70c76153428847e190061f82792c5c50a3d1c26404870900bd3be602f8ef903753c8e319859b09e60b4416781b9065614143578f218fbe20444104f1f827201fa13dc27b03c11eee3dd872b902e1caa78ec7eb0f8d3c3e787872e8f7b1ef4390c8190e413c6e78587069e3304bc7354f178ec21f3438e4f1581de044a789c2f91ccf1d9c3af47119cce1c42403c04f00a20bb230ac811100e1852788c73f0e2b205c38a4f0f90121d0a786c3010d251ede32884630f6e147a785c8190e213c260cd82ea9e0f04741754f05809e01441754f0386021a42780c3c90d1d3bfe074807e9dfb309c35384cc9df70dc42294ef98e8e1c1a77bc6a906813bd602682908e9320243a44ef381be01fa3e4c14700fd1b4e3278441096a1f243ec877310620c5c2b786d29de3083c19783169ddf0a9c776c5d505193bae70886350ace1ab2774c1ed0375112e76b84c50b1e112c2248219042a00ca754c6a50bbe3aa2773c6a50cb6175c3714e359c6a1f023dac8110f693b960a382071dc703ac03f4ee18f061dd23f5c8030fd5209e1d0852a8edb209c3b686cd8d3a1b3430683149dbf38e440d4edd888212ca3cdc79b1db7207c3e847a190521e8273cc4f51cf13b6632685c50d953b5e2c3862709893b561cb851e9d2b1f5c74a4ed38b4a02747194ed18d5238341934ecf8b521bd239bc8170e6d3b363a2870b8e16017a706c6a90b1a08841118e0c8ecf20243b3476b8f9a1daa765c44108c91fd6293855e8ad315a436547c38b7e1b2a381c7f50aed0f9e2d683e507cd1bfe37f881c8ad31a7c413882b0e061bfc40d87c30ad2159c3594ec9829212a2744c69f07a616847444ec7843a163a762ce990b1d3b0e3eb88251d3e3a52760c21706413afe41487c09d2b1a7c25b84b50ada3a52368c69d0da10586354822302c20c9a75ec7d109dd3aee1d08e0a9d73172436847d78d36209c41587030dfe206c3e18eb88e031c043eb4e178d52385a75cc4b7096a159c30286ac9d6f088c0ac8eb586963a42190c6a906413ab6244846489531aa41a58322894b168c75686ca8567129403d84a885630acc03a82b09d67199408e82ec9d63199417643e78ba6163a1f1c3e707c600ca757c69d0c9a1714366452389ea148a72dc3db1cb53ab673d86b29d571b9c3714ea986a21b8a753c3570dc53a960ff81f90a253a8e27c84fd03c11fce38187f30aed3a862d6842304b60a9c0f04e9f8e021f2274ec5a11c4f1a7474e86ad10361c0c3e088271c4d3a761ea85c90d3a180430286cb086a12ca74dc81f0f853a661f083dd006510d621a87c29d2f1fa44164e958c161b2a749c4fb09fa00ca748c6a906513a3e32786ca8f3b200c3ce4e8d8bce207440f87fc9d17383c3fd4e5b8b72396a744c82b0dfe1f0c413870310361ab430284b29d0f16fc742c69d0d993a0e063821d069e0a32740c21d051939fe27b85b31cb539f6332811d05d139ee73788268fd320443f44275841a0a5413a4e79872e148a3dbc7eb10061eda736c6d31cda09d273bc5770f8e200c3fa432186960c82718ce310da515a634f84b30c0a1ac2133c5690aea17a413384129ceb10f423146cb8d3a1b2a739c7c110521e62738c7c11cdf20a440d475b90061d6a736c75b100620ba735c2f900be1da4385c7f90e1503f631480fd05d109fe028852504fe0782734c0e7035502ae01e824d0155399e40c87409ccb034c0d34e6381f218a2705c6631c15398623584710c51397e0d881ca884707ec0fc825a86d3108c1b483a29cbb0ef420c83a89cb71aa410b858e9cb317641ed858e9caf00f412a8407015d395602881fd00fd394e0f982f09ca3130c2c7447d842616e41ef858e88ef11f423b86289c9f0ef420c84369c9b17dc21c4e4b849a0ada724c2511c89391e1e586890bee1582722c03d01551d1e40c87468f1b205c3c64e438d4616bc31f86c09c830f2c03f4e3f80e6129a71ec79f0aee1c043fb4e3b887a12242314e3990521db271bce2309d538d641487ce886b1bfc4154431886201dc21a4e3387a20fd270cc5a51c3138c670d83169c5f12242754e2d89ee1442715c6650c5138a635383df0989389e34e85c907aa1b2c30584b29c4b0f143474e239c1e1f3a710c3810065387e35483209c3b1ae43794e1b90561dbe40f876e9c33027411c4e17843a0c8270ac3c70ac1384e34e87c10f861c0c37f881b10561ab42b286ca9c231a7c21f84b29c1f20a44134e0d898a112422580329c1713e42ed81df0a5d38261e883970821156e0398079056d15662ac807d0ab5) (q (ReplayFast.packedGroup 6 0x18d435850058c821b02801c2ef05d1400632f88118bbe20427edcfdb06313ffe18082cc9ffb084c12f4ffb84260a327fcc6430c513fde109858e9feb10fc25a4ff386f2142a7f8c1c905a53fbe7ad8e1e87c70f8c2c74f7d8c863df27f6c6ad1cf61b3a7f5cf5b064d3fa62d88fe78c8638b27f2c57109653f8e3d487b29fc302240194fdf891e19c2369c14b0da53f760e485129fb715d425b432584460c92391c7790e460412766cecd034d3f6603e8079095d3ab621e8eac9faf399c1524fd580e610e27e9c2530b1d3f460e485b30a313f3e31a8f6b1ce238427e6c33b0d8d3f2e10783169f9317842c74fc7887a114a7e2ce9f10621b3a7e1c6ff0d593f062cd86330d593efe10b8e1e9f7b03947ddc08d1c893ebe21f8fae9f7318d432784891f6a13b27dbc3670709384e70984b30ace15b43568e7b0d953ebe31a8e311c2612cc4158fae9f6b1f443e786ff1c1e3ece35685650d953ec670784b31f5f15b43654fad8a620e3c2954fab9d3e12d27d4ce7b0d5d1ebe3d788249f4f037c1464fa586c60e8a7d1cf6b1f433c8c4124f9f8b3a122431b843d06f2114c1f7879d0f59030e10f80c305193e763c7877706f93e6e74f88311db13e6674d84b29f2f18d47b54f9586f61e0402f4f938b5e18fc35f4f9198a619b43efc7df101514462a88510870716c41c18e2c9f1f0bbc1664f738b5e3dca76ac3791da93e3637f880c9f17082c2ae4f898c5e14d43374f8788c61ed43e24f858ace1aba7c1c7610e0d3e060f587089eff1c1c3b082a29d4316747504ed59daa38427bec1c905993dee73886ae9ef3168c3574e319d361bfc7184f778c7a0b3a7bac1130e561bf27b9c63f1c593dc62da86be9edf38d42764f6d89961afa7b5c5a10d593da62da84c70d7d3d9e73886b09ecb18b42d08f151eab39c43564f538b6a1b02792c49309d53c8e38084ea9e2b1104778c3d309653bae31c86909dd308242ae4edd87aa12ca76ac4530f2e1f12755c631092619b2753c7070ec20a9206dc0db00fd3a861bc85029cdf123c3364e6d84220c6a72ec48b0cd938461e98e10814700d4051469b8d363c8a225c6a70895099e2e682669c971a7473647b789ea1eda252c69b09491b4e35086d29c631a6c7754e0980a23a82288c4f70a21314e3288ed49053014c72e481f8b8e382240cc3fb1ea9205e27a8f5288db188423648118d4a3a9a194c6a90651203e0b98c529013011c78a480389ea3c9213dc05104f5200634e8e6e8ff31a8477847f78d3e3b723f8c0391dd109d62e182748fdf1a9475547e581c6392a18bc6a1062d140e2798502820b00dc082451f89ea147a0dec039037906fe01c81be837700e40dd437d80760df21bdc03b06f50dfe01d837e813f00d404f40a1806a0282089c0470225045602381148223011c0884109806e042205cc045017102f602280bc8177011405d40c1808a030205fc045017d074602481d083a701240e941cf8092073a085c0370215075602481d4820f00dc083439b80960e6a1cec04b07390e6602583988d9f1a74367452189ea14823d4c81f0f511f7640f87dc8fbf20a43f247b190521ec23c4c7f90f111d4e3fc87528e271fe4389471b8ff21c6a3c9c7f90f251bee40486fa8fb320243f7478790121e1a3a8c8090ea11cbe404872e8e472024391479190121e423dcc7d90f711ebe3ec87ae8f3f1f643cf470390061c0a3e6c80310011eae408880e8f2f20443d5478b90221f7a3c0c7810f151e163c087968eff1f343f8477d8f9a1dfa3b0c7cd0ec11d563e687548e971f343a546f990321be23bbc8190f091d3640c87768e1f205c3be470d902e1d322bbc7f70aed017e387805e8e0f1c3402f47058e0e017a37ec70500bd005637e80148df71bec00a46f98df200523c1c3450b961a740a582111c611dd63ba878310663a1275cc69d1d710c56350831486371a8418d43198d420c62356c69b0d591ace34d86b2896f1a7c25b44b38d3e12ca25ac69f096912e634f84b88a0b13cc282450989e61422283c4f30a0d142e279850a9e7f1a9479f4f2d8d4a3cb277ec6a31df93bbe1098eee84ff07ec13f40ab81c602aa752c4f71d493a0e2f08e829ec71724747436980a60da272fc1f91cbd395e0728e569c8f082c7234e49811639220f0c05103c10e9e02983a68757014c1d543a580a60e921d1c05307450ea602983a88dc71a9437141cb8082072a262c6a709891b0e35186c2816300f405840ad807a02b20dbc4fd036d0dbe27d836e821b00fc08640c9809a0322297c4f90a5d02be01e80ae816700f4059451389ee144a28bc4f70a2d14b627c852c8a5713e4295438780860e1a1c2c04307090e2e021838a8713010c1c4438d80860e32191c6a906450c963548324864f1aa4193451589ee145228cc4f70a311b1e35186c68d8b1a8c36246c18d461b0235fc6a30d7d3c9e2d38f269e6716b47994ed78d4e3b5a751c0511d453d86117822b18d53d7e54189b7052a263a7aec62902023d5a7adc589044608843148f59888a111c0194f578b12161c04c8e929e133c241734f55882a10ca7a9c5c50a413cae02680510515389627c81df1e55370631d854d0d1d331e1a58eb2904f195c2e984f90a96209a182ccc704d63702181c3050605144631d8e250a213d466a3816718e91a666ca85011ad51a5e34b86170d31) (ReplayFast.packedGroup 6 0x25a64b4896ea2e7249c4958379126545c638a80b8a16f42dc39f4aff95fe29928b7c3c322a52bfe29a8a6295f745bc57d853d15fd45be29a853b15f945b630f8f08a2d714045d0496989f225a429d8934a2d3048c08951678f121cc28b2c04b008e2dda8b1c0d71d4d2b0627b84f9158614d456051618c3e189c27c84fb090a10641d2515f9852307c3358bf692d313dc27c89690a6a25928aec47320d5456e36e86f4a2b30c642ba84b89e03187c78051579822114460f5155888212d28a9c4f709f60e228a7d14f1731454627c84fb08de0e9a8a7c51d17454536785809ea2970aac10585fea293064c7774f058c3e3c12666c03f1999451e0d58079026e451630f84f909fa0ba4175835503c1450e035806d035525be27b84f912d7259c4b7853312d545061e180e5080610e289fc4f709f201a4033855ca27b2cac0b88b62a277060c17450ab89ee13ec1e28388a0eb2ed42808bec9fbb039485541a98e1206a27c1cf8305393c0608d82ea99a703942194ccf8c3e18641e58f0082b7056c0ab8e92999b03dc0458e92999313dc27c8cbf80f601e42ae4cb180ea06aa64ec3d5096d32661e585fb120303ac21b48dd8c7e1b1a3fac5bf0c8e3a12294c6431fb90b2602382c91939120e2bc857f05190b260248cb50096333429482db197e18f43218b4f199e120c1e083bb19a60b2466444838c8618f40248cb5009633342418cc90fea334c164c66b120223746588451059232625a7c13b08ea0efc25547f583fe1fd2480c66b0a022402241c363071111ee23d84830c5106a63a181a88a53012465a804b199a2d3c5a683bd083241d423f83a906d614a431451398cc60ba289bc2211c3d436e2dc82608d0318bc86d46798cf21a0431450d18926191c86884ec8beb17d42f8858ea26b039c7a75133a1a6202a87dcf411e6a07ec87d50258c724092898cfa1219944be2d4912d86764012895c80b0ce144a632c82e8a24f193c892c4411c25448e74f88311ec53ea67d486caa243110488d4c5389ea314a88fc6e7202d44762e890169c1b12ec2608e0d1d21446e3568e711db9446671a8f24a22f192c24786ad222b3e3433651139d264412888c6390dca3da2887c7ff0bc93e462e084f50a763e42886c4c11da1442e32c9104a21314f43364e5989f23962883c4d9099944163548628a207383c76c51018dce1b022a9c5530a0943fe33282e8a1fb0574254451f8cda1f7c28f50fb81d60aba87cc66f0fff1eac3ff50f781fe11323f1c79f0fc543d62a48694a1e70e5c7b1882f21e31e9420850ef9dba43b674f88250d6543ae352865f0c5143a62df85970bc9439e29882930bcd43963318628a1c716fc323853d1d163a127c7c82f105a1f843d585050cde06e47c750e185a60b3486fc13f021943760e485b304b51f763ee87fca0c3418441650db8a7a140a2a9c7dd101915462d8840d1c5a03942a9855100fd4366131825f0382086401950d78c421a527a2cf450a09435632c830105d1434e70786caa1a3388c36550cf8282129a7eec5b31fb93fbe3548fee9d173a2c2f250cd8c6a1ab2865c5571e6201fa864ce632175431e13881ce9fef0f6c2f08ff6a18b1144861c0ef0211102e20583ff0b1d43061108326a17f041417887278ed61c9a85ec3af06be041c84f837aa17704f408650b98a3a074285bc72b022142d60788165020d42ce3218518a1631e1439a50af88a20d7c1bd50ad81d610e2855c405087142a60728436a14f01f403c84a6a05f01e481750a58222003c0e750a3828606aa84ec145213a428603b81aa9fef16e47fb509f8f021ca284ec1450959426e03e8075086d42663468560a12f03d4086509581c23d3a849c63d1cc542461d98708a11f198c2ed81df0a5942362db908b8c821b1a844c3fd080e163a843c1ef0072011c092870aa10b04b4077908388c2044a840c0ef020d41fe0828009013d41f607b810ca0f70b7c31450798a1e0e2283bc401070941d620c847f074541ce04580aca0e31d2c3934717810602ec0508f0b0e2d41be08290410225416682c8718a0db03cc0a881130e5e1ce2366ce0f1c721b32835c61f05d541a670d8314a0cf080c0e550658cb20b9a008c70b00be1cc43c2811300220e62831c7a9101941863d5866e8f731ee440a4acd888210f4566505f8c1a0c5282ec0f30221416e04380baa0b31cbc08850578cc614ba82ac1af03a51dfe383877f0a89414e244848f147d41463d5882ca09f09240e5504d85020374157504b8d5218f419385890c5141263548e2aa08f39ec3595045887a115a06dc0db0519410e07080b2a0831c84396503f81b202ca81ec5cb1d0940ee320833b0d8215fc193503983e21c2a80ad0150d7240ca81bc62d0d6140d61998f798c6a3de280ac34d202a405a819c34d06453fce2ce8ff2a0631c4c392502f80e60ad2816c34920570874748502986d611321fbc3d307ed1efe38587be93b3172c4ec50278c8e1b3a3dfc7bf093940962db833d0d813c3632c8f0ca047193c367502183be0bb280fc5a10d654076305856d09653dde1808f76a03720c441286d10d9e159480cc6010d59405e32f834d0dc540562c28e90a02716dc3604f0d8c7a3c32808c0730219392e2e58e4aa01f040c17782ce8743176433083a10a554036367856f0c1a0c6a805c5cb0da1402675c89fca00f))) (q (q (ReplayFast.packedGroup 6 0x40e28ddc6b90de146e60f782f0a36f050408651b5884a0e8a71fc0771c7d46ce0f281af037d46ae8208106800b1e4c38580050731469e21b84330b561032049c09304f203228d2c3bb084a3e92720c0eb1c81468e01d83b50e1541de1e19076986f021c05c480f901e30dc0b48c3ca337468c0ba8169162d1c8e12d826101c602b219bc33f066e466c1808722a34311845bd519b8b6e186419f86c1066e1bac84b919b23421a2c30c82cd038a45128d0c61f0c32463a8cdc4f709f2186434482cd038a38228c7c3010d2942de0488e929e3730040b48b909c130f2c2ae4bb196aa04b45d24ad58a762b525b9c12b02092d860908b4381de04420c1c61f0312060c1764a9f8f9a1f1a3c3c533153d1c4e5d88f1b178513c600781ba884717e42ac4361826204a45b04337867e089c35584231c121e1c1b08713168646945b991a1025e13c48c78be101ae0cdc3a68741034d2e1e85b81a696e716dc19f84fb09ee18643638389044e45f45c39097234e05a46008bf923362dca8d3cb9117162da48cdc3b7008e466c2f18fdca34b2d0c19f8619084646925a1c7131c12108c2db833f0b12097c5a191a723472e240b38b22968716dc19f858904c2097c10091a30e270cfc2c485b70e262d0c130820104bd2d0e2db833f0e2601d430c86c70ef71014839471388461c4c03280210c320cfc8ce47138c320cfc211871300e61dea389c5b7067e108c8d483610b1246c403f91ab023e16dc19f8423235213ec27b861906c20e243c38e090b1246c43608227059e03dc0a08e930102024438991af235a30045fc8b2317f62d0c1dc81f70076034c33580451cd546b60ba8b2f164a2ca458883b903ee46b28d7cbeb02ea2c82389c713235e30028d8c041007a09821b0c4230c320cfc03d83610ef741f416747138d560cdc3bd8713231e2cbc069809ea35f17f44b451ad807619ac02280cf1cd546ae30c91a4a353162430c825f199a0b3a1b0ce090b6e186419f86c70b120d848be91a904be01dc8ca807b231945d6385866b22e946a619f8e0906c2108c30c91a71712059c8d28b22a34f18640ba8169162e469612482cc970f2fac0b48b8686c301f41b091a3867e1e1c7048423044e1aac8c78b91180213dc27e8619059a0cdc827877b165e1c4c3bcc0d3010a027a1b0c589067e0eb43c38e09084616dc30c86c1044e1aac12d81b9234204bc1b0896918022f8419b87790ece394a1b0c6ab0dce0d84278d18f18010d862c4832709e213dc27c8619231e0d845c851a1a31e2fd23c3c5b70c320cfc284c6c1089f13dc27c85f70ab10d8619b89391266247c49a893d0ef2192431786a1061a0c3c7578787105e20b47c787e10f5618542ce85090cda113c1b0837aa337466c0f98bd902d22e128cdc12f234205a45ec919b17f146860978b851716466e01d91629c13186419f8e092336467c21182cea33f0504257519d821a0b3a850c07b2141466e1e48e08a333456c1744e0989ee13ec70483c30711462e167918585d2425e09a90969c13108c19f8e09230a46645d2918b1741466630c80e7035604f4167518b89ee13f430c803b076a0b3416781c50082413c8c5919181ce04f40d5518b89f213dc2ac8b9d173e2eac58c813303ee19ac4b4816f16fe03dc0868065026a3a4c5b58091008e2ce40668e6aa313062c14851859c1216dc30c833f0bfa1b028bac76905ed391e30c82cc9c13108c2db8619067e1b04363858904be38247238b9d174a2e848c284f70bee45d28c2cb9d174a13dc27c855922eb2eac335840522ea286c1bc8a729c8f04f407081aa9c130cfc21187238c320b3a211c5b70c320cfc36084f91c8e16dc2c4833f0c321b1c8c584f709f213f48c491910e463824211904f230a037c0449195880a02b2391c5b70b120cfc30c86c70d82462c3918b9f232246242c08b990bfa1014072825b173641cc05682c316fe02245aa8b39051605b4135891a8e4746442db8619067e1b042c486c7231646248ca8722976307c40f58bb0a32f00ec01c8bba9df306bc77c51958b1217f420280e504b641cc161918f22fb45f40b9816916a545f65ad816517111c8e8c885b70b120cfc30c86c70d82462c8c482270d5630042fe840501ca096c83982c317222d940b680f102521c8c8be5193827e41f28c8c5b70c320cfc3608589231646242fe825ea0ff1c8483f518f89ee24cc49c84f90a6a24d28c5c1430356039c070825ea31316dc30c833f0d82187c2c4918904b6098410380e3056a462c09f86f5021a0d5c07b80f505da09f40cf518d804e0432560cac1158d462e30c82d2a31316dc30c833f0d821b1c0dc82c32312101421884cb09b61bd28c4c2ef09ee13e48c4917f12d224e44998935126e18bc2c986490aa63e228bfd17f164605c45ad517f82e645fa8c4cb9f17562d5458c817712d1461e0d19162a30b160427c84fd03c20b547fd518389ca1bd28c0c089019145fe0ba8b12978f2f1c5f081e717a52f1e0fa81eb178d45f68be8c00a2a30efc8a8517d82e60cda5afcba102ca2e2a5a8cb5f08c22d428bdc969185145e65e98be104d62d2a0d4c0d7035129be29d8a6ea1c7164c8714ad982fe05ec1744a938a662a02548cad90a662b72547ca93152214d4547449b82261eec24d51778a6629ea8bac4f709f228fc51c8535147525be29d853d12c5) (ReplayFast.packedGroup 6 0x4ad63218fea9fff18f47ff52b386aa4082958c10308ad4abe1aa8e7c8707190c1c152ad88a23662955c4430c5139763188e5ca5533a6c3b784b90aea0c5a938c63124e11a061bc8680a54f022c0b152a583be0b9a22cd0b306e2116292ed08f24ba382a8accebf1c724562951c3710206116a22cc6310a260b44298810308b139763258e5ca54318c417782bd0ce242cc40683710f52114a831d22502c51166831845885b30b64002529f8b2614f42f247dd8fba179294ec16b08b54a6e0e682ef05cd4a6629885288a5b175c32d852ca52f07341779260a52b122c22b41b7842a06da1c2d0b3070a144a949cfd10a520e161e383849fe3190c7f852918c221c0a947c07900e60aba946cd01190205c46c7528b8b4a1c0a944c207055d4a1e0bb8d8ea50b085c19c83269f7f0ce47df5283887e0f5425c52818b8217a22d8c6430b6133e667c8d4502d631ca815c3512055361e21f92809a97352c6c3816718f14a061e984b8a4ff0234056433d867a3b0293ec0e3016548ce9198326a4f7170c2f34e218caa14b22d8c5b11c5a38842895279838600ca939d2731af149de1a78e16a4eb34bc0b78c5aa4e731c40b38d40a4e3192c2458670a4df35f467c81651a8933f667e8d4b02d631e2936c1fd03c149ae73b84b8a4d303949175267a12e0b42810c66320412c1629d8b04a4cb097c8ef8ffaa0c7418c336526381d60ada1b6c36d08993a9675281e0a4c319242de853b0a421f7c3374e158a26385428c4e21838638827ccce8f08823e64415525f811602c28ced19d01ee0b4c83382cea33b43840e580790406467292ec20b0782158a873c1df0cc6423c173853105de19ba144c5db0512439c296525b8a62179a92cc59b0c6614120dbc1c1036d418683087f4a4af16a43f786170d81436e80b858521b5495610985ad0b1d494e1e083a2a1f343e42f34ad58a7a2b528e9c12323a5432e2aa90ca8aa318ec2a84feb8d523faa001c3b100051276096849c9f2b0ebc7ca51e9824a47a28d4c57b235142fe09590be9eb71aa47ad4ffd8c863ff2923c3b9248d3f1e31a8fc6a4a3048c8dc52079d46481a842c3b1210948b6323922c88cf122c23350f38b9243ca886c4bb22193b5631b8ed49dff013c77f51c38256470a8e4c3b723913fe627b8ff8a107049c841514b8b5a452a38bc0cd0e2d42be1d890aea17307ac85c523583de06ea84cc20b21313e263248f888493038c1244011840a00428e3c33b24691a062c986808ef3059c3bc518186024192629c5c718a5413e100904e902f193440b480982422022401c64d100509ee0fd827a8fdf17443f747e5840e1f928b8c0d1054645c43ae40dd8112471a049c0dd01250b2602282c881b303648c04fd18c863f427d2c3bb1f49397e0208e5ea1b70d3470f4ffd83923f4420490da8a9f0a9c7fe43838a9e0e0a927c14b096d401619f9004a23f174488f524d898e0a0a8fad1f50a55492e32f86e2a49310d474247c9840e1f22911c387005602ba124c20104920ada002c13f0009487e1c292230711481607280b2858b10641d44011878e4812002c2c520fd000e025846100220014001921e9fcf3f9c0e541bd83d614040d781bca48f07dc922c1330e11490e086802723b20714722524181c648ba3bdc0e50ef548660a09219021948fe0748f4ea47b39841594e4181be032204bc2091c81025604b80950b1d48ee20f923981be10ca91bc5d307b616ac2c74eff826e3bfa82cc3bd07490a3e82d80f320b10a1e1478585050d23762d788dca46b387c32092338afe1b1a419c8330da148c641187e10a1548be0458e449f2319442458f90a45b18b47d4522b84320262914c18109891ede1cb85350f6d2d0e0778b42a103048484052278e3230da912c0ff0c5132c603c8cb0a44716c428952218486163a90fc731022548760d781cea43742240565219804200640a083c900fd485e1df807ea42b04f4909c0e9035546d61de91b48f7b10048fa449d820e1ef424e5211897e132a907c3b70e1146560729194a41b424438c905a84c71c2c392810884b309642bf8262a37b46f4399520ba1620e7283cc02f20f1431609090c4a10b11441af908522ce0dfa39ac39d0f0a1cd40895209828a1082903c02d21ca0782902c50f0abd480e0138e44a40312fc26651ff82d647ba8fec3c7071147ee1e083a689a312fc26851f986020aca8fbc0e11c8947d61b183bb070947ce2018432a3e30f1425351ef810a02828f6c20b00fd47ae09281f723d304448f3c2f923571dac3994b43824246ac5a151e58106033405d51e38a9a47862d385fe9e7f1ba479f51df8112036405651dd85b218a2256c3c90959476e07b91b6a123012c84851d98032008403f51d7802e007c03f5093a126043283fce6302191c9e785907e82171c9c08551d580e601dc25751d3808e3b321b2c365070d3e56025835f1f2939361e58e4ca3a3082c2af50b5858a18a2047c12921690236046808f0b1d473e1e4813b239b11cc2535079878e41e28e5c271017147261af851d0735471e06c8e44884300f4070807e882f105c210858e8f630f2421c44678c9610f4318867110161ec4233508d8c5a1aba141c33f211909e613c82830b1d471607283fd011e02ba8e1c0f1020947060f482f0a37f1c1c8dec76b05e1074e3aa81d2a07300e409380470772)) (q (ReplayFast.packedGroup 6 0x3a12061c6650b5e191c36486410cce030c53386f51c86047473e8f9105de0af45328513204214c44d8834520c1030e4988665201e261419686a31ff211142d7814b114a19042588e7d1d6607346a782bd0a260e142988547018629944d88817068a4aa43f34d4f8d46199427b80051262403c4c2832d1ff216bc45488a50d92190476782d30996070c0618f591d4a26c42e78345012a353a3abc6651262298c53683590ead403e27b86a3067e4b923abc5af029610fc34f87ef09c2299c51292830b820f543e387c50f961e5c7708757130a0cfc9514757865a083c2cc929082bf4a840af900f0eae291c2df86470a7a44cc72e47578eae29b2807c4d914a9116627c85591851112672f82ea888710f4966415f88ca057c52a8a6305060cfc26390de82bf110c52a92a10bc6119433388a51152298c4f7863f0b5e44b419d815f0de9110e5318985041e24c419684650b5e18fc27b8a552542178c3338443148e0acc21e848b0c9611243ab86f525e21164509475789be2952224c4650b5e18fc27b893114aa4a842f1866711ba390c26386f5201e284c9838757089238640dc8384a5434a84960933514a9356e2da8d5aa66f02741bc859f266d4cd699a8a66a66f1e741fc533589b2291c99a84dd14494cd6245843d0b923d8c3db882d14ca4c9e2e7866326314b06533932714d94a8652a8a632582299a22cc09d191a4a8492f904308b235946cd82c702ca3432960c4f708ca18fc9938a6d0886291c245843d0b5218c426e8a251ec620b43cb87ab25814c9e232931b8dce4bb2807c7ab0f2e11943188443148e10f4245900ea5f310d425a52bd8c2a1f1425952978b9617144d892cf14c93e46174929705d91ee632f846506b21fbc27384e5148e3e4421e848b0c96382c847838f0f7143762a385fe9ed70f5495e4e7f8cbe3cb2232c46514d517ae787811488cb4c6c31892f9264e0d0c232834914da26c432385cb1d0a20ac37f8f6b14260f7c49890351f821ab4358898514c6165419582171cfe14a486e85eb14cd4cb62c2825ea64f4be499384651f7e24c44c28fc50b460ccc4d885cb245911964f7932d264e18c4232931d12611196245843d0c8e18c441087970f6a1eac9388e5d03ee115c09582f10ec61cac5b08464a667169c716532da65a291a998c5ad04b94cbe2d1922c87030e041b7532d89b24be2995c5c90d954ca629a8816a64f4c6c53653238b5a097a291c5c50a4540f61a2903c802300441b752f9a636295497c8a6ca6374c6c5355321a4ee44dc0f0531b8cbe4c6c1a6932309b6201c45284d7148e4c845128e0d087a122c2e88931264e299498c8821206a4adc4c253278cbe1a942e387b71ff2298a992d3190f894c8e991931b069a197c3188a55148e10fc718848b0c961ecc406900388ca400c3385323a636138495b863114aa28944c285a31ea94c6e26f931a838f190c0e382d0a643199c7c8931f8dee3b9a98ec3310d614c6e31889ef14d62954498814b06623d9c7fa53198c96122c21e87b50f56118c7d68e5c8f7314c43dc8462a62f0cbc7bc53159ce23fd23dcc7b91cb93e463188a67148e29947c88a24a627164c38152938c3213dc72f82cca1bf4a4c7be8ff1005e437a807c457201e49c2988cdf51bf619ac6ef530fa4be324293ccc8b0d723232819c5a90dce1afa0b0d2d524f1057e0b090330cbe057a986d0970909110e35384430cca4c22985c041007e0b4a984c6410c514c1e32090eaa60b132c14151f58b9e47d2767c6c31d9e1b1a981c2190b1d071e0e381c303c147d62a391f51c594c0606382869edb19047b652ff9d3e38421fbc37907ed4bf66878e0708a2380a7f2c0e121453f160ae902c9ab7131c3634cf38c2a3a6c7f24cf19f8a20024dec1f903c125862e589bc92b725847e0895a8fbf1a9c2ea847c870733cc35c8cf085531ae46ad41d98a6a3e243ef8816818717540ec82ff0cca201c1c18ff91caa3d6415480c2937b17244de52fb9bea37b42288d02a5f3191c7d752558baa495297bc3c5095d3b1e35285df1d8d4bd66cf8d0f02e23242979cebf1e753d567aa8f3aa5e319047b452ef86b2492a976c65f06b23cb2975c31f0b1d400e0879002871b0f0c1c652e98dba067a77dc65f0c820cec1a68efb05de462a77dc64106763bea969c33b25a54b9e166800505a54b967f880051ef9418e04a9062989b05dc6264efb869a40cc7df913702923bec8ce52e38816097a77dcefb0f8a3fd2970d1d51e9d4b7e7b78ff4a5bb043c23252db86a6471a88cd1191e75497692e92a4a5b3175c29552d78f9a1f5296ac0430082146293cd27907094b4e1a88e169c6b38d47084efb8c621e5c3d586750ce214c43058efb1c593b5621f8ed4a5a30bbc9385295887a4a5208dc11b088e0402967c547211d4b3624592c19cba4b0422952cb8cca3c1a951c1c921664a8c7f84eb58c3e0d2c75a8159100e0554749529d8cca3d6a1fbc81b1d7e361c21f88210f2e208c3ce929d07ed4a469488318a593121c8c752c78ae6184418a52c58a62463a961c10f039a0bb2144d09721a9076e0ed8288a31f196431e918ea1af186c86b511382d631920afc15f0982444a960c53106e238b295fc6550a554af62e68702a577059422b452f80a2014c29741cf839e1d4c39852b98362078295bc34d1f7d116e01b803b08b5) (ReplayFast.packedGroup 6 0x206c75f8a5d02963a529b2d37109ba4d649ae8ad71f82206c7078f6326c94dc626c9372a6b74dc49ad935d26b22b5c7e0881b1c1e18f49ba8ed914f54dd69a8935d26b22b5c7e0881b1c1e3afc31e89b50b961b2c3278a4f09c613645168f3b14b94dce31e8a4ea6d7193c4a95359a6d64d629b6c59b219941162449044a5870d14368505f8da21b3c2b7905e88d34b0c234536b89be4db49b553718c7a27da9b6d3710c7a4d7456b859b0c564db29b8c4e726c94dbe2708a2ca6db3d5451f4f7b9ef63cea708c21706720c82229c43d0912114a2cec3d30b3a0de4708536b8c7a29729a0d34110554da631e89389ce7164c1bc83d31c2339cc70853678c9e3eba9b2c63d14594d8e2df86d0a6c314cc629535fa19a2074717535d8c7a1904543535b8c7a28fa98ad31521994d6631e8a88a6af3a8479086aea6ab139c5165249887e166c88d4ad78c7a190c539864314724924061849315ae191c31593539f6a13aa9a8c34924ee0b0616092a4a5833d8c98c882ca493030c9a89353249139c62ca90cc9b0f361c7388f96a54b185c952476d8b9608441a283310eda4b029a9c64309be295a9a8cad7269f38c43e88f24a493190c53b500388e60aca570c76905e12b6e31586170f6a1eac8014801a492200256bc6410c8629d256acad715c214d456d4a9195aa2a429a6ca3d147214f451f4ee58c763b927cfc3d11f3d3b962e886531dc94d2e71b815e877f0efc1d351e38cae1a52772c5a70a9a478c6e085111dca1a429a4c0e7056d47b61e591eca68f196434a53458b2a13ac40e86aca6871ba497653418dfe3f0299fc6470d954cf630286aca67700a401681629df3079477c50a58e5e1d448525339810602e2920c24d24814cd631c86bea63b375c67d84511ba14c266cb8d9b08a233ba983c0e3056d353e245880d102a3a6c3d487011fea353c0b284eca60702c492f8223064d3e8e2478fa29f9308747e452e588823b72971d23714614b6692c8f211f814b363b0829c993b052c64e470387a61c0a22cc4f708b14b0631a931ca5531a8c984528782e24a1a6a4c64f1a913fce31b8ff28a4719342914eb58b123ad2750c6371d41495e3739256a1330f3484c51ad825e46b27c7c62f1f1d4a8e2d585fea5430f24219529f8af21b0230ac65b25b115ce3e287cb0c2a3b842b983189ee319047b852979d361fda221c7970f56110a94ac5af25a91e6e3cd84eaa52301cc21947ff8a7a403c3ff9264a21f16f429d910ea5171f4427552658b82179292ec5a90baa1a8c19b8283054e084c19f92e29ee70dc42988f72a21f443c755518994ee14f4542506f81de41ba8b3c211062944ce2cb9280a213170494f4abd9596123c55e438786c60e1a871c18d231143862cb85e8a1bf16fc2f2447d8d4e13e42ed847ca1bb151c2008e2c87c7174c1f1449b824e126a830c6a10b96084438146c38c821b0a807c62f2211401610992649ff316dc8024fef9276052c52f4fc3891e13aa6c1cd831c653eb62b684b89f2314ec6294d8382ce13ba6a4c5c91d0931de2e58f90849731dc6c181671a9108ee11d824b0b1d3e6e0b78c669f2317244e144438c62110a77dc5b5098e1b12765c217055d05862d3864302c119861988930846b083414a8234881307247e8840904b114ae2e786610a8e14aa369c5cf0da538662e793189a9f18c494a4cf38b2a1ab2454c2d301ee4382453c04f009a067a3fac3d10bca3eb420847e78b5218fc8fa47b99cf63d8a0edc21b03b50c6e3ba831a8eaf3f0c40646d38b4e4372339c3cb0865146619d8e1f0afe44b2232c6a1041e0f4494544479f3620020afc6470f85030e06189ef0696111c523848b018627bc0af84650676385c70f8323136215fc0a48efb14da172c231c801086a3a3a223c0c313de119445488a50cca0e16320833b1fdd0dce2df8e8e862702540b141d98d3e1b2c4168cf31055030e061815f1262291c0a5864b03b20d0c1ac8cf114d907660618a470c96122c0af89310296229c4518667056610fc34f84650c620764279838514da20043e387c50f2e1ed43d5861508ae114c76582bb0572040c1b9810f088e0cac19f86d30f06261418989b116c2167c810872d14ca1be42e283d90e05111e32092d1059d0e160af84650c8210fc318865f0fde299c2c9853d1fea1f1c3e287e10f2e1eac28284570ce606e4154c10305de0b420ecc9310296291c320843f0962298c2d781d914da20043e387c50eb21e5c3da845708a63b2c2318371075e0d7c28c8fd103722614196820f1c322d848b3837c83b313dc498864106161a8c32f87ef260e403c5338985065a07646b18d530d7240044d882b1052a350a0ecd225089a00ac0b140c382be030c1a181d914da191c498814b087e0d544d885cb25f23a120ecc3590187057c06184ff0cca11943188667070a29b40ec8a6721c60d144d8811d24ba3e4453241d98b5229b4498814b1152229427f86650c8212c43518667023a39f475982ef05fe07340ec8a6509f2173c81081dd261241fc4d884471eb20d1404a8757055235623abc6410d463b3c26582d31d324c0c72f438582be24c40a584f30cca1a7c23287ef09c2299c5128593250617041ea87c70e0608443dc89b0818718c4232815f0eae191c332843f1262298c0a5900f130a0cb40618343255220ac3fa8a67252e)))) (q (q (q (ReplayFast.packedGroup 6 0x2182422c4d9108221147cb8f2109ca3ccc3798e9c90833e5c08e834b1e4240842728eb31096214c42b864d09ca215c7d788409d673a747cb834b09ca047486a86f09d3b3e5c75984d9030201b401e84cd1d3a32427cbcf211ecb0cec93b4f218696139477c800726163efc19d832b10b621ac45f88c71186172c9974ef986963b7e08e90d49d6701ac1a58e7d023a40b4851806b002e138c7594edb8c8e18c49b487b722553ace064819e9d3b367c0b881671a1e41f46b44e8980d201942534e7987a243ca737c5c9267d39b62a592be912b18e488542338466027a448c891112a01fa70cc0ad016616b40464d3380a6485a63ec5b70d8d2c3e1968fca9613001c19f82ce95f340b40c8902095b70cbc10783451543172c550418f85ce063c1754ad782e231f240bce97102d2b261de83a68b8f19442e34aa589e64c4a1fcc0e51c990fc61fc856707e1157e27c84f70abd2a866998aa10c0e41a2550ce850c0234ca3bac20503951a061108e908c833aa4158463d9c1e3afc2208fad1d1d171e2e38e7886df0fa41b7462b86724a147f891931ef9185e04580328c2b1a9c955460d8c26182c1a287751cd9122e0038041007e0b4211bd2e7000f001c340860d0c7a2b5c55280c2800f001c273863d0c1a1a042458ad70c8218ac30a8a7d046e28ba30ac6410d022a84306863d0c2e38643e28615155f3cec51746158c82185452f4aa18c2a18f4340864b0c1a122c0038ad70c8218ac30b84e715922a8455785d726492b262c987ff145d2abe55c8f3b15f12a962458fa126d92a86584823715712a3629e853514f11fe60248ef88d0318f430680c30d02001c3fc84df14891fe627280068d0318340038ad70c8218ac340924909ca2942340c60d0c7a4d3c003864109ce13945574643865e1fe476f8f42846f192c1cb85c7046d1836306861589be001a306c007146a4d6456b8fc110363afc2a7c4e709ca28849728a32862b192c7374007800e0c54521451f8b5a153a0d9c1b30449140e1169162862b0c5431e93690c2a2b5c2cd90cd0a3e208c3f0862b10421e5c3d58e5d0cea4964336860b08ae06e4177810305960cac2818427000e294c26c86428a072b5c2cd851f000e18f431593570a062a84846864910421eac9b4866c862b1a040038a53023a18f49b4851f000e18ac30b8a8d10421eac33a82ef05d20c541aa89b8862b2a34410811d000e185c174834b13f6084428f811d0c2e0ba41a1863d0c2a4da4003862b0f5619b43068a8d103638e418a8a95866224f2546ca8d0c291a0656b86410c7a001c28f8e5d101a1bfc3408593219a2a2a546cfc115ad1a067e08b0e8c87290c5308f551461147e3218ad70c2a14c40038681148629847e0851f1036294c75f83a11e7628c2387cdd10a023692340cad70c7a14d40038a7e8c87136456b86150b36001c31e864301864da4898464395a62b242478fa11f81185632080071515147e003863d15ae190c30b8fc110421eac72e8e192311140e3208a1d000e287c506851f0962140a2b7c38f0c29147e26f8a108a072b5c31e86170bae3f04410881b26323afc27384e5151a3cec54a449790fe21ac3b6883a88cf0cac7a1430b89160de47cb87af1f8d0b06830882e846f14d428f401380260bc20ddc6811e423e5a003c63d08ce2b5c32380070b924ca2003c46715ae3f0431e864708ce206c70786cb0b9615bc36788250e0220843d588230eb21f8456d82c107da2b5c31581bb08be001c55284dd2249001e0038fde83772b6c18540078026001c24c84ea802714fc0f79258800f166c17887630eca1dac38787470eee0d1c744866d24b2140c24b803906f6001c009870703760cbc27780d701a608da744c66b09d52b6e31e84670c8e18ac061936926a51ede75f8fb088cf190431e82c114821edc5288ad709164d6c541846714be191c21a8427145d119e32084668f6f13643208a5f148218f432384e3145e10d679d843526550b0631e8ad70c820b0450e8a410f6e297c9b48ed48f6f1904160846794822b5c31e861709ba28bc2e484d914a2122c21e87b726b629f454185cf25810b06160863d15ae166c233815d15b648b419584a895b717242e5937288cf18ac56b863d1d124d043238e9d06aa119c7cb882110361eac56d8e0f21ce1b2c52585c909c628a2233c355142e4a940ef90211c160bbc759810f071e119c5074e9d9d123a744d389e50eda249a74ec63d0582191c7cb881b1c1e1b2c2e485cb26e13a261608ad70c5627a474493651db53a2631e86470c560d5494d8a3b21ce077c4058eb309ba383c5198f6314410b0631e82c1141a28d474e8f65061728842718a3285830b0431e8ad70b36191c31593411f5e284452c89ed1f2e3fb44108343068a1eac87389ae858318f43238ad706160b049a08faf142229647cb93511036172c86942c18c7a191c5068a3506963a2494d82c10d96172c4d553739f8a4dc626e89a8a24b2b2c8928abea6d3124c0615341a6823b6294dced9253620b24cec5c90b9626729a8c9ed26a226ba994d3410d954a6e3d587e90c7a2b5c30b932925363e2256dc63d091610f456d4edb8b363b6c4d55365866224aa4e5c5bf0b96272a160ce17058228ea9aec5cb21a14d6e323815f20a2403a9acc64114813a5684789d28c7b4d949ae8ad726b24da49ad863d1f82) (ReplayFast.packedGroup 6 0xf342af446783f63a8a1a4cfcb05c3065c846413783ae13e427e81371f963ec40fd81e1054e0b841a0817b20590b860cb8e46826f3ec430f82e105d204dc8a181ab00ee01d423342e185c232c48a2429f83de07cc5d941978082075c30f84f709fa0a7c10081cb054e3a8c0cb82e6853f0d2414f81b91e0a046c0eb858909ee13f429b877523520c9c27b8a77151627ec92c878b10422a547a145378b0215ec37885fe86930b1c1a444679e0a3ec417080da8693046c27b861914ee1a6c545429f83ae0ddc1a4829e86ef187c30c86950bee1a4a14fc1d702360a7c3338f050c3e18642338bf50d2204bc2fe8be1119223140f980d706ed119e0dc84f709fa17ec3ba8a77151649643c5882108ce0f2430c82cf028242da179c1f301ae0a9214fc66700823c142f184f709fa2eac5ce85fb0aae1dd45cd822703e60a7c58682651d4641aa08dc1d70c3e18642988a8b20c2412433386950d223f1c2fe853702360bca1a4c04107923c1430f80e9028a01fc0fc8ec285e70f240eb85e30c3e13dc27c8a7f0a720bcc72f834885e701047828227038a2c348a2429f973a2e6c1798e67053d2c361e4813b1dfe01fc5ce8b9b01963f5c179434985ce0bac23a8185229d046e0dc861f0a62186434a83c903ae1a442fe86330b36199c86982cf06563d0c41187e10eb2142c01d83b70c320b3c19581b90c3e13dc27c8a7f14da14e45868e5f1322046c173809b0472083c10689fb069226e2586c8c903ae178c113893d034a068c78c916317ad046e0208f050c3e13dc27e81cb1cbe01e417382eb1fbe2c3408d84a6a1a70f24782861f09ee05041638ef9216f01042c4857b04be0714072807ea0eb09741a045378a6e187c29890610c32412491f86948a6f075c30f86190a62418482486910bfa3f1c34a866709f242ac8cb90751e3607dc09790b701ae29fc4648536a16f2ecc2808bda88eb13e427d8475074d065e27c84fd04f63f2c782861f09ee18647d6904f059e03d40cb818f1ead423630c9266a0c30c04824c4f714ee13e47f8ca7f0a6a2a227f6cccf01d60c0a7e5c61f09f213f4174827b20d53c6e8b58b969d3b187c2c4857b04ba148415382ab05d63f2c08c8b0d832e3d5a290c5890af6097415382ab1d450a4e328852085170cac0b98f1b23b62d920ebc1d705de2a1427b84f909fa2c3418082fd0ab24124544833703962f0c19b899109f229fc32484f714ee18bc2de8593161a16042c4926121f207341498295045a26e459780dd05152c1635c8bdc83af187c27b84f90c32075c2ac8cc9160a1a4c74e83cd239a0baa779cbc517ca08b45984b05960a13dc0eb84fd0c321bcc19b86b90eea0b32583c4f709f201dc03a855c960b075c27b84fd0de60cdc3ba84f9199214c45428a7714fe164c2de8b050fba290c19b84f714ee15ec30c85871d42287c168840d021a03949014b0589ee075c27d91fc83af2a1430f861903ae1a447f841d7950a3bcc582861903ae1ae416641d789f22a140eb8fc7160e30827e3c4f714ed075e542866703ae2c3627b84f914ee14cc53f41d79fda2a145868b4b1f8e2eac0eb8be120c241a64dc8295132141862c0858906aa0a320ebc61f0562039c15b835503ae0b9a7e3c04517ea3bcc5e181ef0072033c097837789ee0ddc53b4b0d97ea3bcc5e181ef00723fb427b8b0d17c23f1c5d5812f01ae29dc4648377948639ac1d6837722a6303a7e3c61f031244ea586cfc705612c1e29e853316192c1627b84f920c21bbc6148bc522de30442808b05160d3fb630f8619066e3fb419b90491509418630f86191fd941263778ff189ee13e453b8a7f0a6611627f6c6f30d213f7e30f818e9f97187c27c84fd03c2063a7e3c61f050209f41734ef38c323bcc167909720d607e48a24fad89ee13f41238f978402072a779c61f0c323bcc34882c7150a13dc27e8f9703960cdc7d64fb18c3e3b0a7d6c4f70c3229dc5448a8b0a7a1a6a7cbc1f922d93bce30f84f71de61bbc19b8ef99cbe3c22779c61f09ee13f430c86950de60cdc0e58e5f05d601e403e91cc9d870b9c0c282ea8a6f14dc7354bbd977a305c2808c089d6703ec85b40db8b02162406d8ea29d3b187c27b84f90c3215640ff86931b0f0f342ae4d6d879210da358c6b114d1331e1e5855e95a715fc2c285fe91eb034c0948171034d1ac60618ad2894b3adc2528eb5198e0d2c33288070d6207747ac800720912106252834b0cca201c1c246b1998e0d2c73e81fd26420cec2728e9d1ada23d41a58cc71cfa07f4420814926420c7c19584a51d6a0bbc0e684d90d52298453f8a8b24c21ac4542881b1d7e290c6c3928325c6287a74ecef9150e35b447a8cc7069639f40fe932106563be426c8a5d147e2a2435884e710364bcc5164d6d9df235b474e8635147d3a765438d6d8c6218b452048f591ea35b43268ef909b228fc5438faf14b935b647a864d0696331c73e81fd26420cac1778d6d0ce23b6441586ff26d21ac45204d6d91ea440c4054d6b879212ba47cc3c91de523d653e834b198e39f40fe884102924c8419584d914b23b0c35845239db23a5c29148619ad635f41168c6490af35b4633822d1b01212e0618a68908b26bc14a8982908340b434081e0899313246ed44a58696136479084e5108223e408e902111e219342e28f9711ea49dc1958845094a)) (q (ReplayFast.packedGroup 6 0x9b459280dd1689108e0488c110dba199c30f8fb10fde44944b440918122304205ac4f709f22bea048c0910cce1bd40488667016a303470e8767182213dc27e83370eea2eec33384f908461ae45ed8bf90456244270ecc0d1d66387207ac0f51d25387604886670ecf1bc460840b5981a0244333809f16ba02d4281c3c9233d02d66078091013e2d746058bbf0cd630445f6907705862eec8cb81f1016a178c2678337211a2e8409885fd240a2f6c2818b24812330446068091074a1bac26643a58de2036e6068337013e2d7435c8bf9127241245d0818120ce2e2c0b78b24816b00fc27c84fb085a109c20284e9074a39ac8b0804f01ea06447ab409181221bd460840918122046c27b84f9126a24cc49b85c51db2164c2998e8a812343e404f8b5d0ece44ac05a8b450122036c7d84091809a027c5ae8091171638740c58ba0a257187c30c86950d223ec4892cc0d013e2d748ed86b917162fe4846816917413ec62668c0c816b02d460840db8af6186415f86c0816b027c5ae80b5057e2fe43798181066e2e847d88175164902d604f8b5d027e02d401f85891716052c70e8ba10356063403b807500c6039c60380db1d220a1c5ed826d133538760b48c0d1c3a2fe23b3c76718211d4e3a987689cd7187c31384e9033212123b3c6870d12302c5f6813319922c1c89f809f16ba00fc27b84f90796393c04b8767086e15746048bdb083e081402583b1168a465c0688e6aa1f33034266892f181a3ace8248ba1013e2d7419b9067164a06045c5816f1d65423604f921516b9412619b809f16ba42345928fb120922e2a873c405240942360ba8eb2a0cf03847228027217541260b48eb3a1ce2fe2704d18d1c892d7e90a8ba095b301e483e4ac9809a0242393c4f909f62b220bed09716e9027e393809f16be05f45d0409f813e2c940708756813f027c393816b171605c45d0861f15b1185e27e84fb007a185a13ec1fb04fa3a8a393c727171603c404f8bed0ece42fa393c72717422f3607487568e4f1c9c067908c8ecf13dc27c81e303ee07cc6078bdb0bf63822393c09f17da04ac0d3809f17da040c3938bbb20c22f6c0f987430ece4122393c7430ece11d609591b8813f303404f8bdb216e2e8406b906702523acc23a877b164a2f3439350e78d723042869c1f5212142de07490a2813f03ac04f906721462e82833ceb302fb05c4592877b1819027e759810309ee13f430c809f164a413c92082d2813f3acc04f80d3019a2e840be8b44813f3acc23a8f0b20ce027c041908d83262d12834c68b1821419e11390669d6711d45c58eb3164a05ac0788721020a04b40908c0b239e2dd2833c20701d60adc2fe8c109d672e2c07884750e423f945d08b5f025204125e6c4f709fa089c1169067177511d639690d3179a42dc23a8129030e2e8223ac2d7180e1d3c01b84f709fa41a487c8c0f08ea423489281af1776010410181cb057a3efc5fc8eb3168a034406690e69d67013c27c84fb1d662e2c18689f30a3a3024212847f075544968638199168943e61058301198d439e592904f17b541a60f381eb17b641a460750b78e5a42da869c2db216f2d845ba508d809207ac38250778092011c5e682db16e941a627b84f918221a242114475875a2efc1d984751811418630c8fad059d412609582f09fe3094406e4fed819e035c59f4fdf83fe331a549c53515253bd6748834085170a2c02885810b120d3c77a828a812300fc27e84fb012203dc0194fc78e7e069a5f5cb6f16f614745bb4b5997d62e740b991af199a2d627d8cccd00c648ba7cbd06915093ce679c8ba29f1b050c7344f39973214745d54c19983230a278dc59b0c6648c47e04bbf876e0ee460544d589f213ec1d384d507492d5e5df845116ad3b0e5928b2908a22c4a60ccbd50a3a3062145c28b20593a762bd8589236201fc15690b704b5391e1039262961b05d45974a95985230442808bc491973c6c5d5428b82aa056474941d793f62a54545411b8236075c30f85810af60a2c37588cb118e2c342ff8fed1dd52c3608d83371322231c46584f709fa0a2c0eb86190dd63d2c0e58555161a391c18180e51de5391e0eb811b05161bac19b84f709fa18647a581cb211a075c08d861905161bac7a59144961b075c14584f702360cdc27e86190dd63d2c0e5861906022c341684b53a3ae3912586d0971f9514e629c8b0582e2059c5a948c98416331a409c4f709fa3e5a3abd0a3228d0dd61168231160a2f621a4cb9b04562e7a145c11b066e13dc27e8a8909f229dc7f8828b06921dd430f8cc7041607fc84682ea869313e453f864909ee29dc317811b066e26442cf81d70b0215ec5f085ff0692121c33688130fc2141411588c886930dd460e428b81d60d2427c84f714ee3fc408d88c7119615ec30c875705161b047d683c90f92467c168428b823624f489a8bab0516232661086b918011d5e1a484f909ee29dc7f88c1d15120dd69b48a4286930824663411b82360c0454584f714ee18cc2cd84f914fe046c1778a890eae3e22170d15716cd065e7c68f88826f2c645cd822d172d046e0cb88c51192231c27b8a77026e0d247238f050236075c2f1861f09f60b84174906b1d6a45141a08e9d03c607fc1138bf517562f84610812f20ee10148b18c0f06ea287a3c5c1ff03c114e679c8b548a6f) (ReplayFast.packedGroup 6 0x15c02d8059019602440c48183174a2e6479c8ba306be11841ce87350f2a003c0e94183868e060c5a64347840e16042c485fd21c60ad20c4c0b5019a02ac30f8b6b03122cda064c61f0c4e03242424329812213dc5ab845126d22d945a8850115d506260c482ec8553032c7a783c9016a035406680ab01962ce45cd841f086e17f45d640c9877a458205ac0ab163202d40c58b10816b02d40558b190196034458f81ab0c32050c83082d0816b02ac58c813d019606aa055c05b0122034c0678bbf01562c44140827d165e2c740648b2706be14741548b1503262c5c07980b506520e74858916886530324593845f08c22ca4186c3c9219d02d605580d305522c5402d80cf16222efc13e8b1d05022cbc0648b270a3a02d4048835f009a032c589830d08c22ca41e480ec861b482c40440b5812213dc27c8041016a23ea154c0ab01a6033c0cc8b10816b140458d40ab89fa2efc27b904f019e024430f84f90c320a040558b4b167614040828b47016a0aa45a4832900a209ec1a382db0d2a2d04186866b156a0e5c08e8aea868f2d245a381a101222cdc8428b35199a067a194c0cf01560aa40828b4701222efc1408b4b09fa13dc8278b3b0a02016c02c80cb0c3e13e430c8b3d0a3a0c341948b030a821a3c3f685fd0e8e391c11381bc8653081c2c085890cce2d342fe8e47056a0cdc14883570ddd0c365a48b4b0c3e13dc27c86190d2a2d043358b028553033c0558105168e02445df8281169613f427b904f1676140401e80cb09f20f248e7830d167a147447e80ec816b033c0558105177e13f427b904f167600f419491cf007a02ac27e8bbf09ee413c0678b3b020a0ca4027840f168e0a045a580cb0c3202d41a38b3d03f60b6c03f8b41026a0aa459a4347812214041a340b5807a02ac27e8bbf09ee413c0678b3b020a0ca42078b4701220a045a58501085202d416d8b3d068f47243c78747236502d606780ab169202445df8281169613f427b904f1676140430f86190d2a2d0405a866b034a259a194c40f019e2d1c0488bbf05022d2c280861f0c4e13dc59b832907922d24242846115c606944a74329819e2cdc048835f177e0a045a5850100b6032c27b84f906522d248b0846107322ba4472878f0a3a1ddc59e837f03f611447e5807f027e2cd2194c0cf01222efc02c80cb061a2cf48e4851d0f2a1d5482a430d80a203b2082c419068d03b63e48fca8193106c1a340ab8326013401e80891d262efc13e828109fa13dc8278055019602ac20f80c904ca0ca40828347023203b404885870c4e13e45b48b6d16de2ddc5f59195035e0d7c85c89f3098a0c343a7434789f213ec82c4105977e0224065841f01920994055804d007a3a4c076827d050213f427b904f00ae01645bd8bd317222f0c07a8b6502ca041438f870d24390c36048803b09ee13e40d785010df2053457b428187962c92055c089019602ac20f80c8815713f45df84f7209e0224026803d1d2609f402c826505021ccc0558755170648745c0428181da015c08840ab977e0a041328089015609f427e84f7209e0164399877d0eaa0d1c1868bb9243a2f2a1a3cbc9243a2eda186c30d068d073e0e78110977f035c7f68bbf011246545ee4c0f8bee10da606c0d3011e40c46044c0b8e0a3c2c604c16723dd301e5dd82db22c92fbe27b84f917de157a5fcc42f160d2fd60fa81ed03e62f0c1618bf497df0ddc2ae4bed8b02162427c84fd03fa078472a82d501d63e9a5edcb8d02ca2d8a5e7cb8d02d22ff207ac04f01e92efe06b80d3163d2eee0258049179d2bee57d8c14974304bc5f7471383c63a8c38942858c3e13e427e81e1050a0ba25c5cc1d2342305a5bac5fd0ded02d605a8a6896bf04848374b5d810645c2592c4f709f22c925a2c3b124892c962fd8ee895f7306c2308b788e730cbc357461780ca06aa07dc04f01f6185a048d16f01210e9635c84cc82fb1ae426740db8c3e189c02780530909027e0268fe08123027c5ae84f909f6024425883a5181a12fc5c580db174204f40be84dd0316061c1d58b4516ea302404380f302a21ce43979083181613561e484a682fb136404840db813e2d740be80db181604c40488c0d097e2e2c1d284b109b22bec26a8c0908c241b40408085232a2c9257dc0db18160e941de8c0908c224b206dc091013e2d740a084d9094e027c5ae909716ea46dc07680db0cce0f3460791eb20d22fb23b3c5fd21590e9660680db0122027c5ae861f0c3212fc5c583a5236e48545d0816902ce2fe4592840501ca0afc3498e4d0d290e9604884bf1716027c5ae8027232a2c940b38b5e82a709b48b840db82a6304406d83a482a7054c5d087671812024426c82b318164da46068091097e2e2c04f8b5d212e2dd4230894302ce41245928969880a134a3b3c091077a1352211c1410959054e06d8091096213e427d84dd031606040c6818709b20eac5a28b8b180e2dd4604808701e6108c5fc830d02a61ce43979083213a302a211c6270b0e48a48dd8c1081b7137c048c42301223ec460886e501b5108e04884f709f2199c60884230ab21b9c7d844239822199c048809f16ba303c2118c0b177e19ac5f6907705862eec8cb81f10ece25a4606809f16ba1bdc90a904917411d9e36e8c07013e2d742f185fd242a2f6c5d080d70262458c7bf8227045a))) (q (q (ReplayFast.packedGroup 6 0x59c73242d5876a0dea169c127024a378a13dc5b90432029c12e41d382e62dca0e8c8391d99058600382d280e3049c089406d88ba181422a4043994e35bc1358d768083005c07580970f921a4201fc2e904f60baa00dc017009e3c7a00bc06d118e005c01f86330b36006a01fc03f10fe010c0208fd111590106020804300e242cc456407190b601c47988017065e12ac00b8007115a22fc2d3862d11721abc2e182950652208a038c0170082010c2c890b302c100fe03688c7002e3cc445f862d000e00fc02082d30672216c2d1801a80df32b41358d7280d715e4371401b89ca137c27387271119005e461801703a100666e58c750462369200bc67103a600640378071067e3cbc00b86e50dce1ae42b1886b115a216c45f88b90a7a0a546ec401785aa006400d801706760cfc11280070ce2074c351806b00de01c4798855f0ac616a42e886cd20650b56798867100320cfc797866b05aa074c45f886b115a2a3445c885b052a377216acee70a5a0b5424546cd9032163a338c06d118d19be00390ea8cd716a42e885fe8a2f0f5473b8f3a86eb05ac6a343298f9a010402192d50a2e164492d406d86ea12ac194820d0b9601b4035806f00e219bc0e981d1067622b443f83450d9a202c79888bf0916191c31782ef0ce24da444843298652074228ac5a90c721452194c3290cd6230a337c329118519ae19f885a8a2b1bac36044ab803221aa1e0c3450781125e2e78e6c87830844550432987820ca21fbc6351ef50f061e08019092d0f0679881d109160ce419582ef003222fc42d8f7910421eac9388f2111310e1e3e1830b9cf633ca0ddc82f0f9a437a00ccf31003102762cd863507ed00f62d48386803b423c0ef868d06aa419200cc329013a007400c88bf0c8e00f49a08faf1036383c0af8e6f037614c4847890311e2234421388cd06f20c2c04882a911cd06ee00e8019117e191c01e88210f5618b433782ef0915027600e803d1036383c76c803d1036383c0dd809d259e22ca04ec8bf003a00f440d8e0f02be02742988e6f10421eac46a88fb119e397475d88e2807b006401e85a3117e18b43578375865607420ddc01d117e057c45c409d8082010c847890311f6169c28a403d90b63ccc45c8213003a006445f85bf0b2a00f48d8832b245900f61948019117e16e42d988ad0376222200cc8c300320f0445f888900da01ac03780711122122c177862f003a191c9b4935b0ce222e440584271c1e39bc44640198f1e01c400c806d00de01ac4484019813a074419d8019002e058c0e9883b115a00fc01e804306f23d2435c803f007a010c6848c8902d6358204ec09d00da01c4257806b007e00f402181d109161ae4851930905c212ec95482df117e4da46868d2b191a03bc0b880d300ad02760e9803f007a010c1ba88ff109e0de46838c8702ee02746f5833f10c90dd6036806b007e00f402080710506122c1ba90a3095e4da43358daf1916342c3f68171045a20da1bac28300de01ac0e9801d0d9200f402082b7095602446128b2b17820dd41bc88628957001c37a84aa8f1f1e5400e890d11be212c9b4934b120e3ccc3c788668fdb00fc02192fd0bfa37523cac06d00e2243446f83ed007a12bc9b484d319151e3e04e88528efb0f4c7cc474f808e3dd239ac4eb1c4639ba2a0c54108191c9e44c9121113d1c7e22090ee8e1b11042ca90ee8ddf1654359401d803a231c036806b00de01c4448865309ca0d6c4088f3f0dca229444c88b911861a662ca935e8cd700fc021866a8ceb33b48898d368cd736549568cec8c7f1a646ce454187b610da255c06d007e010c0388c2725fa3984255447f987a339c0b38cde803b231c800801d117d0d5e1cb8e74803b00741ab86e71e660d040e8435791720ca4061832906ae1f4c79243c183a622b21ddc649221d0d5e19487ab06ae192429d8eaa86af124c31883bb06ae14c429e908f11f6074c482435786ae0c5433a82ef116601bc038908f1c16077c2b182e503a611fc47543bb89261654898432980da01ac03780711121007600e88c682c3166c2d1886280c318b488b401da05a064419488db06a2197c57c88d70c9249dc19580610032005c00e804305d20bb417781cd256e4b4c42f88df0b4618b43579261104223643d58f890cde23542988fe902c10ca626f806d0cbe0d44816819125a6001c57c85df202e087401f8019003a0104038819309ca0a3425384cd0dee11341d385f9220a0ca460d43878dd64cd21a3d08f03be1a3417242a98cca001c30a41d38c7e4a520e8c00726150626028804f0c420bb20c1c051009a16342c1829081db07fc1e085270ab902de1dd8386816b0554816409fa46a41c48e1405b800e41fa02bc123170d015678781a6802b08fc7dd400f815600545b5800f00aa1014821833709a501565bc801581961d5c055809f16fe03cc007805b01562dfc007803d019613dc27e8057167203440438b9b209e0a045cb8055002a014c39383bd01da032202ac4fd00ae13e413d819e802b02440558ba306be2eac02a805900762e6479c81af002a1be43c2874f239202dc0e8409f8156003c3bd8ba680b7009c8ca8ba680af00f427e84fb013d003e05a800f01aa033459f80ab03162e6a007cfcb016a033405580cb001e09f48518b38801f3f2c14082a901921c9c05a80cd0156) (ReplayFast.packedGroup 6 0x409c7578ac715ba3ae43688aa90b963aec4e647f78d9e193c3fb47e79062408c41890270fce20943fbceaf1d721b3c36886010aca172c35687f68fcf20c49b188250fce209c75c86cf0da218042b285cb0d5a207c3f18ab91d762bba413c8312045207e4f089c3104e274a3f3c8310da220c441285650fce406436747e790623abc56f87db89621f6c26647e38b96152c74a88271c4a31da3edc8310d9e1b442e5864f0c8a3ae440f87e30fb64d8c81385150fce409c7578ab709c62bb23f3c7e71082052c4a089531d7624723fbc7f71615207e41886cf1062193c9b18eaf14f23ae436885cb1456293475d89b28fc71f8c19588310ee6417c36786d10c9e207c25887ac903f172c20793631d5e29e442c881f13411f8e195883126c61dcc3f1885920be40223f1c32b1062409c757877320be3ae4368885913e627fc712899c8fb71f8c3ed883510b312c419d84cc906b20c48138eaf13e64d8c75c86cf0da2193c42c881f1c4a20d242cc5cb133a267c4d1882713411f8e3ed8831204e1f8c81393631d721b3c36886450c9e15942e593150fce210450489a51d762802420c841134614544d04841903e145441aca071d7627fa40fc9fd1d7628123f3c5bb0b9612c426692770fce26fc28a89c08fcf1aa429784f90fce16d472c881f0a2a12944e8481f8442088c3548a81139e18e447586288fcf1f9c42089ce8fcf14543f389bb0b3a27723fbcaf113c63aec55d47e390623abc3ed84b10fc61b442df8a790a2a13323f1c83120163abc4f9927713bd1f6e4188773201a20c436847af83863a923d6c42709951e860fc92b88e0702340574605879610e2285c4eb25ae1792283c29524f5116e34f870287e302c40598027202108d633b805a82f31654823837280db22c445e83f1118208d444e806d116e05e428a406d846a22741f888c100da225c22d8179865620e444781791649116e31c85071c861b0445585b508b6221a283c657106a1b944628ed9105e20ac3f08e9b0a0e22ac41c888f1fea05240a5894f10f90fc6036889709b222741f8850b116d0fc644e806d112e0fc4462864d1f5e223a1f8c8350dd22a844558ae907e21f6a285c7af111d0fc675f84e111163cec447423580da136444b406d914608d4455803900da221c1f88ff3111d0fc61f8888688b7141c1f8c7e307e101b60368af9118216d401e9335116e1b9428388c522061f6a036c039007601b478d88c080db00e401d8037098e22744478441091218dc03687ad0f4e1f8475f850b0ace12ca11ac835114600ec01b845b1182181446286e51c862a8419588b70f42221c888889d111e20e4244817900da21f43d690251e7a1d6442c88690b3208d23d0c3f10f323afc3d08f15103e227426d888a8c0b181444743f1806a00ec1f846058912181401d803700d9116e45180370fee227422d88c51db22cac416445b8ca2136c4458397111e18d421e8e3b1fc6116a595c797111e18d482247f7914600dc595888f0c6a41143d387971d7e20847c287f6965720e4198833310fa18ac42c4ae9807200ec2cd8ae8964f17147474af78ca61a4a3d7c63515ee1ebc679473b8a9a14a2302d1030f4d05e601a80370296181439d8178964b0cec43e45078b26141a588d09705a10fce01a803b07a2165c1f94b0398a63a5c7b14af9807200ec78d4507807200ec29985068e7b184c18c473b8e7a10fc3cb845a8c0b181c3028035006e052c0bc91590e752bde21f845a95d318cc2854235806a00e411a4abd824a22fc8d58e52802f005c5f640f5802e03d247cc01711f10a2e00b828a956b005c6994aa1802e3b921f1c01707c5253e00b92b4870b005c1c2490d802e4a72483c0171d6916c600b85b0920b005c77f47c9802e1f2204bc017012d056e00b815a9207005c70648ff802e43622a8c0170aa123ee00b910c91e3005c7f548eb802e3d62473c0171eb5239600b8f5c8607005c181444b802e112a471c0171da1237e00b8e9891b7005c74948d9802e3952019c017006501fe00b807e9003172c40048d7990608b46d548d59ece12d2468c5c90c9e233e36588cd9c4638ba463c5df0bae0782461c01707923b8a45fc125022122e6003918a865304bc194405781e6015a459c04b16891fe601c87f89003193c40048ad8c6a3d521e2d0ab078922a6312805a914b1aa47e4489f87962fba39cc5a30e7118362e5860c83cb079490e466b8dce19aa44cc0cf186d22460669338911b001c88242cd800e0b32167c007059d222609f81410d2d21fe0038f8e90d7001c8ce469b800e1a6a433d369157921962d590dc90c7001c454485f8d3e3daa42dc5a723e9000e093800290a700ec7ca484f86ce47f241dca69018628da41bc6390d8d20667388e7b06e5027e0d7809e85a3001c16847ff802e03f476247f5802e47b23c9c03518150e6638d8793017600341cc47ed86be0ebc1bf467f806a033437e43c582820f1425784a70d0a19fc34690b50586111490f4795a40a02b4127808c8f1f005c04b85fb0ab51d9e1e487668e4f034c604405b8282016a366c301000e3ddc16883391cbd19c62c9864b091e1ffa2c8c64b091e403a2b1c595224114b62e087cd0f4a1fd2255c3d10b821042245c26d04d636fa22eccb9196609a466244559e2a3afc3e78fc2805f340c0b88c82805700ac01781628653)) (q (ReplayFast.packedGroup 6 0x320a5dfc17118b12ee62dc821504b92ece0688b869757367c5d1cdf902d235a25b2cb6916ca363a5b9cd6702ce323a59bc12319222cdc668480f800e0afc348470f8e1e377233ac80f0ce9122e6878d9f02ca35a222ec48b08ba2dcc6e64b9999f605946a34b7b96f635f25c1cb99170630ec0ba8cf6973335e462d817719c92e462998914970f04940044b8382e205cc63840af811602ba5c0c03108992da65b48c8102ce35525b4c16916d1228e2bd858708190c9689b88a306492dee0ba8c7296ef244414a891a96e709c46da4b6f8d4a0d4c83148db8c4e236a5b6c16d1a6d2c166fb85011b51074641e81d094e709441684a09808e29ca407cf4d19c2059c620447f901e11fc5048c4d19b514e629c8b19160a2c4c0b28b1696d305d462b4b6598ca05bc69b448b89161172130c57b0b12098218ed225063a0c4a5abc23f049e163a5a8c57b0b12097a5a6cd9d191e05d46fb4b4b8af24cb25a4cb4b169233b25a5d28d02ea05cc6204b49a50e319254bc53d0a762a5a4b5c5e312d525be352922509be0c4a4b5c96f12d52cee1208fd28aa7164c3178553201d14be297898c84ab09549104b0b82523b32539c04b161529be59d8a6f14e52d1684d9262826f232c09b8986963f024412c8b1f17b22f841188bb29683139c06c4b3f8cbe0ba259ec0870175236e08088da967714f48bb45eb824617ac0d34b378106399455b8741052a453259ac1ef03ee368a085c1ef0215086e2bf821b04263f9a574c1f715d12cbe07991e88597080410382ca964b2c9465280cd18b5235632c88d49657080410382d0964b034c0678c2e92f70bac72f8549038d15062a0843890bb207c4bd452f852a26d217dc86d052a2172096c5db0a5d04ae094812c821704ac08582fa961f04a40d34b0b808a326a4dcc22d13712be606880d5185504b609681211a3102ee05d87151f8d2bc6091813119ad2bbe27e857b1fce0b42576c985052a26c2574c3b922e92b7e040914c95bb09a41368c92957b03cc55e45b38b6618ec7164adb8e56129c22f880895af20248209080958f1cac5b04ac58dba1bc255dcc6302de34d255ccab91b8607b46d34ab983de07cc6d041e795722aec0fa81e71b752aee55c8db303d6371255cc1e903ee07cc6db4ab7834e3c4405c47eda13e1fb2278c0f7062504460f792510ec61d94395874709e20442555c121237a2d82192c32500652a9e21f8eda954310fc3f3480f88fe05d44074a0982da05bc61c447f98be11fa004c26b0011281e0b381651885281671f8f4e940342dc3298359030e0ba246bc1ef03e6369200cc0191ec2235a3e0c4d909950dd61ba8c748ad7123c3e092e483b315ac0ec49ffa53e1b8a4fec937126224b4495869912750dbe0b1836f0065278e2208f8725c9229614588a487df165c3e6879d07de3dcc2f249e1800e13e487248598caa21623fac14301d21fd24efc0070c5123e62d18ada878f013447c4071a6d201c21b2c0e5078647ca13fc3cb181d08ee0d8827f00a20f1c2878e5f0476237c1b249dd828a129a4e9c0071f99273e2448e3706e5272e2bd86be818f067c06384e89387013c02882e4938301440ff807e937f1cf44158ed8871b0e346f649bb9c6e4d8a4cecf530995221e4438c611b1605dc6744887933a05cc4434231846226e62808986934f00ec01c803518d126960a584629347052c3f349a1a3ae47640b1476f8a020edc3bf473d8ede3a6c0a5924f096a15d439e499f800e0cec919499d95ae33fa4a7d1811cbe22c248ece5f1ffd23560038f02862f08441a28316918b001c19d8ece918313bc40e86b2916f08dc0038079040641fc16748b186020b42455c1cb0599228e0aa8322912f4da496f488b9c6a3c92443cce902ea30fa43ec69f24d5210603d8fd4904f081410582d086170c2c1b947f18a8e4cca08cc1df02311d7620c84e88e9303443af875d0e921c543f8800b801602e23ddc0d302ce015a276c0e50486127e046921a80e3049c24f87bb00e1136e26d89a92212209c3fd89b91c1e057a26dc9ab26d213b49ad89af09b626e2413c9b10ce226b427684d7135d13b629e85930c5e26ac4d8936926b626e42768827135113b627084ed1cba26b2276c43f101a205474d87a90e023fd427692bb1235209e2e0850a8ad715b42b592bc903f286414a89a68fef13dc31d86288fcf3eac3ed46d1a5fe1f6a300c6010c1623520e7c7db0d9e1b4474f901c8013079c85287190172002400581ce873f05048f841198bb2415c1cf80c706aa0a4410f821b0066046495947e384020b323edc8310d9e20c436887e70b92193c418902726c6406c3f18a811d5e29e43ed87f71556423c0ef811d06aa0b943448dfc8fef1f9c4188eaf26c6406c3f18a790c9e3aec52647e790624d8c80d87e30b92172c32789cf09c626fa20dc3bd083648e23f1c81f0fee1f9c41887e2903f1f9c4188eaf14f91f8e36786d10c9e1f8a3fbc7e71062409c41287f68fcf1f6c41890271d5e00f453d803d0da2172c367864f1d7226d45278ebb14591f6e3f3881f10821ae435e88270fb619542e788588fb71f6c4188eaf1475216631c854b1e6a14bc775868f0792051c020482790621f6c4134841903e1f9c3ed88310a2a209a41ac14b161d209e757936314f23ae436786d1154e193c4e58ebb1589207e41387db1062) (ReplayFast.packedGroup 6 0x2ea321ca5f14a2075c220893b1fde268c23183450b8a17244db8a7d023228ba1ccc39913d627b44fd936713d10e661cc8df31b1e04c46fc84e90eba107c37886f3081e37bc62684971982199c2f185f70bfa0ec403680cf1bee37240fa8f7f1d4e1c243bf826d0e32416c3214399866224f4198892f0662003437883990de50e6e2a5918e87330cc44968331065e449c31989110e7624ca006cd9f1c0e13a4098840f0eba107c7028cd10762033c05d81a7001a021c39f87450fae1e341cc8b2707352b765238a5514da29ac9b38a368cc327bc3308a6a878317b41e04a9793ea052c52d4a1d9a0a35640b58c848c831904134826d1859190654b8c3084d72b7467a826b192910362d5858d044610342178e448abb1bc461241d9887e0762251c6f70c8112868e283c18be6163a1a3c3b3076e37fa17ac3c924750bce04883b7075e305a04ec53525b1010626c8041094a0f02020c09d00820bcc19b86b900c613f427b8067039616042bd84a109c610dc782868d0bfe12848a98a9505e9010626c809d05e6010401e89bb0dca12941a343c185e602744dd86e5007a0d1a020c2f3094202742c086190946195c35c84cb0aba01041e0455d85e61ae404e88d509ee13e432b84a10d1a15740ff8f068d0f024401d800f16f2011c59a42f389b2133404e8c250d163c1404e84cd164a3094345868709461284333829d120e30845f881f7068228741138bdd247e2e9c0978f1305e52cd609280f31ee92c9626c809d099a139458ec6f3184920ce7708832955f1b9479e496b92d627b250ec34112f70aac156807e813b139404e496b93ca3b544f8409d894a0272062c5d5018a3fea1e0c6eb16390276592809d0dd6195c351805b12f5027650e8b2506560d0439d809d148227a451c859b078226ac3b6c3551dbd0276154809c87ef1db44d8409d964a0d0439d832b12d629ac4988a5514c6166c7a1809d07ee109c509496b964a25ac50ecb250cae2874351805b0dd625ee19f897a943b27ec195834115161cec53b8f430552206c75f8a43151624f4530809d193a287c2138a3092d70cac2438a1d12d6297a50ec32b090e25ac59a86d10fb6287474f8427155d2cd61a18ede964b129426c8347853a0cac51e89f514b624dc5428c61137e0d1a3e7c7b70f9d16ce2a485b292f7195c08e897a868f29e408e8343068e2c864fa8345136525ee18088d512f6435258ed2a3085e432a4e0c26d16b925ae7d09006920340d47a1898691fb07cc78c480f96422c5c5898b1b013e2c7217ac28109ee13e430c8b7d05ea014c60c88fc8ddf2c9468e46bb8dba1bca239c5951d1a1bba17ac65709460bd214ec5e3053a0f242718900853b0a7459a86bb0c3e13dc27c8619053a178c4e083c91fba203c2398337247e30a45988b67175a05c44b58b910d220af47794b7d8792187c30c84a3002e1a42239c29d0d76187c4e083c9101e178c7ee923f08e648045be480f901e467a5bec00f08be14e45c98bad18a62df2583c4f709f2178c4b5845893831aec2f183cd160e332427c909913824572634cef312210c16182826904da32d2555cdc71a3e2aac67d4c638ed61c721bac37519f51aee14e84d9099a1a8c35d8e6098c3052c5504bed97da33ea62fc80907321cc262dcc8902e23422629c12301e601540894b3781e645a259ac6b9099a178c26b86f290b316a442c4af182460452283c5990a0d272e2ca92648cff011433f49c38242430a454c1f316690f760948af087030f741c047ff8c4222a23c9c9c30ffd0bd61e480408027004c17a46858282424a235c0d30f250ca662c822d1a790a7619482bf0652051c6b5829d0652051c18383c6853b48fc2f183c913960ca40a383c9095e1a2c14e819115f2367c97a8b36853b051c1e484af0d160a746138c250d0a11ac8ee4c4d809601146654c3f867e0372194c5e306520f244e5c4e3215126ee30c89ca8e23451402d43298bc60ca42bec4e308610ca619489bb0792050425786570e22050408680f90af926ee1e486a3028212bc32b805b0e2342ac4514329937630f427185e3189a30fc21883ed15f235a46cf8d0f1bca32448ff8711065126ee08e89bb1e9e475433b82e9031a26ea626c3c9188703a421b49bb9376138c2f18c3e937730f414e83430cea121c27289ba853b11cc0cf40bf84da034405f8f1705392cde59b8dda96bf2d7c67d497b86aa25ec4584c41832a435261fc0df1ad9197632e86570de930f60ca8e7c8013360465780d100112a5e1358c6c937724c44dd893c8afb0b1c02d888d0afa162c83a47dd819e035c65c45058fba14123c3ca970f0d2db661e8b6d19da05a46704b6d987a05cc5b64c3d9a02363c0b28d54987704bc0918d228e931d2414e4b8f97fe05a45c74b919722261a61ccc97186605ac64f4a9b9b3e32440b38d688f0f1e1c54d4c2f81ee058a615c6390d812efe5cc8d8094e729cc1a0402f805e3642503cf37140e2efc6714b25989605c466c4af995f22c9260ece3f1ad930460ba817318852cde59b8d2c981f35a4687816b1921302e1968331131d30260a384a697df033c0698c3497db05c463a40099b0232bc68e80091ae92fae1b3844c97c3178c71f84e71ad92f4e0b281731aad2f2e2dc82450b1d0fde5358a2514aa0fdc51b4bc98c32189c4724af981ae2be25e1c16b02da))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc3208ae715662c041cb8ad08e231c4426984bb1c7e3a2407c8745140a2cd420286a7158d2cd60a090cb11a92c9e53983c906052c766818d9102ca355a572c64f0c9a2b92388c745140a12ec8538e3f0d4e1c4490c8ac68e2319dc34590a70d4e2c7484b8710963b1a2c53982ce958f14e434140f9963a2c9c3a28a05158e03e48538e3f09d2384415b8e8315ba49bc5df8a050e8a2b1c07c868b0d720b3a563c4cd1c7e3844379848b158e2a6a593cb1d164b299c2df8a55148e26944f74ad195ce3ca45684b1d89ba307207cc141021a40ec19d80f90cee412a582c6750d7211fa576cf511b012ba6056814123191df652a8a470efa284a4ecc5bf13b12b765768a66959f29ac19889ee862f0c5c81e4ac782823822556c34103820b4218bce1b062d24065f68d808cc319846fc464192023d0c567426b84d605c43204aa993de29b41a289b095470e5c4f14a8d9a5a37946ed8abd1ad1124e551849315591eee6cd87bb1ac929f61ee812b19d529be5f780cd195d29261118098943329bc5388a8d15012856554848f15452846409816093fb01ec039843693f30b0c12c49d18c32187c34a489b9126122444d49cd87863eda4b5c08702a5152e2a5878a8717109c2e991e107151a0e32c89de8c0b03ac2fd86048cfb1a0c33e86288f7734ac3dd8c8c91c731546a9822f1a8523760458c2e906f070416647d78912254a3c6c78d12951d8607587608eff049c3bf478d891e250a3afc0e50ebe48123bfc1331a2d16862d08d7b1952361468c8b871ae11dbe09781231a411d863ca8b570ebf3eec84441bb8a6206ea391c46118bd19fe6cf8175192119866cf81731a1d06ee0dd93628c87039483945a18b42035c0678cb68b4335ec0688ca88177033c05d459d82662ba22aec1251a31150e2a18493091227422a1c9cd091e2712224cac70e7d056e722840300523f9a000c0010c3215ec363815b163a15741bb84e9085210ac181415b8002056c76b430f885210ac8ec4001861e000446e883b106e14542da84488a3f0c0477c8ffe8987425c1524449948e29b45338a63146e284c32785bf0d9620bc3f092c51d410c3e000830f0986112403644c38b52274a224c57f06410c3e000844911ba0c3c4f589e90912130c4b5430f861e130e2da908a861f23741878a5314ee298450f8a4309123b52187c8dd000e3b3c28a830f148a29245078a331ce62932187c30f09860f4c7cc85bf14e2167451e44c394b6273c51a430f8c9e1a845088a0d142a2864244863703b216fc6f9830f08c512862df8462889311240038d5a8897414c5198493149d112600386c31d9e1bac1d5c4dd08610ea62498734854b0c047ff8659089101b636288370de9003632c92a880030004006806d0de6291c5368a6706e620ac37f8df914d60e643158fc114c501b600680010de627bc5358931066237e2006c06d00021bcc0068df91c0e27f419889eb091227a2006c0010de6294470384891481000600682a500010b4e31a8fa8800300040068a6b0cc2190c6f98a6d13de291c26e8a2505a60d144d8844b1c4a29941cb8def1f4a0eac1d48deb1e4e00c403e855514c6072c582444b94da27bc6f984dd05a60d144d885d5068616b43ef82a720090b4e5128a471bce35240cd882b1a4e1bfc2308f431bde298c7d28f2683a330ec1698d1a80030004036c2a500190006036800d0d4e178c1978df31b1e04c46fc85fd0bee17b46e48df701ae07d41dc81d100022da47de84a0800306540c881931bce349c660826d008e45c40008f7e865f0cbc6058979066627e2197c91f12220cbc49d442fa1961a3a1f2c42f085a01fa160c07b252101b6006806d054b0574471406d844e178c1608df31b1e190c09886671bf217f42fb8dc91bee035c1dc81f5054a1d7c3ec85430a3620a403690911bdd0b06006876107ca0fac1ef85830b1a0f3c22585ad0d4e130c0eb872309da147c5b2867f127624b4494891f124e3d8c2d08c23058107c60f8876e8ec3003435392550896075c33f877f1b3e35a40b487608eff06547868e071bfa0d144f5848f13ed19fe4cd89b70662246a225c00d08960f941f583df0b0616342d686a70986075c391867f09da2d923b0c92b127624b43aec6351c5e193c7da444b801a16b43ae85ed08951d7637887458322310233fc92b125a234449443e7842a00ca150c6a707cd05360e08236801b053415086f31b3e37e4274841d001a2e8c0ba8159192203947228e5b20e50a861508adc8c871bc46fc439994d62614199893085430e640a686a9054237cc6c781311bf217f42fb85ed0be613a420f8ec11b9237dc321840f198207d41dc8c8123ca1c5433f400d925e24f4006893a8e3b033c59e464381ca1c0a150c399029a3b0432182a11b3e2e8c0ba930e854305341cc84e91d82103c2f187450952497c0c9819518ca32ac6c991e50e3a1d8406685fd1afa08bc13682a08e8b17f43a24643a4ee190a3a2c6f10cce13a42f18e830c8605d40b481a30e8a06942fb875d083e48145a68497189a2dec5b28c3303ea0ee40368f7f032a09b464247459916497c6b14643924e24bc496893d1236172c3be4399884e13a20a6c39913f20e643218df31b1e13a46fc840f083e1bcc2fe85f70eba33046e487dd1bee37bc0fa8a5f026205340018d26829b06446aa814b029a) (q (ReplayFast.packedGroup 6 0xed470049979aca059c646490781c6241a4b5c96b02ea05a4622496b988e05bc688491d807600e46d64907802a49fa293c5270f15218603288ea84d709ac651463f90c218fc4c348ef938232f224fc0e5093d054e50e8cf9187207cc4b581530106315a470c5ed0ebd231e68d8c4902ce344a44ac4f90b9e0f72438c89510e2317244ac16902ea3142438c16f1a6116863bf81a30b41216635492ea87bb1994252906282570f74095452f8a5e2a02425cd631916059c6cc412b825629f40938cd4906720cc697477f82621dfa420cd8d1082354a422d19b173d21060b38c7e906705b46724807842a23aa400ca690186271a3f4d1372675102e0c3818d167d005607180150815150e13685428c2f018c30b416b82d6342a3dcc2b300011e6e420921286af19441ab439988760e5c32887b50fd20e623bece071a1a323425f816b1ac91b3e37585cf10b11b366858d9902e2322a320c4891429018618a8061101a159c94b463d8f363b4a315c3451066459a308ced91ec628a21c3c6470c5a0e1a301c84514b5171e1aa8eee8af318b418545058b2614122b9c3cd094d154e14a89aa8aa335f46a2816718e5152693a816902ea313a287c62d19e514361968982805700ac87b44b9852a26b2234cf0d21aa121c96e43f78a7a154a1f5c36b13c1063e301818e8737364464181671aad04b6003812c8667425c23f42d3a05e025a096c3030d250466331812d0231063e30786090c22063a0e3ce6f1cf640da07cc931018b20ec06281c705a603e437286390ca61a3c57b820b0dca0d4c32986e30af24cd42c084df202a22540aa819105da2e0446342d3838e031498d80c509ce291c06281c70666137c169900114aa299c4f78a2514ca1b94220814b07aa29a425c8f1d1f210b4e26f8a5514ce27bc5128a6508820b4c0a583d5072e12e487887c6866703141ac81c7018a3b9c372883a838f071c06293431075071e41d83330736031432984df06a61a9407c89071e8e424c003918f23020c0434188b10d9a03f41b6850d1d8e071a1cdc4f9018a194c1a986a501f23d1c849918f23021524366439988d2171a199c83b0666031407c8acf0ca60d64273918f21aa0c045358531212e22e4168869b068207245718afd15e61c34558433389be0312169c5c30b7a275a145c5d91c41063e2b984b8818b24c40628a6c82f30f5473b92e4818b05e406282d3031e0cec28a927710962afc56589c70b963b24231418f85a605e41f585ab01f20e6c06286a9031e0e641fb828b043a40b491b814906650fde4d885cb07ed063e07c839b1f7e18ac1a186cf10561bfc0c742d387d6001c06282d30676356a169c0c502ba4a147e280f902f20e6c3208a6b1362261451b85a30b960b4a1f5c179018a143c2a8833b24ee0faa2a8c0c502f2143c07c84cf0aa20e641f5902d029229ac5238a55142618f440d901e8aa33efc942833906860d3c0a4817f00022384477880110e1143e0ae92850a1e0cec28a883a8a1f0e6426e850e8737191c572839b14d1143e5358a47142628943dc901e8667291c512912306650fae4d885cb0ef905e6062817907d20cec93b89d9148e12a40a4846314a90fa619d90fc879f49b4176433394aa110425c83cf07aa2294512418387d60fa40c141898312240a0c1c183006505e607c81790aa22afa0bcca67018a384432785bf0a1e05e4566899915ea16643db84630ff6052481689db052a17a20bcc0c50c9e384428785bf02f219040a483328aa32c9c425450f82ba190453585bf0b2a0b4c51b43338666118c4cb43f794aa15a4535418f94c63f0453540c593de29b406280f91076063c3758f0d1075063e5928a6d1076063c07c80c507bf1bac786418f948e20ec0c780c501f20fdc26383df249a0d5432c918f21aa3d1c40390971162253c287855087ef063c07c83f7068646040ef891c87ef193c1aa918f230214c40e681df07ed247626e891c8a5b165c2964aa986020cfc45c491d9426289473c8a64831f20ec52380c501f226c43278aa90cb2084435082b115ba392c0e68f0d060246040c782eb030a425c93786b91eed1a8619b8283097600322b9c6a10ae50fde5338a65102e3a1a062c9ef14d629b4062835507ee28da062c83b167a2cd407c90d523023c348c7804f022e153486585f9018a0d0448e4b3d90762cd407c90d52302463c2a581b1212e22c259ac83b01f22c9e3798f0c9603195431d90f481f303e41594ae9960a281a568c21d1d9525862ea80d88e23481c172467b87f60f02320d285073103e607c934301f22f8453340f9926229b407c87110c821bac89746418e2203e43a28a0515a238fc85386410cf6486433a467b8e222b445804641a14e38fc5028487099a134c26e84bb0b5640b44b08b01061a11fc1958b2721f60abc5748ae50cf62b4c2008e911e4e0d0c3208e84964f19dc5744b019c7e3adc7224ae98a722232568c7110e8a4a12388c0f90e2213a456887ad00792b4607c871109d213342e98745140a38fc5688efd0852129c0a08675084e3864573cbdb174d2b4634584271c7e2b445b68ae916c92b4626a814114e619d2388c0f909ba38fc38886390dd63da49504ac78dd63fe2388ca050e8a03e471f8711158e3a2459a8675164e2db2563ced70d4e1a2c11a867514e62db2559d17d173d1906416882b0f6a) (ReplayFast.packedGroup 6 0x4ae0549269051e0a8c0c88193032a12fc17183dd0d7a02a47b684e308be1bbc0038e7d1cc20af409589db022a1cb4398872105922d142008af9120229b48d190c503da0e0a1eec2a3018a0acc22589da85c70a3c25f82a306764cec35e8191032a0b8c1b7c00707ba225433285d5079d0b8e14784bf09d2109c908828e85474804147c0a924d24bd2116c19f01ba04462a88d4b118e049455e8d3718ae34ec116811084f74794631925084ef198c95c82d084af06944f742458b0a162c2bf84bf09e108f64cb8d9a83a3001c018921e838f31cc4488cb8836f2ae44778c78836b02b407fc1f30546399c17840bf8b1607ec13b81b513c20782056c12f138102a6003833f067202a437b8ac50de217442d686a50daa25bc05681870316137c2728eef01fe06a426680be83533f9417440bf867e1bdc2d680bf058e464412e40bfa13a3bbc06280bf048e2d320b5c641092503fe84e80c5067e08f412280ff099a02fa07fc007219102fe61c8a1d19f2150c645816b1ac502b6056833f015212f437840ad867e02a437b86f10ba202b412286a50b5a127a056c33f01521bc400386d50dee17442d6833912de19d415f8ac5230902a613d80a9015a3f9420540ad8152168413d824d04ae091405482510672089c05682bf09be237405f8ddb1b62367c55c8dfd01fe2a340cc8cd081ff033c1368748817f1a94370849e815b1a94003848b09be4a9c91286df093d02a6054833f12d209ea054c33f04f60ce405480e11fca06ac09e8a72815309ec128824d000e02a415f80ff184e02b422f84771cc2376c6d88ab91ad200e473e8e051c0e0ec46cf819b033a28240e88d2d01e629bc0d440ad844e0cfc13d824d04a2095c12280a9057e03fc61381b709d2103c20b80ad0992334455c80bf1bfa066c6cf8cd11a5a35a43ee8c3b051d06de613800709ba071c4b081b6838f27f42188e290c4241fa0dbcc27044e178c0ab84c50c421ffc83f811f0582100c6cf8ab9123a271a0abc583093d03fe05482bf04f6094417140a984f60ce4003848b01524a9c07f8c271c56309c13d848b015213a432180ad87b610745e540a9815a0cfc245827b0672001c35384c10c8602a40db8aad05ba18a2054c0a909ba055c260808b080642a4727806906dd02b624581910326065413d808b04a2093411380ad038e13a422f8808838f09ec2458193032a1a9c260833f0916190c126808b015a09147768ddb06720cac0038a730c520bf416e82ff060a0f9443b886f10f6071c43c427b87f609ec2d0c33f097b19bc211c4bb09990fee13d83fb0302061c0c68c0f057e2cfa1fdca9b25ea0b1c15f82e3844e2c9a13dc33f04f616841718e69027a108a171c5a1067e0fec25e84cd09b2031415982e287f716841fd833f240221c22d0c27b048e16847348f8d027a0b422d0c27b048e0fec19f822715362ccc376427b867e001c25e85f504f632c40c3818d0b420afc16384cd0d4e12ec26985b904ba42ec10987108b430cfc2fa8423899a0eae26c909d018a112c3be427b867e0fec25e85f514c60afc163827a85c7425c22587ba84f70eac2dc8bb904f6097410984cd14c626c441d909709b21374211909b1c820b8c55885a087570eac26745f59536061c60782bf151912f625e833f240112f60c083fb067e089c37682bf058e2c9a1fdc78b048e2cd45ab9191067e1e2c11e8b35167a26c425e85f507f6133a25ec6a7097a17d25abca07169b3e341684b3d953639a409e8c0e966b0cfc90081810f16091c11392f516670afc593c1911bca36c46968d9f0246044253ec6a71ca11e2e3c5818703160634777921519620cfc19c80e921460b945568ab08f171e2c2d6833f1536281c15f82c704ba29f42c5821304320f2c8cf84d3084e39041719097033d0b8e54d8007099a066c54d84d90976031431482e30b411e2e19f92010b5a06040c981951dde064419c92f5057e0b1c07b825d14fa162c2c282150626130417289e10f152c968a483ce963b1aa49348643042e42222d0caed148e1dbc2d080088a93152493948718dea281a125c8710495270609281331a311dbe4e0876f176634fc0b38c6e95fb13dc27c85590dea2bd650c8c2882ef45fc58c8b9f02ee2d521e7c3cf05d12bce378867f8cfe37e2572d13d174d105620a83c095c700a400f802704320f8a509c6d50db225ba4eccb1d142627646774acf878610ca566c40519a52afe1d783b518252aee20e8c42956344e40f046ed8dda4bd2531c6ed140d20ce531883302d205cc66e4a639af233dc0b28d408edf32840b38c348abb1dfc3b7855d1b090a7614e8be09083210455d817502d231521cdca6307351b1633282ea864b132c36240ad8856109c0564137a33604da135c32502b200ca134c26d04d209aa4edd27913b6366a53ecad3266120266878cd11b3e37f46968ddb1b6220243ee826d03da4b343994a6f834a068c7ba4a6d98b6365a535c6570c7230ac532c0410d25298e5318f9b1a71298e0b4817518b1291e6c48d4d02ce31ea514c34f043a3bb24b0d1df084e25848444a158ef600ba509cbd302da34e2017c02f1822319c0bb8cee93df29bc63349db82e234324ecc16919c5275e6878d6902da37e24d8c9b1175d054e0a98cfc938f0b247038e031bb60ed48b149c19a2a059c62549b1972a059c59949998762))) (q (q (ReplayFast.packedGroup 6 0x187c3138623000e026630b818b11c900fe00880bf01520cdc01f90e709ee13e42ac8a19184100fe0088099007d02fe01f80110b02162405f833702a63eb404c8c3f01c6425c59582d1055e0b5c16d82908133161c2c481910a72026407a4153817e004419b803f02a6439c19b8007206603ec76b9205084e04742744153802200fc05f83370b0213dc2bd84fd02a61ae409585ff0eea2c4205fc03f0022162405f8fad036a09349208ef505ae2c420dac011017e3eb401f85870b1206d407a8191013104d609a80f5009e161c0db897a8133066404c41b7885a0664268922a836b054c027853916560b44268813907c9029607a80a5014e133c26e81830b0215ec33985fe817f00fc00880bf12d205920c1c4df0de102fe01f80110b0e060c05f8539068203d40cc8a488307004401f920102cb054c07d909715cd054e84b8ae4807f004401f80a915fa16040a986b925dd054e0a982bf002200fc054833715ca49a45734153802200fc05484f709f215640a986b915e9054e008803f0152187c8cc89ba815313dc27c86f71432116201fc0110c3e001c054803f057e054c19b90330fde0654873853882a700fc15f80a902a600440b2861f16ea3cb40ca853902e30934873416595ca49045734153802200fc0958ac50c3e16042c484f909fa054c7488193051a0f3a0a9c011007e04ac56282bf057a16242bd834104ba25a430f84f909fa2c94573412b8b0215ec46485fe807f02a4008861f007e1b9c56282e8822301a4033855e817f16242bd825d058e14e201fc0110c3e13e427e803f002216042bd85ff1fbe41aa054c011015202fc15f85fd02032eb45b3816502e22e4c9208b30817f00447e580a9802202a437883370d7202fc15f8ae524d23b5c30f862709f213ec902842720b213a424280ff828e35aa061c61f228a07fc17540bf8022187c174801101521bc419b833b032a004404883710c3e45141aa807500f20a8c7ec80c91c1206da056c0ad173a04945b540ad824604bc5b840a98b0215ec049c5ff1fbe232483540339cbe0b9a008c0a9015a024c008818d030e42dc87f401181260044850803309ce310a019c093242a024c00886f5196202a49a4818d0316061c0c08007006640b424183410d7e02fc27483ab25e2410a05fd0a1196240842b093490bc20a3465880e90f361004851821b05a100ce0498cb1030e063485b82e904ee0b92008c093216e024c90a8093031a061c17486630c420b9459f8cb10c2e0604054810105a24ae472f81c30baa169c00880bf0b1e0f8c0c184e88023169c0e185e3012606340c58617030202a4776821f23ee00cc00891bb02a50046776858d0baa17fc4148010812702a404980ad8d463bda049c0ad009a030c05481110daa1b7404986b90682223448184cc8127030c08886dd0daa02a405680dd01fe19d415f82c70332139c0958ef5012608b2095c6e70369044605480ad01ba03fc06186f10dea1ae458282bf058e06642fe8110815b03fc06180a9000e04ac056833b04f6398423b8ac50de21a0474886d509ae088c47384cd07f601a4033806300ca2d4c33a40ad815a139409541b58d72001c58282bf058e41fc2ad8110815b02a406186f511c2030c05483410d6e1ae409580ff000e2c1415f82c7212e398423b819f015a19941aa928f20fd02b66a58af9212e02b450486f5000e17dc2898d4b000e19944ef907f088a01ec1c481b4825703fc06180a9038e0cec37886d5111a108c19d86f120561bdc47080070cea0afc1639097025641fa0e3c0ff018602a40db81c70db21d7a0e3c0a9018603fc0db88e10de906de1a086b9018a0acc225884a836b269c2a881f30c7e2dcc1a391be82574a3c08840ff81fe030c003812b06761adc50986f5032a064426c933b06dd04ae07f80c309ca1bc207fc193018602a409586b906761adc0db82bf058e03dc84b907d00e648bc0ca811f00f60acc0038a130dea178c2f685fd0bee06d404a83130b1a13748d381d1044a099407f41b7815249a415980c302561ae4062844b0d9906d62f6841514fa13a207fcaf9036a2be407f81b71b8503fe45480ff05e21d8c38a81c6836b37340da8de08257030c054800706821bdc378831f0daa223491284c106da0f02061c0a90256030c0ce80dd04ae281c15f8e7c84af02a406180dd0815030e061812b0152425c147848a818702a417183dd0902136427282e30256067c054832b000e281c54d82bf058e48f45238477047a441c19d80c304ae02b411e8a9b140e0b240cf866506aa41fc94788d70802269c4cc91be818729a435880c30cd20d545018acb0f062002240c40b05c602a41eec3dd21ce3dc223cc44b01890fee242886120fd0b8e09580a907f6136417143fb81520fec1f8840b818a04ac003923d089608f21fdc12b0152481450343dd8256067c054834b06810e0e862909f215d0b8e17183f10996122a171c4cb15350a8e00382d105d606c472f81f90fe20782147d0e7140d09ee2408479111904ae09582bf187a04ac15f9097032a2cfc054812b20fa01cc917909701ee0b1c15f828f067609ec25f86bd09d21074189427b9ee209ea147c193212e0b1c15f834124020574274840f051d09ee0c980070d7e16a4218840f04f50a3e934827b9b6233446488d9f1bca09ec696412b815204ac272926907b9) (ReplayFast.packedGroup 6 0x5042538f01236d08be76c8934817f022c2c4857b053e101412f809f0d161a3405f422b952a259210dc09100762e9c78c8bf0836f3a9c061c22b045e2c6a05fc245017d022e04f809106e2022c0db827d0282030c45180eb0435030e04f81b70ece030a16cd0a7056d09f604f81b701861a2c7d682d0838f02441b884f700962ef442341b7811613e427d809f00820efc333809100762e9c60a8bdd0156012c1d780c30d1623f45f840c3984a022e04f804101160c3404f408b81861ae404f80410656121c04584f7036e046c5f086e912be25944b884eb103a3d0a0dbc4f7036e13e476c896312ba25444b684eb0c9e18cc7da41b7905620c437f870109d6256a085c25121cd030e30f861901861a44298808b09ee13f4085877512660cdc34d893a8217030c16840bf8b1215ec12e809106e213dc05f40c3813e01048fc409f8216027c18089d120fa01e444f409f81160c044e880c3113e07fc1028377013e02441b8857b00ea0f2c2a080791c12042e18089d1113e0814061808b0cce024460d8bf117822d8c228810a813f089c5f88b8d038e2f045e89097013e2d8a0abc22d04fa2eea061c30102ae030c4e841578602274430c861f0d2616242bd889f050206dc102825d0602055c4e842bd972e232c1a489868547081c2fe9262853f022c134428f812213dc5918bb713723002146c0ab012200ec1b88c0703da1c1405187211d862c4c0478b1684f702ac5cd80d5163109de1a984e884d3024427b917284b302445cf8bfb16b62e2459184511819095e0b0824581220dc42bd84fd04063f9a0f6cabf012105b60b6829f03da2ed2099c13317422e92116c04b008a2d1a10fc61f0c46014413e82db179105be1b08bb081f702441b882e11de6244a045c0fb247e03ec045822d043e08b404580fb0366476c0b7422d81f6022c0a083c90082129a111c0d11671022e111817701161dec5fe8ba702e62d8a111c0fb079201041118c0915ca03945738e4905a1088e0d987450a71087e8ed806e8437093470441e797b22e140b48b9a83a30814166413f827e2e920e3c00f012213e427d8c1b171a2f045f88b79076a07bc84380f30e621a1c841845f23f630520dbc40507f103ee18089d101f6030e84b80c282df2f3c5d340fb81f6060407d816f0133187c31386230c32061c04c416f81f613dc27e8fe513a2209c168816f059d03ee04884f9036e2b9460d8ae701f6190c06483ed10522d8c5bc8383182906de30f858109ee13e430c81b302ee14e40ca84bf2402132c35c868f0d26333c3718bf904163e2c00d8427019213a20d9c969066e439a0b7c251039504ce0998131173905b614f8bd682af13dc27e877505a104fe594817517f5022e559917d16fe05b45aa406fa336211458c816f16fd00be0348063087100b60038011005e00b4013819109be425c2668b6c805f009c0c88011027e009c84b802f004e06440088b6d080a00440138191000e2db4167907b0976132a017c027032200441994027804e00bc0038011005a01bc26f808b0b561a9426681b302ae2d020d9d2e91755022e2e886a501ca3862037c0110ba22c7404585d10d4a137c46e816124d2395c276402f805e0044037813f8d461bc45d78c0502d22e5207bcaff14d101be09f8027080a04fc0138011000e134c2d480f70d81010e0218d7f0b3a35da021c1e71efe01bc2ce8042827f00440178b6d03521ee42718027036616ac09f80d902af037492a821302ad04fe008802f000e06cc2d586c7027e067a0d9c011005e2db4013800723be0fc40cf8c7d027d06a60108065021904fe5628baa81ef17b407284051c3103d65c78ba8805f009c0178e1124d100be013877b0022001c017907d11ba476c03284d9000100be76786f10cc100b62d49100804f0044017839b0bfa009c01780110951009e008802f16ca03dc01392570979009e008802f08fe03d407b81a9027e27e41cd86f10d462d942658005021a199416e802d004e13a49808225246d06a6008839b0de21a8c174862121fe0b3417289e1036207e406381e081ef004401780f7002200bc23f839b0de21a8c16c8007005e00441cd86f10b521a8c07a847f059a0d540d486650d8a11dc73189df116e01440d881e1088a14ac47f81ca835300bc0088b6502a71eb427440f78dba0e6a07ac011005e001c353923d10820aa423c402f8022065407a802f24ae4802017c011032a03d4017815301ee3efc70b928f20f903de07b8011035206cc2d580f7097e41f4900928f0d46175418941b389a216a40d941a9897e03dc2d684cd0d4606a47fc41b5800e17f48099200836712fc26883250d4606a62f7831282a700440ca80f5097e00bc0c987e9035228a40a941a9897e064c3f482451dda054e8c9809585d20b341728663137900be00880950bfa00ba04ac15300222e0c003802f0de216a4351819501ea064c44384bf0fd20b3c1b7816105fa0bfc27481cb012a28a40d482dd04d210ac214886d00fd06a61e7886510b502562e9809520c60b7414381b30829054e008819501ea12fc70885ad264609640e2821902c60b3c2c587e905fe0dbc18784e881eb001c00880f5169206548c98b3e81eb3b3c579403f8a3a23a2008c03f030e004205fca951de6261a008c03f031a004430f81a9002200fc0c080bf0c3e063415f82e8817f)) (q (ReplayFast.packedGroup 6 0x36c00b811100a6013c27b84f910862144424884d0a6a2e2a009c4bf1341003e0098089001e004c2bd861900660cdc360881305460b32019c0990026022c007803300860b3440980170a060b3427b84fd209e2dd400b8b0722be2a0409a8fca80870264019810505e6004c00b808b0a06003c1618b75013a0b0c130801701220dc427b8b07008608aa04cc013002e003c27b84fd01320b34827881300de0cdc0da80a88133003c009857b0c32026419b82a30d810266009801716ea022c161800f0066026404ed0e7017d026604582c3001e098466682848117003c00980990026005c5ba800f059e004c007808b03660414019809302de134c90083ed043e2f541188813044e2eb414681eb1851024e075809281330cdc508408b89ee13f41008176801f004c007808981ce1d5a007c0131f5a005c008803301220dc427b800f057e140c04586b90111022e7d6801716ea005c048837109ee02268af8a9512cd003e0098033001e1ae404481950326040430f85810dc612fc19b8fad05a2004c07585810b124a2414882db0116024e1e487c8811703240a9408980263eb41688013006605c400786b902020cdc0758105002e004430f85810b12081c172821f25121fbc148841f0112051c1e340899cd6131c134400f802605c4019800f240202441b885891dea2cac1728aee801f480401980131f5a005c0088089054e1c4c0b885210556089c2fe810505e6055c048803b0116230c08f813b028e003c46d880f15be1c12045c16f09a60fb45d680ab051a028c4074089802e1bdc080404389ee13f482782a708ce089c14f40338502004e30f80930026022c04c809d066e005c27b84f90a06041487381ed04f600cc2f1866b0236027c09980891cbe2eec0218911127224d449986471db2167c29a887e808704cc13d809100760dc4037813f15922d642ce8043235a300204fc091007613dc1618c07013e2c7c5fa828f018624448c3898480670cdc2bd8619013a1b0487380170c3e13dc8ad80a1058600ca050c01709ee13e404f8b1f051e030c50c8b0d1221027600b85810af6004435c81828133004c04c80170af618642844099866e1ae4873801709ee0cdc27e8775002231a2009c61f0026024e07481872146063417440898b1215ec12f809100760dc427b8b1f02da0a3c06189871d4e012c5de40138116005c28180930026005c04c80a10dee04cc2f1810503da022405290e704f60274048803b09ee05b40e38b1f036e0a3a052c57b0b12027412d40898132005c009809301421bdc08281ed0bc604cc045808921ce48040374089812200ec1138b51232a333404481e7045a2fd475391630445028604c80130116005c2c484f70af613e417782c304b6439c58f828f0186261c0508919122e24540cb8fc0814316242bd825b09ee02441b89201026d027e2c4857b04b602441b884f70579026600b844f0127004c00b85810af6028400b84f709f2156409581d1198d004e0458013002e162456282bf0126480477a40938026005c562808b0126005c30f85890af60b1c12e80a505d1004e0458093002e00440ff812b058e140c7ef810502da2eec099809109ee24ec4998fc1175a307c5fb88230156468c3f087690025024e00b801109ee13e42ac86f703fd022e0458093212a0262049c09f01260cdc27b80e105c6439c0bb8b1f051e030c4884093813e1ae400b808b0b0215ec0569003012502b635c801700220b7204fc09f0116005c970409f813e0b3c045809f01f6051c05683c902c209141018e9c815b02b400b86f6815b005c2c0857b014317fc054409f8116187c102809f03220654174409f811603ec102915105e6005c00880910076187c31386230c320b44801810b001e02b48b288db11ca020417a809f07da1c1478580a11632474c58a4205802e03fa0ffc0170b0215ec0c1c5ff22f503ee00b808b079a157c0ff84f909ee400c8e8906a81c30cdc178408b81f6022c16790a301c202660c08098811703ec16780fb03060cdc0458256830703ec9008589064e134c1f6857b0366097c1978258811713dc07d84fd01160cdc173408b8116060c266408b8af6160410280fb0af618643609201020a06cc0458306813b06e404e40fb81f60e9435c8183802e060a07dc5810af603ec102c5ff05c103ee00b8011036615ec00b8589198e081412e80fa860f09ec00b84f909ee15640b78cc7040a078c7ef85e3012200ec0f68bbb17ca3bcc7534101802e04048bd42e1802e02441b882e104fa1162178c4f709fa0b9e3ba816085cb081c30f86270c46186416b904d11c909f600b84f709f22a4413e42e3848a0b3a16ec4f709f215648bd409d802e13dc27c8935127624cc04e8938853f2eb460f8bc517aa02ac09887f8850b2eb46018169172509f600b84f709f22b52100d04f02c1027e0f18285178d005e00b923f013d022e30f86230316061c5e4401786023c1400b830101160b3404f827d02820804461427d8602022c167423184c202fe04884f7180630a459882311789005e045809f01220dc414f80bf11460f240728017059e0b340a09242802f0a7c0488371017e228c072809f079216042c484f70af613e434581470d1a005c2ff8307060622ec45788b5078e3cac299917910d902fe14f808b013e16242bd840504be02fc16792930792) (ReplayFast.packedGroup 6 0x3a092c1911ba604940c08d80824b347c0d780191a3e04940f191bd15e1080e0cc8cba815f02bc6ed41af88be11848538dd6815f00640578d81030e347c092840518ea00d46e984011ba206046a380f3035e03340c58cba835f0ebc02581e30e161cc484181131bae117c85340af880a31d401a83ed1ba6012c00c81e300f204bc06984011ba20ebc2358d4720fa33ec5f68b0a8033006403e80af159a376a057cdc70406082c00c829f0e1e37440d78cb11b02377403a807d00f223646dc840f015e10e41f682a31ba60d7c7ce91c88547371c00c829f00ea32c46c08e4f015f103c101820b0e1e37440d78da5007201d403e807911b236e40248ddd03c6178c21385d3229602bc153903f1a8e32ec82d87190f221f6438491c90a8a048c0988dd30cce347c5a78dd6853f0d948a085d3053d06be6ee83b7076637446e9836522820d8c1c540199b8e32c46c082031b4a00e403a807d00f223646dc80490416377463a8019035e06540ce8d4719760b7c1dc83b70766375c6e88dd308de0a8a16fc0d303c601d403e86fd08d61c541f691e5081e10ca16ecc751b022fb40ba82d3857e372a0d7cd8102460b5c68f40199962360463a82031b4a01d403e807911b236e40d781e31b9e0b4c65d80190332347a00cc1e300ea01f403c88d90416080c6d28db9035e32c46c08c751b9e0b4c65d80d31bba048c00c8dd720721cc482e82a18326351a00cc12318ea034c1058ddd00ea01f403c88d91b72080c0f1801919f62fb415081a6837b010460440199b4a00e40248be9078a37441db87050e8e06f415f801885a7034c6dc808323961c643a890c6857b2fa41ba800f1bb50aae1f684ca85530b7c02d42a781a6033c63a903f19750a8e20c8fa485432b6c39f429f97d20394201812a82cb05942d39222801f46548738fdd159a16b400742918296268c3ed860b0c263a7c92785750ada0c6a147c14b22a90976003838511e20d0c12e428d808624941a2893c850b09b40094015802a0e6a0f8c41920b100560f8801500a50a0627280f884fb016c167427b91aa3ddc7868555219d09e60208f0c8237195c08d426b894a03e2134c357142d09862448f2284bb0524550417f82fe4a1212dc4cb238d09663728ff884af3c3446a8f470ae509568288eaa849f03d43cd42458dea3fe207ac0f5216e03d490a82ce847706340c390d481eb093c07a925f04760fc45b6423b805a145411d84ce81eb00b428a80f5048a133a07ac24f23be171c016825501ea2db4003865903d60c047ff81351e121a540e0854a84ab1d14016424f84aa00b4122824e84ab00b428a84cf049f1d145b24245805a08ee35384bb03d508de2e087f2846b02244aa864b12e908c610c83e6845b1e84175422b894a293a111c4a51465087e50a89d8843707cc7eb82f8840b195c003811a801f003c5714027801e009a100c00f0cf500b6007802c83ff003c42c4015801e00520f8c00f120d07b6007867c83d7003c34141e7801e1d820a6c00f02990036007800c83a3003c3af41c7801e0a820dbc00f13bd06d600786788367003c5b74197801e0c720c1c00f04a905de0078b3a82e3003c831416f801e08ea0b6c00f116d0596007870282af003c11a4153801e1e5209fc00f0d0904de0078792826b003c3ff4133801e0aa202dc00f00b504ae0078e188237003c30a4111801e08da085c00f0fbd04160078ff6800b003c0024101801e2232046c00f011903f6007841681f7003c13c40f7801e4892073c00f20fd0386007909281b7003c23d40c9801e4322061c00f0cdd02fe0079088815b003c73140ab801e03f2054c00f0b1d029600786288147195c09640a18d963b643278950813f44dc135409d83ea3e0a04cc00f0cf20b3a048c4b91301022e31a862d12950226323936a80df4a14981405f801e442a029c24f24f9010e1a2891e807f172c3154033842e103200bc5fb05a5004e0678ab6801f2f34007806500d2005c257803e801f003c5d380ab0026005c15991d51fb2117c01983c900fd00ce048800f006630841db803b023e05040a3813b16c62fc45bc80ef03ee1d3a019c0170a6d004e0488371001e00cc45183ed002e13e427b801301ee30945d38c1b015604c40828c1500861224228936916c633340298017212e03244a94053801e005c0088bce8087003c048827d10a617f40fa8bdc8067004c019800f002e13e427b801301ee306c08280910c3e189c021848908a24da41bc8b63261a2baa021c091001e004c5d38c1b020a30541af804b026202ac61283b7007609f42fe8bdd03ea017c3c2878106fe010c22f87bf0a6a0e72021c013001e005c27c84f701ee306c0828ac115f6123c0b2894a8067003c00b84f909ee2e9c60d8105182a012c09880ab184a02441db803b008600cc3c385fd08a24da45ee8b6303e207d45e082c30435004e009800f1841004e00b844f002500fe06d80170222014c028804f001e13e46108bd1182a2bec01f4043802e13e427b878715322a4c54e4033802e13dc27c8a8e80273094007c013001e018c8518f048027003c0328069002e12bc0218337001e018c00f8e45002600ca021c043001e007c8ca80128087003c00b84f709f221544288849109a00cc3168fc10c9214d424391148027003c032806300ce01a400b8589002201bc19080128067)))) (q (q (q (ReplayFast.packedGroup 6 0x58e1448f7682bf072408840618c5a0182060c1310f7d002600480c0811f002404741478012097204fc009013d024e004809281470024051412d801204b2092c0090fe9005e004801681ef002421740018012000204cc00907c9025e00488c280ff00243c740698012432a033c00907090196004890c80c700242d8405180121082027c009012d013600488fa80670024475402f80120c0a013c00911bd0096004807e8043002488e86a50dba1b5408085ab1206139437380070ba2008470f80251d2100860048101000e00841b3844d01560bfc17e83e4804b07fc07b836c80431334019401fa2aa12dc1e98a0e8013009c004806300d2138c21b40098012009c032806300d210dc00f81ab00ca018c026804f00ce01a40cf84dd1341007e004801f004e00bc0a386a30042009428c91c70676131c0d4844d01321bd200fc027107e0194031806700d210dc02884e7003e242c4418909066213744d088f3024a052c30085650ad1007e0318069004e10dc02884e7003e243c2df8885107e138c26e88ed134a23da00fc051110220fc1988051004e018c03484370b2a008400f812509ba058a092c06300d2009c21b8009107e229c27181a111820312028c02700c601a421b84e700c6009c0048051009a019c3798fbf056e0a1c00c830505f621d2011c21f0cc100260ca8617003e20fc0af919500460d2c013806300a20084026804f00ce01a421b802f024a281c4d8839b236e0d0415f823d020a291c3bf82b500121dbc576415f804620fc0d4848b024b009c35d40238696009c031801f004601a43518437005e0f6c20e85b501520494141815e824b20fc00f91950359009e30b883f009e049401341ad83522ba20b4c0110d8d057e1aa822482a31f3c275414f8c9e33c20a3c051009e197c1ac82ec824f057c3238254824b0144027865906020baa08ac2b11f2e0062078c939150e0cc44fb40db924e24e44968455125d03062dc80a90432201a047c007046202b41674083a6d21f5a035c06b0d7d01f6158801880eb196437585150b5215346e08511037a3baa02cc0db1d6101563f68106809345042e98cd2806b47540208e3e806301247c04019806a32ec1508035197600c46c0807d18ea034c02c8f0b0032375c03a8d1f024603cc0b3872707da106c6e98055210501f601a8cbb00fa477a02cc72d0062360403a8d1f006a32ec02c82a0803300c46c080751a3e00d465d8019078e05040a38cfb1b8e03bc5b087330e5a1cac3b587210e7e11d40e988f51b4a372c7f88c7480eb080c01ac0751a8e00d40188d8123b633ec04780cf0322347c2248b0e806b00d422f80751a8e064468f80311b02023c06785ea806b01d46a38ddb0ef631d425f808f006a0aac38b4035818201d46a380311b02376c3bd8c75010600d40ca8dcf0322347c25f8dd70262023c0228019081e13a4800891b1dce09c44148db91ba6078423081ad167e254408a82bf072a1cb467d80ef0df1030603a8d47006236046ed877b18ea020c0ca8dcf097e375c098808f019e2f9c5f18dcb034e004c05d892d125e1d04137827302f23c2c11940af88be03e2047c0751a8e023c0c88d1e811f01d46a380311bb6023c6e3877b05b9023e0188d810246376c03a8d47019e011404791db1bae1dec63a81751b960b1c6d288d715c2421c8d183b11ba21ef46e9408f80ea351c0188d811bb61dec5f640758062360404780af1a3e03cc078816900ea03046e58da51b8e00440f7866723d103c60188d81015e347c09180cf034e02bc68f8031024e3602057d097011f05240188d81019e33ec5df808f0e421d04587408f99f600c46c0812902922efc38e80311b0233ec0a48bbf019e2c3c05785cd19f600c46c0808f02922efc0928d1f01e2021c5f1873f0e821cdc785814f02a210fc8e7931d053e3b7463a87c70e4e11943bc41258062360409281278e7e1cac02c412599f600c46c08149177e033c58740af8062360444c87190e5e02bc02c8d1e818300c46c0816905a502be84b80311b02226438a873f0292033c67d8bbf161d01d60a480311b022e640b482c71b950166091905c8063061c68f8181031606346a38cbb1b9e03cc0188db904e2016438c872f0ea222fc5b081e51b8e33ec1618da480b3061c68f818b0302351c0c68dcf00ea00c46dc80591bae051465d8271050e117c0438019186e224406080cb18ea103c55a8dd3079210dc256839724123d044394059997609c422f812708c241746e987330e621d5438d8c3700b2075428d88288063049401880af1bad00c6092803100ea117c0c38d1f08c2374c0ef82c4824b01d40c38d1f024a375c23083bd1ba5049603b8f4e815f01d422f89dc806300c46eb807508be2812018c07508be061c68f84611ba600645f48419214200c40f083eb074500c601881dd074d01d60c08d47030e347c0a490a1242a0af45af4019815e01d46a3801905de078c0c88aaa815f01d456c8d4680eb06bc03a407d880a376a03ac07507da052400c8c7519623604576812f0e4e3c2c3a08e6480eb02bc03a807d083210ca057c0af19623602057c07d00ce01d403c81e30032374c05781251a8e06bc63a820b247632ea105c0d3006a04bc219820b081e48346ee420b809610cc21c840f2196416c38c870911660ebc6eb92f71ba106be6ed807d17d2) (ReplayFast.packedGroup 6 0x15e0f1810502860092027c02f1bea004c694846101be107c0c5802f000a340c0098d29004637e456b92fb08022b3a01dc037005e001468180131a52109401d804f01be0ef42198df908024bec56b404f807610940178df5002634a40028d0301de048422f8489234a37b408387250f12037c1de91b508660d741f682d48077064c1de800e806f02bc498802f1bea004c69480051a0603bc01b849b126200dc0178df5002634a40028d0301de01c201bc02f1bea004c69480051a0603bc090805d077237ec01181251bbe044c399872d0ed61c844e1849505ed00c601b8262805f00c46ab802f1b220f2400780131a52006c02b402f828a0f242578667079203a40a28025005e078c0098d29000a340c0908ddf23ce2d82007cd57000a340c602800f13ad00c691f803108be004c69480051a0603bc09081130e561cfc6c8803b11ea320a01dc77b1bf100c615980310c7214547a98e3f0f6100c69008df8800b485403f8d57009e00c46fa8d91002634a46028df90076320c042845f08c2020c6f888290caa00140038692810b2cdc3968f0b02460214393906d07da12c4265404f809e01fe0038df9240212fc4ce404f873637e401dc9691ff2439a018c14109aa3014238805a8037034c06c8c82801f003c5e14013830e364407e80cf002637d46fc80b70126064416b8d571bd2066409c81311986021c1428dcb0036013c6f68dfb007604bc61b8719006201fa049cd91002637d409880cf01fa377c0c88d57033606646f482c91986021c0d380bb050a1d0c2078dcb193237ec9888697117a491a009c1990322355c6c880fd1986021c04b8d030252004c16b8de9050a024c6e540138322355c661813b01fa004c0cd8de8825f09c403f40978322355c09d80fd180a066c0cc8de919860aa4009c0871b22377c0978013050a09c46e580971b7904166ef81ef020a36aa067c0cf0332330a07ed0970322276207dce4309a502de1da83b9076205946f68dfb1be2100405b841903e21814369843081b3301406b80cf1b96330c8ef80dd0b720ff411f80fd01f603620b7d1c10ea60792082cddf180a07a40f981f71b7a372c6fd907902dd01fe16d8dbc802f005c03f8605020a32620b2c3b1076a37c41b18dec8093100c1e180e5009205948a041fb89b203e200dc207078603ac00d409783f6025a047c08f0489076e5bb8936839f06a430692f882b30fb42f18430829f27848478e0b023a04641b59252825b09343f292890baa074208ac69f0a2d027e34f83d5046d01663798114804f009c51e812d067649dc0038a350b521b1c0ac814902aa132c02c83431f7e44dc252886b00c6151c04f85cb08c628ca04fc9c5088e272202cc007067616a43638159099604b451a834b000e0cec0e7882f0fd605243f3843b029e055493b86a31f7e44dc04f886b00c60e042988547071e149c40180591585056619d84a8825b290c013911f1479009e01392b70506000c2654027946a009c9698a37025a1b9451f84e709ca28842b58a32804f009c51a815903b6290c19d8e430bc6082c0a484a1043e0d0c1448204843f1a8c3f3843b0fee195c519420b86760c8c1938343043a4d8c41787cd016a16fc4bf85990bd1076e0138a3882b3178c51c833b0dea390a096c5e30562006405ac55312fd009e0138a3509fe178c4bf8a43016a1f340968a3f269a141c96984da825b164c27986e5155e26ac2e1820d08b628342da912c816b1f1c2a74027804e20bc1b98222804f28d4096815912fe14cc51d86550a6216fc2c984ff09e61a8c3e6820b141a16d401389ab041a217c510828b1cbe087a013c21d016a0d3c2ed81db004e02a2105c7cd0f3a164c27983d308b6438411483f482b3164c0ac87fb1c1e1f0c9b183730c8a0d0c105421f8d460cec088420b80ce28ca0acc5bf21d2179c9328a0d0b6a25fc510829507b622944d5412d947e164c2df933f0a7a3a2a031c15900c621aa07bc6e713e903ce096807b01ed03b63168fa281931bac2d4830114d5000e1f680028087248479d89228007000c2f18ff9067e1bd41028659011e0c047ff909706aa08b2001c0030bc6198c35180071ff20cfc10289fd01cd000e10f8043127a178c351810501da103c2db80071ff20a0c19f82050dea131c84b81570cce196404783011ffe07ac8c7814d0192039c1a582eb1efa149c427811f205e32fc2718e590056090c12588410a92000c521848913a903b627180f8810720ec041878c80870cf4021408f8cb22aa2021c21f0416196431c86670b7e1a8c082840f0bc616dc11386ab1ff2010c141833f060208147ff81eb1172131c7be827d212e032407381b908760d0c8c782eb023e40bc65f8531109e03b472c85d909c6023c121817101f20d74420824b0a9207cc17b87650e9a1ddc00180f3044a0ed41be82d50c6e1412079c335134626ba001c1f305ee1da414b889b234608944b591e9000603cc6ae42259a4a2cbc6a840438d46041448d80430416196431c8283067e0c047ff84c71efa09f49a3892b037224bc4998531039e164c31b8f44843f4c14350820b8bc60912102cf770de9080e54f928083ff00cc0ee41df85fa071416641dd8cca06da0eac7b506ad074e2c286db1c3d06f62d486eb040a3db208ec11d256506be08284ca835b049456941ab8c0601f20d4c5cb2585)) (q (ReplayFast.packedGroup 6 0x273c4d5814f06aa07ac0278a3a8163137403a843100ea044c36486f525e101d60fd811309ba02c401e86cf098e06f403a8a0b141a283c50b8f6309120754416407589ba044c0fd80b1007a131c0de8515067e1b3c0a181391442288c494897d0c2220bc99b8075144d04e61e8814511a243cc51d40b1828607ec08984dd0d4604cc09c8a2d1442288c32380b10c2240f40a789a8827307ec08981330896054c09c8735131904e609c8283067e131c07a4139822607ec26e813882a707ec225811309ba001c0a98d5b002224ac49689391ec620b43da932706ae24d20a9c44b027218f450d8a0d141e39bc41687b5264e09a20a2c3d10b921a744968a4b13023b4c27a820f0b4a38f20a1c3e9123e044c1f4814313ee13744f385c903f627a486881a10059050e26e83e913ce07ec089803d098e06f44f488d113d5044e08981fa827738fc16c41138226137c49e41138226136426f8a53000e356c2638a43027600f4008413b89120a0c4c884dd14621a8c542859909d61f543e987cd0f6a4a041ab8f97029e29fa089c4df143e1374521813b150a04cc2cb81131462294c7cf848914ee050c4c885290a62142a0a1c4890c7904ee52184dd1462287c0998a53091204ec31e899082770cfc07a4139925224e41d4892a82631b9432989fe81c30c0432c80070d463ffc070827d054a0bac2d78b010f5d04be37a8018825729644d7811982320474274412986e63b645254125944a28844e78a22816b02d451e4123852a266a090c159124d044e2e085bf1461042696d88c4820f194455140bf9e7602fa082d2b7048903fe0088efa81830cbc06040fd82ba279207dc085003103ce2ef8e8081df1b54073400b808a00e438387090e961c6400581be81d71a2495f40e1a12e3dda06fc67701a71a2c13e40cfa6d2028a058d3691c6d029694090d324c9028e3188647087e2a9c3db82ef059e1e9c9584095a2aa110c3e240798a7a18bc75583f7101a06e43d492b102c101ce6a7859080cb018c4a084e3023224b446680a080c710d43048114809b06c40fc87a10da6072a00fd277003e01e403280d306420d2c254822100e605740268001035a05ec04a404d803e001c007401f81460194026802d04d6020c27587d11d3612a40a4815d00c6007c497406382aa01e406980a300ca00042fb86a900c60802051c0e9242a428c16740798cbe1aa400380a50ba200844e683531f7e387c19191370dc605b4431857f0bee3f9a032c321000e0192039c0eb019e2b42031c221042e018a026c0d3000e013403d8073061202c403c80a30bee478a058c6e915ed01e6069804d06120b3c09e8515016201e206dc0071e1a17dc9a340b1884e02c203cc04d06120b3c16680d31c2201e406d854d039644dc0ca90c081b704f403c86a9111217cc1608001040210041108fe6809b034c0268557231d01360268f770cae1aa4070404d81de00941e184291e4e037c026927706423844157822101b622aa077c0070856037c026805e81bf13a413b8f3e81b71aa40f681b515a60c82069c0d31eee034c07f82ce81a705040698d6a81b307f40fc82cc81a71964354805a819f081c3f140cd82820002065c5cb0b8a246c0a7893481830d040024037887e1edc40587a70c624da45538eab006e115c0fb82bb217d02fe2ca83d50b82272c94092e50826104427584ef03ea03441d980c08177193470940b78c6a3ee43278f63016e20ac82286ff02e6401a05bc7a70f2e383c4108fb28163134c0004055880e015204bc64f08821edc40d86b30aca159c7cc402984c21f6a00ec097016e001c35f85a91ee20a0c7c986a30cb20c0446a8f0d00b6209c6c388b10396397c01482eb016200740c292f5015d02de04b80070d7e16a414186c300220d54057c2b103b6006204bc6c31ee20a0c7c986a30126025c0088926812f001c35f85a91ee215f405780970d463e4c14180931ee202dc0ac84dd01b502de00386bf0b5224da057c6a31f260a0c04980110d85025e3518f93050620ec049c6591e1a016c4a74087800e03ca042c091149901fe30d80128013189400440718ae2063a02ec20900d20ada02bc6590a3d0156072815a809f18841cc40478d3e05e201bc69f03b100c60cc819d006200da01dc1b7029a00ca01bc037030e425c5b64037806e03740ce828321aa062c01686f7175500de0ce818b16ca0664018d0d5002100be03980e68037195c53240138c42039a007c99d09990016002800f00363642007c005019630140c58cc3019a03446418dcb001e004c8508aba802707440a9823f017d003e2f8812b07fa079a002c0131a5200146818057001e008c5a1400f806e00ec02b80311be20ef40178df5002634a40028d0301de0484074843307da003c22f848d1f4a0e8c6f6835d06f61e043948108801f015c0098d29000a340c56b80311be20ef40c0800e806300ec0178df5002634a40028d0301de048402383b108c2015c018805d01d2013c6f6805500e20fb41c1407181ea10c202ac02f1bea004c69484610762001468180ef0242127485e805507da14fc3398dfa80bb001468180131a52008c56b4057805e37d40028d0325f611446fc840101f60e3201dc03b198600bc6fa80131a520014681840f00ae10643918df080af00bc6fa83b1083237c2027c3c300ad00ee01d804f1be1) (ReplayFast.packedGroup 6 0xac89786eb131900ae031802b2636000c02789850a2a0cac37586cf00060194328806b132a12240838427132501ae2208009000625fc4bc8c610e7a0d0c3d9846880cb000c4c440638006013c0648980809f000c4c6402b8006012c4c140098012000c488400992560194004804f0dca24b432b802b127a018c19d814680c7019402786eb126e1664372893d0b7e00ac004892d123e083c03184e31251013e032804f0b6a18e4360800904f224b2032c009125a138c494893900564464498404f8056012c032804f0c721964039834d0dca132c035407380e624f2027c04f00c901ce032804f00ca249c00486590da20d0c033892c80cb247c004892d041e24c403989270b4a10fc351893d0da23bc41a183451d3e39f448d80cb10620c0499f806480e724c4004800300961a8c03986390dca01e40ee83011eda006c23685af054901e637292ed0dca40040018075856203ea039c009125a249c03a807900e616941dd893680f301cc27a85a5150227dc2de820f022a4d5203ac65f124e0f4c21f84b30f8e222c0398a8114f6175c296936e80e7012c2d486e71ed9013e02584cb021100de0cd8fff06021964152835503863c245808ea48053104c20880a5244d0026498804f127a002401b89390dd624dc1b98029106100de027893d0c9e012c4978931091e24ac05180370676247a027c04b125e00243728939126215ac27389288013012c4978009068624c422f804f1dce24d432880731272123c55189290bba492a039c3431e7e24dc5f08f0c809f00241a18519127a1a8c146891b029e032c327804b125e1104498845f014220b441887b51e4611a40414009801200aa01dc003027500ce37580030d4623542a6809280130024019803b1e2a249c9728427125100ee74f87db127a1b9c73f4033801200cc0018911041e083448f891b0676385a019c003122224dc2cc869f001200cc3b988150fb624f401d832b0676247c96384e712520f542e085768077197c0038131117224ac9688938806724c4014c261125500264958931001200a4015c04b125d00261ac893c80070cf401980030012012c351802b03d5000e19f80331eee48540398033067e3ddc03a8033158e0cfc141804f007618e43338009044e012c35184e90336067403c865903d63ffc1808f09015a15743d0810d06da132c2ec902f0306000c57c85490436092a03cc28300961a8c0d74073801224b40398b0902060a0c02584cb00662b1c19f803b12621a8c0f580031efa10ec4b9894912b2259432787b70c6e1e9c822407580e62c2484b90d5006501ce1808032809f3fe401986a3067e037a01dc259006700cc0259304806700cc008803b00660024025883b009e06847fc8e11089601cc03a8a45146a297452b864b087a01e452d86e724ba29849ae89ae80eb052c96f8a331ede0a3a039c44b009627c44f489f713d627b4051807301ee27ea037c02b0185013e0278009056600cc2db804b0d4600b400382831ff2091408286d50db205c442083ff03060442027c83b0012112a01dc283067e3fe429484090bf200ea019c04b125e002449c8ff900661b9c11a8083067e24c402780a31279013e4a1894d08820542019c0091272020c1228033007624ac004892d0882192c19f8931126601e449b403b848a0a0c19f80070b6e1a8c29481c91ffa10241048e15042640bc32d80e702c100ce004892d0c960cfc498804b0d4628d44ac843d00f2197c0af8956801316dc351803b001202a410c821503fd00260048ff9067e0a0c35187c103ba19940a68033014e2d2c2f7918280771994141804b009e1a8c19f803a80130cfc3518657001200ec141804b009f0f8426540098cae3fe437586e5067e0a0c00386a303d60c043e081df011e3ddc1aa92cb001204d48f1814d0a4a0782025c4d9009e012c496404f83f6044c027804b0d4604cc0378075141e16d4263828313a626044f58599016204a40d4814f135902c641788310f9a1c0486f84eb0a624b2203ac06f009e012c09985970162260419f8007009e01d408986c90d460c0432c808f04fa1a541a181ba8163137402581331446044c02780750d46089c76987990f3e383c4028129226602760a7808480df137402581331446044c36481fb00ea1bd412280ff1302112c31e8a0e809f012c03a81331499012e089804f00ea012c2e4864f03f6233c51e404f809601d426e8a2a809702c431c804b1ab6013c08981fb0676273c4f4404b88be044c26e812503f6013c089864f0f8620c4380882f0f9a1e943ce85bf0d3a1374090806f07a213bc76989cf09560fcc89990e907de06940d1804b072202741338aa5147101be03a89e501fa0cec7b2806f250a0ac442e824f0a91013e089864f0f8620bc3e6879d105a02c403a84dd0d46043c09c85990242050c9408ed3103e053c1aa81eb009e285a0a1c11309ba117c092413988be044c26e8125021e1374090811303f6193c3e188310e0220bc3e6879d139e13ac2778a0d111e224c248848d034a165c89990e91b0638cc04e8175062d043e0878139098e1374141897c821f04e4058811303f6193c3e1882d0f6a20bc3ad84dd060219645108ead021e4354175834306aa073413a89a88273131c09c81fb02260a0c4e7897e827307ec05881130c9e1f0c41787cd105a1a8c2cc9281052a))) (q (q (ReplayFast.packedGroup 6 0x2c19d8009002a4b4c158800d044221ac0098027170641f427389fc804f000c934801c802700740a4800700160cec7a980150dca4b4c00985b50096009c0158003010a180c04a852e803b002c00a85b5202a274a00ac0030056002c00a821d0676001c7a980e10de90056005833b0641004e005833b000e3d4c009800b0696019a009c02b0cb90036032800b8056002400590a1000e1e6c62184e7001a1bd40088f52801b002c07490a3196242844829215247e000c45890d50cb20bac0d88e5f06aa2c040f0400b801a1d14005400d8012004400684e5001a002c025806e801b012c003802b0dea003c767400b8016004c0068015006600bc01580030ab6001c35180ee802b0024019800300560ac42ef86a3002a0072019c0070056002437a86c11ea6014c1cd400d8016004c006802f80560024001847f05964c1a006c0030056002c2ad86a300fe0032009c0090022004c015800b001200bc33a8249116100be009800b00121ae40198a068027002c0048011001a000c015855b000e1a8c009400b800e00ac004800300961a8c0058019005e04bc01a86b90aa249bc15f807301ca074420e84e904fe478a01ac00b005600bc097801900121a8c41981570016000c0048549003200bc015812f106600d435a80dd000e425c01b819e806b00ac001806d0b6a0fc2017c00b0032002401c85491066001c35186d50db200bc01a403980121b94008400b8076002c004800301ba00ac02586a313ea2a5c4c58a5b065a018c00e8d55193e00e413689b300221b9454289bf029e29e201cc01d005600240258a5b0522356436e8a848017000c01d90e7001600e401e803a807300ac00480030096180c0a5812312f1002e004800300760374026806b003a013c64f8d3701a2068c005805d12ee266c43482990b32000c06e8c9f008a1a8c0e880e5009216ec7228d5f007202043b880b90f9a1c6490785e48017002469b81a30006037464f80d1003a00ac351826503a2481407280490bc210dc6af827f21360eb402a8d671a7607d4280800a80d700ec031c00321cd01760278003052a25e403181cf1321013601d80030056012c30190e7007b000c02580dd0d46007401e86e506024abc27485e103a100f600e80070056002437a835b090605a201cc04500120cb40a58071041e026c18c861305760ae443e83d907aa0f5c05e84b50e321f1c37d8759007208e201dc06b00ba00ac0048003009600ec54b804d131500ee01d8009140e0afc0018079029601340418991007a0042041c0030012052c14884a1068639f44c040798076002450382c7057e291c46b802b0006012c35181ab1306228444e8a5504ca01e414d804d010629840d1816718d646fc0a792af14b229140b783930a4501ae02e80090736000c4bc805d005627d414a899b0012281c03c806b002101e615f803d00f1020e0048a07058e215a03cc011001101ce351815680bb00ac00480030096013c02e898b12f2260c0a580630dea26440e784a112ee1db44c040638006012c4c186e509ce26344be911912fd0176027804b00ba1b94273806313ee27b44f3856b09ca27aa031c6e50012018c0a584e50dca002458280070d46004436a80ad236e112c4714063805600240258a5d14b613945f08a45091e0044420405d80122c14003802b0006012c35186f500ba180c5308a5b0b7e19641808355029e4abc8c0805b268e296452281cd0a623b6474b829280bb0024031832d00b9018e01586f500122c144fd89f5052a018c4cd406b93f6018e01589f5000e1a8c32c830106aa053c957918100b64d1c09489f3039a14c440b405d80560024025805d150a0a444df8b21023229e202ec02b0dea002458286a300c60174184807f0369018e004814b00562c1400186a30e7a20ac03184a1013a04a2031c0090056000c0258f9714a60a3c3e58ee1106a0d0c84b80c680bb00ac001805d255e3e5a02ec00905220d0c73e404f805600240018281018a2b743b686f4809b0024503839b058e0ca201ec007053a2bda01dc39b001100d600186a3016639142da808c806718e401580030d46156c93e80e300ba16d47a9812d0d2e29ac01d402ba63600ac333800900061a8c008802d034200cc01a803d0296073c067897f13560cb40a789bf147500f6333883b009628d486885c50b9604aa01ac0090cce00440c0818d0646012c4f680090cce00440c0818d0646033c4f44033801200ac333802d002206040c6832313f6002433392e103020684025803302962982019c0090cce0044001804b006628d428693691aa500ce333883b112e290a015c02b006600d43738a88806b002401985a9000e004436040338d4600240018035006617440e88a010dd6194c0438515027e012c00385a91e7e065c50340338a2a1bac01a803d0d9e00ac025803307be121c5308a7f1462041c529403d8cae010404340358a2a1bac01a8f0c806700f402587ac805700ac3758515000e000c35186591e1a3d2c180803306aa016c78482d1006a0abc026402b801200ac027832d13ee3d944da85cb0656012c52e806b001200ac027832d069627da027c063009d01ae191814908c608aa031c06313ee019619d8181031a0c8a031c04b14ba0024351814b137e073c53d814f1369013e0168008805700ac02584cb000600f44c6402b8006) (ReplayFast.packedGroup 6 0x446401388d30a1e00ac88d84990f461ff440d80d70c263afc71c807b00523f6a009c83b0c5a158c00991191389007600e803509ca293c07c8699146900d62728034806f1654013928a806b00742738a2d002a1654035871f149d00be7d7892a801b01840068037006a0074247935b009a14a42988127005d006e0048657003501962ca92810ffa1bfc0138e711469011e32f8046802b178c00a4003a686000a02cc077000501562f180748037006c00140018002000a028c5e30355007e00f8002804b0094001404f8bc602ba024c5e300b100860108002808b03d4001402d805a000a021c54b000500e604c800280673c9c00140198bc6013a00bc6a9069606240f54015802a40ac00b819300c9005e00a800306a2006414e807d00a2197c00b803300860c0486b4033802a0d4419c8018802f1aa400b401589be139c0198015135e000c2ca8015135222b44d54033802a011200cd0db02c6014200ac01504ca4adc1584015803201cc26f8003002a099402a859515ba00640d082951306139c4be802b804e3af200cc34d003200ac00a4031907220f405f89288057000c14a826509ce137c272819106460cac7df800300aa260c4c0870d12f9006600a8019226e1a04195814904ca137c2728fbf000601542ca80788033006400184e50326137c273802b007a24b4497892900de1c32015c4df007600c200cc0330032099435484e709be4ba427286d902aa00ac22e909b03c244a40759029036900ce0288018802b005400c80030b8601442728be1231e00fc298832b08e500561a984df09ce000c32f81011f7e10ec01c801500923b742cc8202803300641a680708033139413292b7000601d4019806d00322b7434c80b480ff08ec008406586a203ca019c65f00c9000e51e808114b6000c019863500fe2a148938a4c80ff10fc001807f006618d454280bb1c6229e4415811d035226ca001c00309ca2932001c03314ce18d403f808114b6139c5158f3b1d3e209439c898b0f8a1e5c1ac848908a6041c1b88a79000616cc7e08a70810304cc526808109be2a12040ca670eba00ca03fc03314ce01fc542808114b6137426c8a2b149a02dc49b4081806601fc54289f50c6a449c2528a4c80ff00cc4fa84e709be28ac52d88ad0b464adc4c5407d8cbe3aa2038c4e504ad01be195832280c3178c02840478cb2014a021c101009500fe1a58162804f3a6c37f933d1db900264968043123e00f449e80091236009c47c8910804f002448d891f007a010c49e864f207a20ac37f882d0f563f0449985290a6224c4013830b062a24dc39d8938804f072401e891f0c0e18b401f893906563ffa004c03d008624f4004892f26ce24aa004c04308be24c403080270216084c02381c71272002432a801a804f009c025806e80c3137449b8043127a00f448f892902423d8c41586ff00c2244498b892a80c33d8c41787eb08fa24d4581936100e1011e01e810b01da249a021c91f00c2010c32988111236084403e84e7007a24dc49485950b860d6477384df126a24bc27a804680870d6403e84e71262010c540893f09be15ac4ac4043807a24c402186991295010e01e85951262018477384e70c5a192c24780430d5e20843d5866d0a761a644a3407d80c24bb2038d2991265018601e893100e21ba449c864b091e139c49484df125e018408389e30a6215bc49a4071926200f449b86991255003e32b80071e1a0c04099804104fa003c613406f80de196400dc01b0096009c7bb84c31eee0c047938077073e016c099807c803700f400d86e900fe0cac02e80711ffe1cec49981330372166c319892f0d5a389c96c881b125214c470783a1045d01fe00d86e900fe01c4180804101b501fe00d85f700361ba4038918f0266034c03ec03b17fd006e0068efd000e00047868301003609f2021c0271262010c494892f0d4a0cac32f8133022224b40e486990ce22512021c62d0b2a33cc40d8ebf008624a403dcebf07aa3b7425b860f0622027a03cc09100aa180c876915480eb014403a40778c7615349a3407382fe3efa038c04f0002014a037c053000901b602a807c8007000c98f405980060162035c00301e101a6001842280cf000c55640658006128a031c00314e5017600181d680ab000c7af405380061bc2028c0030ded013e00186f2809b000c53a404b80060d02024c003131d011600189b6807b000c49d403b8006133201cc003145d00de0018a50806b000c545403380062a0a017c003148100ae00192008003178c113800106020b3c0158251048e00bc08f803300f6196408b8f4706aa0bac3d085cf092e0da40bb403380060c0433386a7099a2fcc5ef8b2d01aa086a017c4d5004b0c0406d4001800600ac163827b0dd207040e283010cb216b4003909705d600bc07380250b161a9c03b82ad1c7e097c2668051000100be0018141005e1a5426984cd0216152a012c301005607140038069004a0f249a3402f827a0332015c30101b60c0418682d0804f000c197401d80062a1a00ac00314bd004e67988230f9a1e942ca911b04ce183c42f400d80060302005c00313d60cc45284009925a24f449489351cf2249a001c04b0016000c00484cb133d00260ca800b0006012c12d400380160cec003804b0b6a3d4c00a81d3003a000c70f86d70365000e00e80030056)) (q (ReplayFast.packedGroup 4 0x30c26f8be11b3600740348ba2803f004c03092150266007401d8baa801b0174035800b0af2003200ec0130036018490a88dd007619fa00dc4a91d8200fc93b815d094a00540a4805300a2015425080488027485400d861d005a0c047ff80451e1203640d88013028200e2009cfff0602001c9a3805900261dd2001c0030059006e90a802d000e1964180805b268e016402b80138602000441b92af00864b2a007c063140d002601e801b00123844488801d0b46022c00980210036002400e8089224e24bc7e2891b0b963ea4007832b003d008600d892c803b006c49680130036002400e892f012e0cac01f401d8036005c004401b80361364497401b894a004c007801b1272191c0174013802624f427280088027003c49e84df125e00844938fcf1255003e01e800f125a004c40c892a8027003c0138008801f0074007801d0026384402780290b7e004c01e859524ee0cac91689388053004c013c0151279004e009893d007a0e1c49c4013923e00f409984e1002500760038019002a0024030811b003201843338015001224c401e8595125e24ac8668823103620943d287cd1d7e1c0427080308027139400e862d002620ec4339344802700742728013107605ac7d0850e80270074316859509ca0f542e0801304ca20ec2b1803700ca) (ReplayFast.packedGroup 3 0x2400184a50696000412b800480070004001807f002219641808f0d0e8a002c00740018002000c003801900c2011c352801509be0d6418090d5009601fc36c8191001a22c403180670482094c33a813702f90036000801906b20a240304001800212941a5800306721aa400380110cb20c0400b805f1e8e02ac5f580e70066253a000c003009600140008041004900160088003800a3ddc0068003000a42dc167400d800a0b3c7bb8061216e008a001c00300a6008a002c013000a1964180800d00320d6445c400d8cb23c34005cefd00b50016009801b242a018441d800500d6007c005800d091e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27567 : (runProg 6 (evenMask 217) (s27567,get4 s27567 0) p27567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h104 h106 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s27567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z5540,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z1961 104),Z6562,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2914 57),(R Z7802 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z175,(R (R Z4372 u32 32) u96 96),Z175,Z175⟩,⟨Z1163,(R (R Z5647 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u111 Z2234 111),(R Z6844 u46 46),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3091⟩,⟨⟨(R Z436 u89 89),Z4683,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5845 u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2576,(R Z7133 u46 46),Z2576,Z2576⟩,Z3337⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5118 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1744,Z6238,Z1744,Z1744⟩,⟨(R u117 Z2742 117),(R Z7433 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2013 104),(R Z6694 u46 46),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u121 Z2937 121)⟩,⟨⟨Z250,(R (R Z4439 u32 32) u96 96),Z250,Z250⟩,⟨(R Z1206 u32 32),Z5701,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2276,(R Z6931 u64 64),Z2276,Z2276⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z548 4),(R Z4815 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u89 89),Z5986,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2635,Z7243,Z2635,Z2635⟩,Z3413⟩,⟨⟨Z758,Z5231,Z758,Z758⟩,⟨Z1808,Z6318,Z1808,Z1808⟩,⟨(R u53 Z2761 53),(R Z7508 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z6744 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R Z307 u15 15),(R (R Z4461 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u90 Z1327 90),(R Z5755 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u111 Z2334 111),(R Z6997 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3206⟩,⟨⟨(R u68 Z587 68),(R Z4856 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6058,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2690,Z7333,Z2690,Z2690⟩,Z3470⟩,⟨⟨(R u90 Z895 90),Z5265,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1854 68),(R Z6386 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R Z7604 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4158,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1127,(R (R Z5631 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2198,Z6784,Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z371 68),(R Z4596 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1384 91),(R Z5783 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2444 111),(R Z7064 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z645,(R (R Z4887 u78 78) u112 112),Z645,Z645⟩,⟨(R u1 Z1668 1),Z6150,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2717,(R Z7376 u64 64),Z2717,Z2717⟩,Z3550⟩,⟨⟨Z966,Z5308,Z966,Z966⟩,⟨(R u117 Z1907 117),Z6486,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z7701 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5557,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z6602,Z1968,Z1968⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4422 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R (R Z5651 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2243,(R Z6862 u64 64),Z2243,Z2243⟩,Z3096⟩,⟨⟨(R Z464 u26 26),Z4716,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1436 90),Z5864,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2584,(R Z7151 u64 64),Z2584,Z2584⟩,Z3353⟩,⟨⟨(R u79 Z739 79),(R (R Z5122 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1762 u106 106),Z6254,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),(R Z7443 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R (R Z5603 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u104 Z2062 104),(R Z6710 u64 64),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨Z270,(R (R (R Z4444 u32 32) u96 96) u112 112),Z270,Z270⟩,⟨Z1218,(R Z5714 u106 106),Z1218,Z1218⟩,⟨(R (R Z2291 u106 106) u112 112),Z6941,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u89 89),Z6010,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2659,(R Z7256 u64 64),Z2659,Z2659⟩,Z3420⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5236 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1816,(R Z6336 u46 46),Z1816,Z1816⟩,⟨(R u117 Z2781 117),(R Z7527 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z5619 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6760 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z330,(R (R Z4467 u32 32) u96 96),Z330,Z330⟩,⟨(R u90 Z1334 90),(R Z5760 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7015 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3211⟩,⟨⟨Z599,(R (R Z4864 u78 78) u106 106),Z599,Z599⟩,⟨(R u91 Z1590 91),Z6082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,Z7343,Z2694,Z2694⟩,Z3491⟩,⟨⟨(R u90 Z908 90),(R Z5272 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6410,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2820 53),(R Z7648 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4201 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨(R Z2215 u47 47),Z6798,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3062⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4604,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5802,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R (R u111 Z2448 111) u112 112),Z7073,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,Z3295⟩,⟨⟨Z655,(R Z4894 u78 78),Z655,Z655⟩,⟨(R u65 Z1698 65),Z6170,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3585⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z6492 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7740 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6626 u64 64),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R Z5667 u106 106),Z1181,Z1181⟩,⟨Z2249,(R (R Z6880 u46 46) u64 64),Z2249,Z2249⟩,Z3100⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1455,Z5954,Z1455,Z1455⟩,⟨Z2607,Z7173,Z2607,Z2607⟩,Z3373⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z5126 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1770,Z6286,Z1770,Z1770⟩,⟨Z2753,(R Z7452 u64 64),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z5607 u32 32) u96 96),Z1093,Z1093⟩,⟨(R (R u104 Z2077 104) u112 112),Z6722,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z4449 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1230 u96 96),(R Z5732 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2295,(R Z6958 u64 64),Z2295,Z2295⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1510,(R Z6026 u64 64),Z1510,Z1510⟩,⟨Z2666,Z7296,Z2666,Z2666⟩,Z3427⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6350,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R (R Z5623 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2151,Z6768,Z2151,Z2151⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),Z4534,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 (R Z1338 u89 89) 90),(R (R Z5772 u106 106) u112 112),(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z7033 u46 46) u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z621 u15 15),(R Z4871 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1594,Z6102,Z1594,Z1594⟩,⟨Z2706,Z7354,Z2706,Z2706⟩,Z3501⟩,⟨⟨Z940,Z5282,Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z6434 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R Z7666 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4228 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R (R Z5639 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u111 Z2221 111),Z6819,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4630,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5814,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2507,(R Z7091 u46 46),Z2507,Z2507⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z663,(R Z4899 u78 78),Z663,Z663⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨(R u53 Z2731 53),Z7418,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3594⟩,⟨⟨(R u4 Z986 4),(R (R Z5515 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6518 u46 46),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u104 Z2895 104),(R Z7753 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u111 (R u104 Z2008 104) 111),(R Z6650 u64 64),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,(R u121 Z2932 121)⟩,⟨⟨Z225,(R (R Z4434 u32 32) u96 96),Z225,Z225⟩,⟨Z1195,Z5694,Z1195,Z1195⟩,⟨Z2261,(R Z6900 u64 64),Z2261,Z2261⟩,Z3104⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4766 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1472,Z5970,Z1472,Z1472⟩,⟨Z2611,Z7197,Z2611,Z2611⟩,Z3385⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5176 u112 112),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1787,Z6298,Z1787,Z1787⟩,⟨(R u53 Z2757 53),(R Z7479 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1101,Z1101⟩,⟨(R (R u104 Z2082 104) u112 112),Z6733,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z302 u15 15),(R (R Z4454 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1253 57),Z5748,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2320 u46 46),(R Z6978 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3200⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u90 Z1531 90),Z6042,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2670,(R Z7306 u64 64),Z2670,Z2670⟩,Z3445⟩,⟨⟨Z864,(R (R Z5246 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1838 4),Z6366,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2789 117),(R Z7577 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4137 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R Z5627 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2160,(R Z6778 u64 64),Z2160,Z2160⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z361 68),(R Z4574 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1374 91),(R Z5776 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z7052 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u79 Z639 79),(R Z4879 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6126,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2713,(R Z7366 u46 46),Z2713,Z2713⟩,Z3531⟩,⟨⟨(R u91 Z954 91),(R Z5294 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1891 53),Z6454,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2844 117),(R Z7683 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4248,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,(R (R Z5643 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u111 Z2228 111),(R Z6835 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3085⟩,⟨⟨(R u65 Z422 65),Z4646,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5833,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7114 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3319⟩,⟨⟨(R Z677 u46 46),(R (R Z5102 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1729,(R Z6218 u46 46),Z1729,Z1729⟩,⟨(R u117 Z2737 117),Z7424,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3601⟩,⟨⟨(R u68 Z999 68),(R (R Z5519 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6538,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2903,(R (R Z7765 u46 46) u64 64),Z2903,Z2903⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z1963 104),(R Z6566 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2916 57),(R (R Z7814 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4408,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R (R Z5648 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2235,(R Z6847 u64 64),Z2235,Z2235⟩,Z3093⟩,⟨⟨Z440,Z4694,Z440,Z440⟩,⟨(R u91 Z1429 91),Z5854,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2581,(R Z7136 u64 64),Z2581,Z2581⟩,Z3341⟩,⟨⟨(R u79 Z736 79),(R (R Z5119 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1750,Z6242,Z1750,Z1750⟩,⟨(R u117 Z2744 117),Z7434,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2014 111),(R (R Z6697 u46 46) u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2939 121)⟩,⟨⟨Z254,(R (R (R Z4441 u32 32) u96 96) u112 112),Z254,Z254⟩,⟨(R Z1207 u32 32),(R Z5708 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2278,Z6933,Z2278,Z2278⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4816 u78 78) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u89 89),Z5990,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2639,(R Z7244 u46 46),Z2639,Z2639⟩,Z3415⟩,⟨⟨Z771,Z5232,Z771,Z771⟩,⟨Z1813,Z6322,Z1813,Z1813⟩,⟨(R u53 Z2762 53),Z7510,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1108,Z1108⟩,⟨(R u121 Z2121 121),(R Z6747 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z310,(R (R Z4462 u32 32) u96 96),Z310,Z310⟩,⟨(R u90 Z1328 90),(R Z5756 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2336 111),(R Z7000 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3207⟩,⟨⟨(R u68 Z589 68),(R (R Z4859 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨Z2691,Z7338,Z2691,Z2691⟩,Z3471⟩,⟨⟨(R u90 Z899 90),Z5266,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6394,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2810 53),(R Z7639 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4166,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1128,Z1128⟩,⟨(R Z2210 u47 47),Z6788,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z372 68),Z4598,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1385 91),(R Z5796 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z7067 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3259⟩,⟨⟨(R Z650 u78 78),(R Z4889 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),(R Z6154 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2718,(R Z7388 u46 46),Z2718,Z2718⟩,Z3581⟩,⟨⟨Z970,Z5310,Z970,Z970⟩,⟨(R u117 Z1909 117),(R Z6489 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z7723 u46 46),Z2859,Z2859⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z6610,Z1970,Z1970⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z4425 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z5652 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2245,(R Z6874 u46 46),Z2245,Z2245⟩,Z3097⟩,⟨⟨(R Z466 u26 26),Z4720,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1447,Z5866,Z1447,Z1447⟩,⟨Z2585,(R Z7163 u46 46),Z2585,Z2585⟩,Z3355⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5123 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1763 u106 106),Z6262,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2750 117),Z7444,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R (R Z5604 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u104 Z2066 104),Z6716,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2946⟩,⟨⟨(R Z275 u78 78),(R (R Z4445 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,Z5721,Z1221,Z1221⟩,⟨(R Z2292 u106 106),(R Z6942 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3158⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z6014 u46 46),Z1500,Z1500⟩,⟨Z2660,(R Z7286 u64 64),Z2660,Z2660⟩,Z3422⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1817,Z6342,Z1817,Z1817⟩,⟨(R u117 Z2782 117),(R Z7530 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R (R Z5620 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z6763 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3002 57)⟩,⟨⟨Z334,(R (R Z4468 u32 32) u96 96),Z334,Z334⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R Z5761 u106 106) u112 112),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z7018 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z609,(R (R Z4865 u78 78) u106 106),Z609,Z609⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6094,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2697,(R Z7349 u46 46),Z2697,Z2697⟩,Z3495⟩,⟨⟨Z913,(R Z5273 u106 106),Z913,Z913⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6414,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2821 53),(R Z7651 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4202 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨(R u111 Z2216 111),(R Z6805 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3072⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4614,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5804,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z7077,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3301⟩,⟨⟨Z657,(R Z4895 u78 78),Z657,Z657⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z7407 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3586⟩,⟨⟨(R u4 Z980 4),(R (R Z5512 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z6494,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2892,(R Z7744 u46 46),Z2892,Z2892⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6634,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5669 u106 106),Z1182,Z1182⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,Z3101⟩,⟨⟨(R Z515 u15 15),(R (R Z4758 u78 78) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1458,Z5958,Z1458,Z1458⟩,⟨Z2608,(R Z7184 u46 46),Z2608,Z2608⟩,Z3376⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5147,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1773,(R Z6290 u64 64),Z1773,Z1773⟩,⟨(R u53 Z2754 53),(R Z7457 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1096,Z1096⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6727 u46 46),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z280 u78 78),(R (R Z4450 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1232 u96 96),(R Z5736 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6967 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1520,(R Z6028 u64 64),Z1520,Z1520⟩,⟨Z2667,Z7297,Z2667,Z2667⟩,Z3428⟩,⟨⟨(R u65 Z843 65),(R (R Z5243 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z6354,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),Z7567,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1120,(R (R Z5624 u32 32) u96 96),Z1120,Z1120⟩,⟨(R Z2157 u46 46),Z6769,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z345 4),(R Z4553 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R Z5773 u106 106) u112 112),(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z7036 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z625 u15 15),(R Z4873 u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1595 79),Z6106,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2707,Z7357,Z2707,Z2707⟩,Z3503⟩,⟨⟨(R Z941 u27 27),Z5283,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1879 53),Z6442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2835 117),(R Z7672 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4236,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1149,(R (R Z5640 u32 32) u96 96),Z1149,Z1149⟩,⟨(R u111 Z2222 111),(R Z6825 u46 46),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3076⟩,⟨⟨(R u1 Z398 1),Z4636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R Z5817 u112 112),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z664,(R Z4900 u78 78),Z664,Z664⟩,⟨Z1720,Z6194,Z1720,Z1720⟩,⟨(R u53 Z2732 53),Z7421,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3595⟩,⟨⟨(R u4 Z987 4),(R (R Z5516 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1947 u40 40),(R Z6520 u46 46),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2899 104),(R Z7759 u46 46),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5595 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2010 104),(R Z6674 u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u121 Z2933 121)⟩,⟨⟨Z228,(R (R Z4435 u32 32) u96 96),Z228,Z228⟩,⟨Z1198,Z5695,Z1198,Z1198⟩,⟨Z2264,Z6910,Z2264,Z2264⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨Z2613,(R Z7198 u46 46),Z2613,Z2613⟩,Z3386⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5222 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1788,Z6302,Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R Z7482 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1103,Z1103⟩,⟨Z2083,Z6736,Z2083,Z2083⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z303 u15 15),(R (R Z4456 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),Z5750,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2322 111),(R Z6981 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3203⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1533 90),Z6046,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2671,(R Z7316 u46 46),Z2671,Z2671⟩,Z3451⟩,⟨⟨(R Z885 u26 26),Z5255,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1848 68),Z6370,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z7586,Z2806,Z2806⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4138 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R (R Z5628 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2161 u46 46),Z6781,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z365 68),(R Z4578 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R Z5779 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2441 111),Z7053,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3246⟩,⟨⟨(R u79 Z640 79),(R (R Z4883 u78 78) u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1599 79),Z6130,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2714,(R Z7369 u64 64),Z2714,Z2714⟩,Z3540⟩,⟨⟨Z956,(R Z5296 u112 112),Z956,Z956⟩,⟨(R u117 Z1900 117),Z6462,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4252,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,(R (R Z5644 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2230,(R Z6838 u64 64),Z2230,Z2230⟩,Z3086⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5838 u112 112),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3321⟩,⟨⟨(R u79 Z732 79),(R (R Z5115 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1734,Z6226,Z1734,Z1734⟩,⟨(R u117 Z2738 117),Z7429,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3602⟩,⟨⟨(R u68 Z1002 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z1952 104),Z6550,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2904 104),(R Z7768 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z5555,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1965 104),(R Z6568 u64 64),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2917 57),(R (R Z7829 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4416,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5649 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2239,(R Z6852 u46 46),Z2239,Z2239⟩,Z3094⟩,⟨⟨(R Z461 u26 26),Z4702,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u91 Z1430 91),Z5856,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2582,(R Z7141 u46 46),Z2582,Z2582⟩,Z3351⟩,⟨⟨(R u79 Z737 79),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1760 u106 106),Z6246,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),Z7439,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1070,Z1070⟩,⟨(R u111 Z2021 111),(R (R Z6698 u46 46) u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2940 121)⟩,⟨⟨Z257,(R (R (R Z4442 u32 32) u96 96) u112 112),Z257,Z257⟩,⟨(R Z1208 u32 32),(R (R Z5710 u106 106) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6934,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z554 4),(R Z4825 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z5998,Z1497,Z1497⟩,⟨Z2646,Z7249,Z2646,Z2646⟩,Z3417⟩,⟨⟨Z773,Z5233,Z773,Z773⟩,⟨Z1814,Z6330,Z1814,Z1814⟩,⟨(R u53 Z2763 53),(R Z7511 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4018 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R (R Z5617 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u121 Z2123 121),Z6748,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999⟩,⟨⟨(R u79 Z315 79),(R (R Z4465 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u90 Z1330 90),(R Z5757 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2346,(R Z7005 u46 46),Z2346,Z2346⟩,Z3208⟩,⟨⟨(R u68 Z590 68),(R (R Z4862 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,Z6070,Z1568,Z1568⟩,⟨Z2692,(R Z7339 u46 46),Z2692,Z2692⟩,Z3472⟩,⟨⟨(R u90 Z901 90),(R Z5268 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1859 68),(R Z6398 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z7641,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4178,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1129,Z1129⟩,⟨(R Z2212 u47 47),(R Z6789 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4600,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5797 u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7070,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3291⟩,⟨⟨Z653,(R Z4890 u78 78),Z653,Z653⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2721 53),(R Z7391 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3582⟩,⟨⟨(R u4 Z973 4),(R (R Z5509 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R Z6490 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7729 u46 46) u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,(R Z6614 u46 46),Z1975,Z1975⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z4426 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,Z5654,Z1179,Z1179⟩,⟨Z2247,(R Z6877 u64 64),Z2247,Z2247⟩,Z3098⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4722,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1450,Z5867,Z1450,Z1450⟩,⟨Z2599,(R Z7166 u64 64),Z2599,Z2599⟩,Z3357⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5124 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1764 u106 106),(R Z6278 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),Z7448,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5605 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z2068 104),Z6718,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4446 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,Z5722,Z1224,Z1224⟩,⟨(R Z2293 u112 112),Z6944,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1508,(R Z6016 u46 46),Z1508,Z1508⟩,⟨Z2661,(R (R Z7289 u46 46) u64 64),Z2661,Z2661⟩,Z3424⟩,⟨⟨Z811,(R (R Z5238 u32 32) u96 96),Z811,Z811⟩,⟨Z1818,(R Z6346 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2783 117),(R Z7542 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R (R Z5621 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2131 u106 106),Z6764,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 (R Z1336 u89 89) 90),(R Z5766 u106 106),(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z7021 u64 64),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z619,(R (R Z4867 u78 78) u106 106),Z619,Z619⟩,⟨(R u91 Z1592 91),(R Z6098 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2703,(R Z7352 u64 64),Z2703,Z2703⟩,Z3498⟩,⟨⟨Z917,(R Z5274 u106 106),Z917,Z917⟩,⟨(R u68 Z1864 68),Z6418,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),(R Z7656 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4204 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1137,Z1137⟩,⟨Z2219,Z6809,Z2219,Z2219⟩,(R Z3073 u64 64)⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5808,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7078 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,(R Z3311 u112 112)⟩,⟨⟨Z658,(R Z4896 u78 78),Z658,Z658⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),(R Z7410 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3589⟩,⟨⟨(R u4 Z982 4),(R (R Z5513 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,⟨(R u104 Z2893 104),(R Z7747 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u111 (R u104 Z2005 104) 111),(R Z6638 u46 46),(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,Z5672,Z1186,Z1186⟩,⟨Z2256,Z6892,Z2256,Z2256⟩,Z3102⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4763 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1469,Z5962,Z1469,Z1469⟩,⟨Z2609,(R Z7187 u64 64),Z2609,Z2609⟩,Z3382⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5156 u106 106),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1777,(R Z6292 u64 64),Z1777,Z1777⟩,⟨(R u53 Z2755 53),(R Z7464 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3922 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1099,Z1099⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6730 u64 64),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R u57 Z2952 57)⟩,⟨⟨Z281,(R (R Z4452 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1233 u96 96),Z5740,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6970 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3198⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1522 u26 26) u32 32),Z6030,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2668,Z7302,Z2668,Z2668⟩,Z3430⟩,⟨⟨(R u65 Z849 65),(R (R Z5244 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z6358,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),(R Z7574 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4044 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1121,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1121,Z1121⟩,⟨(R Z2158 u46 46),Z6774,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z346 4),(R Z4566 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1372 91),(R Z5774 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2438 111),Z7038,(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u79 Z637 79),(R Z4875 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6110,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2709,(R Z7358 u46 46),Z2709,Z2709⟩,Z3505⟩,⟨⟨(R Z942 u27 27),Z5284,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1885 53),(R Z6446 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2836 117),(R Z7678 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4240,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z5641 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2224,(R Z6828 u64 64),Z2224,Z2224⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4642,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R Z5821 u112 112),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7098,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z666,(R Z4902 u78 78),Z666,Z666⟩,⟨Z1724,Z6202,Z1724,Z1724⟩,⟨(R u53 Z2735 53),(R Z7422 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3596⟩,⟨⟨(R u4 Z989 4),(R (R Z5517 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6526,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u104 Z2901 104),(R Z7762 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6682,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,(R u121 Z2935 121)⟩,⟨⟨Z248,(R (R Z4437 u32 32) u96 96),Z248,Z248⟩,⟨(R Z1203 u32 32),Z5698,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2266,(R Z6916 u64 64),Z2266,Z2266⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4781 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨Z2623,(R Z7201 u64 64),Z2623,Z2623⟩,Z3388⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5224,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1789,Z6306,Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R Z7484 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1104,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1104,Z1104⟩,⟨(R u57 Z2086 57),Z6738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨Z304,(R (R Z4457 u32 32) u96 96),Z304,Z304⟩,⟨(R u90 Z1325 90),(R Z5753 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2323 111),(R Z6988 u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3204⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1535,Z6050,Z1535,Z1535⟩,⟨Z2677,(R Z7319 u64 64),Z2677,Z2677⟩,Z3454⟩,⟨⟨Z887,(R Z5261 u112 112),Z887,Z887⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6374,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2807 53),(R Z7596 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4140 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R (R Z5629 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2162 u46 46),Z6782,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z366 68),(R Z4579 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1376 91),(R Z5780 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7056,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u79 Z641 79),(R (R Z4884 u78 78) u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1659,Z6138,Z1659,Z1659⟩,⟨Z2715,Z7370,Z2715,Z2715⟩,Z3545⟩,⟨⟨(R u91 Z958 91),Z5300,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),(R Z6478 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),(R Z7687 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4369 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R (R Z5645 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u111 Z2232 111),Z6839,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3087⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5839 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3327⟩,⟨⟨(R u79 Z733 79),(R (R Z5116 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1735,(R Z6230 u64 64),Z1735,Z1735⟩,⟨(R u117 Z2739 117),(R Z7430 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3606⟩,⟨⟨(R u68 Z1004 68),Z5538,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z1954 104),(R Z6554 u46 46),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2905 104),(R (R Z7793 u46 46) u64 64),(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z5556,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1966 104),Z6570,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2918 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4421 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,(R (R Z5650 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2242,(R Z6859 u46 46),Z2242,Z2242⟩,Z3095⟩,⟨⟨Z462,Z4714,Z462,Z462⟩,⟨(R u90 Z1435 90),Z5861,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2583,(R Z7148 u46 46),Z2583,Z2583⟩,Z3352⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5121 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1761,Z6250,Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R Z7440 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5602 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u104 Z2059 104),(R (R Z6700 u46 46) u64 64),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u121 Z2942 121)⟩,⟨⟨Z264,(R (R (R Z4443 u32 32) u96 96) u112 112),Z264,Z264⟩,⟨Z1212,(R Z5713 u106 106),Z1212,Z1212⟩,⟨(R (R Z2290 u106 106) u112 112),Z6935,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u89 89),Z6002,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2649,(R Z7253 u46 46),Z2649,Z2649⟩,Z3418⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5235 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1815,(R Z6334 u46 46),Z1815,Z1815⟩,⟨(R u117 Z2780 117),(R Z7518 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4027 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1113,Z1113⟩,⟨(R u121 Z2125 121),Z6749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u79 Z327 79),(R (R Z4466 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u90 Z1331 90),(R Z5758 u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2382,(R Z7008 u64 64),Z2382,Z2382⟩,Z3209⟩,⟨⟨(R u68 Z592 68),(R (R Z4863 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6074,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2693,(R Z7342 u64 64),Z2693,Z2693⟩,Z3489⟩,⟨⟨(R u90 Z905 90),(R (R Z5270 u106 106) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1860 68),Z6402,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R Z7642 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4182,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1132,Z1132⟩,⟨Z2213,(R Z6792 u64 64),Z2213,Z2213⟩,Z3052⟩,⟨⟨(R u68 Z377 68),Z4602,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5800 u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7072,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3292⟩,⟨⟨Z654,(R Z4891 u78 78),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z6166 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z7393 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3583⟩,⟨⟨(R u4 Z976 4),(R (R Z5510 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z6491 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),(R Z7737 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z6622,Z1977,Z1977⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5666 u106 106),Z1180,Z1180⟩,⟨Z2248,(R Z6879 u46 46),Z2248,Z2248⟩,Z3099⟩,⟨⟨Z493,Z4732,Z493,Z493⟩,⟨Z1453,Z5871,Z1453,Z1453⟩,⟨Z2602,(R (R Z7169 u46 46) u64 64),Z2602,Z2602⟩,Z3359⟩,⟨⟨(R u79 Z743 79),(R (R Z5125 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6280 u46 46),Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z7449 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z5606 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u104 Z2072 104),Z6719,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z2948 57)⟩,⟨⟨Z277,(R (R Z4448 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1229 u96 96),Z5723,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6945 u64 64),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,Z6022,Z1509,Z1509⟩,⟨Z2665,Z7295,Z2665,Z2665⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R (R Z5239 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R Z6348 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z7557 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R (R Z5622 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2138,Z6767,Z2138,Z2138⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),Z4530,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 (R Z1337 u89 89) 90),(R (R Z5768 u106 106) u112 112),(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7030 u64 64),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z620 u15 15),(R Z4870 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1593 79),(R Z6100 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2704,Z7353,Z2704,Z2704⟩,Z3500⟩,⟨⟨(R Z938 u27 27),Z5281,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u117 Z2833 117),(R Z7659 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4212,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1143,(R (R Z5638 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u111 Z2220 111),(R Z6817 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4624 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z5812,Z1394,Z1394⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z7081 u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,(R Z3312 u96 96)⟩,⟨⟨Z660,(R Z4898 u78 78),Z660,Z660⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3591⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6514,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2894,(R Z7750 u46 46),Z2894,Z2894⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2007 104),Z6646,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4433 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1192,Z5693,Z1192,Z1192⟩,⟨Z2259,(R Z6897 u46 46),Z2259,Z2259⟩,Z3103⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4765 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1471,Z5966,Z1471,Z1471⟩,⟨Z2610,Z7191,Z2610,Z2610⟩,Z3384⟩,⟨⟨(R u79 Z748 79),(R Z5165 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z6294,Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z7467 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1100,Z1100⟩,⟨(R (R u104 Z2081 104) u112 112),Z6732,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u57 Z2954 57)⟩,⟨⟨Z291,(R (R Z4453 u32 32) u96 96),Z291,Z291⟩,⟨(R Z1234 u96 96),Z5744,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6977,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3199⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1526 u26 26) u32 32),Z6034,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2669,(R Z7303 u46 46),Z2669,Z2669⟩,Z3441⟩,⟨⟨(R Z859 u89 89),(R (R Z5245 u32 32) u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u4 Z1834 4),Z6362,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z7576,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4046 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R (R Z5626 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z2159 u46 46),(R Z6775 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z351 4),(R Z4570 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1373 91),(R Z5775 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2439 111),Z7048,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3244⟩,⟨⟨(R u79 Z638 79),(R Z4877 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1597 91),Z6114,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2710,(R Z7361 u64 64),Z2710,Z2710⟩,Z3530⟩,⟨⟨(R u91 Z948 91),(R Z5293 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1888 53),Z6450,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),(R Z7681 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4244,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,(R (R Z5642 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u111 Z2226 111),Z6829,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3084⟩,⟨⟨(R u65 Z418 65),Z4644,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5823,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7108,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z669,(R (R Z5060 u32 32) u96 96),Z669,Z669⟩,⟨Z1726,Z6206,Z1726,Z1726⟩,⟨(R u53 Z2736 53),Z7423,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3599⟩,⟨⟨(R u4 Z990 4),(R (R Z5518 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R Z6530 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u104 Z2902 104),(R Z7764 u46 46),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 (R u104 Z2012 104) 111),(R Z6686 u64 64),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,(R u121 Z2936 121)⟩,⟨⟨Z249,(R (R Z4438 u32 32) u96 96),Z249,Z249⟩,⟨(R Z1204 u32 32),Z5699,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2267,(R Z6928 u46 46),Z2267,Z2267⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z546,(R (R (R Z4813 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1481,Z5982,Z1481,Z1481⟩,⟨Z2634,(R Z7237 u64 64),Z2634,Z2634⟩,Z3412⟩,⟨⟨(R u79 Z752 79),Z5226,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1803,Z6310,Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6739,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z306 u15 15),(R (R Z4458 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u90 Z1326 90),(R (R Z5754 u106 106) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u111 Z2325 111),(R Z6991 u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3205⟩,⟨⟨(R u68 Z586 68),(R Z4855 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1544 90),Z6054,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2681,(R Z7331 u64 64),Z2681,Z2681⟩,Z3469⟩,⟨⟨(R Z888 u26 26),Z5264,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1853 68),Z6382,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7601 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4150 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R (R Z5630 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4582 u106 106),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u91 Z1377 91),(R Z5781 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7058,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,(R u111 Z3254 111)⟩,⟨⟨Z644,(R (R Z4885 u78 78) u112 112),Z644,Z644⟩,⟨(R u1 Z1663 1),Z6142,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,(R Z7373 u46 46),Z2716,Z2716⟩,Z3547⟩,⟨⟨(R u91 Z961 91),Z5304,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1905 117),(R Z6480 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z7696 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4370 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,(R (R Z5646 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u111 Z2233 111),Z6843,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3088⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5843 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2560,Z7128,Z2560,Z2560⟩,Z3331⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1736,Z6234,Z1736,Z1736⟩,⟨(R u117 Z2741 117),Z7432,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3611⟩,⟨⟨(R u68 Z1006 68),Z5539,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,(R Z6556 u46 46),Z1959,Z1959⟩,⟨Z2907,(R Z7799 u46 46),Z2907,Z2907⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27567 ok27567)
