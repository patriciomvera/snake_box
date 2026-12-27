import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25659 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408207) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 1080962874132037678) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1022424878559035428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 7010483406417541988374) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 9372026952319524274228) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 666609716033650700) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 846761398515499034) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1080962875541815348) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 675618016410648590) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 90166933553188) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 119855827861582) (lf 10805797013) (lf 10805797013)) (node (lf 103916399648923) (lf 8855419057754612645974) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652943790294) (lf 5903633724897170210836) (lf 139652943790294) (lf 139652943790294)) (node (lf 3359011) (lf 999902477678149692) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 17046683694) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 124806381764656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 8191147084731138834454) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 3309953) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1135007169977630774) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 6125057699778824273932) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 738678306798600224) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 13690830853) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 6125057700878335901710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523604031) (lf 999890383050342438) (lf 8523604031) (lf 8523604031))) (node (node (lf 2214813719) (lf 1080981567373705302) (lf 2214813719) (lf 2214813719)) (node (lf 139100906021045) (lf 9372081028500401651824) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 7010501419716539875348) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 104460584714302) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 8043600170231632674868) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 124807187071036) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 855766398747000854) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 1135001673023848492) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 8855355991966666555450) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 828739304229896204) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547861) (lf 855771896305139744) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 8855419052257054507084) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 792711605111881742) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 96763197915184) (lf 3416479) (lf 3416479))) (node (node (lf 4228046863) (lf 1135039056419192944) (lf 4228046863) (lf 4228046863)) (node (lf 8523341879) (lf 855762001170251790) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 7231970434992514236436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 122052099670096) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335897) (lf 3391851) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 15234564176) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 999881587628425238) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 131950321729582) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 119860458373196) (lf 31339638579221) (lf 31339638579221)) (node (lf 972894631594852500) (lf 6936642382528994508814) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 792723700545093668) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877013) (lf 954875280114745420) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 1135024762163740750) (lf 12416639157) (lf 12416639157)) (node (lf 1567303803656110156) (lf 855761999895183374) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3178773) (lf 101162049732664) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 119858310889516) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 124804636835862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 999880487445594132) (lf 893027) (lf 893027)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3539279) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 1135007169977434158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 846767996055027750) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 720658410730946582) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 12214452278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534087) (lf 6493929530858903093260) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056437) (lf 8191210137324945391642) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 12214255621) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 139652204838996) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 7231817309306648477710) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566557) (lf 792724800056721446) (lf 8389566557) (lf 8389566557))) (node (node (lf 12684845205) (lf 138547525812302) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 9298239994716249522262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14899937440) (lf 7010438369321756573716) (lf 14899937440) (lf 14899937440)) (node (lf 3260709) (lf 999902477678247996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 139646433083438) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 138001058168888) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 828744800982728726) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652990688889487364) (lf 810742499852582956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 9372026953419035902006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 7010510422517748121612) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 792721500716531744) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670933) (lf 1089614) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730988573316399126) (lf 131956831289446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205720621080) (lf 738668409583337486) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1148555360443678942) (lf 828759095439196208) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2214780943) (lf 1035947769988956250) (lf 2214780943) (lf 2214780943)) (node (lf 16980091061) (lf 1022408384273760268) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 7010510426915794632724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 972885277557784644) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3539301) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1022439173955239998) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 882787996511272982) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723237347941498886) (lf 376837) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 1080966172667134010) (lf 3959840787) (lf 3959840787)) (node (lf 102762089264516544363790356) (lf 7231979437793722482700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800679) (lf 891800694129475616) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 15436144742) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 8855464088253328293964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 6936804512115580141582) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 96764003319856) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844508694) (lf 1144052852273938439) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 139650796044470) (lf 1022439170734014478) (lf 139650796044470) (lf 139650796044470)) (node (lf 1108016365720846534) (lf 846758099980615700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326265))) (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 1080962874132250676) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 5682236762817187397644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175186156) (lf 720660608143589402) (lf 16175186156) (lf 16175186156))) (node (node (lf 9731956877) (lf 837768495663366196) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 138552156323916) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070629994644) (lf 666610817155891214) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443449529) (lf 828752497564123172) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1144034160575987790) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 882783597659455502) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 7231979464182001549372) (lf 3293461) (lf 3293461))) (node (node (lf 55528357437477) (lf 139649520484396) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 846761398985261082) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 81370840530964) (lf 909387) (lf 909387)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 639022) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 124805710479398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 125356540198966) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 675616916093714444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023651) (lf 972862188082102298) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 12482723845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 8191048001141289992206) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389369917) (lf 828753597881057318) (lf 8389369917) (lf 8389369917))) (node (node (lf 12684894349) (lf 1035944471454072916) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 8855473103149164445786) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 693635713455046676) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 891817185998585918) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1135024762163740718) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 891816086956720188) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 7969840199041750106134) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940491) (lf 11543830572) (lf 9731940491) (lf 9731940491)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 792710505600253964) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 828750298540867616) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838921751) (lf 14228185172) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 7305658328797149446158) (lf 14564384969) (lf 14564384969)) (node (lf 9408965512754617893054) (lf 855780692398161968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612431) (lf 1080989263955099748) (lf 6375612431) (lf 6375612431)) (node (lf 34638576148527) (lf 124803965648908) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260036) (lf 7969786154746709934100) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424565) (lf 999906875724759108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3506535) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 119858847760436) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 124807723843652) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 8191246163922941165590) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597698182) (lf 9060335662) (lf 9597698182) (lf 9597698182)) (node (lf 12148170899) (lf 9298140900131284402234) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 8191246158425383026700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 999887084515459104) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 16912449541) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 9298194953222417596492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 7010609502809062080526) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293449) (lf 846777891995222072) (lf 3293449) (lf 3293449))) (node (node (lf 158331889188880) (lf 1135001672419229740) (lf 158331889188880) (lf 158331889188880)) (node (lf 139650796044470) (lf 124804502716436) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273498697) (lf 855765299235373076) (lf 57731273498697) (lf 57731273498697)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 9371900851529957670964) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 6936615359831718608908) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186096) (lf 792718202181648410) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 14630469710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 6493929531958414721038) (lf 52232775720983) (lf 52232775720983)) (node (lf 135256306548920) (lf 846766896073637924) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 50031738707987) (lf 1080976068271767559) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064487979) (lf 1135039055815114830) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825364418639) (lf 891790797719519246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408159) (lf 8191210156016643063868) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 8855401020266358947884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289283) (lf 1022408385615937568) (lf 117111747289283) (lf 117111747289283)) (node (lf 614443) (lf 7231817313704694988822) (lf 614443) (lf 614443)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 15301640238) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963880284776317062) (lf 882802292242808880) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194605) (lf 7010555464011580047382) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 139650191573046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 7231844329804901122060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 6125057710773940551712) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 7231844330904412749838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105000128700) (lf 7969849215037097885734) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 103364831690900) (lf 981902375571374166) (lf 103364831690900) (lf 103364831690900)) (node (lf 68723570810925) (lf 9372081016405773746266) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 7010483405318030360596) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 999903577189777470) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 1080990361923141678) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 972880880249536572) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 7231979443291280621590) (lf 15906480301) (lf 15906480301))) (node (node (lf 11611021453) (lf 1026915281966759980) (lf 11611021453) (lf 11611021453)) (node (lf 1080961228892078224) (lf 126456320278586) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8043744303020015894674) (lf 792710507210866700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 8191201133424225517600) (lf 2007221) (lf 2007221))) (node (node (lf 7896026202252887867526) (lf 14630469637) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 1144026463994495052) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 747675610448707598) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 882802290967740464) (lf 3162371) (lf 3162371))) (node (node (lf 6375563287) (lf 1080990363332509798) (lf 6375563287) (lf 6375563287)) (node (lf 69823216705583) (lf 1022405085873045518) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 828743701471100948) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 972886377337913414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204805) (lf 3260777) (lf 204805) (lf 204805)) (node (lf 12550774955) (lf 138550545711156) (lf 12550774955) (lf 12550774955)) (node (lf 51132458688581) (lf 124807858061382) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084813030) (lf 82470352060438) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 3288473615) (lf 119855827861550) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 9372080998813587701818) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 5534689832924518449166) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023639) (lf 747687703466000420) (lf 2023639) (lf 2023639))) (node (node (lf 12416393367) (lf 17046741118) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423445192728) (lf 9372081008709192351820) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 51133398294605) (lf 846754801445732366) (lf 51133398294605) (lf 51133398294605)) (node (lf 3244301) (lf 882806687403638840) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 846759199962005526) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 891794096254402580) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277117))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 9371927873127721943092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 8190993956846249820172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007735) (lf 828747000811290650) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 963869285229969460) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 16912449614) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 7305586271203111387150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 8191246171619522560036) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9298185950421209350228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070935) (lf 972855591012335630) (lf 14967070935) (lf 14967070935)) (node (lf 3244321) (lf 7969885255928744820796) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565667) (lf 9372080991117006307372) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 124805307826208) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056429) (lf 8191048005539336503318) (lf 2056429) (lf 2056429)) (lf 3375437))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 1144013269854748718) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 124805576359972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958091) (lf 7231844335302459260950) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 9372080995515052818484) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 666609716838957068) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 7305766421785276301338) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1144013269854748677) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 5903651735997144842254) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 6789194543922755797030) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 125353251864654) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 9298140915524447191126) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967054497) (lf 6493929535256949604372) (lf 14967054497) (lf 14967054497)) (node (lf 3178789) (lf 103361072988220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999046) (lf 1080976068271767598) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 846777891659677752) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 792716004769005590) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 3342721) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 9298113876334496874550) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 7010501415318493364236) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 7231871362397781671968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408787) (lf 13691297868) (lf 14295408787) (lf 14295408787)) (node (lf 65425170161703) (lf 131956697071716) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 6493992582353198022670) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 91266445180966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214813711) (lf 1135024762902249558) (lf 2214813711) (lf 2214813711)) (node (lf 12685107373) (lf 138001326563388) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971941) (lf 7231862348601457147924) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440943) (lf 891820483728162884) (lf 3440943) (lf 3440943)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 8412535051706494795828) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1022424880303865918) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 8191210135125922136086) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 1144008872278605868) (lf 5301739535) (lf 5301739535)) (node (lf 3691421747) (lf 9298077849736501100602) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 7010609501709550452748) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 882793493264105504) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 15301640199) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 9298140910026889052236) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 7969786151448175050766) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 999895880608383024) (lf 3514795) (lf 3514795))) (node (node (lf 6375530511) (lf 1144046255204073477) (lf 6375530511) (lf 6375530511)) (node (lf 8523341871) (lf 882783598934523918) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 7305757411287486660628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 6980075600) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598041) (lf 3441003) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 9298077846437966217268) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625501773) (lf 1130525566756962392) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584161841) (lf 6493974574551758274586) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288604689) (lf 131950455947310) (lf 3288604689) (lf 3288604689)) (node (lf 33538661834789) (lf 125358016593996) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098997070630109332) (lf 7010429358823966933006) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 8191147092427720228900) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 963882479369502796) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 1144031961552699470) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 855762000700489742) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 999900278654992440) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 137998776369174) (lf 1613893) (lf 1613893)) (node (lf 1007725) (lf 81370840432660) (lf 1007725) (lf 1007725)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 12482723886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990211) (lf 1022420480646676518) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056395) (lf 7305649325995941199894) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 116560447045686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 7010438364923710062604) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 891797393983979546) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 12214902838) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 119861129461846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7305604285601620901902) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566525) (lf 792724800862027814) (lf 8389566525) (lf 8389566525))) (node (node (lf 12684845197) (lf 963886877416013908) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 9372026971011221946454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1818784) (lf 675621314140225556) (lf 1818784) (lf 1818784)) (node (lf 3309861) (lf 103361073086524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 1080980466318344238) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 855787289937690684) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 828744801788035094) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797105876965343236) (lf 11543085061) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 9372080996614564446262) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 7231871351402665394188) (lf 14295916739) (lf 14295916739)) (node (lf 8389566517) (lf 792721502327144480) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1105998) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091763) (lf 138553901154406) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 738668411193950222) (lf 14564384981) (lf 14564384981)) (node (lf 1148555360443678910) (lf 7010609521500759752752) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4228128791) (lf 1080983766262743130) (lf 4228128791) (lf 4228128791)) (node (lf 16980091053) (lf 846753702403866636) (lf 16980091053) (lf 16980091053)) (node (lf 107598382910851810972958756) (lf 7231871355800711905300) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260721) (lf 107758314192964) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 12080234548) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022425980218163268) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 8191237156723686408214) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174434898054) (lf 1089582) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282405043) (lf 9298113878533520130106) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 855760901188861964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800663) (lf 87967104892960) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 16107044869) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 9298185946023162839116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 828740402130911246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 999895881279586352) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613844508686) (lf 1144052852877934716) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 139650796044470) (lf 846758100450377748) (lf 139650796044470) (lf 139650796044470)) (node (lf 1108016365720846502) (lf 846758100785922068) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 1144013269854961716) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 5903597691702104670220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507124990128) (lf 720660608948895770) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715087) (lf 12080021509) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 5682272792713718054926) (lf 1761367) (lf 1761367)) (node (lf 16510779608) (lf 7010609514903689986084) (lf 16510779608) (lf 16510779608))) (node (node (lf 3959644179) (lf 1026932871938015239) (lf 3959644179) (lf 3959644179)) (node (lf 833265998702641304) (lf 1080989262411497550) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451407) (lf 882783598464761870) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 855787288662622268) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 8855355984270085161004) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1022424877887946778) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 5903651740395191353366) (lf 909355) (lf 909355)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 14227767342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 124805710676006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 747680006884605974) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 126456051843126) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 8191029985643268849676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 8191327230915257237530) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 138552827412566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 6493974567954688507918) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852565098911132447113276) (lf 846767996390572070) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684796045) (lf 1080980467727859796) (lf 12684796045) (lf 12684796045)) (node (lf 33539064504365) (lf 9298194960918998990938) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 6051252713483388846100) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 8191246185913173721150) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 1080983764853276718) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022425979681292348) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 846759199492243478) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 918828890909671468) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833297) (lf 117660227125306) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 7969786150348663422988) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 828750299346173984) (lf 2072821) (lf 2072821))) (node (node (lf 84023517546404981246148614) (lf 14362001413) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 139654889193596) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 747675608838094862) (lf 14564368585) (lf 14564368585)) (node (lf 8523849841) (lf 8191210149419573297200) (lf 8523849841) (lf 8523849841))) (node (node (lf 6375858209) (lf 1135032459483644004) (lf 6375858209) (lf 6375858209)) (node (lf 4228341815) (lf 124803965747212) (lf 4228341815) (lf 4228341815)) (node (lf 1099008066820260004) (lf 792714904452071444) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473717) (lf 108857825820742) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204807) (lf 3178857) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 125356405981236) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1022439174357893188) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 891795196571336726) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 116557158711342) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 9371927876426256826426) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 999876089399083020) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 87967910297632) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 16912523388) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 9371981929517390020684) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 7305757407988951777294) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326217) (lf 855785089639366712) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 98967589650476) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 137998642249748) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 855765300040679444) (lf 62129454227529) (lf 62129454227529)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 8855401024664405458996) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 7010402336126691033100) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175169712) (lf 792718202986954778) (lf 16175169712) (lf 16175169712))) (node (node (lf 11879587985) (lf 918833288956182580) (lf 11879587985) (lf 11879587985)) (node (lf 93091568007182266614972436) (lf 15301640270) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 6936651389728249266190) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510550200) (lf 8191201135623248773156) (lf 16510550200) (lf 16510550200))) (node (node (lf 50031738707979) (lf 1080976069815566412) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576115755) (lf 1144046255204073550) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376054863) (lf 8191246159524894654478) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 882808886426894396) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044227608580) (lf 9298122878036193493036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 846764697520144416) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 7305604289999667413014) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 15435874350) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035937878814244998) (lf 124806381568048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 792716003158392854) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 918834384776822838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540187664) (lf 720652911562194956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056371) (lf 6789140497428692369440) (lf 2056371) (lf 2056371))) (node (node (lf 10182981044251920580612) (lf 981886982408585274) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 720654011073822734) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105000063164) (lf 855775194840023078) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 103364831690892) (lf 1026938371845161046) (lf 103364831690892) (lf 103364831690892)) (node (lf 1423205656064065580) (lf 9298194966416557129828) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1892579) (lf 720657309608706068) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 972881979291402302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 1135039055815114798) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 103360737542204) (lf 14564270279) (lf 14564270279)) (node (lf 9298240007367613317292) (lf 7305766419586253045782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758505101) (lf 1035922481221517356) (lf 13758505101) (lf 13758505101)) (node (lf 131953275011216) (lf 131953878499386) (lf 131953275011216) (lf 131953275011216)) (node (lf 1744981) (lf 7231952416195958210572) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 7231979448788838760480) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386017198214) (lf 14630821978) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841255) (lf 8855392030659290234956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777865) (lf 6936768483318561112078) (lf 1777865) (lf 1777865)) (node (lf 3195139) (lf 891809488611885104) (lf 3195139) (lf 3195139))) (node (node (lf 4228079631) (lf 1080990363466727526) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 792711606386950158) (lf 8523341883) (lf 8523341883)) (node (lf 65427989127207) (lf 8191183112428646236180) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424567) (lf 8191327255104513048646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3309929) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1022439174492110918) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 972859989058846742) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 125353251864622) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 13690847308) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 5682263785514463297550) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023607) (lf 6936768495413189017636) (lf 2023607) (lf 2023607))) (node (node (lf 14563877015) (lf 17046757502) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 1080980466318344270) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 68725718605909) (lf 8191201123528620867598) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260685) (lf 8191246182614638837816) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 11543363628) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 855766399216762902) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 8191246162823429537812) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309885))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 8855464075059188760628) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756131049612) (lf 6051198665889813790732) (lf 129756131049612) (lf 129756131049612)) (node (lf 974947) (lf 7010609509406131847194) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 981883683739484212) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 17046683726) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 675618014800035854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 90166128148516) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 1144026463994478599) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 8855473099850629562452) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 999877188910809102) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 8191246184813662093372) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436579) (lf 12080021550) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 124805308022816) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941707) (lf 6493974572352735019030) (lf 1941707) (lf 1941707)) (lf 3440973))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 12214255662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 124805576458276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958059) (lf 720658409120333846) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 102266795671606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271347279) (lf 8191020978444014092300) (lf 61029271347279) (lf 61029271347279)) (node (lf 111830139851395718072385586) (lf 855768596964950042) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1144013270325116980) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 6493947546356924235790) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 7231916401692590342182) (lf 2056379) (lf 2056379))) (node (node (lf 12684894363) (lf 131950321729614) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 9371927891819419615318) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818840) (lf 6789077440436839301140) (lf 1818840) (lf 1818840)) (node (lf 3195173) (lf 972880879779774524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1135019264605519918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 6936804516513626652694) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 1105925) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 8855401025763917086774) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 738667310877016076) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 747685506053357600) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 13691314252) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 138553766936676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 6936714440123032567822) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310257855) (lf 828759094633889840) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228128795) (lf 1026940570734198874) (lf 4228128795) (lf 4228128795)) (node (lf 16980091067) (lf 1022399588180606988) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 738671708923527188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 8191246189211708604484) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 102266661453876) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 104460249071678) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 7305793441184017317910) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 98964972404782) (lf 5301723147) (lf 5301723147)) (node (lf 3959857203) (lf 9371864826031473524794) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 846753701934104588) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 882793494069411872) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 15435874309) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 9371927886321861476428) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 792711605917188110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 96764003221552) (lf 3547567) (lf 3547567))) (node (node (lf 6375858199) (lf 1144046255673950320) (lf 6375858199) (lf 6375858199)) (node (lf 140200551866551) (lf 1022424877082640398) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563297027211302) (lf 846758099175309332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 999917870841036888) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 9371864822732938641460) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 124809468690524) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 7010483408616565243930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 138547525812270) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 126457528238156) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 666610815545278478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 792723701350400036) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942553) (lf 963882479503720524) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 1080983764853276750) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 8191210130727875624974) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227925) (lf 101162049830968) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 131952938975276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 1130525562327777302) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 972858889547218964) (lf 893003) (lf 893003)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 1080966172666970158) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 1022424878693253158) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 738672808435154966) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 117659958689846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 7231799293808627335180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 84668570009626) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 125358687682646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 693632413309550606) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389501021) (lf 7010591501604692099110) (lf 8389501021) (lf 8389501021))) (node (node (lf 10805747853) (lf 963886877550231636) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 9372081014206750490710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14899937440) (lf 675621314945531924) (lf 14899937440) (lf 14899937440)) (node (lf 3162407) (lf 882809985938522174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 1135023662652096558) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 882808887701962812) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 7010609507207108591638) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 112162668904506) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916691) (lf 7010555458514021908492) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 6936804522011184791584) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 14227767301) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 6936723447322287325198) (lf 14564384981) (lf 14564384981)) (node (lf 1148555360443547838) (lf 8191201142220318539824) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375612439) (lf 1035953267547095140) (lf 6375612439) (lf 6375612439)) (node (lf 1135011022429913260) (lf 1022420478901846028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 7305703368091958116372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 999906875724660804) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 116560312827956) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 124807723745348) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 891795194960723990) (lf 8523735119) (lf 8523735119))) (node (node (lf 79174434898054) (lf 1105966) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550840499) (lf 8855401027962940342330) (lf 12550840499) (lf 12550840499)) (node (lf 102762974708232082422267924) (lf 8191237151226128269324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 87967910199328) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 16107217008) (lf 5972893717) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 9371972922318135263308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 828740402936217614) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7010609525898806263864) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613441822734) (lf 11543101484) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 17047216314) (lf 1022424877485293588) (lf 17047216314) (lf 17047216314)) (node (lf 9076870067985174806694) (lf 7305766418486741418004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 8412670159695316156468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 6051171644292049518604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990128) (lf 720660609754202138) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 14227767374) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 5903633721598635327502) (lf 48934106587207) (lf 48934106587207)) (node (lf 16510779576) (lf 846766895268331556) (lf 16510779576) (lf 16510779576))) (node (node (lf 3959644171) (lf 1035940073407561804) (lf 3959644171) (lf 3959644171)) (node (lf 1531963) (lf 1080990361923141710) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 8191237152325639897102) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 7969849227131725791292) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 9371864818334892130348) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 124804905173018) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 6493947550754970746902) (lf 811083) (lf 811083)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 14362001454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497987) (lf 846773493613166640) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389533805) (lf 747680007689912342) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 131953610063926) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 675616916899020812) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 999883785980575770) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 12483354682) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 139652339056726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 6936696425724523053070) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105000128748) (lf 7231979452087373643814) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 846764701211852940) (lf 1080980467862077524) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860085) (lf 9298239996915272777818) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 6789122476433113088020) (lf 811075) (lf 811075)) (node (lf 3326247) (lf 972881979022901310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 1135026961187029038) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 103360737443900) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 8191201127926667378710) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 954857687928700972) (lf 13758472331) (lf 13758472331)) (node (lf 97318323159184) (lf 119859250413626) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 792710506405560332) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 7010609512704666730528) (lf 2007269) (lf 2007269))) (node (node (lf 819738705199775878) (lf 14362386518) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505339063) (lf 1080976068271784012) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777877) (lf 747675609643401230) (lf 1777877) (lf 1777877)) (node (lf 25770836092) (lf 882802289357127728) (lf 25770836092) (lf 25770836092))) (node (node (lf 1812127759) (lf 1144039658604183652) (lf 1812127759) (lf 1812127759)) (node (lf 69823216705591) (lf 1022399588314824718) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062975421309026468) (lf 792714905257377812) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506485) (lf 999907975236288582) (lf 3506485) (lf 3506485)))) (node (node (node (lf 335879) (lf 3211625) (lf 335879) (lf 335879)) (node (lf 3959775243) (lf 126455917625396) (lf 3959775243) (lf 3959775243)) (node (lf 981896882577490058) (lf 124807723941956) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114734831) (lf 82469546754070) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 117656804573230) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 9298239979323086733370) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 76972793921548) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 7010510435711887654948) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 16912539772) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 9298239989218691383372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 846754800640425998) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178765) (lf 855785090444673080) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 100067101294636) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 1022401787874983958) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 882786896194338836) (lf 62129454227497) (lf 62129454227497)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 103915460059301) (lf 9371909858729212428340) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756131049668) (lf 7305550241306580729868) (lf 129756131049668) (lf 129756131049668)) (node (lf 958563) (lf 792718203792261146) (lf 958563) (lf 958563))) (node (node (lf 792721505079378060) (lf 98964972617780) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 93091568025196665124454420) (lf 15435874382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 7010438366023221690382) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376332472) (lf 846766896878944292) (lf 16376332472) (lf 16376332472))) (node (node (lf 12550627475) (lf 1135019265344110668) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1144052852273938510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 78071500242958) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 7969876248729490063420) (lf 3522847) (lf 3522847))) (node (node (lf 125905424130211) (lf 8855473077860397006892) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182403) (lf 1022424878290599968) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958125) (lf 693636811356061718) (lf 1958125) (lf 1958125)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 16107044910) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486466154191170060422) (lf 96763667775536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 7969786155846221561878) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 9298077847537477845046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 720652912367501324) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859795) (lf 6936714450018637217824) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645083369476) (lf 1080966174076698682) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65425170178103) (lf 138553095848026) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571222) (lf 720654011879129102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 8191246172719034187814) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364428988556) (lf 1035945571099918422) (lf 103364428988556) (lf 103364428988556)) (node (lf 103916399665325) (lf 9298240003512342544486) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 720657311219318804) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 8191327250706466537534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 1144052852273938478) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 999902478013808700) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 855766397941694486) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 1080958477495304236) (lf 13758734477) (lf 13758734477)) (node (lf 131953274978448) (lf 138550948364346) (lf 131953274978448) (lf 131953274978448)) (node (lf 51132995625029) (lf 828739302619283468) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 7305766425083811184672) (lf 16980549845) (lf 16980549845))) (node (node (lf 963870385950048390) (lf 14630838362) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 9298113888429124780108) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777817) (lf 7010555459613533536270) (lf 1777817) (lf 1777817)) (node (lf 3227907) (lf 891809489417191472) (lf 3227907) (lf 3227907))) (node (node (lf 6375563279) (lf 1135033558256893959) (lf 6375563279) (lf 6375563279)) (node (lf 4228309039) (lf 846754801915494414) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 828743702276407316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 999907975236386886) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3342697) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 918833285265195060) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688525) (lf 1130525565549002822) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856913489) (lf 999881586957320214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 125353386082350) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 116561923440716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704470204565) (lf 5903624714399380570126) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 7010555471708161441828) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 112159112151116) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974313) (lf 1135023662652096590) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718605901) (lf 7231979438893234110478) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326221) (lf 101161244426296) (lf 3326221) (lf 3326221))) (node (node (lf 87650737709102135901454371) (lf 116559775957036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 1022424877619511318) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 972858889278717972) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3350935))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 9298185932829023305780) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 6493920523659648335884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 7305757414586021543962) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1026919680013271092) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 117661971955796) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 675618015605342222) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 90166933454884) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 116557158711374) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 9371981933915436531796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 78072305647630) (lf 17114587351) (lf 17114587351)) (node (lf 3293473) (lf 972880879511273532) (lf 3293473) (lf 3293473))) (node (node (lf 99517413531813) (lf 918833285130780718) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1022408385884373028) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941675) (lf 6789122477532624715798) (lf 1941675) (lf 1941675)) (lf 3457357))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 918834384642424878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167501956) (lf 1022413883576811558) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859787) (lf 720658409925640214) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 112162400469046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 666609717644263436) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 855768597770256410) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1144013269854748679) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 138552693194836) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 7010456380421731205134) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072701) (lf 792724799251415078) (lf 2072701) (lf 2072701))) (node (node (lf 10403094669) (lf 131950455947342) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 8855473100950141190230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14899937440) (lf 6936651393026784149524) (lf 14899937440) (lf 14899937440)) (node (lf 3227941) (lf 972880880585080892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 131948912164910) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 124806918635576) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 828744800177422358) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 94566925844524) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 9298140897932261146678) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 8191093036038052151308) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 7010555469509138186272) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295441557) (lf 638981) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 139653278580836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 7305649321597894688782) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140203773386943) (lf 8191183127821809025072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375612443) (lf 1026940570868416602) (lf 6375612443) (lf 6375612443)) (node (lf 12685058221) (lf 1022405085738827788) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280644) (lf 6936723450620822208532) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522863) (lf 891820485338775620) (lf 3522863) (lf 3522863)))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 7527109350565335220276) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 104460249169982) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 882787995705966614) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301985295) (lf 102263641554990) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 963872580610670650) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 8191201122429109239820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 8191246169420499304480) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 15436128358) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 792711606722494478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 972874282710007856) (lf 3383707) (lf 3383707))) (node (node (lf 6375858191) (lf 1144052852273938437) (lf 6375858191) (lf 6375858191)) (node (lf 12819316918) (lf 78071970103310) (lf 12819316918) (lf 12819316918)) (node (lf 131407143297191) (lf 7969840197942238478356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 122052770775132) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 981883680853704756) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 15234564188) (lf 51132458639373) (lf 51132458639373)) (node (lf 7583965233) (lf 7231844337501482516506) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219409) (lf 139646903238702) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098995421161226388) (lf 8191020979543525720078) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577667257) (lf 7010591500505180471332) (lf 16577667257) (lf 16577667257))) (node (node (lf 14564139161) (lf 981896877879017548) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 1135026961187029070) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 7305793436785970806798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 999900279326097464) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1022405086678351898) (lf 55531042021443) (lf 55531042021443)) (node (lf 892971) (lf 999880487445692436) (lf 892971) (lf 892971)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 13690830894) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1022425978204897318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 8191093041535610290198) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 119858981978166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 675616915288408076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 84669375315994) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1135007170716205110) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 126458199326806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 693632414114856974) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389500989) (lf 828753596270444582) (lf 8389500989) (lf 8389500989))) (node (node (lf 12684894357) (lf 1026937272199315540) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 9298185953719744233562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1769632) (lf 5903651739295679725588) (lf 1769632) (lf 1769632)) (node (lf 3211559) (lf 891817185193279550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1080981565829988398) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022424880169648188) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 846759198686937110) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270329483268) (lf 11543085063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 12482887738) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 7231916387398939181068) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 7231952427191074488352) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838659603) (lf 14228168788) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957911) (lf 138554572243056) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 7010510423617259749390) (lf 1777879) (lf 1777879)) (node (lf 1148555359906676926) (lf 846773493948710960) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228128783) (lf 1080989263820882020) (lf 4228128783) (lf 4228128783)) (node (lf 1564735) (lf 1022424876948422668) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 792714903646765076) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375413) (lf 107759119499332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 117659824472116) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 1022435875822960708) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 891795195766030358) (lf 8523735087) (lf 8523735087))) (node (node (lf 9664848006) (lf 112159112134702) (lf 9664848006) (lf 9664848006)) (node (lf 12148170915) (lf 8855419042361449857082) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 882782499758440460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 8191327234213792120864) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 16107233392) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 8855473095452583051340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 8191183109130111352846) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260681) (lf 846777891189915704) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1080958476085477420) (lf 1318945) (lf 1318945)) (node (lf 17047216310) (lf 124804502618132) (lf 17047216310) (lf 17047216310)) (node (lf 62129454243941) (lf 855765298430066708) (lf 62129454243941) (lf 62129454243941)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9298113875234985246772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 6493893502061884063756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507124990128) (lf 7010555466210603302938) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (node (lf 64324987297813) (lf 14362001486) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 6124994650483552600078) (lf 52232775721031) (lf 52232775721031)) (node (lf 135256306548920) (lf 7969840206738331500580) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 6107389979) (lf 1080976069681348684) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 1135033558256894030) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 891790796914212878) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 855787289467928636) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 1080958476085739564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 124804905369626) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811051) (lf 7010456384819777716246) (lf 811051) (lf 811051)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 14630469678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1022424879364341808) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 8191102048734865047574) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 138550679928886) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 7010483400919983849484) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056419) (lf 84669375414298) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 918836587625283642) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 7010483402019495477262) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703804) (lf 855775194034716710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87971266199692) (lf 1144030862511161428) (lf 87971266199692) (lf 87971266199692)) (node (lf 68723570860077) (lf 9372026973210245202010) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 6936696429023057936404) (lf 811043) (lf 811043)) (node (lf 3375405) (lf 104459779309630) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 1144034160575987758) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 124807186874428) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 846759200297549846) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 981879285692973100) (lf 112711552835723) (lf 112711552835723)) (node (lf 131953275011240) (lf 125356808634426) (lf 131953275011240) (lf 131953275011240)) (node (lf 14698569875) (lf 8191147079233580695564) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 846764697050382368) (lf 2007253) (lf 2007253))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 1135019264605536332) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 8191102044336818536462) (lf 14564368537) (lf 14564368537)) (node (lf 25770836080) (lf 882802290162434096) (lf 25770836080) (lf 25770836080))) (node (node (lf 4228079639) (lf 1144039658738401380) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 1022401787338113038) (lf 4228341807) (lf 4228341807)) (node (lf 1099004218327990436) (lf 7010591491709087449108) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522869) (lf 108858631127110) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598023) (lf 3228009) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 131953475846196) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 124807857963078) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 999881586957221910) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 119855693643822) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 9372026955618059157562) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 999876089399181324) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 7231871364596804927524) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 17046683653) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423445291032) (lf 9372026965513663807564) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9224371956382669815962) (lf 7969840194643703595022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 855785091249979448) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1022405086409916438) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 882786897804951572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244349))) (node (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 8486484157588052852788) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713499443340) (lf 639588118269378572) (lf 112713499443340) (lf 112713499443340)) (node (lf 958547) (lf 828747000005984282) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 954862085975212084) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 16107044942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 7231799294908138962958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 855774095328395300) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 1144026463994478597) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 8855401042256591503444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604047) (lf 78072305549326) (lf 8523604047) (lf 8523604047)) (node (lf 3211553) (lf 882808887232200764) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499043) (lf 9372026947921477763116) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 1022425977802244128) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941731) (lf 693636812161368086) (lf 1941731) (lf 1941731)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 16912449582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035945575462789254) (lf 124806381666352) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693613) (lf 792716003963699222) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3211649) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 9371864823832450269238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 720652913172807692) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 738678305993293856) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645284720644) (lf 1080966174210916410) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 720654012684435470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 91266445082662) (lf 2089087) (lf 2089087))) (node (node (lf 103364831641740) (lf 1080981567239487574) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107381) (lf 9372081023002843512934) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 6936714443421567451156) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 999903577189875774) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 7527091336166825705524) (lf 11879653543) (lf 11879653543)) (node (lf 118760746303684) (lf 103361073143868) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211047) (lf 7969849206241004863510) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 1080958476085460999) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076869) (lf 8191183108030599725068) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 855771895499833376) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 9371900864724097204300) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7305703364793423233038) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 972874282441506864) (lf 3293443) (lf 3293443))) (node (node (lf 6375858203) (lf 1135033558995271782) (lf 6375858203) (lf 6375858203)) (node (lf 69823216672815) (lf 1022420479036063758) (lf 69823216672815) (lf 69823216672815)) (node (lf 65427854647335) (lf 7010609506107596963860) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522871) (lf 118753430536272) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3359083) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 8412634130898297126964) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 124809468690512) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856913457) (lf 82470352158742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 126452897726510) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 6493920524759159963662) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783959) (lf 7231916400593078714404) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 112159246368844) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 1080981565829988430) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718556749) (lf 7305766415188206534670) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211535) (lf 999900278654894136) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 117659287601196) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 124804636737558) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 81370035126292) (lf 909421) (lf 909421)) (lf 3547567))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 9371972909123995729972) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131000460) (lf 6936642381429482881036) (lf 129756131000460) (lf 129756131000460)) (node (lf 811091) (lf 846761397710192666) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1035926879268028468) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8191029986742780477454) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 999889283538714660) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 119855693643854) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 9372026969911710318676) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 5682272796012252938260) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326241) (lf 103360267681852) (lf 3326241) (lf 3326241))) (node (node (lf 125905692598437) (lf 981883680853491758) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 846766896543399972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958115) (lf 6936696430122569564182) (lf 1958115) (lf 1958115)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p25659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a400b821d007600f4465890b128e0efc10890e71e1a36a41758ed4a1cf1c7c1e750e580ee219401f80730072004c00c860112b21b548338655219219bc2bd82b508fe115475083c6a1c7256436a83c721913f7e1288fdea1c31b5c86250df84e2183a432c03f0b6221944a050dda1b2083c150829890cb01cc03b8865056a4364690c8ad03da232c03b8069002e087c03980130196251c0348019007a01e4494841b018e348286cc6530cd543561e290c8999343244ac486592a6186c2c886db0d561bdc01c803f0c02435486489591196193c86c8913072a094416283b906ea1f2c3e8889310da220c43287130be6110423e892308ba116466450db894a159c2a2480590da201286cc2d304b20e8c1c350d5a1aa251c86bc6530cd143561d789530c36164437b8039007e432c48988cb072a094416283750c961f4443688650be6110423e8923088624a227fc4ff0d451e8e35c87a2a1a71bf412883b106e9432e01c803d21954346166839f0625433e421887d0f354336302866ea1571e943e84ffd9ffa1a123d1c03b007a0b2c855429d8c961b4410887a3053942ae1b08310982708a46094d27a156019a690cd211a5616f469350cb84b20e8c14650c98caa1caa863d067211a140c19886f2a18b194c2e550c38952139a860c6d90a5e1baa2d8c5990b612136426887d100516c635a85b0908b21b442250bf8a6a139285ec3bb07822a1285dc5810b151d3643d874d00cd203624d880d00cd4266033909903dd42e6421887d111142de285858c8edb21fc3b650b58a7a021a84ec163213921c644388710d0942ce85989d7072a274a859c39707322912858c0e303a142b601b84c3215a046c857c8250ec722043b14827904e21ec85450ad885e14a2855c7570e9542a63bc81d0a14f2ccc1dc8a1ea14b21f43dd50a38d5e21ce43e88730d09410e36784f720861702850c80b0eaf22043ab509f82ca42760798086a13702e414549a7934e269404350998f0a1d2a406c80d0e9926de413880d90f62032300c6010cd11e1e43d8786936b26d44db8086a12f059c0435095849a0e5c1bc509386f21f542a55091895e0f7420c44e986a20d240838159026d1386270868d09d13f6e1d18fdaa11f0b6c16c904c8fab1f543ef8838a11b1c0436e86570e550ca63698328a06b1c0c81a508b8dfe40d240ec87d1039218632184950be621842465089907e201a843c7df0fa942163de908390da213a81dc6fd076a40ea840c6fd058e0ecc1ba507f9ff6220a822c593208941f607680cca0f7181c34e8554865304c41945079881a17021f8c3f1005d41de1d287050e3541d63148716a0e704c4720507185a60f3a837c44d09521552828c7051f9a0e347e782d905b641423a7c74f00cd3f36382860d04ba097c7e6506d8ef21f0e43d87c290c3218444388008f8f20f43e3506b8c5619a2834c8650be5419e32a8728a09f1c1435082d905b6413c2ab48858e0a22142a850658e0a05f42a985510c1a2216350838e8e831d04442505ba0b62072831c68f0d42138a82fc63920bd418612c83a320bf02f4145482f912620ba82ec6bd0e311cbe32a872e8a43041c09e42bb895612b401742b7857601f415b451b8a421a4c28d505b90fa225a2e2c5930b89416636f872890bf166c2cf821e8e8f1d1c42f85f2a0af17cc441889310bd20de11f82b48e871d0c41b45378a6e021a82ac0bd0519414e4438830a0a3114c827c451005d4136227844b005d3fe67fc8830a097411c44b50498b3a167c017503191161ff643687fc9123128c2ac85428f4f40c444847458e8a1e9a3d1c5c30f46411e43e884c9fb33f642f95045881a1712821c84f10da207a820c28d207f03c415e503d8be620d44368864a0770b1c1ba503984a20b1c1be503782b604d281ac6bd0e293d2e33386611e9540ce41790319126220a3d2c86d0f4940be06880cf004601ec09b502d81fe04aa815c04d04391f161ac80670f8a1d3e435874ea0530b5c351810b0695409e1ea841aa04b00f411e81df04110c56199836a86170c2c3478314a047013411f821ca04312bc2a84103820a040c351501f859a0e1a80ec1350dca04da80dc2cb0695405e08083dd09aa405a282c4fd0a0a1a8a80cc10f09a6405e2a684b8a02b00ec0af8086a027166c2e3860ea023077c1034fc9847e08f41434ea59f92107c21c84749d431c1412c860e9d333a6475282291d413a6611782351d31403e0268241010d365e0c3818b1b2d3b3633186671d99403613d82bea01706340c883128f0b22043c25009809a08fc11147ed90fe1fb2803c6f70f961f4c3a38743110620dc2a285470cee17943895005876e031c0e550038dfe18bc35d8716a0031be436683c10e453ffe2f0871311061d1c3e5886f06ea17bc34245e18bc2179c34283751ffb21cc43e87ce9ff7224c3e54ff98e8222527e5cfcb0aad3f762c886af0c3e3f727fbc2cd06253fd637f863707561acc38b4ff38b3216c27f8c6e50d453fbe381844d0aa93fb631a871a9fd710f43754fe982de0df27f3c13103913f962cc83fd0b713f8e44a8fe1910e1f327efc2c506e93f760f685ac9fb709641c54fd9910e21827ebc6fb0946156c2a14fd58df605bc1bc4fd39126224238ec6bd0e393f463a1889a9f9f1554350838c9f9b15547e5c4b5096e00ba7e4c3db0841) (q (ReplayFast.packedGroup 6 0xc405640a9806202a2055c031015502be01880ae8267010c09940c98082032210ac0450429085e022821684270114109411f8066047a0f9c03503e508660228218823b00cc08e411b8066046a208c0470821104e0238412881f011c2074799910e1e623c0c8930f01077644981dc8fcf21ac3f3478990d61e223adc86b0eb520fe43588588f5721ac3d5480f90d6203a3f9c86b0fe51cf643d873c8fe321ec42b47e590f61f923c8c87b0f211d9643d87648fbf21ec3f847bf8fbe1efa3dbc7df0f6d1e7e3ef879e8eeb1f7c3ba4821907e208240dc83f10351ffe41f87fe8ee720fc3b9484390da41a23d8c87d0f61205e43e8816907721f442147dd8fba20ea3f5c7dd0fd521763ee885c905b1f7441648138fba204a42dc7dd11451fde3ee87f6907b20f442d47db907a1f6a3d6c83d0f591e4e41e87928f1720f43c54869907a228239dc8810e751f8e44087e28e7321fc39c478d90fe1e32342c8790d09219e43b868490c721d4342478190de1a122f9c8690be51d4e43385f28ea3218c2f941dd8f020772033c75300cd1d2e3a880668e931d2c033473f8e92019a008c73f00211cf639e80108e771cec008510387d21874356846f014e0a340f385aca203227439150ff8ade0eec0b783770d061be41bc85f10cfa17ac3918831912a221c418854a86eb1bf41ba437d8dfa0df21bbc6fd06ed0dee37e837a8e271bdc38947238df21c8a2a3c6fb0a8d152e37d854a8a871bec2a145458df615122a4c6fb0a9116a62c885a88b5716442d545ad8b2216b2874c04921d140de0259036909f1c0442750c98e02432283ec04920f943162cd90c4a0c318e4830421d8c560872848c04f21213f6e3828fda8e5f1c0439750758dfe41d2833c70120cd41663809058a03b012c80e50fd847a40aa38ec6ff0e39417637f905ca05b00ec8165027809e409a290c04b0a413fb637f8feca0431c0c810501f8e0a407a808c23d2021087e026821e844301341104225809a089220ec04f0839108602784208837013c20d4419809e106220fc04f083d1cb6380872c8e571c0439547298e021ca2398c7010e61088e0268222840f00f410345538e06154a2a8c7030aa10e3e382838e8aaf1c0c2ab454f8e06153a2aac7030aa91c6637f871883cb167c0f243e18b3a0f82068c04901a117362cd85cc826f012c09b4139809604e209ec04b027904ee025813a819f012406740cd8092033205fc039017d04ae01d812a826b012c09a45b38b3216ca2dbc5990b6d172e2cd85ca8b93166c2e44205807a0812106c03d0419082601e8208841700f41054401807e10021ffc03f07fd101601f8404880700fc2014407807e101a1c3c705070d0e26382838887171c141c5438d8e0a0e322dac5990b6916e62cc85b88e371bfc38d47178dfe1c5a38ac6ff0e29439e37b90e6a0df1c0c83750fb8c4e16c283dc70320f5217e026885ea1f30e5c87bc16f200e3f5239cc739002143d6213880ca1e743cc3308ea91a82068c73850f39cea3aac0d18d469e3f198c3338f1ea1e32cbc50f82a313cd12ce20e859d07ba1a8a258c60904be097435184b1096600ba877c60921dd42b60a690aca1df181c0529048a1db00ac01184549fa3067c0cc8095017d201e37c864d091e1c8c7e88806a1d71a2c34886eaa1d3027c06650e78df61bf456850e58d6a16642d986ed048a3e4a5b0c5770aea2d82871c6b50dd5438630f81ed04d943462c8859317353c361b28f0ca1973f1c77f85a51f6142fe36c86b70a5a1bba74fcec50b4a3a7a37ac6b7217d1bce37986870de9431e2c790b58a7642d27fbc15b02b21bba7ccc6950d1e3e4e37586ed02ce0daa78ac6b709521a8a786c363010d3b56595840d1625373e36d83630dd937366718dcf0906373275ecd651f32120c7c94e679d7a345c2418ebe9a43012c02683509a33346470181b51ccd33267358e07036a34722e1c5930c961b4410885c29753052c3e247cb807600fc3e548f98f5e0bc41a986ec91d31a9c30d85910dee21043d788830b5a0bd4262871290cb166c870484f8daa43223ddc7cf0da604c443e87bb064d1f363d9879d90da1e723e5c53509c1087601c803f08fd032e4a986f7007e16c401d803d01961a2c2cd869f043a1f2c4a088cb1226251c3e688ed0c361a9c3d183130622242c1c8835307620b1c10886d10e260c9485288888f9708740658953007e16c430086ab0d221bdc4a088cb1226186c1ca87cd0e26220c44987cb1fbe0ebc1dc8cc88f9b181c34e868b007600e401f847d09ce248c2af892e8793111c7eb421d80d201dc065885f0b3601cc01c803d1196251c10e88ed0f4623e41ce890b056a22b41088c071752099c5fe421d819600fc2d889410b36432c69040cb807e16c401d8069002e00f403b860110ca032c38f88e91282232c48988ed0b22193c12883b90f46087448583c921c21b34163894704223c5476a85a50b86212c427888710da1f343de903b064a0e441a9830a91ff0e7c47cc03b007a23d635c8ff68197032c87188e9807600f447686b921a1032e36d87a3120a419c86a80cb0caa1b6c034801900f2172c2e490c70831032e009807300d2032c46288ff11d200540098069003201e42bd857d11f605fc20e88f911ea05bc063840d1a152196034801700ee219410e90e121ca01d416f807706d6) (ReplayFast.packedGroup 6 0x40862bc9020a4f7090c15a52798af2457293bc2d102060c4a93ac2d3070d49ce32a905890c7210c4315271908a20d22d3c5a708d61ffe3ff88469fd73fac203526f8af61ca2936c6930dd549ae402848ca4d31c04370926785961a8a932c24d06e93f9e1e08fe6a4c70b44090830ea4c318c47f9525f895245e2378c6930de1406e36d8361203541be0be906ea4bb0ff427351998c6646628d9c7052365496e14b8212a4b30bac0f75257821604243515255804a494e07580cc88ff056c285813688ef11fc2fd8476a4a30b6412e838ca49f0464926c35524971f1c3b4473f8062038439f5223a4461d22924c5fd0c1a11ea923c3050255491602380431ca11eb632b873085571d2c3d682aa87d70fac921c7eb0eb9490635c86eaa3db02048f6523ba476046a91fc2bd048e1bca91ec5f50c0611ea91dc7eb0ed548e6121828ca46f0b2c90a52358dc21cb21a7c5fb0c1a0a1a1a3c34f0d2a0d1a919c4d309ae1a8a908c0e9242148c608686a2a45f03e408d522d811202a2915c1192453001c054522786720cbc35147878f0e1d64054522581f6046a911c76302351e0e10b878d0f051e2e3c587688193022c06452218126487e07480cca43b1a7c348834ca437090c10452198d8a04a41878313242f091410352158db60d22909d0b314b2279c1c98abca423024c05f520f8456085a28ec4af0a3948367fe887ea18b0cd419890c4a417036406b8ea8a413039406d8d129b4700cc01b80351b45204641e8810a40f0ccc09d52058e9620f42ee520384a20a6a7efc4391fbd48060ec81eea3ff09e410351fd866245f27f8c70505a63fc28fdc157027547e607580cea3ef0f0c8fac64f0e45345e0da8d16a3e70b0c8c951f185a60d2a8d0c6a92341448e3549122a3b70b4c1e291db23b946d630e91b4a3df1d6c3b351ed80f60af28f5c44508dd47a636a91e78d661baa8e3c6db238d47960838136a3c7092c8c451e186c247328efc25907460e1a8eec6e1078a1caa8edc605071d47661e3872aa3af0b4c35151d58a461baa8e3c6b9238d474e36286a28b5307b435785a8a3a319f439151cf872a21fa8e6c2cb2241472e35f8716a3930edc1288890a38f0d8437751c59072421c44851c38bce1c4a8e0c2cb06c20c328dfc0dd015d46f60b7837aa32f18848cb51bb894615128dcc6d5236f14d437551b587d216b28c8c3cf073e46428d9c2cd0962407a8bac12922e946c63a08712a35f090c15e51ad888e194424947bf84220ca2342c7bf0d0946ae3a285f2a24f1b0c89351a98bda150a8cac6ab0c4646528d3c6d50e5946963239193112e40028d1c0e503a146863108712a33f1884819519d8262103427d519b82aa04d28ccc2030b65465e31189eaa10b4214192519587321c4a8c9c5930da221ca8c8c2cd0711463e1d98ad69fd319447f4518d888e111459a518b849a0e5c8405189818e194414d5187858e0ca28c2c60d0515460e22380c70ca2123a8c0c2c706ed401e8038376a2ff056c09d47b78f6e1a128bec241044545ee343868f0e5618141c351798d8a04a427151778d8210028bac6c5061d45ce2798fbca2e30b341875137874644da141c2830c1d45be0ab8134a2db18c4201516b889a455a8b4c63722cf0eac38b51658942131a8b1c2cd0d45458604e80d0a2bf096480f515d889a153a8adc3d907fd456636e86570e51455e31c9155817a11ea82dc6b110e513e682d84f8a2a712a426f505182fa41428a8c1e10409453e226817d0aa9453620485cca2970f5420c43f182520b3c1f884e6a293195c36e843b0b91451e3408890a28b07542c75143883200b4815514182be0daa89fc6f907760b143918871112944f63a18866a0d30fa4834513b818e35ca89cc10702b204d289bc259071944d61cf838ca267091c1b54851888e1294425885120a64224410854b092606d427d51318d0e1a4c271512fa066151a896c1ed11f144ae04d80d0a2531d2c3d682aca05f187481750698ab241a4436512784060c32892c89520a621b2819d0330e25448e3118712a2431ae4187476d82661db439f511f87fa129c29586c109bd447604d907ca237026c06651198bf61c5288bc6d50e51445629a86f289ef1b3c44b881d09ee444e29186f2a22312a42a7510f8b4e4436263910b9036211a86dc6310d820ff47f94fd7888e436c7eb5109900a20d2883c6350e294416252855d21f311142a150f58c061ca286dc835100a123a86ac2430419427635986eca12b18bc35d8714a127128c83cc4470a8541a62639055902e20ca821c74b0f5a0aba81cc579095e153a817c3e90b4d406630d8712a02f09441be500d9006207427b4fff81da033a7f4c24b10853f7e1ea841c90db111443648f98d5e23e27e7c04721e93f2e37e909290c3110c4304f158dee3ffa752c24d21f1365e2c9904289d3348427445e38e063f2a2f0c5e30bc10a762c9829c91471b3c83c48a1809e3a92449c7051f9d224637e8fe8910f1c0c78a48818e02435243fc6fd1fbd21f6123909c90f71be486d48798dfa425218ac159062921de025902e90eb18e482a486f876240e2436c6fb112113f627e901690d7060c6cb485989fa406242bc0f120190de637e83788b4f16442d34119806604622e0c5930b8107c601a81f083df00d40f743ed806e0fb21f5c03707d50fbe01b83ee815b))) (q (q (ReplayFast.packedGroup 6 0x87a9b8c15b026d4dbe051809508f54db62518548910b22143068552a6d711dc23d803f20991716324840d10a217129b4c02709714d9e2f1904f071d208641084fa864b420c2e2429984a20b1c108832505324d963d287bca6c74d840bb85510aa612dc229802ea6c312d4228854ea6bf0f749a6535d83ee07929adc2cd226d46ae22391ab23114d66316935784b20a1a9aac2510c964abe37e92aea6a7092c870532da3ba181499653518daa1caa7e4c2590c5a3f229a5c25924e9437686e88648ee7193c2bb80c70ee61c8a93cc4af24f14536169838ca25f11142ae912ea10b1b4410890850b87173c2e14491900a1e9432280c723120a7c333820f229a1242932c2c50726499299cc2d326710c262c983088c17182c9a542fd82be0bf29a7c4d324d9493e0a5924e90a315b442851a58df24692258c705096112ce02784b290c3185c4304203874e080a883c6a9220d3f9e2ba8fe6a0d31ab4834534d8cae4d32964c14b259102b606d80aca57f08a495f52a58c5a4a9292cc23324b107762cb81dca67f03c499f533d82b64cf28e5c3a923954b7e0aa92dea40308a4900524782be491a905c361246d228e32488a28193035406451ff848647fa904c0db2415481e0739208a32f056490348818c2a465a437c6fd10dd21661ec885890af091c42b47ad8dc22202300c6dd0f5917e62fc8600a1fb077c87e50278872409a808c03d20214d3636e85c8a69748c4051817ea65b0f1493a518385a24cb2847d04d211e05d41c64ef38ada460a12dc6d520cd080e361820310ea3bcc12d8257005e0b440908312a69343ec32992f50b914d1e3ea837aa68b3fe439153438302061c07a5097848e425a9a0c401004e02fa99fc24304f20afa99ec50d02714cee43887b906494c361ff930d08054ce689b82b4a66f009405f5335810a01fc15a53338d6a16ca921d24307d9146e297851aa66318b433647dd8bea181414347ab8f561dea2b0c0ab0eba1f742b040a181460284307532f9c6a06c4679532d859e00ba71bce37086a38ba995c621088a157423551638e0a458a994c5f10bd62014841848d0cc21702993d1371d4245960bc81752091441e2af9164970b110c2354b698d66441a378c68d0de12d8e5b48b630ada2e125b4c5730ad22da2845c62921150a6e322829a8cf319ec33c85f2a64b164c31f8746a6471acc38c4fe79fce1dd444e9000a643031c69e531d82ae4c7409b84b70a9d45b68b6847aa63f16742cc84028ee71dcc0e5531d82ae4c6e28791e50aa94c66257857f0a9d1dce3b9889aa62f1a4c34686ea9b2f10342e78d96a5c310b41e9848125c148be0a0922ea62b05641998134a6271d3c4148526a463043c918531188ca4c3e045930e9fcb18c47f2530f81aa02aa986c6310b65103e240840ea61700dc216874ea61310ec04353078dce1ba408153058fee019a981c10703294c06925835aa5ff0bac1ad428f80460332142c2850bfa0a3a97ec165259d4bee36b86eaa59b104c96683eea55b4ab43b552f982b24bde275813aa5eb0f5421c83fea5e7038423080aaa5e30234055440f884e103a977c4a90aa94bb6370872aa5d709041b552e98c4e19aa973d257026d0cf619e83430d454b9621d8418a5c71ddc0e852e189ea103a96fc0ff026d0cd619a832b0d454b762548550a5b7005400e8086860f004c00d808685f70c1c17d86a2a5b3109c2408498a4571d5c915484ba4ae4b1a184c8711096171217ec12b05fa0c2435140998292489204bc0970132183a96bc50725a14a5e11e9296a5ab0d0481152238066488a969c27d056d02b6045846101594b460ad91e4a59f00e40778086a59b1f8c3f752cb87b21012964c0fb05d60462963c15b0a0e04da26ec081010a1374201802b02554b1601680290806020c09550af805a082208dc0fb029a130408d90af0a49143e287810b026d4b0e0839036a583129c29686b709c9452e21c914aa2cf18dc3459166a573026c82452b785d2052c08c411182224122630d2b718aa10b46304c13a572304c60252bf85da480295ec0dd25770234054521b8b32167c90d52b9846a08bc5fe52b7886a10c4626509983b2426295ac74d0e921d64915c76324554ace18292a0a563024c06642ab8cca0aaa281c43b0a054abe42187d106f54ab64168528a54316642cf92a0a5573fec3d752a98be21522887c61d07d2443a953c83d0e95140e2cd859d0a061072155c29305554a96158866aa53700ec94d52a3912a3f841bb4c2198c2199c61052a1848a082294fc6af0b4a0bc294ec23f043d4a6e080809520914a663458714a33320e4843837682ef05ec0bb802ea05b1b0c8cc49438c663fca28bc15b0a1604e2288c5110a2e1a8a477c155205922be47788af03da250a94bc1df04093cb616c825d070d3bce31883f30b71331e6638ef304ce3cb294ac0f108f14a4e075911aa52311342a9504f8d42413a2f1c60d04ba097c2f1528f894a152a2d3c3e90b4d4a36122820ca51700a410451d3894e474a8dcc6db0695467e882855d233d19ce35b91b88ce319cc2fa86709147164c45150758d6641d2944c157026d4a1e350854d1f9a0e3a942c66109194a0e16186d30f014a060ac813aa4ff15ec8d3504f8aae114c8274519895e1462854c74d2151475e36d91d6a4fb18cc14551d78e0a475a7f2c6c11fc9) (ReplayFast.packedGroup 6 0x2860509394a90f03cc15f51efa3de48baa42c5350b1d520e4028492a13308a484c54818a724c1c095547f827604d436c9256a8fb18a4a3dc6b30e2951e681783e90ffd41661088b2c9127416444946c5873e04a43629170a57b12942b290789a4f349c95e54778aca467a911c0f9244551d62228842a8bb0e5452d52a585624a92a20c6cb288146d635691b48a3b15e428e502f8d5a40ba5a5c615169516a630f85a891270e940be838d0d1e517444943f18d1e0fc238ec3ab0c6e1c72a39c24d13994ece2bd94710e2a4ecc343860324dd51c62bd85f50bf651be93786930a9d51b62ad855f168151ae301854ea8d348f483554678e22517aa32c833107221cc84385ef06f550c63119430a2bb15ec8ae5463878e1cb2a30d0fd26ed4df632a906a8c5f18bc9be545f818e358aa2ec5fb0e2d4aa61d992a8a1a70b1c869545b8afa49caa2cc25106e90f561ea840091233f8482988908a6f1b0427384e307f614daa2bc4e309ce14cc20054558c3616b29efc62127bd514e2c8861d28a31bf432782511085513e37e824d0c32210a448c54b0be22242a26c43d09cd4e069c0906aa24b449439153ffa88615ac9ff544b87c6139aa24d0530a8d511e253852b22f12276843889d0fa61d0c25285670e4617a42a554458ae22c2aa21c64d0ad61c8a88cc5510aa61a3488c54418c9a15c4391543f81ce1d22a1ec64f1fcd1b8e0809374882f1b8c32984170b911636291858ca3c70a8c8f1543b816a113c23d43f38c6241341f9802ea4fb096493e415582aa04e2a1cc0c70aee35921f9c3f308e950de06391aca86b096415a46c38c4e16ce36185b2a8530944a1953b3a8521c52954c2c70df605bca1093b3255150ce83f8374a8630e5c8c5907fa0fe1c4a974c65325d1508e2b49422a85f17ec2aa44b7827a148425b542d807e00e423e542b84d647aaa14c68d0a9d4a9612287dd254946a6444888310e620bc8d45427a4ae04f2192c325103d50967f0874123860dd2954d2a906f9508e1d982c70dfa128c0b794210a9617b62f885ed1ffa2242a10c3b3058e05bc9d1541f876e21faa0ed0110699506e16282f4a5570b1412681ed06f64aac17a541987764992a0bc56f224a47da98cc3a5263150564198542a0ab132c82a8542a7633fec42046bf8d7e0ea438c510b82de1bf48e493a30f9e4ec42a5510787d240bc8859106a82719442218746a80f0e5ca039122911f05bc2ad8fd50fa6421c3a1888f28254f6622393d8a8271c4c2f2936ca8231814145540f8c5a0a2aa06c613108546f67fd91bca6ab164c9aa540b847e0ae2a04c17d26b5501e83f8878a1eb15442a9869321e9415e2c9864920ad16ce9be85b2a6331c64346868f280d15fe98c86030afd501e0be838d0c1a1552a02c03d00760c4a753cea71c3206a469e53a78ffa21142c8861d274e440aa01c6290cd150062b59092a7ff3fe483c46358c6a472a9fec68b0e2d41660be8fcc8aff15fc82c53fb9ac639040d48ec0a64f0e9c1668259264e21d40fb908ea7f305bc9c3435f859604941af830ea7ef10f420353af89464eba9bec03f007a16e22d9d37d0b6541a62519068a7eb01ac01744b7896e3fba9f9c44d08f54fc60be839f03354fbe2c98649088e210a258c6e509614fb61e791dea7d7157c2ad8b449e2b0b1c3548f14a24f0e9c89353e9a3061a8a9f3c6a90dee12849d64f1589423c5228ec52f0db214729f2c56507914f8e2ad91baa6db156c9b65135859a44d29f0c6d70b914f7e2218842a7bb06d46bd53db881a357a9ecc65110853c563698f14a7af013402785cca7ab183414453d38ab64f3a9e8c085043d4f3e2b6909288db111423650a1a14212629e6c3a320a14f2e0ef821ea7930e7c82845b58c6616d29e3c17d20414f1607d8118a78700cc01b84cea78318c42da504f82de413a410c6cf0b26111c2b2840d10421d4a9d6c593275900463c98010970b12545c253bfa21616b232ec3e90d5a164422285590c2e21143fe8843205e197423551c18d7247029dec3a7017a492482f53bb8ca64cc23ffc7ff23d54ee62c9864910854ede25786a28a3315e428c51eb8ab247aa9dac5490be20de265ec40308ed32ee65e845f19754d1e9a39386a7671f3c2a493b18bda21ca9d7d3a3270d4eb63678872a75702f491e535d859e4d729d4c6570dba172a9d3c24910854e96080812aa7471bf4419883910e6421c2f7837ca74310f41ff53878ab24e1a428c40d10a2228a75cc6fd02de15642228eb8a6bb095c9ae539f8bf618341465369a6d205fa9cec03d00720a129cdc17f0202067a9ccc57b25212d2e30b861316954e5e015817ea72b48c40bf53858ab24e1299dc59326754e4e221846ea72303c405f4eb9a07a4e1a6ffc2470569345668a8dff03863ae29c7c10726294e3668e8e0703863b42997d32f035a06a46ad515f817a067a1cec39d22bd413e251856d088e152a2f1c56d10d911ce2f1904f071911c623884730c1d3cce79985411cdd4e2e2c986d12677084499d53858d5a0fa49c2938789464e1a9c4c8450ffa440a9c3c4450a914e1693885aca70717d49c0c60308e90f5e1eb8404a6ff10f42014fd1833e03c47e84eb79ab23adc0d48e32a6fb07ec017537b87ae0ffa1c4c3cf07114de6033881309314dde2d985b708720f5431883fea6eb058409553738482)) (q (ReplayFast.packedGroup 6 0x11e687781130c0e1a742cc85f70b3a1a2c0d481c3036a2fd46298beb030a060c94a8583185e11e46289457189e13049fa871116794596022822f0e9143be7ff8bc4a0f731342138c4a90af108c42b842b20b31074625430f8d3e1a2ca6e830f243540565e292b1175d3e4e30385f7188311d49084bd784d64802398cc530e621c840584bb597ae06840d18bb48443166c2cf823f04412f5e5eb81b51771304601d859f0b3a026c080802e980f0b1c1269432980b3fec47c4bfb8a5e04ea058c0b129b10a66368864b07620a62058c0b117e32fc429a90ea97e31a44345931f0dd52f56041808506d52f46a6f8b3093ef2fdc5f885bd17f5215e2188437189d0a1e2cd859d0835057e20d8c4a816317dc05885ff0cd102c605892a1060a057c62a8bd1050e2c242628c66850f02c495083050d3a1a2c273415fa9c22cc2058c15f0162181c2cc85f70b362c9c5968b310b9e43ac62a8c4110ae14d4584847907d22baa0afc5990b362c9c5968b310b9e3082058cc050d22182434f85f70d160e4438b80b106263e4c0378077048e0a1c5fe8120816317dc1c886090162091c143806f00761a2c38b8bfd06ce04868598b328163057c602859b0b3e08841b58c0702420e4401d806b0bee18245ea80b1051a27dc8778c0b856e4d0a4fbc391180a166c07689f720b22882603cc050d160e44875852302be0dac2fb87170c0e16642cd8129164e256c5968b31166640542e7929b20f52ff6304869f22c927de2fb8609050e301c6088bfd1816199c13289f6a0b3416454c531582b24b6c98a54e9957e0ec454c54e78f3e09ba9d8c5a927624992a72c5990b3e536a9facbaf08ca313294dc95b0076182434f859f0b3a4a6c1c68abf072e27a409080b3005d2f9e5d68c2f08c230da5eac59f0b3a01cc9fa4bb797aa2edc0d48be6a9c708fc42f540d80ee01cc15a5165a2ca0e329fec447281941ee298847920f50abe11b80e3055d10762cd859d0a161072602cc050bfe17dc334521d8b36167c94e921ca53317dc9fe4bdf806a08cc85441778b3e16740bb4ba5974a2f7c2308bdca52b17dc94c4c05a9b20d84a6c8b31180a459c1b194e112b6256430385990bee43ac29190b50a5e14d498f907b252a3082602ca5b254253842cc8b27180a27a2883c5f70d16064438b4c0583da301283dcb2716662c2458a8aeb0d4e441a0bbc17720f54c7e21e931ea9c316642cd8b270b9e2cb2a6fca21054627a2a6ec5990b3e09dca6dc243040d208625288209a4f2fd45d78beb01ba052469352b9820e4ae2a6cc6910d161bb2a6bc2e905d63bc2a6ac6e5078a1cb28f3c52f23cd43362fe90cca3671ae4a0291b2a9a711142238adaa9a303cc6ff54cf942e0a8c4f0421b805a086c20d4ff1894e3fc2a65c733129914b629686eaa7af3f046bd84831f79231e06388c68dbb195c36e93d68ac313042b051f7848240aa5b9cb73278e532a5b9d1f729962dcc2ba857716bd2dce5b993c717152dce2b98b729bb313bc6ec54cd86a60bdaa65d1f715ae15dc56454618d6a51828fbd1f7159215cc2bf8acca3ef2bdc2b993c716213fc635b8ff092630eec8fb8fe3202d1dce1e18772910f1b6c443492f925e24c4043519b81fe466a984c04f261150b630685fd28594d961949365053d53260ac91e4a98f3ddc6e484c31f0941e6417867f20f152ee12382b8a30f52ec44c4f15876a3c5289dc57322751cb62be872ca2130ecc8c3489d8af64d8a448c447257a4424249437d8ace129444e889106fa22542f58722a98b0b143559432a9871b2c2ba8722a08b1b3c82253e98d721c0c303845327d153061c89322a97f1b2439154bd9fc6510282dc4a320b550362b68546a1571644a064fd584a246248558fd488db18842ae846c9d6b164430e84430ea5097616c825d071d38966a88eb5035238b26a4cd4903523892822c649208952ee42291b4a973025401753b78e064edaa5bc3bb0aee1c8a942c649081a164c3a88fd9208e200494288a2a96b1ae401e803b0621518636e8657269a51842e54f759b8e13147ba5099808a4262a58c6fd296152ce252816f0a9552bea57854aa96315b40b7844727b21f4441a9005a3921a0c2a5477182de111c802877120a63f842a58683202d52be41c8775039952b61cb89e8a937031c9e7856d2935528e2c894a2a957113423a54a9889a18ac23a54a78c5a19a2a52c26f01be09b2a51c61f1fd141b60a781d120da0d52a50c3c3142550062b6949ea74f11143269401274e20d2131c5f104c54f6612893d8a93f0f242ad9032a7474e8c2a554238da6508a8e8c4a307d2156426743758df2193422188430fa222648e88374a54f11142ac84a30c3a0fa437c8591291621b48348835106621143fe8843102e40bc237846b0c8e133c11a843501c2053495347ff87d21ffc8da4325864a13ea7fec6f9058e3ff481d48518d9e21427d7c5cf1f5d4d169a285e2a20b15a4882532b87d240bc330932aa3873f843a091c306f14c9e31c9326a93b15b49e980c7293720d440291aca64f4eac9935499817a51a2a4bc65524dd51ae34686870af651ac9375345a2123bca43dc567268a21ea514c6430c8a28a2a4ac5350d6e1bbaa49c65529231b54937548f862e0f1aa46cfd32881098e131846ea54f4a9c2ed548b90da49c48da54898876107284dc62d2135) (ReplayFast.packedGroup 6 0xec07f80af2092314c0448093175e4fd407080ab0eba204c96c8c4b087610720afcbeb02be06845fa42218b1e057e628800b179a181c34e86090d3e17dc0c68181031e155423e8beb185e4a641c693f50e222d0c0b78ac28267012c027851e822303fc82440af81fe4b1a005c00b015e309408982370466305c1878c00801731340578c250296002c5ee80f902be2ebc11481190ece04443c480e70266305c606921d044108a60578c250b32167c16f82eb05d2300461782810415057e0058bdd01f2010c62680af184a052c08980330b32167c070811102320b7c1758c01061e082c60b8c5518c2098433290428223010c0578c25029600cc3b38c610e9d002e62680af184a052c019804b0222057c3b3822900162f1402087490eae0a1c60082eb259204645f580f70526167c2ce803929710a1e6268229006604440578c250296002c5e280410e921d5c0af87670096167c2ce803d050e0b7c08c80f701f600bc5f5809505272ebc156930e850f02bc089830f182e0104612814b006616642cf90250416303462a82610555002e626822902be1d9c088804b015e30940a580330b32167c1438c170016300401e92b917d603ec08c82df05d240941058c2f181a3154130828122ca2ebc3ab80c88017057c3b38287182e31341148111009602bc612814b00660bac964811917d6000c00592b90e9200e43c28baf04ce07ba143c0af184a044c1878c01259244745f5422981a6036c070901482bf31343c4815f01ce04cc60b94e31819057e6268111015e30940a580330e9e0114606815f010a217a0afc033189a04440578c2502961d3c0238287189504462118433084e416462740c9811a037c05440c1811602a2057c0c10f0a00cc0648c0d008a04cc0888c17045602bc5fa814904520a4c5e29221055202bc0648c0d0222305c115804518c200cc5d7815f1a4d0aa60888c1701923034019804501821e14099822b015e2fd40a48229052644ac5e24229989a199c6309128815f044460b80c10f0a03246068133189a1d5c2ff85f7015e2ebc8838191185e314433786670e222cba057c0a702be0ab4057415f8b32167c1308267242e3002088c0c10f0a032460681330eae04445e28229175e022c1548bf501520984a72815f18010aa60888bc5035e310c23c81a317ba4e3c5f54229848e03c4114827b056908a62cf859923fe30040648c0d01821e143b18c2f05da4afc1308229012a2fac07d8119029253445fa42298c0e17dc23a9390822303043c280c9181a04cc3b18049045230040888bf502920aa401c8093209203dc1b78c2f05da04621b7c6070bee09ec62042a9819230340608785026608a40888bf50eae2ebc1548261237e0ab69fa8c50855303b46ff42298092091c06087570b32167c01e92a1040e47fc16f8261175e48ac95d814117d64ae45ee411181821e140648c0d180204445d7815f82be30bc13592be82bf2ebc0608785019230340998757030a2fac62893f525e104460c88f93022230ba099cc4d0b32167c07380db01c2039460b8bc5175e2fd40c891ff1f2630bc600811184c24afa060c0c10193090442f40c1822230340648bdd028241ec019804502be1d2406980c1223504460998baf007230340648bdd028241ec019804502be1d24089869d0d3e11e460b80e301b22fd45e280490126060c088415f8b3616742118c550856057a099cc0d01922f740a0907b008a00cc09980d30e6104ce60680c917ba050483d8045006604cc60b80df0f521a5c62981b9035a2fac5fa8185185e09a41544133819211e45ee40c982661d7c0ac85030966305c0648229175e144c5e280cd004604d2114c75f055a310c28184b3182e215c211824702b204cc1b58c0d008a1e3c01985990b3e47fc60081d90452085462a85bd189610ec6278c4d029a0dbc3a445138ebe0ab462185030966305c42b842302b204cc60680450066035409d8531189e053428948578192091c98a40c98b36167403f80ed01e22f146268baf0192120c0af44b38966034c06f80d9202912ce606822b02b204cc022803309661d240a68bfb189d140e0ac8133181a01140198503182e08ac1498bc5026a008c06680d301d62fd40a4873198c21d22281c2ad188604cc1e785030d2217fc39442ad875e0ab439883c301611cc634885ff0e550ab660687a90e62305c1158c4d01ce199c156476fa5ee104a398c3af0d2217fc398872b01611cc63908c530a07091c0ac8133181a011442a803306d631341b78503189e05342198513a0f61d22281cc4d0a06312c62a8c610b7a08bc33085da86df1a7c2cc859f0d1603940708bf5175e47fc8054133981a1a442ff81330666310c398836f029205345fa8583189d0dbe1998c43062e1e3c01985990b3e1dbc83d8c5510ae459490081d9180200f49508245040e0c041ce8c2f06de2f1406c80d521dd0dbe025859b0b3a4ae45f5836f157216f462585130841480692d911b819e2f12877cbaf23fe305a3b7c76f20f708bc62a476f81a601143a484b390ae3152099c317181a01143b7803317ba050407c813309d611e460b822b2402314c2598697a23643bc5e281a917e912ce348869f0d2e166c345807f01a612cc83d8748a23743bc5fa81a122362faa900c4eb0b36167427884f5189e522462550ef8b06313c6268433287d)))) (q (q (ReplayFast.packedGroup 6 0x1ea60d781c11bf5032e06588ec8b9312942a4421d802a254a065c01512a61f2c01f90fb1282087400a80cb0c5a01d4039807700f222a44974503a4ca07b4602445980e600e401e80770c0a195422c445d80e600f403b8261054607b415c8ee4802b51f400a43d58a0635a46b684811acd00561ea8b690f9601a400c8079002a265c4b089930daa17244be8991083612542e791e71f6e10344c5401580d2005447389c50c8a0f545b489790c3a1f2c45386b300e600e401f80770e2a1c6431b839111860ae412582a31e6e32bc60c845d117e1afc482401587aa2da43e586b3002a006403b93b30daa1bac8f38523097222d42b188b90f52233c83488d691732574834897e8f534ecc36a85c916d20f5401f86511172259c4d589a907d21ea22e4c01900f2195c8ac857d0832172245cc4a30daa4ecc1ea8b690f961acc00a801900ee1bac8f38523097222d42b1906912de258c6cb896c916b1b5484e86b30dfe1ca48d385f50bfe1c5c19a86a305f23e621eacb690f960f54034807500e601dc03c89b511b6263c4b493b3134a260ca3e89af116712549a248a780d225e41f489968deb187c45f406980d2254c37a894d043a0f5437a89411fea22b430f88cb049616444a686290df201d4039807700f2422c497892907d2504c4208fdd239623b23a3c3ab20e91bd6465806912a61d1c35f86f48e8f196c039807705791bd637a88ad07564e7237ac2a307aa01d4039803d007e01dc03c894111da1f2c5b481ed125e248c1f48ede8d87119479a40698e6601a22f9c03d007e4f0222cc2bd051101a645380690f96264a034c8a700ea01cc03b8079125e22cc22c8069007e00ec96086b90dea2fec3509405128224ec49a83910d4e2fd222cc7cb1166188445387070df200fc46988f70c9e43ec065898f0c5a164445a824b073207b43a38fdd08b24654445879d0d86210a22cc45908ce539c2f9474787321884420884910761d1c3cf888904de11748ca46c388b609ba034c069002a004c00c86c2916f194c9f048b3a996087610e8922914f532c453890b0f4623b401f90fb0e0e032c4a0862b0c5a248c454cc131159229ea6588a700ee005c18b902b0e0e00e401e803f119652a487d88650196248c4a089470c5a0fa4108940d115a3b5c65582671e09229e608870700ea01cc01f807700f2229c4d588fb21f6032c4d3862b0c5a259c60988b6914f30443668707114e0b0c4628901019618aca0b88f2914f128c60886cd0d521c1c37c803f114e2314480864f21f6032c47e86110c5618b42c888f3115211141258862914f156c25186cd0d5226b445388e1077e4ffc4c248a78ab646542518077002e0c5c81586cd0d521c1c37c803b007e43ec06586110c5618b438988b3114e22ec45c83e9077e084499d82e91b5526b603b8017062e40ac36686f9111246a48c98beb0ad6261401f90fb10ca26b2608cc110d521c1ca6580cb12761844316855b180e22b2612c2c317d5305e2ad86a90c4240cc4364c1387d2157c6074c0d8d9a3032608c8ff1225301e1da8397180d303e8ca90b91fb930361268ffc98031ab4953428780860a1a45dc8bd10ca22ea5fdc03b007e430a5fac567233d1db6021876c97e34a7c7ee4beb8b22428a5f2c2691dc52f86310912e97bb3a6c1768eac979b00ec01f86b9296a2f1635084e6975f399468b8e00936f05bc4c0d1990a8925c674f8ed292d714d435b86ea917f16443a3879721c1215e356910e8f5312547d745c7858a1ac42af86210b8d1aee37286b905964eda336c55f280d18be1f48fdc8b8f0e5483f837687ab1aec317421b8ade15dc4c041e3a61e120c850409d808a010470b8cff013a171c649821b03c618ac31890111c1e39841ea88571c410f56076940a83c7027492283d50c4e078c72b80451c2e086c04e83d50c4e404470785c7192611844b585a51cc10f5672b8e610f52171c649897108ca397210dc5c71926027492286390c5a39841ea821b0f5225c21eac09d0c6618e492283d51c96395c04e862d1cc218e42e38c930f5211844b845c78082488467f421b8872395c2308e4a83c7392c074c43907a902760208cff013a03a464980ed1c4201f40228e17248a086c815822321fa078c2e38e0f05123984336885784ce1ea445f421b808233fc04e807d00fe011470b924517ca086c020916119fd086e10d821f2026027c068409d808233fc0228e17248a2f940668027004a027404f901327a2106a3d4c6611cad1e2e92c875f8f164b22398ca210d2f0eec50545a7a2b2107a298c0db2615135647784d509b61a8a289c61d0b4d140e2818fad09063e92281c48b090e3e8a02fc6070bee11f202ec05f00ba20f42ec44b38d9a0b1c1be449988561d3a23cc11f0ec64b8a088c04b022110762198499136e14921b7c1cf0b1d0c3e8c883ca855b011c0228c0e8557089c42f8c128553024c04d819c85271984610400b97e2002a143c14124450a061cb871284531284267422198ca316427a8be0815f02bc62f848318b5057e0ab91e4815f121c2458c568017002c5e6815f17d602bc0c08bf4815f088462980af03622f12110c15f17d602bc5e282210b064b5c5fa81a917b9057e0578bc50442057c2c181a317e9057e0578bc5037a314a057c0af17ba01240058bcd1822057a057cc4d0092002c5e6822118a2) (q (ReplayFast.packedGroup 6 0xd401b86fb0ab21ffc22291eb127e1fec3fc9003102e4c944d4824d0d6224441d088ea936b0acc33845ab8c2616aa27cc575026213e44da4b858af65244514c603222127160819374938310342b98d7293730d4c379493b877e24ea28cc6d90a3126d62ba900088df00c401b84450aba11ba4d7c55b135126b601a8033072a506a2d5c035006e173c2d549ab806a00dc35785ac9353128c9e149a7894a1b2c9ff47cd85ea1f3413749a5806200dc9c9499f8d52156c25193c310321ff401880370c4247aa4cbc6a70b591e265568395149100fe0ac803e82334afc17687890ece0462088c6cf081a19242b28447094a40342464013802604424c9c01317f905de0098176913b004c44e499180264fa24c7c0132611262e00993269127004c4494537802614da1f9c01307e511ce00984728963004c258498580264f324c1c013279125fe0098fd092fb004c9b149798026423a101c013040525be009918292db004c84b4969802641424b3c013250d0fc600983f092c7004c863496180263c324aec01321692566009909e90fb004c43e495380263f324a6c01320990aee00982ba928f004c807402f802600ba043c013010d1b0e4a386c31e82118479b46c388ce1b0a4a3ccb51962117c657494188c2324249dc211123924d6134826518d924be32a83ce8147028c22a49298d3a512c00549238d4e406248ed04520965102489d17d0de5242e34e86930d321a34a13421f8cae087a20ec14709e6120c20e48218c9220823dfc3bd0f7d24163118c0680330b1400c4901859a46ca448c565112123fe1ca94c486fb1b2c1be48fd876e3f523b8c3b70ee123ee01a909891ef1aa4a0042638bce098a43dc6cb10f523ce37d93d891db1aa4a4f4077892a01da298c0410a611a5e1e186968503188c14048e78c06172a470c64d296d236e35691d090a3192442848d78c3a51e23ffc61d0ffd22b61c988ac91a718749c2484d909a4b2a08cc1410231233e07d92b68e5b1b7c39648cb8c8228a21afc6b906bd231635c917091871ae48b144dd8d721372460c6b924c51a2635c9268861b1ae418643138d720c4a04ec0430139136e344868b0d1a1a1c26d82fc917f1bec8d548bd876e442a447c6a9111d22ee35c900a91731bdc9ef48b5878650e2456c6af2555197637d865c8c17181c30548a78d7249da426c68d269d1e8e30b8b84823303e408c40b780260ff425682bb209a02dc23e478b894a13ec8d68805103d1d2e009817d250e4d9a2f7c5f10bde1bec251905b282919de7488d79036a396a300c1a319f917ce035801b075602fa2e1c1af038238122e0cc9d1d96118476244978db2147a061c443092e030c247452d991a1194723451590da49c481741d983b21e2a188c6b906211346283917e899305642879227026a04ec28a925688d30b2c23440c984d20322234c6e523a508560228011042911760a582eb06a911661e9842507dd106e01880e10e950f5612283052516491a1d8c4d902c204ac35c9247087a1b9c98683d905f90cce1b19214862b1704426848c843b3e446b184831f2d032e35b84e280f310b421a8fa680ef110c321848c80eb1b6435b852c80e7186412582a304d901a60ac947f0d720daa01fc333062a1ae4a3f403d89a219dc264403b8026425c37640398c4e4cca00bc6a90ab640cc9b640158bea181414640138072005400980690f4600fc00b89591196242c36a82c7076200ec1a99085128e195c8ec403b807e232c00987a312160ec4163825100d2256400b821d00721a9c30d807500e600ec01e807700f20c2c1c890d328661f448418bcd0b8624bc4a3855b0cae524449d401780261e8c00a806912b2005c4a6403f802a244a01cc0130d7200f401f85b71281005e1e3884e802b23fc009c01512a6004c4918039115a232c47683990072106c2f9807300ee032c15e88a7002a005c01e83d5054625042e781ed0daa251c76d865727521cac1d683c52055106e22c88ca807301cc03b80cb057a00e401e841a88b301cc03b80cb057a004c4768039007a0f5449185f312821174456841b8c7250b414443d581962532177c5f50e55006635583952851004e49488cb08b222b41778073019601dc22c82b900f2229c00980cd003200fc125915908360f5423480c7007200f463b8d2904ce3502234c625088623b40658015092a117c4e089b90dee1aac1cc90570e250bbe22c82ef114e23b40658015092a270445e86ab073215f42bd899f28ee26aa177c563018e01cc065807708b20ae43288443002603344768015007600e401e803f1ad231dc6948ce5116a3504247846904ce0bb417788012362230222cc651088601cc00980cd11da005401d8039007a00fc30080c71ad231dc6948ce5116a11a417682eb05de352c22c8563091e20043a0871312a5116645388b90dc2116439448b980ea01dc1b544598bea1162300c0c70c02032c00a84951382188447686ab0dee19440098073019a00fc45c891d058a0e5412891cf28661f4422f8bc327bd180624a80cb002a270432888a7075e031c84686011372158c2be857b133e26ac206855d112118060398079114e004c0668039003200fc300841b07aa118463c848118e922e603980cb00ee0af41d1939c916b00e401f8d6908ce31da454c2a326a5229e03489588f973d9478082eb1bd1) (ReplayFast.packedGroup 6 0x2473c8183198209a406f8a18826b04a409a83498cce378a09ac3490d8a2a14788813505220ecc5054c2982ae511c09d4c27a17a2882542c2a11956281616f84bb02964c0408f4349854232ac36282df09760d2465b81358d72309c6148f571c56055c50283cb027604d436f9256940b1ae4234834318e90d261508cab05be12ec1d78cb71e220a445428a050dc20b2c1a44a85950a0ebc1dd920b15312a161d786c5246e2a1265bc14b249a047a65ac6330b6132be13c9390995732ac657823904563c42657ccab1e0608bc7944cab845a08ec11b8f0a994f0ba41768ee697bf053c5ef4c9d84664bfa258c2d30961324e7938f5f0cca3d9a27cc6cb09f10fae6f78e650352341a006c00d037606940db8cec801b2ebc0d181a119e9001e85684c3000e00341f54af588ca11846b54935926a34ec637826b1a4528668f780a88f7b47a436a86b30e2a17d42c187288bbf08442b9840d0f79151606b8d548a8703c4a5d44b382de12ca237c4a50ad21512136c56f0ab61aa460b826d0a861d0c446889b0e26248c3cf85df0e46530c363846f161e13dc590446f8e662864588846f1645286650c8adf09ee2b8a50cc65320d5150e2b7826d0e66128c2ad86a92126150c2f885e50bd21c4c44588830f4a3f4c3cf94d315ee2bd431590dd142109b6136856f0786156c50c8883105e424c1e18a109433248c50c426d8e660f0c50e83c30ade156c251803903ce324c4e686232246222c441879d105e150c2f8826d054219c2649c3c307820ebc34b8a050ce209dc9a54c8d8c1a18142bd946e99033bd43318eda8f7b031c328832926ca1ef42f8948289bf1a3c35084de98f300cc95a475d89e6051c023803101c24c4a208c42507a6120c05684110fee1d72272c419229612ac2724c75a4ae4a22638c6b724da032a636c7a523c531966828e63035237b2630cef71eaa0bac6e84c5b89421b4c8ce4c59a6524a1262ac2c50f0244b216ec02505b9314e0968cc9034206a46874c519d86119c64d4a47a06a17ec9774a3f947e0b1c5234c4f886614a2626c0ed010d312e6258c8101be36ba625c0e101ce31f216ec02305b9310e280834c83c307841054503858a0e4c2814c419fa61c8a617c6ad0d6229fa5f2ccc717ca09941358cb697cb2f946534c19818e201a5f8c39317e1304613585a513c5301e60386670cc63a3a603ce710cc239d249ac9351a4a099c6384c05881a22425fed00903c92fee2e793b097e30b149d892650fa21f3c37988450f620d4c5f8421b84362d8a5fac5a5086248125f5ceeb1e9a0bac6df4bcd88a2114c0174bc382d2171a4d7c0d1019e009403e902a935b08dc85449a9a4d620d24d2c07b06d5265e81582410dd926461f4910d236916f636a86ec801f16f42ed88530fda1e34208800f042d255e1d791df13cd25461628bea9297102445b4945a89a138a49fc93915fe157456e49398ab6157c570493384ca0b9c4e9492da5de1554082812a924f091c122828492431fec18682cf2055244607c92b69213199c073849c9193038497848618b26103443048ab8ac6148c2c243eba5e611841f548a5849a513c3e883789127166435a86a29093475483447ff8c664cca3fdc2cb06191ede1dc91f48f6b090c18643778d060dda3cfc647297d146611e93ca812f025c05f44cd8a6a25ac349917887431beca3a42f3a19e09ba01ec3a1007a0bcc49686a9135e206440a8845105e133449f84f712664f9449344f78db211be29790e285e71adc29a82f3128a01d449984f70d561adc29a86f70b261b3c252846f127e133442087810586242436d86ea88df436c49042f38dee251401b800b0aba11144cf846f125a1fec3fc8535105e14643cf88eb0d560e5448882f312123fc4882893285e71ec401a80330586464c17984a506a642fc499479f806645e4a238129093e24cc2708de50a863f7c6ec451988de1ff4445899f125a1adc29a855d0c421c4c35584f791d649b48bc446f8c4211ba266c035006e186c4cb44af8d6e14d4140c6d50ddd00f601e86b70a6a251449c9153204e14d428c84a90196049c96f925f006a249c499840d12d61bcc36d836b121209140988e0a845309141b5403d8742251426688a5125a24e4354828111d600f448893c712d224cc493839109421e7c27b8920807b1aa401b8033072a26b43da87b11036222401e82291246148c499893f0db2438a140c8a51306244414089330db212bc2bc903926c22642140c6a90dee164c01a803700661b3c25082291032205440b88450f02222416082c7050224244558361224e515449f44cd928a164c388892d12721aa42af892124f224cc36784a109ee24443db84cd11d51ede37b89ad058a1eda266c94524f224cc35484a109ee244426687cf0e96242486988c88e971ae436d83610dd9133625086a90dee00dc01988170f624eb426689ad058e148c47591c7121113de93c89330d9e229401a803302fa260c8a78927273223ac3a58649081a15cc4ab83af0e46225c3d894cd09ed1e7e31089a50e3340c438945ab881a44ea1d0c94512a20e847fa88aa874300c401a947d0742252c496861920ba42541c8893f0b5621243cf826f049a0e9448843a1a8fa2da43598031006a22944a589210c320e8449c90950e3224fc1c891b510921e7c449826f049a24421d0c6190062))) (q (q (ReplayFast.packedGroup 6 0x33ba31acee9046a3d92272c04d047e021a256cbdd05d20bac74e44ab90d636541738d9284ef09dc15b4499808233f223cc27b056d107625292a8823b047473781c11bd904760dd81b51c31036608e80d887e3380c7578ea301f20c7c116924e87d7052c0a481411bf90e6e21683ee8553012462640bf860e02fa143cf4508623cd2100cc9b0cc2327a08ec11d0346068466c411d9b0206d466e401f801a0fac0d781ab19d50026100801f205a0e9c130800902520b7c25d853522f2138408e86a10956129c0ce841d062645d40af81f702c6075466382a9050e1b141cd93bd17a630a4200876700e21d6c91682ba8553012415482ba816b038405a42878402075400f83a70252196c18582bc8403007c81683a70252067c29a811d816602f41d3812922f2138425584ad0eee10040388498803f52148fc865b290a0804a43801f001204a435c82df097604740ce828722f2138435084a722ea057c0b186c509ca30a43b3876b0eb620b43b281d5198e18d423c8f451e7e01841f844e589c212ec1cd843909c91d966a18d41029a313a362cc7d197232c46598c29086a053495642878252007c08e819d0cb652141009487001212eca23858302be1b1414388c90eca386c0e18f4297a703540708d408ecb18d43ac8765245e081e3308e22823b196ca428201290e007c35c81291252002416f84bb030a511c0e981d5023a45e427091310d32331c63a839b18521d9c3ad828717a634146a08d4508ca081a5e9cbd3140a39c208ec4bb0a66263c0438c070d8a0a1c025804d01f60474464876717a611e47a2822f1e0d30a6917811f029a38725e9c7670eb64c4470f81b51ce528160da8e1a8403080420e86a10a6a45e2185c243048e0c2a100c227010a007ca4286b9025224a400482df0976061429a917922621a6435084a70a5231d41008c070d8a03ec08e87671192139423c4201840231f2464cd410cc2351a23cc75b0066035431a8e1b028211e231ac66126223d22143ccb90cc232c2103d30f11923502100cc6f197232c464480db050d02d606a8ce4803f52140778191025202d400f8635040e02fc189801b0d42281200fc0b5290a03bc0c8812903a6007c8bc84e10d42080200fd48503a603bc0c885830a66021c00f8695059a0b2ca3183488403007c1fd83f7266e486200fc087060e007c05f90db243102d6a4280ef032204a435c808500de107435080b509ce4d0410083670615037606e8c2917a523f647e8d1a9853038406d8c6a97a7326c06a8d1a81bb037407280d718ed286668d86611a3d11e67a284791e750a1e21a828691fb170c75f48b18cb60ada3edcd9b0cc236723ecc14f028636123ebd209240e35023b4cea90cc23aaa362cdb50cc236ba1aac6c506aa33621cdcdb31b5e31f4232839a8a53090c1238310883b04a4614917487e310dc294439b9b6236bc6258d8319be10746d6434992aa1ccc4ad42d195f2287c55e88fd16390a9e35394768427074c0ea808681bf233415188b081b3336c6c781a91afd032606c8d1a816b0b4435080b507e100261508129097600243eb8c070426198c16f8a190692037c07d811d0ece1d6c95d80c904ce2f4c18086671f05084e331821303221f5c1508c07001204a416f84bb069203ec08e87670ed21f6c3ec866700663f0c7c18e590e2205041cd82a719811f6633382df097604a41a487d70542301c07d811d0ed21f6c10981911f863e0c38887d90735081e31a871d200602fc01282068c7718ec04b4cc7809e10e40434cc18086058c15282650e9e3bf42118245259e01240da8d768fb3012c10981911f0600240b182651dfa091450284ad094e04da3ebc213025206140c1866305be12ec50c83490cce037c7c18fc30e2209a41cd87d70fb21d943ad92290239084e09484bb0cc63b3416f82130691324e6868c87835237d2614c24506252f4e3338efc8eef01343bb4a85808233e23e0ce6d1c1206d468f477792de00bc0ef83128d8b06a40d78d8889334d7405982ba88f3011c24c4469820e04e2004c66300110d560d58ce2801300241aa8eb301c612ec0948dbd02920b7c23c435586aa051411b800902520b7c25d84691b3a4c04917446985be0d540a2823721620d6e3bc87c306b50d56004823705be12ec234814b196e047c18b87630eee42c4704944706a911a6a23823702520b7c6c68d9d01c641b418b8355921645fc8bc421381c6052423c41358e662af2004c12905be12ec00482131b7a04d40c88185198239e47b280df01f604743b3875b25e211947b04135825245d41658134842704a416f84bb08d2084c18b82cb22ea06440c28145046e32dc1aa8c871b2237a43e080df011a1d5c05584651bc5084e16f8469097604a43628a85030a0f1c109922f0ed21f1c0a2823706b52a1654280089433199c66a4a0582521ae44a28a188427084c6e94469846e002416f84bb140a0c5c65b86b9025224a45e98d8d08d20d1463a4a85825204d250cd2fd22f1281611b8a05025230a46c64135a1fa0c2a004c2a1026a2864004812d05960d348ba8693030a45e473c81b90b06324a004c13514323c4425d81291b7a0a8465580091eae1b141e3400980123d440db81851cf1286609a8a1901f20a8465582df249e0c7c78f4a1982520d22109c1b71b21002691787610f1a0c841488213036e) (ReplayFast.packedGroup 6 0xc6c1d68bd38d721bb218dc53504ea48f4138857b0f9624a49d08583033e44ac32b8283007a1c9c2fa86d525ae0e9c06e947b0dda16c434786a506960e441f582a7063624fc54b8b0716262c74a118abc8f97160c0cf827125ae1b542c182752256195c141803d0bea51ec91e87270a7614d42bd86ed0d721ad4203839101ba0fac32d82a70636340c49f83a321e20adc361431b8cb6324c13b832118c20c6c33087ca84eb160c0cf82710af64d441bf89290a6a16f435a937f08ee028c35986b90d1605a42b18701075a09d423b8391075e196c15387c117a64b4c86f4bd399921b0c3318c7a8f83340c5568ae115d20b148034777801642a43bb842518ad177e56e8d0319c90ae615c8aac863f352471b835903520c7c69645458a9a4da2088d35f0971007e00f811089bb0ef42ef4419a462314c14942b995c22b9450794d326a909c6138857b0b0615145fd87250e0214d429d82b92442336c6108cd48573106414192df1896281454285350e02336c29d865b1842335405e80bb190e0ae4376822709ba2ebc3e08bd30eed1f0633087c0883314d466d853b02c20f76380934d083200ac1ee812b0d7232225e9cc4f0cc22f4a66ac4770336100c67b802b26e9321e29a86e9260e0bf44e284b906ce00844ae4c218d6a18c49998103248e1bb25fdc54525be2fec1384c1ba5be00325fdc58326a2335491e45458a7a14ec1388b690a6a1b542c1870117f64b1c8bf850f00560424449840319b21a242a24bfb84e22fec32d80bd056e160c6748bfa88e34c7c2384bfb8b06065a2a2d2df22fe476c2a24bb7a1662cac5928abd14b22fec4f34bb5976a2eda2a2c54503312fbe31c828a8a8b065c05e83ac819315140644a05984228140d18c86940b34340d08cfa8faf08b4789463b8c7637d468681c11d0918ee31d8c1b19f518ee0dd81b51c7909ce68b8a0484e309c42c193230a7614f40cc819b25be488462580f109ca4ea414182730fae1802139c65b0af6160c138819b0a6a4c8c0cc92df2442312c078853d0a761b543808661001a2fbc393903f00de314c35c86b5025618ec876827299131bb408182fc8faf308466e87d70e22322268bc663036a3962677c0f1207e01bc01d4ced807601bc15e4cdd9c5e35540da8e7e917b129445e4c5381e200ea103c667040d2fbe5da8bee97db198c72c42718cb6314c13883a7056d09c6676870102c2314c29a92df0b0615ec095802321da41f466e87270cb64b4c15b82710c1e2ed45f6866117dd33760b085350256008c83e800c983f307c3318c6698a733b496f86d50e0214d42bd858318a633bc66e8d09927e2c1c57485591639337666e8eca99df4a546774c538daa33dc6294d03927e2ba2629d2df02c204ac01180d118a533de35c83030dd9332633386c29927324c6644cef8d660ea44e24baf9a322ebc0d181a119ed33b62c1865b19da11e40cb4ced8b06065c9108ced0ed2301c0d18c6499db160c33390f299d34884625cc531895324e3338ce8989730846258c9298a7199c6294c659a82198c6bb4c4b98ca312a674c6611e9133267a086631f8531de77d8c771bbd31960d181a10cce33ea629cc651897312c0d181a119e1312e68981b51bf503b6076803a9843381468d81b51cd126de25289b68c03312c62986011991306e0db8d6085273084149866318351da6766876899cb2a1c57489d9155a1aa4a184ce3835606a46a84cdf9c0e070468e4cdd9d1a068472a4cdba63e3362227c477004e113c8b64cd98bee181c23a496f92de44820aac0ff02a93356910800c989b109c626930b0352359a542c04315091d9665587650e99312e6298df688d3056c23447c5a2924d348a193a8843f326c7e141df83be087a13ec27d21bd0c6e6258fc31caa3d7464d831b0f89331e7a18d410386386a13fc5f70c120a32139c27304fe183a3ecc5fb230910ee2fa941087d71f641f542838876107a13ac275050527de21e84008823002c4fb8bb917f22fdc2088ba6854f294c1538a48860f4b6c183817e99830e644ec4cb9878a47c2502ce71140a3502452c16f11492a4e1cc89d482232a4c5478a8d02222a2265bc5fb27a932ce7178f8103863552153ca591496293c1538a5099633bb47c185a51ee5327e30a861316492c3650882a313b524ce77e8f6112663d12579cb21161a2bcc0888b16993710c42158fa299133b5457c4c7d8b4a3eaa63dcf611dfa0bac6f14c7785d63d72637c19704f606625eec2eb196d217e0128bdc865b0cb442f86a298d706ac0d48d60989f050c0a78e2a950b011c5424c4d884e10b472243eb87d636040a28d949897011c0218e4c985300cc01a803118f524a601393968c6b0e0c3514079884e01e2190c635046608ec78043198d1624a200fc01f1ea638f418f8f16803f007c71383191c25007e18d83211e1d003600f800c978b1a3c5e24bdd805205fa5e9c143029e389a255c18b030e12aa298c6650a6233a2362c0430d892ebe68481a91be1170e67d85c31c791dde01b80e50eed1d9602187648faf39340d08e8a8a8b038c3eb44ad81ca1512006cbaf001a340c0e08dea819303243eb44ab895a12aa3ecc1490fb1032607380c890d737543328dd6850f21ac14341e183c2082c2cf86a290d710b421a8f388eef10b485442dd85ba05fa3b2c047008a3842362c0450082)) (q (ReplayFast.packedGroup 6 0x3d607a8c50850f45341e7427d81b603546694273a1fa0894167830c840337246dc82e71b4907fe5e692ee83b307fc3ff40c980662ea200fc01f0cb6076496f82010192061c180427184e23eca064c65b003e0764100858b25be445c2ff86030c0a17d436a81610e0203cc0c782ab0aa6321c064420183b208040c682a684030a9c0ec8181003e445c2fa947b03b217fc30186d50e02154c91e81d5190e1b5414386ec83b30c6c100830704e6056c00f87010cb61b548d39117244204dc96884790bea180c2ff80290046495c2a9871b25aa4e4465786b70dd2098413e8d0903b10c1e183831b84e6056c00f87010daa445c09b85ff0056042c084925711261adc9bf9382860f09cc0ad801f0e021b5488b813725a217d430185ff28f6154c92b82878d6e0a1a139c273054d0c0629e80f1056e0af413d8247019109ce10080ef0cb60c04139824705790c0610080ef02ca060c0c8801f0cb609cc064c6d5222e14ec064860509ca1a3c1a6838d28c509ce1008183003e47e413942d183f216e20ecc6611eca3c046f48f2303b23a5a13bc6e1078d09ce603827704e6319215cc3c7234d0a2e25189808403007c88b923d003e080414591170c0a17d432d858b055703cc15e82b7030a48e2145c28b054f007c2c5428b803e080494987bd25a2445c30285f5030a0a2c649865b04ee331c659871121e109de33086671e96388c0e18d468403065c00f91170c06080434685350d66155c8fc827704fb34247468fc1037a35d213bc6611a123f1c6be81bd1d2d09c62458d748403065c29a801f222e180c36a865b0f7a07542a98287019314ec676401f84e203240c3801f04e2032408081610a6a04ac36a857b0a7611dc2278cdb10b2230c0bf401f84e203240c382712256080400f865b056e0a4a100c01f04e2032436a87010cb615ec1008c0b190d080606482710a6a09f207ac46508be326200fc0c904e2062400f827f2566536200fc26104e2007c064810102c214d409586b905be060438086d504ee4b5c291857b0a7609f417e92470762250c1ee84fd23fa03d46848af31f8631f477d40f581ba01e433080f5054e06a410082d11cbd0a9e6808d391a56050c47d4201835232540f18e5281eb198403c80dd040203d450c8ec905a2078a13ec6d5020205845e9812a803f0324138810102c214d409586b903121c0436a827725ae148c32d908d0e56406c30285ff203e09f42bd853b10be24a42a282b7132e0ffc17e801f1992177a13ec6d50e5618142fa86b9051a0c142de427783124c8a13acbed1c3503d676986611d95035e3928634819309c496b85630e02148c36a857b0b0614d429d853d01ea025413a892902fe062c972810f021a4c8c449937f04ee035c05d915f27064d441d7809502fe00a40c588c10416368c1838227269a0fac91080c909ca368c1f58a85031609f45db84ad215201e464d8f8284fb1f6c255827d149a13141f840c9a69a2a140648769215201e464d89330571035e38086d50a7602540bf80d704ef0074374841881af14d449487010daa02540bf810d021e224c9bf818b264614f429d8523012a05fc0c588c107d6488432d934d04ee00f4078933f060e089c06b427584ea14f429d80f5054e09c42bd86d50dd21c0429a8cdb246202ec4a393a9007a196c0c5858322be150c649922125ae1b145b4852305561c9c1c183850d4611c425c92610042021c122865b05721c448788a1f15f2031c46442b9857232c457942b98cc2199c79742ab8ed20324996871f26a218141c3901f1f32089c1aa814903a242a43be88690e6a1c446718e36854f09d437480f504e214ec29a857b0daa062c991865b19de0a1e6848c9284eb09c407a82750316231496b86d5197214d42c187010dda45ec393838508e2457c32d82b71926160c3b480f52442032436a86ed0d6a09c496b83eb0af61c7c0e887790ef61df43e18869054e4ea43e290fd044e1cd43888c811a9222bc5ef8c9d050e3714298886a854f07443be88690a4600f41418a85054e43f41118227215201e439a8af30e2232c2153c1d10efa21a43bc87c319561d9418f87110e6909d6138857b01ea062c46293230b064b5c1f592210a7a14ec29a86d50ac6148c32d86ed0d6a101c13b903f267e089c07884e51b464ea414180d784ea09f415380e501ae35d2153ca8503a242a43bd8c4d043d09f6255897114a509de64982759a0624fc5838b1d20d22c9207ac53b0a6a15ec36a82710e0209d4374831b01ea336c227939481eb09c42bd831b12524b942c1819f04ea1ba429d85350daa1c049d082b901ea4a541e392310a8a0cd207ac53d04e24b5c2c185350a7609d4374831b0af6067c49492e527420ae42b186d50c164d3401e87270602067c1d7839102d21c0432d912b078e0374542836106620d8c1d6830704c203d413b827d0556104415387770f82050c5d243018b6e32d418083ac85734d341c8857b0daa05a42b1870126a217d42ff947b0b6248c48958b4b02fe151400d86a305820be416e896101ea0a8415c42d188be11943308cce85730a9c16882b9127e1aac3898be111122bfc58593e716310c6e13a8583033e09c437485350af61b54380865b06fe0e049a885f50bfe48f4a3d86a310b20e8c15b8c93056e340c49f90f10d8509d62c187cb033e09d42fa947b0daa) (ReplayFast.packedGroup 6 0x892149d02318c909fe21a849c84f7052c1ab424182d221aa110c5451109086e120832c8327109c3ae41778ab20f72086c0350ee103b62b2878a81631b3c19240af821a0b72052c57318b5017e3568990801f10ac0074013832e31bc01193908017002c1f18cd900be0124875804f0096004c2ff86070d3a14bc29a858312ca153c88b8221043602c462f80af08be257a02fd4d90bfe17dc00990eb0a760754348868b007619bc2c19117016214bc0bb805f1326258414983cb0f823034624405f8d221a2c37680130d221a2c0c781770632017c07982471695017e2fb947b00160f8c66c805e80271a4434586ed21d617fc2fb866900160f8c66c81932566004c3458717131a1a442cd859d0a5e14d429d948901da02944b98c52814b002c1f18cd90bee1a2c38b827f11e20294388873515d1064e009898d0d3e16642cf8193062647fc0cf419380160f8c66c898d002625fc4c680132436064c13f40bf81e202fa0c9c98d0bee091c2ff8669207d0296005859918ce300c6088bb280bf17dc2ff866b0016166438d8d09183d004e00583e304f6017c13d90eb03121a44345898d0a7603b430481930c0e02940098bb484f743ac18c8cdb0bfe17dc334898d21d614ec2cd81930d221a2c07685f728f60c642ce852f29120ab4a6e858b174e037413d897392e6007c1a4427b863205dc2c0801f1336002c01b8c03179e25e463341938a761a44345827b18a6006c9c8405f8326017a4cdc735132b2ceca368b54931b17dc875853500160f8c2ff85990cde3364149871a92e7002c2cc899512e60fa44d842ada9c60ab24b2c00b0b3225944c683e913352e9e00583e317f22e9c07a8bf703c62ee2478c00b07c62f9c61b8bad177e078c619442d922a23c41ca8954800f10b40034bc984da2bc2057c0af0aee2f22506c27924f50d1e28c8346940b0aec271434b941a0d2a484c601175e117c50246878d0e1a4ca178714823b0474333863a9027204c4844225a1b208923ebc23b0fad31969dd82248a133efc6ef84c31f5513fe28484fe84e309c424084871ae11276332849c97fb2ff414442e7994e36841738db6877f0efc4f44637a2ce18da3ecc4330a4d18de12c863708761f6430749a58952138a03ec07d134931865f6883298b307b430f826e98af2bec2068b2c98a30bac6414c4fa99e2c6a626c6270cd10fee1fd8cb498971b4c6129414984f12942518afc98432bc424a8ae0877f27541df89cc85470a8c5094c0d981a15ac2b38b5e981b2d942b88b80981751145784bfb902e236a5fac53b12d92fb63698c2497c3103462c4bdf943e0efc54b4bd38c463fa25e6c62b08f52ede0709378974b19045d24bb1854628524e7c24d04a2273a5d4d2a328812e96365856722492d2e4ae86ea95e71ccc5884297852e46b2358c6fd058a1ac49064a85a91a220a536c8b90fa113c63998b1a816f18e405b44ef89e213bc727437786ee4ed24dcc9b90a952866223903d257928369b98350862b103418a437d858a0df24dcc6fd28c9265e4dc938a90ff1b4c1638872902310d42ee8811093916f61dc85bd10fd25e60a4877092cf16443568c0c92a300b497249478bf6180c33449438d2a1bb2499c68d0d261bb2467c4831f9d0d5e467924b05d20d5a007c22f001d23ee35c87b7284d2326093812906d515164b38554821f043c2a248bf806600c463f48af96262acc1ca8a4e90d721ac43481b719fd0566025815912c204ea447cecf034a3e72435c1bb10d106be0d781bb1cd521a66b28e89036a390a42cce951cba06dc1c248318db61eda410c43708663f0a3ffc045008234da3edc7db298d06ae0d58cdf27f50b4631982d08fb73dd425f84c11b811f2e2038405010a42ba3e2c7c10f89032e25480ca8f8b463c54a47c187822a523dbc6b924cd1a9e35486a70d5629b22dbc6230b6d1ea637e89508f4f0f2c3bec2cb06c2470436d941c8eef1adc8a9436786d20d9a3b8c23517e91da6223883128851d9636d90e285e7187c12681ed05e63f7239ac00b08ce117c5d847318caa4cc2393ce5d27ba3a520d5c727035606a46b147279c8206bc67e421f86424a5c655407980f2087a38dcb0516460fa457346c58946415234bcd7b03463a5231ac2b10566021a306c3af111d182e32386c92249177e1dd8abc86cf0d9c04345578aae0ee450e45c58c3623b22e0c3b7003116f67f187b68b73248c3d3879e8b6f186c4f1455787862832225c64d0c4a09349328375210e19ec8804383870611ea076c04901d90e0e2258cbc835b4e340d68e5d035235ea08ec11d0705150e85e94e9184d0f4e1e9842508250a2e1458d0b035237ca145c1a3034233e213ac16f0515081e103827483c7109c0f14531a65e345227ec6fb104109ce8be827289670ed425944ad8df64fba255c56d286d11e631490d688e303cc93d445d8466117220cc6cf0b8910462b6877087e31b648f341df847a077a1eec6f9274d0ec604194808757194445f43158c920c520f1c0e103c50e1e3068978870b390474381b91f3d0e0e69e8cf1036e34120d8cea70f5233c40d58d12835b06b40d88cfc8703069c0d88d0e863f1cc434b83b7157d0c6e1d59210860f43a42a943018d824972153c2a71f82335c2308fb081eb03d42e042ab997611942338f58854f0a9c666845f19a50a9e23284671f59))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc0b1838b0d721a3c03a84f728b604dc2fc83090bd6158c2bc867101e6091c43e9133082e05dca1a854f075e00fc99c83310a3e05a40ba81791bfe1054017862d03ca19a449f81e70c7a16e42a28afe8b7316e446991250d922c820bbc6210bfe157c00c84450b6e305c436862d072220d41e68177063e311c1ca945113f517ae2978584861314bc860868d0db213dc1f880750de60e2c23a81330d721a3c32d85eb0ce221f420b86a50ade00f418446a5928e40e458e45eb89ee0fc4592430994b22c1c595948b06121b240f68abd12ae17aa1c5d45b026e2bac1c584758a5e163a1c5c52f0db2430434681330de601d41f884f7026e19c407986b902c644cc12381cf0d4a1a3ca2d8087128e105c81c8475286a16142b1854f075e4ce40b48185030637fc1c5862d051a079c56e85b927c61d0c44d879f15c9153e1c7818524e911d623a90d116862d4459e856f14c62b0c25186c90c8e44fa23ac78915ba2b842ad895f0a9d0e2e5ac8b51166e2894364877284f318843538712826f18ac3388947179a11d41c586db12d604dc0388021080609e435a930c826f251c5e68671026e0e2c0c886db01e218ac334860526fa2ecc3479499056a060c41b8333071a0f321c5c1370ce2251c5e680f10c5619a49be8b691312283445d838b056225743798bb582c644ca1c5c19101e218146ff8bad030624cc29785830aaa29e41e7838b0a86484c7b84a0d81e2283245dc671128e2f3407889890d722ecc34a88bb026d2ece3758bf50dd9262609b8671128e2f34315847500e2008413c9333080625ac29a818d226109e603780f104f104de3388947179a03c431584750b1e14d409b806f00424dfc01c827984f20ad2487c9a311ca272c4c489bf1276243a09bc671128e2f34078858f0a7a14ec27285350a5e18ac23a895d12da090c999840300562ecc36d8dcf0d1e04dc1a64bb38ce2163c29e853b0c6a251c5e6862b08ea14d4078895d04864ccc201802b12da24cc297858b26fa2da481b92210b020f3c8a78fef0a86061c0c5830b242638925d8cddb190a37840f18ce6975b1bcca68858e974f13042924b9b8f6e0b2c621441d8da6107245ec56911792e5e38b9036971705bc2b6844720092d8e09880c701d914c60d687110a61248611f8920853b084414e86611a6526c6297801e92cf3fdc42548638dee2f4a38ec71702790ea689b90711fb50a5e3678296874b2b7c1d48a8710c62b741d2909515c50e96a3e8ae70012292438e89d9264614d41d28aad076a2fc2431ca870d661284991909522d20e441d28ae313b2259c55643a995be1a7436d86b3075246dc56e43a9955a1b6c36586f909421acc991909522d20e441d48ae313b229242c886ad18a91a761d29322850f0a1c1c5460b8db643ec44990e307b21a749d045e1827a04244d8409fa2c2027c06844a78db21adc253868486130eec2b7860a852f10342c986fd094a111c438830910c6200414b85e092f30b3c4bc4921a1fa24825aaca1f14421ccc50e4b45a95a2afa56bcb7f15ae17c4540459f981a167a59dcaf317152b4e36d86b910961df2549c6db0d72212c80d4885a2b6224a27fc88509fd29e65b18c0b137b15bc5b145b7a16616dc4de497392e62c7a2a2cb0315ba15143cf45ff949a2c0c5588a130d9217fa51bcaeb11a62c9a4b9cc1715d505de5578177156d16e658c8b1715c2461c3cf40198b722d1453c8ad3146e188418f80188b732ad44e289730b7127161ca8a50937b1aa460b871312bf257c44149b1a3364a04890499b8c5a1a2a4c9c99313a520761c88a930c5a09648818a90814b2074251899b149e29540528a4a93371bdc8f98b0f17da2c822f5d1250bd6191c5cd89bd1801265ea2e8abe9327292c4fd94a314a5264657089e114a2304c58b498d982e188443688350ffa27a459383e92856522a4bcc1f70619112e1c9844a92e70ee450b45c1942e17045284965873e23124afc82f27a62b6a491d4231511181e56f8adb141e181c572466b858619aa14dc0c70f4a20147798667053523ee41990f891e30b0c4cb45f182de1aa416283950e26005c44185f12379239e4598afa8cd71b4c335409f813e183a461caaf092a2aea453c5930c961d4a443c3c3183122162ba857715dd13fe58a857315f5002e00584fe867b002c19e4831801620c2435c00b11f51ede00587b69097002c97347c1801632223dfc00b18e900fe005803e812f002c04b478b80162712034c00b00d1132600584c88ee3002c91344d58016135235dc00b0d751d7600588868763002c1d840a18016028239ac00b11851c6e005884a85f7002c17d433580160cd217ec00b05f9144600585108e2f002c92b46a38016229a344c00b0d111a7e00591d68d3b002c91941038016040a348c00b2051141600585048d17002c750460f8016183a342c00b0d4519ae2c986850f7d182620684aa8c0f1034a4d45b9962e16e458c45ff872a16f22fbc5fd0c0a19a22cfcb970ad22e2a2cec733163d166e34180b08527002c3168ea111ce0a4c016802508a9166625294ae81af002c38080d68a9f248c5714545912a1114a24449184a2124224ec6cf17c10f76520821114ed0d5e58a8b1f220a2baa196cbb113bd001e6618dbf1ed23db40038f6a864b2c1c18cc73316090b7657582ad95d21ccc5734225a046) (q (ReplayFast.packedGroup 6 0x11562e786eb0d6a237214ac8cd076e2452065c6dd1291001e495800728fa2552036c40d018e357a003c007003224da003c0cb109e013c0108049009601c42758573116e252420682951d7a38ec6af8581035206d409b806d1cce3a0c10e83ff0b0606040c281830e22001a14ac95b07862332065c92b01960a5422a949705921b840be948f121911569be8671127a516c466801b0042115432a870100d601bc15a862d1336183c12486510dba0ebc1e384db0dc2419c2b1850d29621c3c38690f68a1b164c4a444db9572245c4638919123610342ae8890852b032c49583af12b6006409b864d009e22dc4a48925126e164c48e84430ae251042068899100a22e424982951199032e065804f116e24ac1d7947d137e272c3248137003225d44d18443081a15c448e944111322014249813712ea00644e586f9009e22dc4df859311ca243c14a86db0e96210c4b581330c3a26ca065c65512aa18a4337806b00de1d1c15a406d80da008403885350196497c3bb858f030224b42008603189912ae1698d2084e309c49eb448f83361b8c0cf42c98af643d213bc2c90afe0a5c13b8b2f0592007c0e6427784ee0b22216c64f29850dae0b1836a884f007c2c242c9852e0f342134297885a265c1648395052e09dc55d4297885a0a5c4cb44758c86110c24a848e885b0b241ca8aaf0e3e10b450583cd095611d2213c2c9157a429c909839109620b144aa8a1f15f215dc23a8579115e51043658899126205a4213922109b5109e2bb916b084d11d64be802508e912ae1c884ab244244ac26dd1f9033512ae18f82c9095612c64cb8b328957484c8b585790ac612ac45794410d96109c44c44ab872a519c5054427957a2ba450f8443018e109a23ac0d11169118e60d8198884f358c4038bc108c65142164c427013e29441648a5b04ef15eca4b82770e5d0b265258427013e294452c86f7148a484c1dd916b0f12188423a8899059111d64fd87a5088629141dd825128a64ee48c48a5314aa0a84974442794ae027c5288a590e66296c14bc9b1039b1b54a3586ea813f291452c8a4b02de1c449fe883510721e944028775210e027c52b8297039a27ea04fca590a7e027c526803f149629140b78a590e224ff43a1889b07760b26a208019149d027e5258a4502de296438893fd0e86226c2b6809f28ba0eec3cf85350d6e0b2204fd2130c5a2964525870f0e222914380865513f6027c0638bc729610b2697d8a54852f15a4223816f251e20d44fd8251076e0a6a141c2830dd508ae1288296839b15b40b78251076e10443288ef3018e462425591c910de038c213829f039a0b24115814311d61db220ec2c70d9a24c220bc16f094a0b1c1d9841d0e16260220acc1d07410f662308bb684bf23f463585c2820b1ae489a84b126b60e7c1af870515a60e7c8f087051062041489a85fd04be16cc1ec85b085df0bbc38a43f7972e14348bf43f18e2e0f76280937087171adc29c931712890e1e083916e852703fc09c933d05250d5e182929686530ba4980891085ff058496f919b01fe23bc80e85010f6d0b8e17f86848527140417e4225a33603fc96f8339065e136c280868482eb3d7c65f8d4f03c63d6a052c0a504b20e8c43a81f9017a05d4112915f258a11da112d49903aa0e8c12c8875235e41820bac3a304b221d48308243017a05d410983f708ed05d61d180bd22be11dc26c858e81630b6c0ba9136814b0e8c1c391568147157c8d0403f8976006409b803f0ab602c405186db026602945328a7514fe11142b49105131a305c41a862d0722265c12c9388814b12ec36d8133026e195412d87ad0ac6156ca5385b6814702c401f8019026e296c36a90c904b605dc2b180a3182e29742e28a5e8147156c1e380a314ba27f4a4d894b0c0d028e251855b04b6158c87c8835088a195437b8993072218b434580a5005a028c92840a58946156c87c8835106611141c886a90c5a0964112938910ca029452141338c4e00e487d86b5026e17e487190e52742182c6e7802112ba26d48a840b1807e006405881330daa432412d856302ee0a4c60b830905c62ada184c86d1066205ca4582ed11b50b8e12d856310da20cc85288350ffa211460b8445075e156c35487ad103a0b0c05288b710ca10241078329142a526c577429382ee096c2b18019026e0a4c56d85c515c50a4e32a86d50ab61e241cc87ad13b20a4c30342758c020dfc75b41778caa3132099c13715d600fc00c817702660b0c1608019026e17e41718a791532522c3058b2682ef00fc22284a30ab61aa425d86f7003204dc0bb8391132e0e6458a835713d220d4419862d04b221143fe93ad22062cb459386d7269105de00c8133937a305a058c019026e0e5416280b114f225ca058c55b0daa432412d83af0ac609d201fc137163e00fc49c8ae1156a18842e0403f8f5a1b5432a84bb003204dc01f94610526264201fcb0b04b6158c35486f7094200fc5478b190cd6285a01fc9ff07ba299c53b8a410ca2103409880b0803304dc2fc852f0db213dc1f8807521821bcc346868f0d720e2c23a81770b0a04cca2d85630af219c443e8417007e2ccc4cb8b090abe305c00c403f82c644cc099887d048e03cca1a854f007e4ce4198851f02d205d40bc8415005e07940f38b09146e2c7a0bbc52f0db24304346813308ea) (ReplayFast.packedGroup 6 0x834784802d0052075c10f8f25010a02047a4840302563cdc6d9803707ce045417482e1022e324c5d0411783da16448ca88e911161e043ce85bb21c2092c1278214819350ec2bf408f94b62cc4047805f16d2017c309836d0b422c24617812101920a944fc40c9858a115c12691bd049a07b430982c510821e5c3d788e9135616a4a5282f51392174c2ea81170191023e7fa836d1612023c5848ba10c36156c56b408f9fea1644309808f147a52c45ba408f8c2616442ad85f1140652c4535405f9612017c0ed84a315d611142ac8ff5011e09641d18173279e0fa441a81710ffa4e243d1862d174105ce02f8ff516ea017c0478aeb03b6128c2ac8171270e05a489b86950d1e1abc1f481e902e647542634173874609647fa855907d2187422284a304c21abc2c886fb1032205442287fd271220bc8da91eb08d617d4316938703ce07ac053808d01c205a414280a9226e49443ac82c10d2a0b4c3f887812046172c0b985cf0da22aa20b9c61d088a15641f4846b086a2e7c99585da811f023c55f417187d21abc2d0883510661d0c4228817111a46d426782ed04f1023e02f81e903b61abc29f81730b4605c4441808f167e3fd45ac93eb072a1c4a047c171110620543fc81e902e616940ed81eb0b4600d4162805f04c21abc2d0844503ba2c24251855923d6236c25684c708d60384176843704321d243ab92bb0152023c9a342199fea27220b9c17100be076c4208173236a2c220eec55d072a09e20b9cb3f02e63fd45ac4173858a0e54474417183b6017c0b8882f27f22c220b8c53f167e3fd45ac861b27d617c202fc1e903b61abc2c886fb090a2c24251805f12f625dc4f68ac50c3e07b41628393049a11e40b990e1294a09bc11c80c9089202ac08b875905ea22b43c887b30f5e05c44228ffb0f0216b493283e70e7a07741918291043105ce1c982c503da187c25186af0f361e7441d87b10f52222c2d682f505e21b1c2628353232a42745ac40c9849a0e4c16281ed0c3e128c357874d0eb205cc24d826f0f361e5c3d887a91ff60bc4932831d019108662dd8218893711240554173849a0e4c16281ed0c3e1abc45687cd02e602aa23cc4a3086e10c42e885d30b662d4c5ab855b08f22d62224c393011a11242a4405f9612128c0ed855913d207b4a4588ab00bd12165758b0903b627a4609869d16650a962ad85f084c715a4a5941ef87464d620f4cb0915d6156425185151156215a0edc5a114ca241c4818a71088a156461784a303de158c0ed88d7205e215c28980e11082211c2918433105e206c9c388db095a02349e28767101e1d6c3a780a9044e09840f4820d04c6178c24d426384c2089c32d82a50b0e521c77241db94ca29ac53881db106a4e1c40c88db0b4230bc25693c50ed620b41f484a30ab2131c21b92bd0a4d076e538861d0ab20fa422288450ffa46d423591eb046a038421a8485011e098c3c381da890b29c41f4861d0ffa47ac222855908d6038442291b503de16846178903120e16441d0865d0c7a1214540849b101a500c4058a830eae12b440a8817105e22249b6871304d64aea256c4a30ab20fa446d814d098d07be30e8a710ab20fa42228903120e21b428a9069291620d44198235086e1ff440b846b23d6236c070814d0e92019c3c2885d03b6197440684ad0bb5076e0ed826303dd1526251824d058a22b41bd87d10fa621143a18fdd098a15222dccafb27662bc22dbc71d22fe466c89842a385462772270c4e3109a13821fcd2df22fe04f409d890b09c61384015808322ed02eea5593f307f202ec02645b38d5a4efc26345b186621fea2a3d1bb0a8e111456e457fa736066a1aec2cb0d724b7c4258339224107f61ae81fd0ff515c637287b68a8b040c09540218afa1b7c01087288a7305bc162839523324a3a22ac4550149041636b896a800f001c08240a5800e029229bc0071409147e0038b4a8443001c1104367800e0d9a28dc0070c6907fe00381fe8a1b001c9b544db800e25ba255c00718a5084e0038212816f001c05b403b800e00ea239c00711391156003898a8803001c29b43f3800e0fca1a4c00708e50afe0038984857b001c4c142bb800e25f2101c00704050a76003896c852b001c4b4428b800e24020e6c00712c5037e00389608197001c4ae4087800e2562038c00710f901be003895280d7001c4a6404f800e0aea017c007005d01360038086809707046fc404983122692010c5f528f5006e2c08588800f001c00d894f069201ac0378ff5057e0d2484a8ff5004201c45b49323124a17cc20080df0d85007663688988037001c4958295009a1b7414e857b003626844ce89191332164c0e694b10c221854a3d89a28037006c026801d053a15ec0bf829500d6013c024804b00de032c0e6840d018e0a2c6b782bd127a34fc2088667123d0a760658295126e0734063804f0092270214ac04f009615f428d41cd91aa1b54471801f08aa21440e688d8809b12ac36e82951376238c10886dd1376013c0268049130e031c6988d33081a12044d0857d1a6d0a5646684ab052a1b740268049129224ac10880c7053a199c69944ab921a1b841e284aa852b136c14a83af0daa12ac1de890c89b70ebc8d384db0afa235226dc3af052a1b5447188d10dba237c0358049009613ac00f845510a223640be923f0239))) (q (q (ReplayFast.packedGroup 6 0x14845f4409180a602265d38c3a80d302444154035811200d403484eb17e630d461c843301ca01648cd8c3917e6014c5e58c3b104e2e9a034c08917e601a45de8093020e068c5f4409380b204f2034c0691756024c83e406980b20554044813d014e4c0a01ac08917e601a46118c35087a30fc0ad80e500b2014c2cb8595047610d401a8bff0486013415480f1177a2eac02080310e7e022c085873901ee04e201ac23b00b200d4085846902aa2fa45e5875f015502260348c2300b2022461c843d010e054461f87d704862ffc8bf80350b2616440a4810b00ba1fd2044c0f302ae01a46118c3500a610cc0d284e5009a30241138243008a30fc5ff8089006a217441e80670836036c5d592b117790696219815700b216542c98439187e30c404488530fda1dba034c0591746091c0344065a3362f2a02cc065181204fc02c8c39034a10dc61f41a5862e165c2c980651812085c2c8879510ba176461f411f885e018a055c5970b220bac0f84091907a30fc044c5930b2208ec21b85d880cb0cdc611805918720c5c02985930b2230fc11d84370bb221743e4835880c716542c884c307dd016602c806318120cdc0554063827e0166031806500b24b440cc4063862e165c2c980631812085c3ca87f70b2a0222032c3170b2e164c0318c09042e1e543fb859500ca022627585070a1630f4618840f1869019618b85970b26018c60482170f1e011402c8bcb006616540af8be901f61cec044809124a62ef2031c06300b22f2c18b8053066e0d041a28c23185601945f9811f034a10f40a88c150b0630f461a83590e42199c3e4885b0e6d0696616815f1746069434687be834b2fa42c18c3b0aa230f4262854115fd047e19b8c2300b22f2c18b85950b2613ac2858c31023e30b421284130fde016e3f1805b098a30ea08fc43d023e30fa0a8c23f010d047e019815b0292042c3fa80d30f8e013422e823d17fd042e2858c31008e014c0a4842b260901960ad8341185601940d291e517d10196283806480c701645e58ba3097605445f9806309ae134c19e8c2b0216083461f410b8f1e1d8c04c8be925ae01960d98c3c80c705445f984bb00b22f2c18b85970b2616446168063066e302409f821880c730b4032815117e612ec02c8bcb062e165c2c985911846018c08586c1023e302410cc2170f1e1d8c3f1809908b22fa4618850b25a1047e18b902517ba2ffa085c10b00b2139a085c10b07b9019625d805917960c5c02985970b2a164c2c882df239a0cdc604811f0ec21d9c3c687e7042e01941f74151987e054425d805917960834616805b0fc21fac3b582190fda2fa40a4815e8433014c912420d862e2e8c2cb859309ae134c3b88c230476085c604833f068a1a120a8c4bb00b22f2c029878f0f2a1d8c3fb8c3f0292057c9128be8829316542c984eb0a1630c42158412827f08bc61f405b8b2a16441cd8c3480b3016c02c80ab9846018e11d8c3e80b703fc18b8ba30b2e164c2c8805b11de12ec26c8c2d00c2302410b878f0fc6116423f8c3080c30cfc1a284d480b72e8c09482fe80b32e8c11240539746165c2c9806100a62fcc0a48151029e050c5e58c3918462f6402c8317065e0cdc19c84d518121e0c127405980a62fcc0a18bd902922f2c07f814f1846054461c8063027e2e8c2ca85930b220554149851709d612ec26c8c31259a30b2029c21f00a60e1c5ec814103022f2a029c21f00a6308c0a581451796466c5ec405397d2016c5e5814117b2053461c80fb00b2014c03085970b2a02ac5d580ef055e214c3c6873901222ef4106821918110abe61f806300c2164c2c885d881572fa402d8bcb187e03ec02c805300c601842cb85950b261644046873b10aa176202dc21f00b6016402985970b2a063461d8bab011a466c5ec80fd0e721d54055424f8b2e1644127421f80b601842cb8593062e087c61c814d028e054c5e58bd91846060419b8be91812085c3c78757055d093e16f8305049d0abe0c68c3b17560234055c0ab08ca30d210fc31700b2014c03085970b2a164c10f8bd902822f2c1708c09042e1e3c0c082ae85c3087c5ec8145184605045e58331185606040db8be8855f2fa407e873b011a0a460c68baa84f306045f4424f83e22ffa10fc31700b2014c03085970b2a164c1278bbd043e03dc08380ff17d22f2c048814b0e76308c3c78337042e302210fc31700c6018409f8ba30b2e16542c9928908fe4074275850118621edc20987f50f26085c10f424f80c6018409f8ba30b2a164c075828f251211fc80e84eb0a0230c43db84130fea1e4c10c821f98120cdc19f8c2309aa052c5e542198b2e164c10b8317019a008c81b420d866e49548fb41ff9ee238b40e18d5083d70d546cc41e990d207760ee81bd037233d20eecd07038637ba0edc2af0f5642c20ebc16903fd05ce26e81310ae610342cd41718b9e0c52090c3bb0895045e1db84470ada05bca58867f0cea19ec34093a2822b15e42c2408f80be023c08a862b2701045602f8171014e0484047862b16120f8c08a8fed20ee0e4452d89e905e62afa08ac117022905c602f9469011d045608a8a5a8243017ca4c808e822b2ccc60789e8811f0454047805f014a2afa08ac05f16d2296c4f48b0909461bec15b8bd1022a045e2ad8b32822b2da40f685a1185e3b84812820b251a) (ReplayFast.packedGroup 6 0x1d2c1e34035873e14f41e6831f152645fc01a8583030a07a201ac00d02ae062426281ea801f04dca3e84bb006a1bcc2c791c7062e039400c865b262e19c44a38193232e0cc4862803d01f6041c2aa8fff030606140be8277016a1f6c97a87cb032a372c6e28ce11b86369c241800e81f700d42c2801901f61eb42c040fba8fa00d43798193218a16142b191c701ca0f3425d813700321c7c01f80fa832700d436d8585003243242c080350de60d942fb86db0dd61a3c2c7813728fa12ec2c2854f128e4c5c8e380e50032196c083931b0aaa09dc1a892930306061481288bf0fb64bd405a81951b9637146c38dc31b3e31fc6e38235032506562608e311aae3bbc7bc8f871efa050411a88ce816b065426080b518fd06566ab80db1ef905d61d6897e82af38e46ae81a91d75052625d947d026e15ec68440358b1e00d43798139976a19c201ac6f30b1e00d4045c6710cd218b4a6840358032161432a813728fa163c2c0853f125e18f430183530d724bec4898563039e4c5c33886eb0542534407986c7019e50242aa8169006a060c0c0808a806b12ec2af8139006a28f47f38a30806b052401a829915b105263b98fe7083a2b1a09ccaab15421dcc504408b8a86022c09c8a9b153e1dcc5034139941e0844572408b9e2e32a46d48f191a5e036c045856081cb00e407287650de6163c338816329a240b411440e5826e12ec87d817700720064291853d0a764e840a4802b189a19c431e851b0486283407282a90e9640dc09c892f02ea055c12f846518e6322c0d48c9682eb2b7c2508165950e13e45754157857a150a09cc137097604e20a4c039006619c209fd3a10b0901e629d853d0a6a04dc00c858b032219c428d80f3010e20dc14e8243031e089c4328039185247e420f93f70ffe0a9c56e8bb102ea052c09f84c519ae3f04138807907b104fe6668fad1f4a078c6b64139a8fa342208fc551031214a40be83ac823714f429d851b0e61042e1ae85e0820f163c4a381810aa903f636a90e281f7439c07d8b4317062d9c51a8ad117262e3c22180c7081a1944128849321123ad207dc0fb16ba2b745658a2d16f2187408b40fba1a21954334861115d221b441a8743157a111450f825111e6229c5b740f9a5be47940ca40f78caa19a43168bac81df18b46ff40e7896a0f82072c20521aa00b41ff90fa81c71bf443f40bb8c6202ea069c32d162102b63728b9a81570c9458440998e0e0a5a049c7050c6d024616b8029020e0d2a046c25717f9022637d8a1880d309441dc837480cf1a3c4a1406585ce2faa031c53b0de501760e281c719e5016e7198e5f1c1a08d472a843504c22f8c02d80710762362c33085dd05da21543c281f280b738cc2da8e0d1caa397c70f82850fba19949988a7b05da06346c5405985be0c0c1828e3317ae3832029c155238e23ba01bd29d2012146401485b126e900d65cf855f16f900ce1218086806330ec01a803300622fcc88e8c15006e2eac61a846501ca014c8d1877b101e09fc61f4037806600d404d921e806b00c45f9803500b62f62019c03117e600d40318bd8806300c461c803317d2160c01a8bd9037230f2019c033006a2f6461e81c325262ef2019c0310b0630e2018c03517b201745f9803101f203f413c8bca806301745f98031186a10cc01a8bd90086165c2ca803700662f2c02c8be900ce2ef404888230e72022c0324067986a01745f9803700b24a4c5f4405980662f2c21980f6806700c4029805910461f62018c03300620a445e5406583062eaa02ecc35086601945e5803300a6017441680370111019661a8433006a2f640d081a917d22ef488e8c3b182a061c5d5803108ca204c02e4037806e30b401a8bd909d613cc8a58c3080c706845f440378b2a164401b8c3f08620fb461a845f187500de031803680b706a45de403780b62fcc3f5803700bb00d45ec804300a606840d48be9177a447460a80e300ce08e461f405b8fc200dc02d805d1872130c02c8bca80bb018c3f287590fd61f8401b803517b2010c02985970b2a30d402e80d301e603ac0778067182a2ef45d5813f046e08c4056808b1812308c5ff82610e720d5c07c8bca80bb30d40b280630fc21fb401b803517b2017461892e10b0630f202ec7eb0fd200d45ec804300a6164c2c8898f044e019c02e8c3e80c710c461f405b8fd61dac01a8bd900b648bc5e5405b8fc200dc02cc03517b2010c2cb8595031a06045d58be9011a03f439c403580b2019402c8063070e2fa407d8035185a014c2c991fb09d6016c3f783d31862142c61c84c32476047a02dc03500b630b2031cbf300b2018c61c92c309a22fa40d38c3c80c701648cd8bcb006a30b4029842f0986018c3f187eb104a1dac292809909d6024a01acc35006a30542c9859100d220fc61f8239086a19942eb4069987e20a402c806923f613ac8cd8bcb006600d460a8c3501ce014c11c810b0fb230e2034c035182a014c5f980690ef642c2034cc3500b216543f9806922fe1344275850b187a103c61840698fe601648cd8bcb17e600cc61a8035182a014c2ca8593187210cc0348c310156104c97c8c2280d330d461c843300d201648cd811b09d6452a08dcc3917962fa407bc11b187501a602c919b179630d489c92c30a42308c61c84eb086601a404840ab81c6011c21489ac8127)) (q (ReplayFast.packedGroup 6 0xadc64940dd81a203740ab83cb062e1b6c19a868503c20fac155833b03a21de43e18359045a08cc65084651db1055e12f88c308be0eec0ab4121874a158c4f28abb02422bda040c08100f60732081c0490d7e1bfc10f93a502561a1c3598102843f05842c7421b9fea2da435f90951492274c5299319148a0eec35f9319148a09342c88625298251ec2fd9039149e15d41ba8a4a84331afc84a8ff526320124584821914b62afc4f48b270b7218bc37e824d0c3e164442094131441012629a905d0d7a0124523421996d22baa0bad1e502e904d609a8abe842f0eec0b7837c803b0f0c00e842c841b09349424205849a229433f8fca83e704ec09e8081005240ac2e5406d876e01b20dfc3b7037d01660d2857b00b107c6349915c83df092c12889d683d7164430c86f50ea2198c41d85a883c7098c0eecff92985071640f84fa832b15a436986f7082e1c240ca41bf837e1f4441a8b8a837f094414d41b388124d3200ad1af0029069e027840102461b0401783f51fe5069628e857920420e1c9618588832b0b1c1d984a50bda098c25294208327111c206856513524a3a025c24103d2012c6884189856e1b0c1538c4f0ad2034a0c3c1b9037a33f20bad2df032d0596280857082c71ae417141538d720be4342414382020bf207cc0c71591035e3ce88450b2209341c98fdd0b52438462c865f08b6513a056c16f268d016600f8588806f455c05e8cb6801719c40b18129059a002c2fb838c8017002c2fb874b02a5002e0b18125030e002c07c817d02020b340a6865b0d721c7c9be86550f5a445c42781770daa3fac88e80d701ba12e41ef8111005a266c11194db126600d401b8737113e216c3c2877f03a2050c64880591c2900de07a8ecb1da63a644b8881080170b3435c87050db2002c93985050dd5002e36c828b0d720b3438284a702ca002c45b83cf006e0d840564165a38e0f3a0b1c2cd062628340cf4153879e407a0a8c369024a23120a6c2470f69052601584ae828f121c2408d5e827328f40638b74823f15b42b78afa823307740e281c7037e33aa083c1c7038a33f207dcd0f038637da07bc639070503be0a9814b1bc9036e442840681ab035457b40939f3e070c6b1408b87862cc2033d4d71dd20bb47a7405b84b2024c1c6868f01164d6c34a818d05b60b4c1a4916f1fea418406d935703de18cc033816325d61bac3ee85350a5e1ca49fb805b0b3e301c0dc820680b7098468490cb00b63bfc7c48de702323c82033c09304b2019c1c640db84b2024c1c682d326b6019c0b182288127060c045c08b02fa0d22045c58504b249f40498bef281e022c06d852f14f1036e29a82dd27ee0a9a06acaf90e662bea05acb1d0b3a2c6a045c6d508761ca2043cadf0ae62ce202fc05f1699014e01586f2807b15d456f402b805600f407b8670805700ac638403d8b1e00f4329808a807b014c04383630b1e058c4a38671007a02d2043c1390b1d014e2c793170bf2006435c874b25f647ec3388947016a15548fc8913010e060c02940b5803216042c24087866a0f3a029c0350086163c038842300565344130805317aa0b7c1ce85431ba2358c7cb8fa11e363e6c665814d01b608bc63c40538db61bac34783508087010c24c402b8b1e02d40c08137031a006402980350bf2196ca3e818f262e021c37590e305fa490434783d50056008c20280ef01f6041c90980d51c65041e00a808a81f70e3412c94d1219903560218ef11f163e146628f771ab2051c06a810c81df45140664087a62e060400c86d50b0a251c04340e79d1a06dc7cb40b58ce21adc12380b50dd50396316828c806b003ca4280350ce2091c00785350d6e01c4375838b016b1b6c46440878aaa160201ad115001f003c09b801915ba021c43288b701ca157457f949301ce1bcc33892e507b602d401a40e7810e003c09b8add01ca157457f88b710ca1b5c2fc80190ce2039c03f80f32122163c01a86e90435039e07790d6810f021c072c00f28fa2c1a043c00f026e2b742ae8aff010e524c00c8b0915da2bf45458b031276284a043c00f026e2b742ae8aff292600643a589470ce202d41238086816b24cc37980670aaa14f40be91e5079a46e2043c365007b02d42aa93170a76021c01e40b58db61d2c0998671128e524ca3e8137003205f48f293a5079a02d4072840501ce14ec043851b02e9039e2c7843f0425039636d802d01ce0d2c3478fea816b1b6c2108283005a1a3c1a540798b22164c5a34035a012408c4a888b6801f19c401a800f0a7a14ec28d80e5026e12ec9fb852328fa006468494931ffe0a5418f83cd00f24b440bd9391010e055c24784bd0efa097c22f8adf141e2bac3278164810f14ec2c1803302a201c403382bb0bee079203ccfff003201e4231403d8aaa24b43468693007901e62c189470aa500f62558196806b3ffc007853d0a76146c09b8019007a00d496f91e526e2008c9c88947032e4c742c18a7900f100d6007853d0a7600d4a3e851b075a00f400c80fb05a602d41bf81070b1601e4043807114f224cc08f410781ca04dc25d93f70a7a00642c18581175e131406c8947125903ee007853d0a7600d4a3e851b075a00f41e780b5803202d403c906514f102d62c1858102fa003201ec14904b500d600780e5026e12ec9fb85f900320e7c01a86d52192) (ReplayFast.packedGroup 6 0x1bdc1968c4f161a0a8c2b4864327a6111c41a8667100a1274779848d0366286a0c4c0890316007c2c786d50112062c00f818902ea0e8c0e98183050a06c492082288363007c379418985f244da0bad145247d02260c586d5024202240ba83c505a6476c274820f16222bdc58d8419165105d6044811184b62c42044c1470daa048432b915923ba2a540888673011217342048175143a2bdca4e8b1a82eb2ddc57f8b5b14561b4c5b14089952a158c4d7817508aa2c4450e8af71636295c5828ae7127e1b4c32880c7058617bc3108bc7011105d62b18b05143a2bdc58d8a5713ca156c0ba41118cae477436a81210e020e7c39a85cb21fa1a8c47a81290221051e0c581b1075e062436a812103e614848958279028e0adc1778271052604c4678828b018e0aaa0a3c279036207cc0c481690242115414582ab0ae60ebc0638147152a08f4098918d0b31051e1d7801f0396031c2b984a5088e051c2a541f383620ebc0c486d502420c7489b82b705de0a5c0ab8271052607cc57782990536084410f429385220a4c15789d50423031c30c824b17760eaa0f9c2b705de0a5c0ab82710262084432b81f3040d09c654a826904d6099c1388131018e195c0f98cf0863b1b5417c82979362095a0d8c1890daa4234395872d04e2181400f81b105f20e3a0d8c72d0daa06248468271003e055c290829705f2477c15b82ef03610be634786ea852f1b540c2917b0dd5062636a83c505a64cb48ed94d5211a477c0c48091030a0adc17781b126e25324379427184d62a54133826902e608ea108c29705b60844145425b952a2874594817315ed002e1cf800a842305cc15541f5942a0ef45464189a2c244ac1c7406b80d611f20b9c2110c9605ca0aec1f52665054ea1d83f2819b0754065401b8032006a047c08f1cb613bc72e408f811e3f1427a8fb8811f13bc8b940159caa2504724400f83aa063429d853502ba003c34686990d2615141b38932801f14d4007868f0d361a543e0400f8b0614d40c08551031e14ec0a9800f011e1c0400f86d5222e224c00a923d0876101c0c482f8811f14d400785830aa214ec01080ab0ab20b7423b9249089e452c1c680cd079a0c7c04780d482a7160c0c0855125be063c065853b02ba096c0a991f914f21c9a0a9c01f0b4e47e4138815284b719c412d85f70a3605341c682f5079a0c7c7b74303852a09da0a9cb6516be15a439340b58e064fc40a1830302a615340cb4021804202d209ac0210269035601080d485bb008416e4139804204e218dc021096109de0108276813f008404f431580422f7a189c02116a90bfe0108b6085fb00842ef40ab804202aa17cc02113290ab601082ac85eb008490942f380423422178c021193d0bbe01090f085db008487342e980422c92173c02113910b9601089c685c700844f342e180422ba216dc021152d0abe0108aa68557008450f429b804228c214cc02117050a5e0108b2a85270084504429180422a82146c02115790a2e0108af88507008451e427f80422e3213cc021162509d60108ad884d700845c4426980422dc2133c021147509960108b3284bf00845ba425d80422d6212bc021165d093e01089f88483008456a423f80422e6211ec021172908ee0108b9c847300841d642378042296211ac021166d08ce0108a24846300845a1422f80422a72112c02114c5088e01089d0843f00844f9421b804229f210cc021154508060108b0683c3008453741d180de0974110838f08a2114c16d802e839b008409a8aba8397008458e418b8a5e15f42c24015856e03cc00a406780ce08020a1c19b033e043c0a1417b84ea06aa0bac447232a222c441907910c5055e8fc858e828f20e43ba836f039504860be82c8822b00845a28b32820714ac08a40f581ea040c65682651945040e13582691db903d67758f2b04ce330a06ec179226d02be38b9370815b315c58a408f9d7a051c6b0848b1f1d012636d87030d721aec4b3901a8043012401080dd003e012436a947b0bea1ca435980ad05de1a7401086bf27661bfc047810f0d0a427419580ae811f3fd435f8049212a1acc5b486d528fa1a7417783af011e1bfc05680dd0f163fac010896726461ef40cb831b121103768f48048815b19cc024408f94c22b045a4850313d5017e0ad850702e9012684a86b316d2012429a84e10b1e063c82e4049a12a2da402486bf011e017c5248ae31fea1a741d289d9155a14bc1dd8bf0811f1afc02486fb212a111404780ad0d3a29345808ab129823fd4a3e89dd160a093432081ea815b425402486bf01ba294c7fa93230d3a278c1c88ab7049a0b1405640dd8092425435f808f0d3a012435986bf0d5a164425186fb0ade21b4424948b10661d0c36386d70db6205c44d8867217a236c3cf82e514a9023e0478b2681af05bc2b790ff0faa151a024c049212a1a74a3e86bf16d23fd458f8b1714a22ad44f08b1b15c2506406b87d0809351f4024408198a23292024c049010206149914081a232160c35987150bf64c5c2aa40498432012484a8b690dfe040c04090210d0e44640cb83a52442163c9fb89090d661c6a040c219009242545b4858b0af20e94040858f27ee03d40c593228103425410c8b691fea086c98c8049020605ec2c585790a9a048435f83a50102479437f858f27ee1acc991818b01ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc18040558a6a1ae4094839f23220f3c79681790a6d01461d7800c808f045c15540458d72001636d901b238e05944b340038ae609fa000d1f90b1a011404e804700b6033418b833f066e0d1407580610002142c43b4001813a011c62e8ddb1eb600041f886848003011c9108cd1008a0014001800100a2015c02a924f05d63be494b902504c216842d78fb501523e94230924280c303fc030847f18b903ae022809d019a0d0489591f9111e3a4a066c9af0089016e02289af0d72011404e804706820cfc19b8345019a016c43b40cd8d7231747dd869102ca4dc202dc50b18c61442022d1f9008a011c78e809d216e21da00ac1a7002900de0a281411b7500be02d80f5019a00bc2c181d501d614ec1098245124e4a941a78037030614bc29a80df02b2154c1e5831f01e5016e07a802f0b0603ac02d40f5805e0e8c29d80710ce214d429780cd005e160c0ea82130322061406f8159063e0f2c12281d9196e03dc2a980f381560b7401085590709033606680eb81e6091c06540cd819a19c42c1812106c60ae2017c02f048a0332043c575010d022e17f825e805f14bc045802f0b0603ac045853b00e219c40178121079d03ae15c83ca805f00bc045c363019900be01794d1001a160c8fd808b070a07a407583070ce2008429a8f330156156c177408b83064a4c0af816929a200340e78093030a03d40ff89d50e22088c10f943d049d00bea68800d0b060efc8fd802f252606140c18935038e2f92017c00d0ce20c4c017808a834f14b4233845f191d062601a80530b063e22059c0b90166069a0c3c1f124dd0246126809082ff185438c87a282e3053c1ad91a28127024c72040398db600e20b1c7ad0241055e0be9190829327bc4fa85ab13e1051e1e3800c826714d40a4412d85b24fb2088c2b32135032631c80bd0191042631690d6813f027c52840fb8e4e061c07d40ed81da39ac68e81bd1da103b61c08696812b0f0c1554091876a52f481d40898d9e05c201cc6b5026e17e487d803921c610f44b586ed0266456c17d406d84b218cc0ec904126ad00be60381b7040d0036846872d021202543709235219215ec006826904d6099c11d823d088e031c367840d08321824076820f100204b41a8905305a6098c120400d812a48d42bd86e121920424846872d022200340448929005e10840364089812a1b848648109011100be04a86e1211a003404890c9246a15ec97685f5021205fc017870d26de055a017c00d012a48d42bd86e1211a02440bf872d1252108442f811121924bb431e802f0212051c0b1858f25ae06aa0b1c5f502be06cc9b7834b03be22044e782cb043a23fc534400d8222025437090c9246a15ec976863d0212423439691db02c600340a3816f03be3a1a006c72d211a042404a92ed246a1b84864857b0222476c2fa863d001a058c388870d02ae228491e818914162ae407c8ac9159a10340c88d528313055c91e816f031228e45138a2f0322103473e418982de0edc0ab8e7b032248f20b1c5f5159e28cc5b2806d076e031c8a588a11ac635846ae845f168100360068163159e28cc5b283b728bd058e0a3816f1d0e06bc687414794162ae407c8ac9180a2b32006c5630e121c443868147114201b40b18a0b157203e45648acd001a1034367812d01d9058e006816f025a058c51c8a27145e103422386cf094a13f474183731371058e08b8af680db2b3c5c08a3316ca01b45c84147801a04b40a386830d0219f40ab8acf170228cc5b28b911682094420688b90389055e2ae8a23155a045c59a4147828e2b3c5198b6517222d0412883b728b2164c53641478aba288c5568b35169e08ac56f4111812a1b84846872d0e02488443b912b01a2033c8fc8157004a008c03d834b0d4214d4088411d82de4aba088c1970336058c09540958e5a4234084884f022100be427872d005e025484681090221025607986e1246a43242c1923e805f213c7ff8189001a042408e8147152a48d42bd892910be1b848468091005e02540c4834b05960b04396842102d2158c8f681df03de0e440cf9485274907be7ff82a1035607bc5058a27146628bc1338a01088e14e20f7c1ef157203e456493db159907be12883790fa21e948c48b6d16be2d9413486cf0e1222f20efca1d076e2aea0c4c72d031247b48f241898e5a4b7c63782b6828f0424846872d062e044208ec6d521920222084c65b02424d4430285f524fe469c36a865b0e5a007c0ab8701031207540e9923f028e06cc08e91fb0f7e4a24084850f10d61ad401481df0fba064414441df83be0ccc10441b38306061421d41898e5a007c2c741478e5a007c84691a70ac6055c0a3818905160aac0638d3d076e0a320c4c615031228545858aef022e2aca0c4c189155e28444ed8af1076e06541cb8f2b1512471c11c418985da062455a8a17076e4c820c4c615088e062450589cd041a286a0c4c4470c2a07bc08b92851571051e33180d3299e2c344288ab9037e286a090c0890316007c090932d23b606142c741218daa02240c5801f031204840a3858f056e007c8fd81d323f219cc0d981f315162bb457e8a13018e04c467841f38d521bdc37986eb0d722f5497593a9083e07cc0fa8b0b151a28545278b0f184e23c20f9c1f30ab62a3c5788b1902e6285a0f9cf3d1c3e13cc7a341b38c2a) (ReplayFast.packedGroup 6 0x12bc0d381af29a6309c1748c4b04f106be2b1821905222a4411793cf291620cc1758bfa834f086c11281e1222641a20c4c6d502a60d4c257871f15fe00fc0e541218cb604820bac65b02e900b60c4802c807300e4016401b803600b2036c65b00d9002e005802c822304440164109821200b2010c65b0041046e08d802c806b00d40164133826600b206ac65b01a9069632d82dc805700ac016405380a600b2072c0e50059064e2fb802c826f04dc0164019803200b201fc03f0059061e32d83128307196c46140ab8cb602aa0bbc65b055905ce4a3802c82bf146c016415982ee00b20a9d49700590546a2d802c829f3f240164149a0d600b20a2c84f005905062fc802c827f419c016413b8caa00b2089c6270059040e32d865881ff0acc01640f9856200b207bc671005903d61c88302813b494c85d407b827604f403d828e805b0274339802c81e715ac3b440eb8aee221a071c3bb03c5027e13b809e81a719240c940cd873e0542064c3c30859000600087fe817725cc13240a9829e076a02ac5690a7100b65988055005a1c7c05580a58db625aa04cc63103f6054a02ac0a500ea2a541e080990e3e095c02a83f916222b9c098855d079e390202aca9500aa026455d84b31621015658890db04ae2c8c2c8845513ca1adc54a80990ade1bdc25280550d560b0c8d28b2903da0e6436b928311f1015638f805514ad02760168b048133027401680cd013202a45bb802d015600b4a488b5b017628aa04ec09d019a026418b8b8501920f3c0e840c9819a05f404ec09d0132033436a80a9005a032406980e3170a0332064c09d019a1b5401680c91455038e5ad9491017705cc05d40d3805a03245bb409d81320c5c3e280cd0e0602a40168257079602ac0e686b70a6a1ddc2db80d522962cec16382570dee1b4c0988e3f1c7639045ed840b09da1034388870910e621c43e788970f7242048c090d311c24424193825304aa05ac4e1809c819b0084016867315fd02a60548099062e069204cc099019a00b40818b04819b0264054c18b0041026658d80a901322a9412b80cd167502660548a95019a2cc457b809905a61d7204cc4a90e06095c55d85570eba20c416082d705aa02640eb8ba8819b1b84064c57b145249ba054c0a5015102ee32b8b7a815300b45bf8b770af645645ad8a2b16f615cc063840d05924d8489584211ae50296016831904ad02761168214805b095c0168b31015202ec25086cb013a2a541e084f10ab64ffc57b409d815200b4598825709e200b412b809d166202ec365826d14ae0e6410b89e51576029450e94170559027605d802d013a02a42cf8b3104ae13c436584a10d52156c1368391238e4784291811325be1b14265901b0bd220541d78c408153287401680d5019200b459880a90176095c1e1842d112a3f848e788990f4a225c25082510c9e027435480c7053e083c1b683cd14ae482c54a84b702622f6c07140c9805a2cc4054836d0176095c1e1842d1132094432783cd15ee0ab42af8c47117102ee0168b31013a2bcc12b40a9805a2cc404e825715e600b4054817d039902a60168b31078610b444a8741112e1ec444c87a5108a193c381809d04ae1aa405482ad1fde1a34350869301920af414a82bf03a20e441e789e50496448c57b8a57018e259c14f820f069a0d4c1b2836301762c8c0f68fdd098a0bda064c02d039902a612b80a307220a5455d402d813a02a409080c9019a2b3c5b98473059215ec016915908422ae4564840d2256282c07c8d72819b03240548701013a095c0668a3308e60b242bd946b005a00948ac842101a228e4513840d0ae63ef46b9855f0e22288c7bd915d030a1a4c2c48ec7015e06a472840cd819a05a416480a9163503360548b1b019200341d7809d0976095c239857b28d600b4012915908420344066813f01a6171c336814905a203ac0638a6926ba0e9c0fb85b104e503ae12b855f1ad635ec1f4857316d5034e59a85ab169d0336239802501a215ec8ac809d005a1084646947104a200341d78257089a45740c386a10c7a45ac0a48623072e21e43e8879d0f4a033410781e503ce09bc053847a819b09441d7829f018e2bda064c121015200341d7809d04ae2e0456682c90af605a48ac9471145e2e1c5af864b018e03242af8adf089a061c06687d10f4a480c8aa80d2819b095c43c93ab13e1032604e800d01522e042bd8121159a28bc5af80c722b22e1c2c982510c9611cc01280d1005a10841648169075e095c35486f71ae235ec24480c9041e0a7c3d091c30e1e3f62064c09d02422b3412b800d075e02a45c082c902d2501c4f8857b145e2d7c063915908e600b4210802501a235c45c3859326ba34d453985bf072a1ac42e3849f22ba2b7a054c09d1622048412b855b0a7e00341d78569015205bc05b8ea508de20d441c9087143a2bdc52b89e5202e09442088651074e1a0445c81cf01922b9a002c6b90e060f3400240b782de0a941ca82c50bce17941bd87d526d902760c582571662027452b80b716364f1c93c90211576155c5e18ae6816f027452b818b1662095c136856f072a0e6455d89e5014a2b9c18484f71645027604e818b04ae2a540d28b1b1662156c25183c10d9a4ffc06a40a982422aea04ec52f238d01860be822080b71ad499993770bea4f8202bcfe503f2)) (q (ReplayFast.packedGroup 6 0x1154003844500ea1a8416982db062a13e48008ba50a46225c10081230d6a076427191410de501d689b91df02d20ebc0ee928e80af0b8c00ec00304ca00f413c828b003a0aaa01ec00304ca00f4031856f039500f603181cb00ae00f4171861900060994320828b088e01d43d2874511320aac391824b0cf101d68f182aa80af000c04a8264807b00f403181ca807b00f422a804785160a340df82aa807b00f4003828b11660aaa01ec0750401000e090800305c6186403e4003808e08dc03c871f0242000c10182f10079011e090828d058a011c10080790396003403e828b075e179c8e2904e808f1c7c0908003008e015c178807c808f04841468009046e0b1403c81cb05c608e417a8619049a00c41458643088e047201dc5630ace00540e5401181d60aaa001c047000619141414003808e000c031823f04ea001c1418617022e097a001c047000e000c13a83d100fd000e023800304fe09d437e82e505ce001c30b8317010a0ebc14182510076097c09c844308ea20044048fe11fb21d142ca85970d02462414f9017241e05b40b580108077094437e803b04bd0216023827500fe001a041d147074101fe37e828304a20edc30b825f000604e4221849508ea20046228fd880fb01e401e404780f2001c30b803d851a0a2c02381ca800f001c01e825d00f2009c1188121155a021411940598a6a014a01ec00715d600f4556805902362924162807d15c2062c0068adf075e15a405789b680fb001c57580798af6005202cc07900120164543800715d626c48e3405995ba01e40038aeb062e01f4570803f00b101f654386a9000e2bac01e8aad2846062c56f4079800e009c575403d800e01f45754007807a283c04189d902ee01e4170871f003200d456f80c9112a1d048ca8a49000e464201ec07902f2034403c8177003200f438f80d501161c7c03c817701aa00d400c817d0106002c03f801b25a23ada06ac035003205f41c8818502f64b4400d408b82ee0064041807900a600bc007802d12ca01fa041c17700f20b8438f83a304b2056408880190096033c1d4801b25a21604298407980f22ab4170871f079a283c39980830032050456f80450d96046c2de8a4881070b843998563002a2b8400c808280f30b84399801915be00d403c810f155a2a1c56d83b52882225408d8a490d56509203cca87099a05dc55683b5058e1b3417086f915ba1aa400c803515be241425089d9021240b403c8ae510e2191c44a87230ac6159c00a8ae0810f00e43be4085837e08d2041c56715bd01fe5248cc105c101f6090802680f7162c96b858e80c715e400a404b83aa014c06580f901ed00fe01f817d002a00fc2a6857903024a4c01285830af61c0c03181a501aa02ac8a58495030a012c1e5883104ee3df46e284c11efd012e18f8dcd043a13047ca403f804a00542c1857b007e012c031818f03a600fc0258025002a160c2bd81a501aa02ac24a807a80c7069406a80ab092a01f201fc08500fe009400a85830af61c0c0d280d501561254041803f0d6a018c98b851f0992155436d90e906d60c3c31d4083810600542c1807b031e01f6284807d1bba13147d4407d898212fc6ea407b802a15e42bd829500f63dcc7be84bf1efd01ee3818277063e471c085830f1c7a039c7c684bf1f29017699a80f68097456c9bd8554807f0f5c9658554804b022c00ac015004e062c21340158b160aec01480150bd64a2200ac2bb002a0a542c5805d04ee0b3c012925326c200fc26d8979061a06040fd87a70095017600a82950b160aec0129253079a017200ac58b057600949298029030a064496e9291204215442a992890bf605cc01f8087259601f403d8015038606e46348af51a19021e0ea815d01961bc203ed2cb054e069203dc08715bd00fe0178584807715cc430402b82de0812013c151004e058c36a8101001600fc01a807b00561ba403e8bd5007603da03dceb1020e3534895807b1cee06847144107834606a473b85211c510406013808b020d03667148d4d036a39da057c55d29a62ab402a8a48812f38cc74081b51ab1009e013813f0117160c0294027827e0404095819724420664006872502a204ec380814901ee31bc07882390116025c35c8027004a044ca6d858f015e27dc30080d9175e24242628add0a662f1414e8310825704ac099cfff01ed04ae0a892df020200d430041018202163a08dc395013d043e55682c5147d0406080813f023604dc087897f01ed043e0a88133021e046c006815b0471040609f800d02a2058408081330256043c0adc689078d04fe09f81468117065c63793908007022c17f8002827f1b8409f408d82b61ae404683f70686212a08cc68f05a60fda025c1190095069e0be82f282cb0a2c24a82e082473094174408d8d7205941fb406b92d61b5c36d8695017a18e429a9131024601ac046850c80d714d489886db024e08a43794057817a18e402b8fe507fa048c0fc806a820f1b54090813e8127024c0838d7b0382397202ec1ff00ba38d40e08d5a83132ad42ad8ab082b305f41d4409986c20e7c4b287fb11824b7c04c877c807f062c1a981b1007d054e5768afd1562111c02a403f8daa0d4c257871f006a054c0ac8189034e00fc37d8aed15fa309c5268a8b1602318495e41a783121bec36a813f0ac6056401a813706a6) (ReplayFast.packedGroup 6 0x52c068827b041603b46bd8f891dfe064413e810c8013000c0048027003200d4025825900060e8c08880b1027a033c1e781aa8013000c0b1804b003609641d18111000a037c00c82d30db602c40659371029e0d32002c53b00a5000e00880090242001400a800320de0a541c8844d00c20ebc3998a5b001a27a40be806f0e0a288457d91e30f421e6403988a903ce2c9c02d86310206183a00ac0090242005a008c0090242004415e8020801b002422a80048013000c399801d001a002400a8115063e0f3445894df009208e47954015800a45ac00e4009803a0034002800922d627a2004c01d001a0c7c1e5800500c612dc58a8a990262000c72087111c5a1c245ed86d3002a0b1c37b8261231608e43e7800910e61284584401d801a005e0088020801b00540088005000601e400683af1362062c585801713c2007c08d8a51003a507c50b401d80220014001800d075e26c40c58b0b0ce62bfc00b89e1003e29441628af10ae61b543e887cf27ce2c6432b8491142d005e00b8a510d72471c1408a8f06a60b1c3dd918a802f2fc4027401580222ad403c81348023007400a8011157e19cc00e8015000a004455f8aaf088e190c29f80030c2a1bdc55881891362062c55992bd11ee20d41c880fd156e42ac1248147238e05d482f82f4802b000c3998017002a1ae486040178242296c090800508aa27a4510824b0c8a537c0018399002a185437b811f15f6111c47686f51612447c5934015824214fc00280030c2a1bdc4658a7900222bec223845513d2005452d839911da2c2451094df04961bd400b4015800a0484008845515f6111c29f8a7900060024584855b07921d0c00a401d805600740018031149602dc3398aec806300ac01d801d06da190c223803d04c208e4018800d075e229201ec03d088e000c30a81170056010400e8003001a062c1d7805514290106002806b13a500f601d80030c2a045c47b8a12805700ec00e80030c2a002401e8041005623dc4ee402b8006007401d8009007a010422386430ada0144015404193b62bb4126860d001900f600e853f000a007e1d3801e807700741b6853f000a000c1c8811b003e0074001836d02360024385839713ba062c4d889df238e508c4ea401f8c7202f436a86b90e020db44d893ab22ae0284140939f060a067200ec0030e66000c1b68afb003e0c6c0048b09003a20d49e9401d800a00741b6801f0636080c593859100062bec30a88f31441007e001861515f623dc0558009000a01ac00ec8cb00060db430a801113d2045457d8447003a23dc584401d849a001400186f70012296c0f58017a1b62c9a002c0050ce60072002c01d024200ec00f800d075e00140018047002e2bfc57e8153149a471c0ca8a8a802f007400180050076007c02386d505e6001c354801715e203f458b83e902fe49044e2401780061aa400e8005024200ec00f80470daa00f400683af05e61c040038615088a05bc00b811b0d72471c37794630082248c57740418ac64fe441c90870eea20d440287fd0c2a11140b780170722501c4cf8643092a1e8c0618fd700ee020c23683e5008203140608253014e1d640a187df0e7a073c1e9812f0391011e00e8121000a001c5058ab1156a22cc557403d80760014003803d16162bbc57e88b3142900f6023863f0b26007401d801f001a0ebc00380030c2a1b3c02b816f007a034c5764057803a00140038af1088615cc044804f81fa2c5a01ec6a9088a05bc01e8eb8808f18fc2c9801d024200ec00683af000a001c0018615092a060c6108aed15de05bc22286a91d721b3c01ec01706e24eba01dc18b003b000c3998007000a2c7c00e8b090076000c2ae89e90012296c8ca888b000615744f48615144222c4a6f86450496105201dc01d000a001c00186150076004458f8b09157e1574004811b14b61aac3898883105e3fec55f816f063e0dda01dc01d000600ec0048733161100ee00e8011161202940088a99000e000c0028b1f0aba00ec5938a5b003a2c2437b93ed0d4214d426f906301d200f458a8155094a023c5f6856311f500f629a919b092d00ee00187330d6a0e8c00e8005000e2c7c584803b05a61a7c06e806d03f2013a01dc00314b61aac222855d0dee2a64161803b0d2a1b1c36b86d9226e2cb458a81690b26129489e85c880770e8c09683fb03b218cc0598213292a23240cf401580061ccc00a8186803b00140108003000e061c39988e6802b191400186150dee22c44f494df049630743a940058006001c01d8733002a158c03c806300062c54584855f003a0e4407a8295000a2a6418f83cb0bc241ca00ec00315f6028c4458805003900ee0318079002a158c29a86b722a6452c4d280030e66049c0038009162a2bec24a803b1006411c0828b2d015a228c331896b222a1b6c8998f3a80772bec00ec475018e2882008c733000700ec0e5828b0006099401e82790d960074171916b000e059422180108077000c132803d04f200ec365864100ae00241008075008e1c14066807d000e44941d78a93062901f61cf82cd04f2129413286cb01320c541c4816901e60a2a03ac0570012080401e8279000609943208075051a0bf40718ba50882455c0034075a6b60e7422a8169034e0ebc43d4057807a09e4252800304ca00ec36586410df208dc10b828d00ae))) (q (q (ReplayFast.packedGroup 5 0x2426680350032008c57f89a715f9008e13680a3150a2c2a00ec0030282002426683af29420f04022826d151d004e0018009099a006415e801315662ac41468aaf0146220c7e9803b2881004e00180090022006402083bb0006002415e8035003200bc0248c4700260b6c13c828b01220b8a009c0030012133401a80190c42004c5448aed1e2a2bba009c06928e60dd2008c003057a00d41d380128013000c09b8003000200240118237000e006402c8a4f149a028c3a08895019227ea004c001000603d404f8019002900060018035000603dc0018001001200440ea801d056a090c01580670302013a015c03f00010076000801105be08e417a8013807600bc7b740118006074c002815e800300040018019026e014c29e92df23ca004c9b8400980060022000c0030002002602a80090b1e016402b4009800600140384001800604cc00082df03560024008823905ea3ada008c0030c0205f400c8010801300240174001800601540c9803300560074000402b8006015401981930b06010c1908001030a063c0c880d90cee31dc61480ef0102208401280e1262613ac01540018006000416f80670302063404b80e5229a0bd2019c003000211c40048109005e0d1a000c0030032014c29a8051006600040be81730aa900ce0018033007e00640298535003614f4002803505be08e4130815f006200f47988ec101523d5201fc0030032014c29a853d026e001416f80f7007e057c00082388067000c00c80530a6a006c002801700b603dc0078033006200ec032405b8006014c00c80170a6a00d416f848f006245fc91081aa809f064c02740578a5e006a02ac00301ed014698b801b1265002615f8008802b0004029400d802a0032027c015050d012e00a8156808f005405d4041802a13fa01ec0150a8500ee00a831e8073005453c4037802a2a62018c015079500be00a83cc805700542c04029802a2afa013c01504c9008e00a8a5a804300544f4401f802a2c2200ec1ad030a03ea00dc00301ee000c002801d0006050437486e70036091c0b3802f0552162c01a80b500be18040d591330a9a0cd200ec015005e42ea00dc24701e21b9c374851e802f0a5400040158006009a008c0010006009c00d40018a6a000c000814514f2160438280351f3e003408c92d1071e3a548b081bb1af5003653c85810126216404d809c800300240018027006a00142c08a7900023974006837f1f12162c109802f001e089c7b18de7006e0ca2006c003006a04cc07d40018006001401a81370e0a023408c919726e24b448bf92df06860d0406d8f630052008c74a83170072379c0008fc71f62) (ReplayFast.packedGroup 3 0x3fc07c8005024a0052002c00300aa03e40038391001a067c0028212801b000c0048007072200341af8013017207f400ac0050099004e0048007072200341af82cb002201540a69335017d00360018009003200340258014801b000c00c80070722002401885e1000600d400c9221035600940064011800604da005c00300b9001e0018137000e0024266800b004e007c05188831ff6004c15e8029002200848c5874b006d004e0018009099a002c00f80190072011a005c01d0006002400c8007002600e400584cd006a0a3406b81ca8017000c1cf802d0015007600380130012133400e8bc915d900760018013003a)) (q (ReplayFast.packedGroup 1 0x4400280130252003400c8035002e006c007819b00f6021c01e803112423c6c7aa8ec11f2e08b40b840138616084c4bf400b8016001600180550012) (ReplayFast.packedGroup 0 0x6014c001800100aa002c00480070722))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25659 : (runProg 6 (evenMask 217) (s25659,get4 s25659 0) p25659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h104 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25659 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z905,(R Z5204 u87 87),Z905,Z905⟩,⟨Z1761,Z6370,Z1761,Z1761⟩,⟨(R u117 Z2743 117),Z7193,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5414,Z1119,Z1119⟩,⟨Z1982,(R Z6742 u104 104),Z1982,Z1982⟩,⟨(R u57 Z2927 57),(R Z7358 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4298,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R (R Z5611 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2219,(R Z6915 u116 116),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7562 u110 110) u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4524 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1479,Z5792,Z1479,Z1479⟩,⟨(R (R Z2453 u79 79) u103 103),Z7038,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3477,(R Z7756 u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R (R Z5246 u32 32) u87 87) u96 96),Z967,Z967⟩,⟨(R Z1817 u103 103),(R Z6486 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2761 53),Z7235,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3891,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5462 u103 103),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6793,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7409 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4421 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,(R (R Z5638 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2240,Z6946,Z2240,Z2240⟩,⟨(R u64 Z3221 64),(R Z7627 u110 110),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4608,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1533,Z5871,Z1533,Z1533⟩,⟨Z2560,Z7086,Z2560,Z2560⟩,⟨Z3538,(R (R Z7792 u110 110) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z5319,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z6562 u116 116),Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R Z7261 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4182,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1235,Z5528,Z1235,Z1235⟩,⟨Z2149,(R Z6837 u116 116),Z2149,Z2149⟩,⟨(R u121 Z2980 121),(R Z7457 u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4446 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z5683,Z1384,Z1384⟩,⟨Z2299,(R Z6976 u104 104),Z2299,Z2299⟩,⟨Z3331,(R (R Z7674 u104 104) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z722 15),Z4714,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1572 15),Z6065,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2634,Z7129,Z2634,Z2634⟩,⟨Z3582,(R (R Z7837 u104 104) u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,Z5359,Z1076,Z1076⟩,⟨Z1937,(R (R Z6666 u104 104) u116 116),Z1937,Z1937⟩,⟨(R u64 Z2876 64),(R Z7290 u116 116),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4238 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,(R (R Z5590 u32 32) u96 96),Z1291,Z1291⟩,⟨(R Z2184 u110 110),Z6891,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3038 121),(R Z7508 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4474,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1424 124),(R Z5723 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7003 u104 104),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3412,(R (R Z7721 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5119 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z6218 u110 110),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z7160 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3688,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R Z5220 u87 87),Z914,Z914⟩,⟨Z1765,Z6409,Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z7200 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3876,Z175,Z175⟩,⟨Z1125,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1125,Z1125⟩,⟨Z1988,Z6752,Z1988,Z1988⟩,⟨(R u121 Z2931 121),Z7367,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4317 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R (R Z5616 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2223,Z6924,Z2223,Z2223⟩,⟨(R u64 Z3170 64),(R Z7574 u110 110),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4548 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1496,Z5812,Z1496,Z1496⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z7044,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3493,(R Z7763 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z5267 u87 87) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z6528 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R Z7244 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4126,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),Z5505,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2115 121),Z6809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2952 57),(R Z7428 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1367,(R (R Z5643 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6953 u104 104),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R Z3258 u128 128),(R Z7641 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4630,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1545 78),Z5978,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,Z7098,Z2582,Z2582⟩,⟨Z3546,(R Z7803 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5340 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1891 53),Z6590,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),(R Z7268 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z304,(R (R (R Z4201 u32 32) u87 87) u96 96),Z304,Z304⟩,⟨(R u57 Z1254 57),(R Z5538 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2158,Z6848,Z2158,Z2158⟩,⟨(R u57 Z3010 57),(R Z7472 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4452 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1389,Z5694,Z1389,Z1389⟩,⟨Z2320,Z6982,Z2320,Z2320⟩,⟨Z3351,(R (R Z7683 u110 110) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4731,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6090,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2660 u116 116),(R Z7133 u110 110),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3809,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1090,(R Z5369 u103 103),Z1090,Z1090⟩,⟨Z1943,Z6715,Z1943,Z1943⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7301 u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4258,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R (R Z5596 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2188 u110 110),(R Z6899 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3094 124),(R Z7518 u110 110),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R u124 Z1436 124),(R Z5731 u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u15 Z2414 15),(R Z7010 u104 104),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3418,Z7733,Z3418,Z3418⟩⟩,⟨⟨Z877,(R (R Z5126 u32 32) u96 96),Z877,Z877⟩,⟨Z1729,Z6253,Z1729,Z1729⟩,⟨(R u53 Z2728 53),(R (R Z7168 u110 110) u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z935,Z935⟩,⟨Z1788,(R Z6426 u104 104),Z1788,Z1788⟩,⟨Z2753,Z7220,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z5437 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2002,(R Z6760 u110 110),Z2002,Z2002⟩,⟨(R u121 Z2936 121),(R Z7388 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,(R (R Z4369 u32 32) u96 96),Z436,Z436⟩,⟨Z1338,(R (R Z5621 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2230,Z6929,Z2230,Z2230⟩,⟨(R u64 Z3174 64),(R Z7586 u116 116),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4570,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,Z5828,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7066 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R Z7778 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5283 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6541,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z7252,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4140 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1221,(R (R Z5511 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2123 121),(R Z6823 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),(R Z7440 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4432 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1372,(R (R Z5649 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u124 Z2276 124),Z6964,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3263,(R Z7656 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z714 15),Z4680,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1564,(R Z6006 u104 104),Z1564,Z1564⟩,⟨(R Z2607 u116 116),Z7113,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3566,(R Z7812 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3791,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5344 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z6614 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z7275,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4212 u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1271 121),Z5564,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z6866,Z2162,Z2162⟩,⟨(R u57 Z3014 57),(R Z7483 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4461 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z6992,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3357,(R Z7695 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5071 u87 87),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6162 u116 116),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2669,(R Z7141 u110 110),Z2669,Z2669⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,Z5381,Z1104,Z1104⟩,⟨Z1957,Z6721,Z1957,Z1957⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),(R Z7337 u104 104),(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4264 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1310,Z1310⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7527 u110 110),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z618,Z4499,Z618,Z618⟩,⟨Z1452,(R Z5748 u103 103),Z1452,Z1452⟩,⟨Z2418,(R Z7018 u110 110),Z2418,Z2418⟩,⟨Z3462,Z7738,Z3462,Z3462⟩⟩,⟨⟨Z888,Z5161,Z888,Z888⟩,⟨Z1743,Z6298,Z1743,Z1743⟩,⟨(R u53 Z2735 53),Z7180,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R (R Z5241 u32 32) u87 87) u96 96),Z942,Z942⟩,⟨(R Z1813 u103 103),Z6463,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2757 53),Z7229,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z5442 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6785,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2940 121),Z7398,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4388,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,(R (R Z5627 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2236,Z6938,Z2236,Z2236⟩,⟨(R (R Z3207 u110 110) u128 128),Z7600,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4592,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1518,Z5837,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7073,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,(R Z7784 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z5303 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6549,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z7257,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4166,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1231 u87 87),(R (R Z5516 u32 32) u96 96),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2131,(R Z6827 u116 116),Z2131,Z2131⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7450,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z543,(R (R Z4437 u32 32) u96 96),Z543,Z543⟩,⟨Z1377,(R Z5662 u103 103),Z1377,Z1377⟩,⟨(R u124 Z2282 124),(R Z6969 u116 116),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3317,(R Z7665 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z718 15),Z4694,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1568,Z6042,Z1568,Z1568⟩,⟨Z2611,(R Z7124 u110 110),Z2611,Z2611⟩,⟨Z3574,(R Z7823 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3797,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1929,(R Z6638 u110 110),Z1929,Z1929⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7281 u104 104) u116 116),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4224 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5586,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6884,Z2177,Z2177⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7495 u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4466 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5707,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2353,(R Z6997 u110 110),Z2353,Z2353⟩,⟨Z3375,(R Z7706 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5115 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6193,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u60 60),(R Z7154 u110 110),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5396,Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z6728,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2919 57),(R Z7351 u116 116),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1315,Z1315⟩,⟨Z2212,Z6910,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7549,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4510,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5777,Z1471,Z1471⟩,⟨(R u112 Z2428 112),(R Z7027 u110 110),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3471,Z7749,Z3471,Z3471⟩⟩,⟨⟨Z897,Z5192,Z897,Z897⟩,⟨Z1750,(R Z6326 u104 104),Z1750,Z1750⟩,⟨(R u117 Z2739 117),Z7185,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R Z5207 u87 87),Z908,Z908⟩,⟨Z1762,(R Z6386 u110 110),Z1762,Z1762⟩,⟨(R u117 Z2744 117),Z7194,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,Z5417,Z1120,Z1120⟩,⟨Z1984,(R Z6744 u110 110),Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7363,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4309,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R (R Z5612 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2220,Z6917,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7567,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4530 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨(R u112 Z2487 112),Z7041,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R (R Z7757 u104 104) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u87 87),(R Z5254 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1818,Z6493,Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R Z7236 u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3892,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,Z5471,Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),Z7415,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4422 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1359,(R (R Z5639 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2242,Z6947,Z2242,Z2242⟩,⟨Z3237,(R (R Z7628 u110 110) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z707 15),Z4616,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1534 78),Z5914,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2573,Z7087,Z2573,Z2573⟩,⟨Z3539,(R Z7797 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5321,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6570,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),Z7262,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4186,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1239 57),Z5530,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6839,Z2151,Z2151⟩,⟨(R u121 Z2981 121),(R Z7462 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4447 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1386,Z5685,Z1386,Z1386⟩,⟨Z2316,Z6977,Z2316,Z2316⟩,⟨Z3337,(R Z7675 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z723 15),Z4717,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1573 15),Z6069,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2635,Z7130,Z2635,Z2635⟩,⟨Z3583,(R (R (R Z7838 u104 104) u110 110) u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3805,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,Z5361,Z1082,Z1082⟩,⟨Z1938,Z6680,Z1938,Z1938⟩,⟨(R u64 Z2877 64),Z7295,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4240 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1293,(R (R Z5592 u32 32) u96 96),Z1293,Z1293⟩,⟨(R Z2185 u110 110),Z6892,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3039 121),Z7509,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4478,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1429 124),(R Z5724 u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2401,(R Z7005 u110 110),Z2401,Z2401⟩,⟨Z3413,(R Z7727 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z6220 u110 110),Z1712,Z1712⟩,⟨(R u53 Z2723 53),(R (R Z7161 u104 104) u116 116),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R (R Z5222 u32 32) u87 87) u96 96),Z915,Z915⟩,⟨Z1776,Z6410,Z1776,Z1776⟩,⟨(R u117 Z2749 117),Z7208,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3877,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R (R Z5433 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1995,Z6755,Z1995,Z1995⟩,⟨(R u121 Z2932 121),(R Z7377 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4318 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,(R (R Z5617 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2224,Z6925,Z2224,Z2224⟩,⟨(R u64 Z3171 64),(R Z7576 u116 116),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4554,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z5813,Z1497,Z1497⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z7049 u110 110),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,⟨Z3495,(R (R Z7764 u110 110) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z5273 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6533,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),(R Z7246 u116 116),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4137 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1205,Z5508,Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2953 57),(R Z7432 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z490,(R (R (R Z4428 u32 32) u96 96) u103 103),Z490,Z490⟩,⟨Z1368,(R (R Z5645 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u112 Z2269 112),(R Z6957 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3259 u128 128),Z7643,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4634,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1546 78),Z5989,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2583,Z7099,Z2583,Z2583⟩,⟨Z3548,(R (R Z7804 u104 104) u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z7269,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4202 u32 32) u87 87) u96 96),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1265 121),Z5549,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2159,(R Z6852 u110 110),Z2159,Z2159⟩,⟨(R u57 Z3011 57),(R (R Z7475 u104 104) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4453 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1390,Z5696,Z1390,Z1390⟩,⟨Z2321,(R Z6986 u104 104),Z2321,Z2321⟩,⟨Z3352,(R Z7685 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z729 15),Z4732,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6129,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2661 u116 116),(R Z7135 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R Z5372 u103 103),Z1093,Z1093⟩,⟨Z1945,Z6716,Z1945,Z1945⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z7303 u110 110),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4261 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R Z5597 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7522,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u15 Z611 15),Z4491,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1441 u96 96),(R Z5739 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2415,(R Z7012 u110 110),Z2415,Z2415⟩,⟨Z3420,(R Z7735 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z879,Z5134,Z879,Z879⟩,⟨Z1734,Z6262,Z1734,Z1734⟩,⟨(R u53 Z2729 53),Z7173,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R (R Z5237 u32 32) u87 87) u96 96),Z938,Z938⟩,⟨Z1789,(R Z6442 u116 116),Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z7221 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R (R Z5438 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2003,Z6761,Z2003,Z2003⟩,⟨(R u121 Z2937 121),Z7389,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,(R (R Z4370 u32 32) u96 96),Z440,Z440⟩,⟨Z1339,(R (R Z5623 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2233,Z6934,Z2233,Z2233⟩,⟨Z3183,(R Z7595 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z695 78),Z4574,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1505,Z5830,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7068,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z5288 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),(R Z7253 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4142,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1224,(R (R Z5512 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z6824,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7442 u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z517,(R (R Z4433 u32 32) u96 96),Z517,Z517⟩,⟨Z1373,(R (R Z5652 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u112 Z2279 112),(R Z6965 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u64 Z3266 64),Z7657,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4688,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1565 15),(R Z6014 u110 110),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2608 u116 116),(R Z7114 u110 110),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3568,(R (R Z7819 u104 104) u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3793,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R (R Z5346 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6618,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z7276 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R Z4214 u87 87),Z334,Z334⟩,⟨(R u121 Z1274 121),Z5565,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z6871 u104 104),Z2164,Z2164⟩,⟨(R u57 Z3015 57),(R (R Z7484 u110 110) u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4462 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5701,Z1394,Z1394⟩,⟨(R Z2345 u110 110),Z6994,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3359,(R Z7699 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5075 u32 32) u96 96),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u1 Z1663 1),(R Z6164 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z7143 u116 116),Z2678,Z2678⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5386,Z1105,Z1105⟩,⟨Z1969,Z6722,Z1969,Z1969⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),(R Z7339 u110 110),(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4266,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1312,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1312,Z1312⟩,⟨Z2198,Z6907,Z2198,Z2198⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z7528,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z619,Z4500,Z619,Z619⟩,⟨Z1458,(R Z5749 u103 103),Z1458,Z1458⟩,⟨(R u15 Z2419 15),Z7019,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3465,(R Z7742 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z890,Z5163,Z890,Z890⟩,⟨Z1744,Z6309,Z1744,Z1744⟩,⟨(R u53 Z2736 53),Z7181,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R (R Z5242 u32 32) u87 87) u96 96),Z958,Z958⟩,⟨(R Z1814 u103 103),(R Z6470 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2758 53),(R Z7232 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R Z5443 u103 103),Z1153,Z1153⟩,⟨(R Z2055 u48 48),(R Z6787 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2941 121),Z7400,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4392,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,(R (R Z5628 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2237,(R Z6940 u104 104),Z2237,Z2237⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7601 u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4600,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5855,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7076 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R Z7787 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z5308 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z6553 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2805,Z7258,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z269 78),Z4170,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨(R u121 Z2977 121),Z7453,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4438 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1378,Z5668,Z1378,Z1378⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6972,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3319,(R Z7667 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z719 15),Z4696,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),Z6053,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2622,Z7125,Z2622,Z2622⟩,⟨Z3575,Z7824,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,Z6642,Z1931,Z1931⟩,⟨Z2859,(R Z7283 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R Z4230 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,Z6885,Z2178,Z2178⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7502,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4468 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5713 u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2354,Z6998,Z2354,Z2354⟩,⟨Z3376,Z7715,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6197,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),Z7155,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5404,Z1116,Z1116⟩,⟨(R (R Z1974 u104 104) u110 110),Z6734,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2920 57),Z7353,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4282,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1316,Z1316⟩,⟨Z2215,(R Z6911 u104 104),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7553 u104 104) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4511,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z5779,Z1472,Z1472⟩,⟨(R u112 Z2430 112),(R Z7031 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3472,Z7751,Z3472,Z3472⟩⟩,⟨⟨Z899,(R (R (R Z5195 u32 32) u87 87) u96 96),Z899,Z899⟩,⟨Z1752,(R Z6342 u116 116),Z1752,Z1752⟩,⟨(R u117 Z2740 117),Z7190,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R (R (R Z5209 u32 32) u87 87) u96 96),Z911,Z911⟩,⟨Z1763,(R Z6394 u116 116),Z1763,Z1763⟩,⟨(R u117 Z2745 117),(R Z7196 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,(R (R Z5418 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1985,Z6745,Z1985,Z1985⟩,⟨(R u57 Z2929 57),(R Z7364 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4310,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z5613 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2221,Z6920,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7570,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4538 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,Z5795,Z1487,Z1487⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),Z7042,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,⟨Z3489,(R Z7759 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R Z5256 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z7238,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z225,(R (R Z3922 u32 32) u96 96),Z225,Z225⟩,⟨Z1195,Z5477,Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z6802 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z7421 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4424 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,(R (R Z5641 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2264 u48 48),Z6949,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3256,(R Z7639 u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z708 15),Z4626,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1536 78),Z5962,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,(R Z7091 u110 110),Z2576,Z2576⟩,⟨Z3540,Z7800,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z6577 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),Z7265,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4190 u87 87),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1242 57),Z5531,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,(R Z6844 u110 110),Z2154,Z2154⟩,⟨(R u121 Z2982 121),(R Z7464 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4449 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,Z5686,Z1387,Z1387⟩,⟨Z2318,(R Z6978 u110 110),Z2318,Z2318⟩,⟨Z3339,(R (R Z7676 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z724 15),Z4718,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨Z2639,(R Z7131 u104 104),Z2639,Z2639⟩,⟨Z3585,(R Z7843 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z5362,Z1087,Z1087⟩,⟨Z1939,(R Z6690 u110 110),Z1939,Z1939⟩,⟨Z2878,Z7298,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),(R Z4248 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1296,(R (R Z5593 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2186,(R Z6895 u104 104),Z2186,Z2186⟩,⟨(R u121 Z3041 121),(R Z7510 u116 116),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4480,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1430 124),(R Z5728 u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2412,Z7006,Z2412,Z2412⟩,⟨Z3415,(R (R Z7728 u110 110) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z859,(R (R Z5123 u32 32) u96 96),Z859,Z859⟩,⟨Z1717,Z6224,Z1717,Z1717⟩,⟨(R u53 Z2724 53),(R Z7163 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z5231 u87 87),Z916,Z916⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z7211 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3878,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,(R (R Z5434 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1998,Z6756,Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R (R Z7384 u104 104) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4320 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R Z5619 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2225,(R Z6926 u104 104),Z2225,Z2225⟩,⟨(R u64 Z3172 64),Z7579,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4556,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,Z5816,Z1498,Z1498⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7051 u116 116),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3498,(R Z7770 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5275 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6537,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),Z7248,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z251,(R (R Z4138 u32 32) u96 96),Z251,Z251⟩,⟨(R Z1207 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2119 121),Z6820,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2954 57),Z7434,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R (R Z4429 u32 32) u96 96),Z493,Z493⟩,⟨Z1369,(R (R Z5646 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u124 Z2271 124),Z6961,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3260 u128 128),Z7649,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4674,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1548 u96 96),Z5990,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2585,Z7111,Z2585,Z2585⟩,⟨Z3550,(R Z7805 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5342 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),(R Z6606 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),(R Z7272 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4204 u32 32) u87 87) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),Z5555,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2160,Z6860,Z2160,Z2160⟩,⟨(R u57 Z3012 57),(R (R Z7477 u104 104) u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4454 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1391,Z5697,Z1391,Z1391⟩,⟨Z2334,(R Z6988 u110 110),Z2334,Z2334⟩,⟨Z3353,Z7688,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5060 u32 32) u87 87) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6138,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2665,Z7138,Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,Z5376,Z1098,Z1098⟩,⟨Z1948,Z6717,Z1948,Z1948⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7305 u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4262 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1305,Z1305⟩,⟨Z2191,Z6902,Z2191,Z2191⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z7525 u104 104),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u15 Z613 15),Z4494,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1447,(R Z5743 u103 103),Z1447,Z1447⟩,⟨(R u15 Z2416 15),Z7013,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3422,Z7736,Z3422,Z3422⟩⟩,⟨⟨Z882,Z5137,Z882,Z882⟩,⟨Z1735,(R Z6270 u104 104),Z1735,Z1735⟩,⟨(R u53 Z2731 53),Z7176,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R (R Z5238 u32 32) u87 87) u96 96),Z940,Z940⟩,⟨Z1793,Z6453,Z1793,Z1793⟩,⟨(R u53 Z2755 53),(R Z7223 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R Z5439 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2033,(R Z6762 u116 116),Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R Z7392 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z450,(R (R Z4372 u32 32) u96 96),Z450,Z450⟩,⟨Z1340,(R (R Z5624 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2234,Z6936,Z2234,Z2234⟩,⟨(R (R Z3205 u110 110) u128 128),Z7597,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z699 78),Z4576,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z5833,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7071,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3506,(R Z7782 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5290 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z6545 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),Z7254,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4150,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z6825 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7444,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4434 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1374,(R Z5659 u103 103),Z1374,Z1374⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6967 u110 110),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),(R Z7661 u104 104),(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4690,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1566,Z6034,Z1566,Z1566⟩,⟨(R Z2609 u116 116),(R Z7116 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3569,(R Z7820 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3794,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u103 103),(R Z6622 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2834 117),(R (R Z7279 u104 104) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4220 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z5582,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R (R Z6872 u104 104) u116 116),Z2166,Z2166⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7492,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4464 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),Z5703,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),(R Z6995 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3372,(R Z7701 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5089 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1689 65),Z6170,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z7146 u104 104),Z2679,Z2679⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1107,Z5389,Z1107,Z1107⟩,⟨(R (R Z1971 u104 104) u110 110),Z6724,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2916 57),(R Z7341 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4270 u103 103),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1313,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1313,Z1313⟩,⟨Z2207,Z6908,Z2207,Z2207⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z7529 u116 116),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4508,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,(R Z5752 u103 103),Z1469,Z1469⟩,⟨(R u15 Z2420 15),(R (R Z7023 u104 104) u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3467,Z7743,Z3467,Z3467⟩⟩,⟨⟨Z894,Z5183,Z894,Z894⟩,⟨Z1746,Z6318,Z1746,Z1746⟩,⟨(R u117 Z2737 117),(R Z7182 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u87 87),(R (R (R Z5243 u32 32) u87 87) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1815,(R Z6477 u110 110),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z7233,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,Z5452,Z1154,Z1154⟩,⟨(R Z2056 u48 48),(R Z6789 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2942 121),Z7401,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4406,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1348,(R (R Z5630 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2238,(R Z6942 u110 110),Z2238,Z2238⟩,⟨(R Z3209 u110 110),Z7615,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4604,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1531,Z5864,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7080 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7788,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z5312 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6557,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z7259 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),Z4174,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2141,(R Z6833 u104 104),Z2141,Z2141⟩,⟨(R u121 Z2978 121),Z7454,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4440 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,Z5670,Z1379,Z1379⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6973,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3321,(R Z7669 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z720 15),Z4703,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1570 15),Z6061,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2623,(R Z7126 u116 116),Z2623,Z2623⟩,⟨Z3577,(R Z7827 u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5352 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1933,Z6644,Z1933,Z1933⟩,⟨Z2865,(R Z7287 u110 110),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z345 4),(R Z4232 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1282,(R (R Z5588 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2182,Z6886,Z2182,Z2182⟩,⟨(R u121 Z3036 121),Z7503,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4470 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1422,(R Z5715 u103 103),Z1422,Z1422⟩,⟨Z2356,Z7001,Z2356,Z2356⟩,⟨Z3380,(R (R Z7719 u104 104) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z833,(R (R Z5117 u32 32) u96 96),Z833,Z833⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),(R Z7158 u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,Z5406,Z1117,Z1117⟩,⟨(R Z1975 u110 110),Z6736,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),Z7355,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R (R Z5608 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2216,(R Z6913 u110 110),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7555 u104 104) u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4514 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z5782,Z1473,Z1473⟩,⟨(R u112 Z2433 112),(R (R Z7032 u110 110) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3473,(R Z7754 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z901,(R Z5196 u87 87),Z901,Z901⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u117 Z2741 117),Z7191,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,(R Z5210 u87 87),Z913,Z913⟩,⟨Z1764,Z6402,Z1764,Z1764⟩,⟨(R u117 Z2747 117),(R Z7198 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R (R Z5431 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1986,(R Z6746 u116 116),Z1986,Z1986⟩,⟨(R u121 Z2930 121),(R Z7366 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4311,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,(R (R Z5615 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2222,Z6923,Z2222,Z2222⟩,⟨Z3158,(R Z7572 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z683 78),(R Z4540 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,Z5807,Z1495,Z1495⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z7043,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3491,(R Z7761 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R (R Z5264 u87 87) u103 103),Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z6526 u116 116),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),(R Z7242 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z228,(R Z4122 u87 87),Z228,Z228⟩,⟨Z1198,Z5486,Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z6803,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),Z7425,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1364,(R (R Z5642 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R Z2267 u48 48) u60 60),Z6952,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3257,Z7640,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z709 15),Z4628,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u78 Z1543 78),Z5970,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2581,Z7097,Z2581,Z2581⟩,⟨Z3543,(R Z7801 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5328,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z6585 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z7266 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4200 u87 87),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),(R Z5533 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6845,Z2157,Z2157⟩,⟨Z2999,Z7471,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4450 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨Z2319,(R Z6980 u116 116),Z2319,Z2319⟩,⟨Z3341,(R Z7678 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z725 15),Z4729,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6085 u110 110),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2658,Z7132,Z2658,Z2658⟩,⟨Z3586,(R (R Z7849 u110 110) u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z5365 u103 103),Z1088,Z1088⟩,⟨Z1942,(R (R Z6694 u110 110) u116 116),Z1942,Z1942⟩,⟨(R u64 Z2879 64),Z7299,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4250 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z5594 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2187 u110 110),Z6898,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3088 124),Z7513,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4482,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1435 124),(R Z5730 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2413,Z7009,Z2413,Z2413⟩,⟨Z3417,(R Z7730 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R Z5125 u32 32) u96 96),Z864,Z864⟩,⟨Z1720,Z6234,Z1720,Z1720⟩,⟨(R u53 Z2725 53),(R Z7167 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5235 u32 32) u87 87) u96 96),Z917,Z917⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z7212,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3879,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,(R (R Z5435 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2001,(R Z6758 u104 104),Z2001,Z2001⟩,⟨(R u121 Z2934 121),(R (R Z7386 u104 104) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5620 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2228,(R Z6928 u110 110),Z2228,Z2228⟩,⟨(R u64 Z3173 64),(R Z7582 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4566,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z7053,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,⟨Z3500,(R Z7776 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z5281 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6538,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R Z7251 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4139 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1208 u32 32),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),Z7436,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4430 u32 32) u96 96),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1370,(R (R Z5648 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6962,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R Z3261 u128 128),(R Z7650 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4678,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨Z2606,(R Z7112 u104 104),Z2606,Z2606⟩,⟨Z3563,(R (R Z7806 u104 104) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1907 117),Z6610,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z7274 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4206 u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1270 121),Z5562,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,(R Z6861 u116 116),Z2161,Z2161⟩,⟨(R u57 Z3013 57),Z7480,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4456 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1392,Z5698,Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z6989,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3355,(R Z7693 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z5069 u87 87),Z758,Z758⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6154 u110 110),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2667,(R Z7139 u104 104),Z2667,Z2667⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5380,Z1101,Z1101⟩,⟨Z1949,Z6719,Z1949,Z1949⟩,⟨(R (R Z2909 u104 104) u128 128),Z7334,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4263 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1308,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1308,Z1308⟩,⟨Z2194,Z6904,Z2194,Z2194⟩,⟨(R (R u124 Z3101 124) u128 128),Z7526,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4498,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1450,(R Z5745 u103 103),Z1450,Z1450⟩,⟨(R u15 Z2417 15),(R Z7016 u104 104),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3424,(R Z7737 u110 110),Z3424,Z3424⟩⟩,⟨⟨Z885,(R Z5144 u103 103),Z885,Z885⟩,⟨Z1736,(R Z6286 u116 116),Z1736,Z1736⟩,⟨(R u53 Z2732 53),Z7179,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z5239 u32 32) u87 87) u96 96),Z941,Z941⟩,⟨Z1799,Z6462,Z1799,Z1799⟩,⟨(R u53 Z2756 53),Z7224,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z5441 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2034,Z6784,Z2034,Z2034⟩,⟨(R u121 Z2939 121),(R (R Z7393 u110 110) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z456,Z4376,Z456,Z456⟩,⟨Z1341,(R (R Z5626 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2235,Z6937,Z2235,Z2235⟩,⟨(R Z3206 u128 128),(R Z7599 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4586,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1509,Z5834,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7072,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3527,(R (R Z7783 u104 104) u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z5291 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z6546 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),(R Z7255 u116 116),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z4158,Z264,Z264⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z6826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7449 u110 110),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4436 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,(R Z5661 u103 103),Z1375,Z1375⟩,⟨(R u112 Z2281 112),Z6968,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R Z7663 u110 110),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4692,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),Z6038,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2610 u116 116),Z7119,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3570,(R (R Z7821 u104 104) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3795,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z6630 u104 104),Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z7280 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4222 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),Z5583,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2176,(R Z6878 u110 110),Z2176,Z2176⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7493,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4465 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5704,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2347,Z6996,Z2347,Z2347⟩,⟨Z3373,(R Z7703 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z811,(R (R Z5102 u32 32) u96 96),Z811,Z811⟩,⟨(R u65 Z1692 65),Z6174,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,(R Z7150 u116 116),Z2689,Z2689⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5392,Z1113,Z1113⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6725 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2917 57),(R Z7349 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,Z4274,Z387,Z387⟩,⟨Z1314,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1314,Z1314⟩,⟨Z2210,Z6909,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7535 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4509,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,Z5757,Z1470,Z1470⟩,⟨(R u15 Z2421 15),(R (R Z7025 u104 104) u116 116),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3470,(R Z7744 u110 110),Z3470,Z3470⟩⟩,⟨⟨Z895,Z5189,Z895,Z895⟩,⟨Z1749,Z6322,Z1749,Z1749⟩,⟨(R u117 Z2738 117),(R Z7184 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5245 u32 32) u87 87) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1816 u103 103),(R Z6478 u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2760 53),(R Z7234 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3888,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,Z5453,Z1155,Z1155⟩,⟨Z2083,(R Z6791 u116 116),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7407 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4408,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,(R (R Z5631 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2239,(R Z6944 u116 116),Z2239,Z2239⟩,⟨Z3211,(R (R Z7621 u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4606,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u78 Z1532 78),Z5868,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7085,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,(R Z7791 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z5315,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6561 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u53 Z2807 53),Z7260,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,Z4175,Z277,Z277⟩,⟨(R Z1234 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2147,Z6836,Z2147,Z2147⟩,⟨(R u121 Z2979 121),(R Z7455 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z546,(R (R Z4445 u32 32) u96 96),Z546,Z546⟩,⟨Z1381,Z5671,Z1381,Z1381⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,⟨Z3325,(R Z7673 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z721 15),Z4704,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1571,Z6062,Z1571,Z1571⟩,⟨Z2633,Z7128,Z2633,Z2633⟩,⟨Z3579,(R (R Z7833 u104 104) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5357,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z6662 u104 104),Z1935,Z1935⟩,⟨Z2866,(R (R Z7288 u110 110) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z346 4),(R Z4236 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R (R Z5589 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2183 u110 110),Z6889,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3037 121),Z7504,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4472 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,(R Z5721 u103 103),Z1423,Z1423⟩,⟨Z2365,Z7002,Z2365,Z2365⟩,⟨Z3384,(R Z7720 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5118 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z6210 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R (R Z7159 u104 104) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5407,Z1118,Z1118⟩,⟨(R (R Z1976 u104 104) u110 110),Z6738,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2926 57),(R Z7356 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4294,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,(R (R Z5609 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2217,Z6914,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7561 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4522 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,Z5785,Z1476,Z1476⟩,⟨Z2439,Z7037,Z2439,Z2439⟩,⟨Z3475,(R (R Z7755 u104 104) u110 110),Z3475,Z3475⟩⟩,⟨⟨Z903,(R Z5200 u87 87),Z903,Z903⟩,⟨Z1760,Z6361,Z1760,Z1760⟩,⟨(R u117 Z2742 117),Z7192,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25659 ok25659)
