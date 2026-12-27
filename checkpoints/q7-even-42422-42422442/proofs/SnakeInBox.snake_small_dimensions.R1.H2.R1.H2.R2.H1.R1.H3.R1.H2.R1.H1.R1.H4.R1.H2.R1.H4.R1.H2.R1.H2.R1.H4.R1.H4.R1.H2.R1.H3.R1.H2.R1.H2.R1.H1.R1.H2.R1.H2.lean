import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s14717 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1098994316951322636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 59926672416805) (lf 2023641) (lf 3375401)) (node (node (lf 81000834017446539126980612) (lf 8707745983091911983112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16443154581) (lf 1040479) (lf 112163272884252)) (node (node (lf 46731190509587) (lf 9002758795676143108132) (lf 46731190509587) (lf 46731190509587)) (lf 1613893) (lf 16846266603) (lf 86869740339228)) (node (lf 8191210140627843072142) (lf 131405666967755) (lf 17114783975) (lf 116559910174766))) (node (node (node (lf 11074084997) (lf 1062965522482430002) (lf 11074084997) (lf 11074084997)) (lf 61026184060971) (lf 15101272277) (lf 3490121)) (node (node (lf 113809185431691) (lf 6493992581253686394892) (lf 113809185431691) (lf 113809185431691)) (lf 16711606425) (lf 1925349) (lf 16643981379)) (node (node (lf 3691241495) (lf 8560145025396877279270) (lf 3691241495) (lf 3691241495)) (lf 13490512007) (lf 7449960527) (lf 1015836)) (node (lf 1351717) (lf 5436465225) (lf 16846315707) (lf 113261912113206))) (node (node (node (lf 7305658333200028598407) (lf 8559928836122088685576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715651726) (lf 1007691) (lf 3359063)) (node (node (lf 26939175854093) (lf 8707800029585975410702) (lf 26939175854093) (lf 26939175854093)) (lf 16845856939) (lf 15638241477) (lf 98965710602256)) (node (node (lf 84122774184073) (lf 8707800059272789360708) (lf 84122774184073) (lf 84122774184073)) (lf 8560262142083443769540) (lf 909361) (lf 113260301500446)) (node (lf 26940786663461) (lf 123709085573265) (lf 1024121) (lf 116561655005256))) (node (node (node (lf 7379454313395251101828) (lf 7010510420318724866056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 133603213615283) (lf 2056347) (lf 3449251)) (node (node (lf 97317584773263) (lf 1044925284241702948) (lf 97317584773263) (lf 97317584773263)) (lf 105015911309471) (lf 8121032777) (lf 95667712540696)) (node (lf 1279038238836817932) (lf 100344827939109294114947084) (lf 136905641320661) (lf 95669054717996)) (node (lf 128104984289417) (lf 102762974726246480931749908) (lf 3473689) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 1062965520469164052) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 1728663) (lf 3457327)) (node (node (lf 95117487743109) (lf 9002947931467330224136) (lf 95117487743109) (lf 95117487743109)) (lf 30239992635415) (lf 2089183) (lf 12215148598)) (node (node (lf 46731190509573) (lf 8560081973902582349860) (lf 46731190509573) (lf 46731190509573)) (lf 125908377215173) (lf 16040943787) (lf 11677319196)) (node (lf 123705863954577) (lf 131405666967695) (lf 8121131113) (lf 139649654702126))) (node (node (node (lf 13221601413) (lf 1099008065611399276) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 15101272265) (lf 3457357)) (node (node (lf 113811198713999) (lf 6494019602851450667020) (lf 113811198713999) (lf 113811198713999)) (lf 16711491737) (lf 1990887) (lf 1015875)) (node (node (lf 12282175639) (lf 8707908129171172032550) (lf 12282175639) (lf 12282175639)) (lf 99135164195684672269221896) (lf 140203773485263) (lf 113258019799068)) (node (lf 8412526040113757855906) (lf 53331750395977) (lf 115457101795695841518534718) (lf 12214829110))) (node (node (node (lf 40133852274697) (lf 747685508200841224) (lf 40133852274697) (lf 40133852274697)) (lf 3288719401) (lf 1827037) (lf 3391835)) (node (node (lf 44533509398543) (lf 1098966279941685268) (lf 44533509398543) (lf 44533509398543)) (lf 1523884) (lf 15906676901) (lf 112159850332176)) (node (lf 10268876937) (lf 1663051) (lf 860241) (lf 10604216350)) (node (lf 57727649128487) (lf 1008921229322191048) (lf 3293443) (lf 139651399532616))) (node (node (node (lf 9597722763) (lf 7010528434717234380808) (lf 9597722763) (lf 9597722763)) (lf 64324987412517) (lf 6241820749) (lf 3441021)) (node (node (lf 114909770817673) (lf 801732003874881574) (lf 114909770817673) (lf 114909770817673)) (lf 140200551866527) (lf 136904835915945) (lf 109961363914776)) (node (lf 1279072873654419468) (lf 130306155323589) (lf 136905641074869) (lf 112161729380396)) (node (lf 90068884532266470469812234) (lf 8117540287063797563540) (lf 3391773) (lf 136354475212896)))) (node (node (node (node (lf 1204363) (lf 122607493185586) (lf 1204363) (lf 1204363)) (lf 11611185293) (lf 9076798002143725928598) (lf 3391803)) (node (node (lf 918828891447050372) (lf 6493893502061884063756) (lf 918828891447050372) (lf 918828891447050372)) (lf 12819292311) (lf 123709622460577) (lf 13691805772)) (node (node (lf 117110136283269) (lf 6494019617145101828134) (lf 117110136283269) (lf 117110136283269)) (lf 7822338331541218279556) (lf 8389500973) (lf 1116992771199516700)) (node (lf 123156108132496) (lf 8781650092566125297862) (lf 16712114393) (lf 116560312827956))) (node (node (node (lf 7231862348606289805445) (lf 6124949611188743929864) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 105015240155279) (lf 14564270233) (lf 3440975)) (node (node (lf 113811198828687) (lf 8707655913298387664908) (lf 113811198828687) (lf 113811198828687)) (lf 136351657033880) (lf 1990851) (lf 954875284275494988)) (node (node (lf 6715326495144419672198) (lf 8707800044979138199594) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 114912455614661) (lf 140203773255855) (lf 94568603549726)) (node (lf 30239724216359) (lf 5436448785) (lf 1148555360443547838) (lf 113262180548666))) (node (node (node (lf 110510650499207) (lf 1098966279136378888) (lf 110510650499207) (lf 110510650499207)) (lf 3288670225) (lf 1810587) (lf 3375457)) (node (node (lf 44533509398537) (lf 8560036929110215540756) (lf 44533509398537) (lf 44533509398537)) (lf 34638576148527) (lf 7449944167) (lf 136349106503696)) (node (lf 2080612379) (lf 13893197963) (lf 7852679219) (lf 98967321215016)) (node (lf 57727112224777) (lf 1728707) (lf 3375377) (lf 136353133035596))) (node (node (node (lf 13624270987) (lf 7674638242969750470664) (lf 13624270987) (lf 13624270987)) (lf 1482931) (lf 6241755165) (lf 3506559)) (node (node (lf 7674638256168252850316) (lf 1062957274937262148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 860289795624386718) (lf 1117020816129425576) (lf 123155503644696)) (node (lf 10551960982613777399822) (lf 8117504253868195217548) (lf 2023543) (lf 136350985551916)) (node (lf 1417261) (lf 729111) (lf 3522845) (lf 139654620758136)))) (node (node (node (node (lf 1089541) (lf 1044957720103157796) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 6510288921) (lf 3375433)) (node (node (lf 43432789811215) (lf 6493920523659648335884) (lf 43432789811215) (lf 43432789811215)) (lf 12282405017) (lf 1013431976714698912) (lf 15033720928)) (node (node (lf 954862087250813060) (lf 8560081975002093977638) (lf 954862087250813060) (lf 954862087250813060)) (lf 6912811079) (lf 130307833233612) (lf 13825064988)) (node (lf 1351843) (lf 1712209) (lf 8523833403) (lf 139650057355316))) (node (node (node (lf 11208351879) (lf 720654014831771656) (lf 11208351879) (lf 11208351879)) (lf 131404458746023) (lf 761883) (lf 3391829)) (node (node (lf 7600842271574581174406) (lf 792721504877281294) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12819325107) (lf 7315693637) (lf 86871082516496)) (node (node (lf 1261056275853262868) (lf 8560226095687728234544) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 114912455598217) (lf 7449976937) (lf 102265185058846)) (node (lf 8486285992611741450374) (lf 114912858317001) (lf 1040509) (lf 12483264570))) (node (node (node (lf 110511187370117) (lf 8560027915313891016712) (lf 110511187370117) (lf 110511187370117)) (lf 97318457376912) (lf 2056403) (lf 3309923)) (node (node (lf 10035389090457605734408) (lf 8560226080294565445652) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 69823216705567) (lf 16040911015) (lf 1116976278524887064)) (node (lf 10671579275) (lf 59928551661581) (lf 66528306159701) (lf 123156577386536)) (node (lf 11879653541) (lf 64327135043605) (lf 3522833) (lf 123159127523406))) (node (node (node (lf 24740957921293) (lf 7674647250169005228040) (lf 24740957921293) (lf 24740957921293)) (lf 1482917) (lf 14832804045) (lf 13087473688)) (node (node (lf 10403094675) (lf 6494001601647080685604) (lf 10403094675) (lf 10403094675)) (lf 565315) (lf 1925227) (lf 10603446300)) (node (lf 105014166282383) (lf 100948774286038799349235726) (lf 17114800375) (lf 100067235512366)) (node (lf 24741897609229) (lf 974871) (lf 3473695) (lf 1044957718224109576))))) (node (node (node (node (node (lf 1106053) (lf 116009215361044) (lf 1106053) (lf 1106053)) (lf 59926672416781) (lf 1777815) (lf 3506473)) (node (node (lf 81000834017453136196747268) (lf 8560226073697495678984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 134702322458773) (lf 778271) (lf 10940039198)) (node (node (lf 29139004497941) (lf 6494019616045590200356) (lf 29139004497941) (lf 29139004497941)) (lf 46734412161093) (lf 15906726091) (lf 11274616860)) (node (lf 8191210140077751713934) (lf 114912858300559) (lf 17114783927) (lf 123156980039726))) (node (node (node (lf 13221568645) (lf 1062965523690389572) (lf 13221568645) (lf 13221568645)) (lf 34637904994343) (lf 14564368585) (lf 3539273)) (node (node (lf 113809185431687) (lf 8707601870102859120652) (lf 113809185431687) (lf 113809185431687)) (lf 12148088985) (lf 1990885) (lf 16644595832)) (node (node (lf 10268893331) (lf 8560172046994641551398) (lf 10268893331) (lf 10268893331)) (lf 13893165191) (lf 8523735119) (lf 17046683676)) (node (lf 29139809902597) (lf 44535523123217) (lf 16846250171) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 6124985639985762959368) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 614427) (lf 3424599)) (node (node (lf 44531361898509) (lf 792721505279934484) (lf 44531361898509) (lf 44531361898509)) (lf 9224227823600260169882) (lf 15638241445) (lf 100065222246416)) (node (node (lf 10805780631) (lf 9003056057440805912656) (lf 10805780631) (lf 10805780631)) (lf 7969930299079227113608) (lf 893033) (lf 116558836432926)) (node (lf 22542605918217) (lf 123709085556937) (lf 1024097) (lf 123158724870216))) (node (node (node (lf 7379454317793767399558) (lf 7674593206973476683784) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8929061901273753084066) (lf 9224371956932425629850) (lf 3187075)) (node (node (lf 114909770817679) (lf 1062939682751217700) (lf 114909770817679) (lf 114909770817679)) (lf 140200551866551) (lf 8121032745) (lf 98966247473176)) (node (lf 10478164980977407000588) (lf 100344827939109294114897932) (lf 136905641320629) (lf 98967589650476)) (node (lf 15637749897) (lf 134705007206597) (lf 3490073) (lf 136353669906516)))) (node (node (node (node (lf 1138823) (lf 116009483894820) (lf 1138823) (lf 1138823)) (lf 11879686309) (lf 2023623) (lf 3522863)) (node (node (lf 112711552835717) (lf 8707908112678497615880) (lf 112711552835717) (lf 112711552835717)) (lf 65424633258023) (lf 1826975) (lf 13087719478)) (node (node (lf 46732801187861) (lf 8707655926492527198244) (lf 46732801187861) (lf 46732801187861)) (lf 117111478853765) (lf 15772246187) (lf 12080021532)) (node (lf 123705863905425) (lf 131405532717255) (lf 16712130805) (lf 109963242962996))) (node (node (node (lf 11074183301) (lf 5239505895649074839560) (lf 11074183301) (lf 11074183301)) (lf 97318524510375) (lf 16711950553) (lf 3539277)) (node (node (lf 96217938911371) (lf 8707628891700623392780) (lf 96217938911371) (lf 96217938911371)) (lf 100067639099544) (lf 1892547) (lf 1597564)) (node (node (lf 10671546515) (lf 6567833617236861780010) (lf 10671546515) (lf 10671546515)) (lf 99135754527523827993837576) (lf 140203773485231) (lf 116556554731548)) (node (lf 8412490009117514285188) (lf 5436448841) (lf 140204578889919) (lf 139650191573046))) (node (node (node (lf 40134926016521) (lf 792721504474628104) (lf 40134926016521) (lf 40134926016521)) (lf 3288719377) (lf 1810643) (lf 3473755)) (node (node (lf 26939175837705) (lf 6125057704176870785044) (lf 26939175837705) (lf 26939175837705)) (lf 12483723436) (lf 16443547845) (lf 113259361976336)) (node (lf 10805780617) (lf 5302231115) (lf 860209) (lf 139648580960286)) (node (lf 57727112241161) (lf 941365585509941392) (lf 3547567) (lf 113263388508236))) (node (node (node (lf 10403029131) (lf 7674611221371986198536) (lf 10403029131) (lf 10403029131)) (lf 64324987412501) (lf 8389369941) (lf 3539325)) (node (node (lf 114910844690577) (lf 936839992696242214) (lf 114910844690577) (lf 114910844690577)) (lf 140200551833775) (lf 136904835899593) (lf 112160387203096)) (node (lf 1302559) (lf 130306960662733) (lf 134705544077493) (lf 113261241024556)) (node (lf 96218878664843) (lf 9003002018649834406036) (lf 3440925) (lf 15033401440)))) (node (node (node (node (lf 1597579) (lf 116011631378500) (lf 1597579) (lf 1597579)) (lf 15906218149) (lf 5973385289) (lf 3506491)) (node (node (lf 918828891648401540) (lf 7674485122781442850828) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282290327) (lf 1013431976714764496) (lf 13826023502)) (node (node (lf 810731505810817156) (lf 8560054953404329705510) (lf 810731505810817156) (lf 810731505810817156)) (lf 8412634141899923931268) (lf 7315497005) (lf 12482723868)) (node (lf 123156108083344) (lf 8191291231262545068174) (lf 16712016089) (lf 123157382692916))) (node (node (node (lf 2617368583) (lf 6493884492663606050824) (lf 2617368583) (lf 2617368583)) (lf 131404458762415) (lf 16711884953) (lf 3457359)) (node (node (lf 6420178585566483398790) (lf 8781442889593360089100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1531963) (lf 1597603) (lf 112163273277516)) (node (node (lf 1253401) (lf 8707718983484380266544) (lf 1253401) (lf 1253401)) (lf 128106595147973) (lf 1076488969238724782) (lf 95668115193886)) (node (lf 88859811120685952352403462) (lf 6510223433) (lf 1148555359906676926) (lf 116560715481146))) (node (node (node (lf 110511187370119) (lf 6125057697579801018376) (lf 110511187370119) (lf 110511187370119)) (lf 97318524526737) (lf 1827019) (lf 3440993)) (node (node (lf 10035389073414974177288) (lf 9002758786880050085908) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 34638576148511) (lf 16040927463) (lf 9664692240)) (node (lf 3959660571) (lf 8634004080183119200394) (lf 16443662515) (lf 102265856147496)) (node (lf 57727649128457) (lf 1990867) (lf 3408145) (lf 13691224140))) (node (node (node (lf 13624500363) (lf 8560081958509419560968) (lf 13624500363) (lf 13624500363)) (lf 12148170917) (lf 8389369885) (lf 3539327)) (node (node (lf 7674638256168252850312) (lf 1062963872007028816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1144019321196232862) (lf 1049465172316979368) (lf 136349643374616)) (node (lf 10551960982613777367054) (lf 8707854109071898132620) (lf 8121147447) (lf 11543740460)) (node (lf 26941055131685) (lf 680007) (lf 3359007) (lf 17046683772)))) (node (node (node (node (lf 1409392645) (lf 1044957720908464176) (lf 1409392645) (lf 1409392645)) (lf 26941189349415) (lf 8120901705) (lf 3408201)) (node (node (lf 43433863553039) (lf 8781316788803793485836) (lf 43433863553039) (lf 43433863553039)) (lf 16711606453) (lf 1013431976446263456) (lf 15033983072)) (node (node (lf 1237015) (lf 8707655927592038826022) (lf 1237015) (lf 1237015)) (lf 4899528711) (lf 130307833036972) (lf 14227767324)) (node (lf 1368227) (lf 44535523156041) (lf 17114816755) (lf 102266795671606))) (node (node (node (lf 13355835527) (lf 6124958618387998687240) (lf 13355835527) (lf 13355835527)) (lf 131403384938639) (lf 778315) (lf 3424597)) (node (node (lf 7600842271574514024582) (lf 6494001589552452780046) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12819325099) (lf 7852564549) (lf 92368640737296)) (node (node (lf 10330573011789929414664) (lf 8707800048277673082928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 128107668906181) (lf 909421) (lf 9150422816960100646942)) (node (lf 8486322021408760414342) (lf 123709085573325) (lf 8523849825) (lf 139650460008506))) (node (node (node (lf 110511187435657) (lf 6272640657369000624136) (lf 110511187435657) (lf 110511187435657)) (lf 97318323159184) (lf 1728667) (lf 3375473)) (node (node (lf 79724190736521) (lf 8707800032884510294036) (lf 79724190736521) (lf 79724190736521)) (lf 34638307647519) (lf 16577781927) (lf 86871619387416)) (node (lf 12550660251) (lf 100344827939109294114947140) (lf 68727597867093) (lf 136350717116456)) (node (lf 11342749833) (lf 102762974726248130400632900) (lf 3375385) (lf 136353267253326))) (node (node (node (lf 42333143965709) (lf 8560090965708674318344) (lf 42333143965709) (lf 42333143965709)) (lf 1482901) (lf 123160135106764) (lf 918841536568459288)) (node (node (lf 12013707411) (lf 6567788577942053109796) (lf 12013707411) (lf 12013707411)) (lf 1614019) (lf 7449976939) (lf 900806791724777500)) (node (lf 8191075032088930599054) (lf 100949364644900102929465358) (lf 16712130791) (lf 109962840309806)) (node (lf 59926403964965) (lf 103367511432038938879508502) (lf 3490079) (lf 950340894631034892))))) (node (node (node (node (node (lf 1138821) (lf 122606285127700) (lf 1138821) (lf 1138821)) (lf 59926403915789) (lf 1728711) (lf 3162411)) (node (node (lf 95117487743115) (lf 8707800026287440527368) (lf 95117487743115) (lf 95117487743115)) (lf 1499191) (lf 1843423) (lf 13087522846)) (node (node (lf 46731190542357) (lf 8707628904894762926116) (lf 46731190542357) (lf 46731190542357)) (lf 97926681115943859833552900) (lf 16846282987) (lf 11543085084)) (node (lf 88521357598865) (lf 131405666967751) (lf 16577781943) (lf 136351119769646))) (node (node (node (lf 10000375941) (lf 1098994320709419076) (lf 10000375941) (lf 10000375941)) (lf 34637770743847) (lf 16711885013) (lf 3375437)) (node (node (lf 96217938927759) (lf 6494001588452941152268) (lf 96217938927759) (lf 96217938927759)) (lf 16711590057) (lf 1876163) (lf 1015843)) (node (node (lf 10671562903) (lf 8560226090190170095654) (lf 10671562903) (lf 10671562903)) (lf 8486430125394151096454) (lf 8523735087) (lf 109959484866588)) (node (lf 125906229436549) (lf 6510223439) (lf 8389566573) (lf 123157516910646))) (node (node (node (lf 40133315338247) (lf 7674512142180183867400) (lf 40133315338247) (lf 40133315338247)) (lf 3288719405) (lf 1007643) (lf 3473751)) (node (node (lf 26939175854089) (lf 936836693356052500) (lf 26939175854089) (lf 26939175854089)) (lf 12550840493) (lf 16443613413) (lf 102264245534736)) (node (lf 10268893321) (lf 8560262138234951729288) (lf 7315726385) (lf 123155906297886)) (node (lf 57727112241189) (lf 123709085556881) (lf 991329) (lf 136352864600136))) (node (node (node (lf 7379454317793767399556) (lf 8560036922513145774088) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8929043885775664726162) (lf 1810525) (lf 3391869)) (node (node (lf 114908697043081) (lf 1098968479770247204) (lf 114908697043081) (lf 114908697043081)) (lf 105015911243935) (lf 7047028777) (lf 100065759117336)) (node (lf 1279072873654468628) (lf 130306155323595) (lf 136905641205973) (lf 100067101294636)) (node (lf 8560081976655523119240) (lf 134704470204565) (lf 3522841) (lf 14228095060)))) (node (node (node (node (lf 1204359) (lf 122606553661476) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 1630359) (lf 3522869)) (node (node (lf 918813498284261508) (lf 8781713103371979554824) (lf 918813498284261508) (lf 918813498284261508)) (lf 11437512784544503480342) (lf 12986944728738600517712) (lf 13087752250)) (node (node (lf 117110136283283) (lf 8560226089090658467876) (lf 117110136283283) (lf 117110136283283)) (lf 125908377247941) (lf 7315742797) (lf 1116991671687872540)) (node (lf 88521290481808) (lf 131405532717199) (lf 16712130793) (lf 112162266251316))) (node (node (node (lf 13221666949) (lf 5460866824533992112136) (lf 13221666949) (lf 13221666949)) (lf 97318524510351) (lf 15101272217) (lf 3359055)) (node (node (lf 96217938911367) (lf 7674638245168773726220) (lf 96217938911367) (lf 96217938911367)) (lf 136351657132200) (lf 1990891) (lf 17047249022)) (node (node (lf 10671546503) (lf 7010555475006696325162) (lf 10671546503) (lf 10671546503)) (lf 99135754527527676485877768) (lf 140203773452495) (lf 136347764326428)) (node (lf 8412526037914533249156) (lf 44535388905489) (lf 140204310388927) (lf 109963645616186))) (node (node (node (lf 40134926082057) (lf 801728703729385480) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 1810635) (lf 3539291)) (node (node (lf 44531361882121) (lf 6494001592850987663380) (lf 44531361882121) (lf 44531361882121)) (lf 1474732) (lf 16443547813) (lf 116557896908816)) (node (lf 14563942553) (lf 5167996939) (lf 663601) (lf 94569274638376)) (node (lf 26940786647049) (lf 696403) (lf 3178765) (lf 116561923440716))) (node (node (node (lf 13624254603) (lf 8560054936911655288840) (lf 13624254603) (lf 13624254603)) (lf 64324987297813) (lf 6241820701) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 1098969579281874982) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 140200551833759) (lf 136904835899561) (lf 113259898847256)) (node (lf 10551960965571011592206) (lf 130306960629957) (lf 1117027414004498612) (lf 116559775957036)) (node (lf 102815948431499) (lf 9002984002601856041108) (lf 3473693) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 134154579869812) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 8120901717) (lf 3547567)) (node (node (lf 1171471) (lf 720657313635139596) (lf 1171471) (lf 1171471)) (lf 16577388711) (lf 8302034753247350751392) (lf 14228414548)) (node (node (lf 954862087250813074) (lf 7231916401692590342182) (lf 954862087250813074) (lf 954862087250813074)) (lf 8412670172895966150788) (lf 130307900154029) (lf 13422362652)) (node (lf 319523) (lf 8781650092566125297806) (lf 1121531563521933528) (lf 136351522422836))) (node (node (node (lf 10134560903) (lf 7674476113383164837896) (lf 10134560903) (lf 10134560903)) (lf 131403519221903) (lf 761931) (lf 3539279)) (node (node (lf 7600842263877932630150) (lf 8560172032700990390284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11585104751532957909018) (lf 8929278100447367282850) (lf 83572547584016)) (node (node (lf 1261021641035644936) (lf 8707746005082144538672) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 128107132035271) (lf 1144045712696787118) (lf 98966650126366)) (node (lf 6715398561535624495238) (lf 5436416017) (lf 1148553160883421374) (lf 123157785346106))) (node (node (node (lf 84122371432581) (lf 6493992579054663139336) (lf 84122371432581) (lf 84122371432581)) (lf 97318457409704) (lf 2056415) (lf 3514795)) (node (node (lf 10035389090457605750796) (lf 7674638249566820237332) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 69823216705591) (lf 15638257831) (lf 139647641436176)) (node (lf 3959676955) (lf 1679437) (lf 9224480056519836713138) (lf 113260972589096)) (node (lf 10920940892388331929608) (lf 1728659) (lf 3440913) (lf 139651667968076))) (node (node (node (lf 7453250302387237781643) (lf 8707655911099364409352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12148170901) (lf 15101305045) (lf 13087408144)) (node (node (lf 7674638256168252833928) (lf 1062977066146562152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1144019320927797406) (lf 1117020816129196200) (lf 10201563160)) (node (lf 86441664369572064459407374) (lf 8707854107422429315212) (lf 8523800631) (lf 139649520484396)) (node (lf 26941055131661) (lf 974919) (lf 3408159) (lf 1004392885984198664)))) (node (node (node (node (lf 4630618117) (lf 1062946276331118640) (lf 4630618117) (lf 4630618117)) (lf 34637904994347) (lf 5973286937) (lf 3424585)) (node (node (lf 43433863667727) (lf 792721504743063564) (lf 43433863667727) (lf 43433863667727)) (lf 12282306713) (lf 106994141370981130044981282) (lf 16643981347)) (node (node (lf 2080579607) (lf 8560090982201348735014) (lf 2080579607) (lf 2080579607)) (lf 13893181639) (lf 130307430383788) (lf 15033171996)) (node (lf 1400995) (lf 5436465229) (lf 17114816747) (lf 109963377180726))) (node (node (node (lf 11208417415) (lf 6493893499862860808200) (lf 11208417415) (lf 11208417415)) (lf 131404458745999) (lf 680011) (lf 3473749)) (node (node (lf 1187857) (lf 8560036925811680657422) (lf 1187857) (lf 1187857)) (lf 12819325083) (lf 15906709733) (lf 94567664025616)) (node (node (lf 1261056275853262856) (lf 9002947953457562779696) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 128107668971721) (lf 7449976881) (lf 109961766567966)) (node (lf 8486322024707295297670) (lf 123709085573321) (lf 1040505) (lf 112163608428616))) (node (node (node (lf 6198790635083801870468) (lf 6494001586253917896712) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466419) (lf 2056395) (lf 3457393)) (node (node (lf 97316511015049) (lf 747687708834709540) (lf 97316511015049) (lf 97316511015049)) (lf 69823216672799) (lf 15503777959) (lf 92369177608216)) (node (lf 12550627475) (lf 100344237589254090412032012) (lf 66528306045013) (lf 11275305000)) (node (lf 15637749925) (lf 102762089264516544363790356) (lf 3408153) (lf 13825441870))) (node (node (node (lf 42334217707533) (lf 7674728314962298044424) (lf 42334217707533) (lf 42334217707533)) (lf 2007221) (lf 794719) (lf 1335324)) (node (node (lf 7748434236364146507923) (lf 7674593222366639472676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630403) (lf 7315742763) (lf 927828389891653660)) (node (lf 8191210140627843104918) (lf 100949364644900102929432590) (lf 16712130743) (lf 112161863598126)) (node (lf 59926403964941) (lf 1777875) (lf 3522847) (lf 87970326142988))))) (node (node (node (node (node (lf 1204357) (lf 950367283447365652) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 2023635) (lf 3309867)) (node (node (lf 112711552835723) (lf 8781587002582412951560) (lf 112711552835723) (lf 112711552835723)) (lf 34638307680295) (lf 1827023) (lf 13087637548)) (node (node (lf 46732801155093) (lf 7674638258362913259556) (lf 46732801155093) (lf 46732801155093)) (lf 117111747322053) (lf 16040943819) (lf 918828887084204060)) (node (lf 123705863954585) (lf 114912858267791) (lf 2039929) (lf 11677958190))) (node (node (node (lf 11074117765) (lf 1062965524495695952) (lf 11074117765) (lf 11074117765)) (lf 25841409253391) (lf 14564368537) (lf 3391821)) (node (node (lf 113810124972175) (lf 8560036924712169029644) (lf 113810124972175) (lf 113810124972175)) (lf 16711590041) (lf 1925351) (lf 1335420)) (node (node (lf 10268893319) (lf 8707800042780114944038) (lf 10268893319) (lf 10268893319)) (lf 99135754527527676485877828) (lf 7449731119) (lf 112158508154908)) (node (lf 6641602578041397330052) (lf 5436465169) (lf 14020088513050675347548) (lf 136351656640566))) (node (node (node (lf 22541666230281) (lf 738678308946083848) (lf 22541666230281) (lf 22541666230281)) (lf 26941189333009) (lf 104576584825608356753915930) (lf 3359067)) (node (node (lf 44531361898505) (lf 1062937482922655764) (lf 44531361898505) (lf 44531361898505)) (lf 1523892) (lf 15906676933) (lf 109960827043856)) (node (lf 10805780629) (lf 8560262142083443769480) (lf 892977) (lf 136350046027806)) (node (lf 26940786663433) (lf 123709085524113) (lf 3187075) (lf 13422788680))) (node (node (node (lf 2885787659) (lf 6494019600652427411464) (lf 2885787659) (lf 2885787659)) (lf 29140480991253) (lf 6510321693) (lf 3416479)) (node (node (lf 114909770817677) (lf 792724804620124198) (lf 114909770817677) (lf 114909770817677)) (lf 140200551866543) (lf 136904835915977) (lf 102264782405656)) (node (lf 1279072873654468620) (lf 130305886871749) (lf 136905641205941) (lf 109962706092076)) (node (lf 90068884478223274941366282) (lf 9003002018649834406084) (lf 3375389) (lf 139652204838996)))) (node (node (node (node (lf 1597575) (lf 116010423418930) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 2023575) (lf 3359031)) (node (node (lf 918828891648401546) (lf 720654015100207116) (lf 918828891648401546) (lf 918828891648401546)) (lf 12819292327) (lf 123709890896033) (lf 13423370312)) (node (node (lf 117110136316053) (lf 8707800041680603316260) (lf 117110136316053) (lf 117110136316053)) (lf 8412670172896167502018) (lf 8389501005) (lf 12214255644)) (node (lf 123156108132504) (lf 131405532684431) (lf 16712114409) (lf 113261777895476))) (node (node (node (lf 13221798021) (lf 720652915320127496) (lf 13221798021) (lf 13221798021)) (lf 131403519221931) (lf 16711885001) (lf 3408207)) (node (node (lf 113810124955783) (lf 8560081960708442816524) (lf 113810124955783) (lf 113810124955783)) (lf 136351657132184) (lf 1925315) (lf 954875282128011340)) (node (node (lf 12282224791) (lf 8707655929791062081578) (lf 12282224791) (lf 12282224791)) (lf 99135754527527676485861384) (lf 140203773452463) (lf 92369580261406)) (node (lf 8412526040113556504708) (lf 6510223437) (lf 1148555360443678942) (lf 112162668904506))) (node (node (node (lf 84122371432583) (lf 1044923083607834632) (lf 84122371432583) (lf 84122371432583)) (lf 3288702993) (lf 2056413) (lf 3318163)) (node (node (lf 44533509398541) (lf 6567788569145960087572) (lf 44533509398541) (lf 44533509398541)) (lf 1564735) (lf 15369543845) (lf 123154966773776)) (node (lf 7969714099905612644488) (lf 13893214411) (lf 13577299093589848621104) (lf 95668786282536)) (node (lf 57727649128485) (lf 1745107) (lf 3293453) (lf 123158993305676))) (node (node (node (lf 11476787339) (lf 7010555456314998652936) (lf 11476787339) (lf 11476787339)) (lf 1387172460461588500) (lf 8389369933) (lf 3473791)) (node (node (lf 7674638247921714299016) (lf 1044931881311469616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 140200551768223) (lf 136904835670185) (lf 116558433779736)) (node (lf 10551960982613777399830) (lf 8707854109071898132676) (lf 1103514964915290292) (lf 123156845821996)) (node (lf 8633859947400709554314) (lf 729159) (lf 3490077) (lf 16644014200)))) (node (node (node (node (lf 7158066364012550996100) (lf 1004399484933111844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707655931444491223180) (lf 5973385241) (lf 3178821)) (node (node (lf 25840603766799) (lf 6124985642184786214924) (lf 25840603766799) (lf 25840603766799)) (lf 9076653868811560468630) (lf 1013431976714764448) (lf 14228676692)) (node (node (lf 954862087049461892) (lf 7674638259462424887334) (lf 954862087049461892) (lf 954862087049461892)) (lf 5302198343) (lf 130307497500845) (lf 13690830876)) (node (lf 352291) (lf 8781650092016033906830) (lf 8389615675) (lf 12080611380))) (node (node (node (lf 11208302727) (lf 8559919828922833928200) (lf 11208302727) (lf 11208302727)) (lf 131403384971407) (lf 1007709) (lf 3375445)) (node (node (lf 7600842271574581174410) (lf 8781532961585907662860) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11585104751532957843482) (lf 1876069) (lf 9663905808)) (node (node (lf 10330573011789929414664) (lf 8781532981377116962864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 128107132035269) (lf 1144045712428351662) (lf 100066161770526)) (node (lf 8486322024707362447522) (lf 6510223377) (lf 9408965512754617893054) (lf 136351925076026))) (node (node (node (lf 110510650499205) (lf 7674584199774221926408) (lf 110510650499205) (lf 110510650499205)) (lf 97318457409680) (lf 1728715) (lf 3162467)) (node (node (lf 10035389090457605750792) (lf 8560081965106489327636) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 34638576082975) (lf 16040911047) (lf 10200776728)) (node (lf 10671579283) (lf 44535388921925) (lf 2007157) (lf 116559507521576)) (node (lf 11342766245) (lf 1744981) (lf 3457297) (lf 116562057658446))) (node (node (node (lf 15944059559947) (lf 8781442887394336833544) (lf 15944059559947) (lf 15944059559947)) (lf 16443154611) (lf 15101305037) (lf 10939990040)) (node (node (lf 10134659219) (lf 1099008062188847212) (lf 10134659219) (lf 10134659219)) (lf 9371806279240076607646) (lf 1117020815994978472) (lf 139648178307096)) (node (lf 105014166282391) (lf 100949364644900102929465414) (lf 16712130803) (lf 98967723868206)) (node (lf 59926672416811) (lf 581655) (lf 3440927) (lf 1004399483054063624)))) (node (node (node (node (lf 9463472261) (lf 950367285460631602) (lf 9463472261) (lf 9463472261)) (lf 26941189349391) (lf 8120901657) (lf 3457353)) (node (node (lf 87420906365067) (lf 6272631652368769122316) (lf 87420906365067) (lf 87420906365067)) (lf 16711606441) (lf 1892581) (lf 16644333688)) (node (node (lf 3691192343) (lf 9002812839971183280166) (lf 3691192343) (lf 3691192343)) (lf 15503794375) (lf 1957999) (lf 16643981340)) (node (lf 1466531) (lf 44535523155985) (lf 17114816699) (lf 112162400469046))) (node (node (node (lf 13356032135) (lf 7674485120582419595272) (lf 13356032135) (lf 13356032135)) (lf 7010555477762724118670) (lf 679963) (lf 3539285)) (node (node (lf 9346855575561) (lf 7674638246268285353998) (lf 9346855575561) (lf 9346855575561)) (lf 16845889723) (lf 16443580645) (lf 95667175669776)) (node (node (lf 1261056275853246472) (lf 9003056039848619868208) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 128107132035209) (lf 909417) (lf 112160789856286)) (node (lf 1384489) (lf 114912858284177) (lf 1040481) (lf 113263120072776))) (node (node (node (lf 7379382255801213173892) (lf 6567788562548890320904) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32439284424723) (lf 1663131) (lf 3482023)) (node (node (lf 114908697059465) (lf 792723705108496420) (lf 114908697059465) (lf 114908697059465)) (lf 69823216607263) (lf 1908841) (lf 94568200896536)) (node (lf 12550627467) (lf 100344827885064449117683724) (lf 68727329169461) (lf 139649252048936)) (node (lf 128104447385737) (lf 102762974726248130400632852) (lf 3424537) (lf 139651802185806))) (node (node (node (lf 42334217805837) (lf 8560172030501967134728) (lf 42334217805837) (lf 42334217805837)) (lf 16443154597) (lf 778319) (lf 1597468)) (node (node (lf 1220629) (lf 8560036937906308562980) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 16040960235) (lf 954849988058529820)) (node (lf 8191210140627843104910) (lf 100949364644899552838074382) (lf 17114783987) (lf 113261375242286)) (node (lf 26941055082509) (lf 1777863) (lf 3162407) (lf 950357387305697292))))))
set_option maxRecDepth 524288 in
private def p14717 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54c0b243dd8eda1d9c3b9874d13521a1c36f804d020a1214209847307ba0c0c3b4847709260e641dd84e50ed60c5c4bc43dd809a104c1e683dd0c72199c2ee81348bff157c2ff46878e9a1d9c3b9899f0eda26a42728413134a1a1c0c3873102a217fc4d14687890a1d9c3b687730d0e125c23b87690a36143c18188f511ee23c425f830e8c7718ec31349a98ede269e2e18772934b157c4d1c2a70ec5195e32b8326934311d43a6851d09ee0f0c4cec6bd04b609444ce499f8ee217043b9494b84aa252c1ce876a933b1af43b987690a36023c287807b116117fe23985fe933704941f5499990d204d22a8c485030e15424cbc27b05552656241811d02dd256e0cc895a932703fc09a461d8cc218722f8c6150be126462f58889026921e6245831d077e21e24c7c2470362239a14ac48b05da0a524c6c13f0c31262e1e683dc931301ec0b3498786960d822eac61d0cc217524c2c3170659260e09f85d09303062c27b45ff821617fa327c303064d172608581648003000432785c892ff047409c42ad89060b74036409189120ab202dc43100b603d40798069012200a40128343081a053a4bec5cd0ba525e609a832d0bc3187c2f0494b8152252a316c47112f1176630a85d8807700ec05a413f8cda18b209ac13f07e204d24b2c485030e2592183c3cf060d25ee03d839f01a9136e1e784da8cbb197c32e497980f605a24bbc48912eb15e42d84973814a064a4a3c417128d182e30a860a8c13197c304495f820a0592087c3cf021d2546239810312be218c09c45df88e201ec2ef895102c50436088810d002d25c6245812f02b6060a4b7c4e1065925b62368105023a18124b5c48512c911261c480b682b31144224815892d3015402780168c23199c3084967879a0c0c1ed460f8cda183a4b2c42d092d14ae29589628c8319b432083fa92c715fc2c084b48cdf19bc319c65f0c65251e082813887d7122c1748946821f043c1f5496187a6118a4afc10302c92576024813692b7130c0d444d1879e13422fec6150bf9256623b83c50929222e32988898cc2177a443c55f0c0922162bd857709691d463a885f290ff16742cd84b490fb0f4c2cd855490f3029c1c9486f879e11e41f543e7879e0faa183c30707cd21ae1e783e690d30594431c5cd0bb9172e0a8811d0b9605ba338c6710271019609683210821018e031800300c92116295852f096920fe08285ff879a17fa41ac4bf0add1d46336865082b304bc0be409f82b2027c0bd4605882e0f3430242ad85c60ab2332c31d068d198e33386648caf18e431dc6670c35185e330863a8c0b0f7c09c86390cce17722ffc3df0bd318ec33085eb02c9179626985ae8bc7026406b45cf879e159428284b48b9b199c2f445cb82ca171e2f9866d0bcd154609289468a3b121428e45478832123226ec15902f9136e23c830707d1132626e84db08210ab62cf82958b0616c20ecc19b09ba07620cac19b032a0a5420884dd099106560cd81b7055a15ec0ca45458caa178a281c2510ea1024e2dc85bd0fdd023e0478005012513ee217841089a311d41f544c9807e06e225dc35501010f960e2886286db08c412c4367884610420ecc03f0375065626e841082bf00b41f2415d82be057400b401983b20062019c36d06ce118a00cc199003207c40ca8019006621c42648885040620d4110c279044112de09e83158b961792182c2fb06290b2e01f8410845f134c279401984f200cc43880190986132416542218332009c10881a6803308bc444828510fa12ec17c8199035206b4104821104260064015886b044220d44428845032e019c27e835907b2079c18286050cc6185a192c4cd03320c92117c4cd033208bc192c27f035108be109822e844321ac019887112b2087c1108039107d0886435803310e2066410c8959044206e426c8886859715144414285833200bc26781ac845f00cc442854710e108b617e803b071e135c192422b8a321404281846283b3077444180330a9621c2019c20b006506ce2e681ab8cc618120d2c64f0b9d00ce0ec8199035621f44348033032b09e40d440338056211401388350032001c00282f90332128425184b70986132426681a511062214444835907b20c1430b85c70bfe181432b803310d6065c27e806703fa07a415982ca806707bc10c822f045a08ac443883f10c613ec2688033032a12740d98551050a099443c486983b2066413c81a68357066401784cf0355020e2e686170106042c18245458a8a221228ec4750842125228dc51b09421472433c5d1017319b42f940b7816e002c05c486190fe222c1ac88368447218442d8867044621a2430c86f10c2087442e486f844a086c437461f8cbe187a4acc86310e2086c43544f7890a10a41e3849489eb13dc24f84f492af12141e78421082121660e481c110b12556242842b092d0cee24283bb069e0e4a199c33b066610422d1c5090a6516862d185a10969141e0ac801687cb0bec1f284cb06291416283850508c5254e31d89518cc217aa4a7c34b06b916ae24484110b56118a4a6c429090a0ef44a5844d0925252e18e8485077a0e4a29bc59f0b6514d624283c308ee124a253c537094e14d2338c5f30cda176a179c58305e517ee2fd86550ce1252611d81bc928f056c0be406d824205ba035c06b00da118a4a2c0fb04c9) (q (ReplayFast.packedGroup 6 0x11ae2358604911f0c5c44748b9889e16c2098c403092903de07b81308ce3047433889948a8711a41a586570a861d32447c04912890cf619e833508210bde245848905ed221e181898a8cd319a42d3483988d6221a309c15308e6059a2f7c88f1072032c45c4139820604e208cc869026d04562f78612800f04640038114910f047c44349c38c8e179a4e0c4130e9926fe2e68164937b092c06b49bb8ee20df24dcc44d07d926de04e816c936b092c04b80d69367134c43f49b1881e060a4d7c2db012e05ca4d6c0b911e90b5e0aa82d702e126ae27f84b492e302644b8837a8237046c20849a9813205b24a4c155129114b62968529096925e62d785b10a3e0b3c4bc837c855b054415649a782a205ba4bcc6350bfa05c22f9c5e7017204fc29ec97902d90d864bd853d06c1016e2f9805a934b132c18749a3863a0e424d0c44106c1267e0a881648b4708dc2d145778696191a24cc5770931267604c817093270c5c29740ad830602ae05580ad002d079e01c81e68ea31d4423e49878af216ba276c4ed09690c16267830492f30fdc1bc497585a6055447a4971888605b24b7c251127503a621080e882c717340b1495988160e5a4a5c2ed02f9252616c8994928b047404c81371112195247bc40f02f9223618b80990caa1874196487788521252430c46b020e157c1ef405f88ba0dd2011c02300bd0c262118565061221aa3b9c58305da16da3b3c3610c5217b202dc7730ece016c15282cc90b30ba441fc59f0b611dd62d885af059e147c0b9837b0ee318cc2fc476f812a034a3b5c15b03051da600881128ecf17043b846558bee18c432a438d8a0a0e3417f4765823e04f23b1c31706f11d8601183108e9b0c0c4c5835b0c5218f2382c38108c5195e23483030cae262a31dc3270c760d6a36fc31712dd1af609580168627132c1894687869e0e42336c52706f9199e215849a8cc3110c1bc465f825603f227bc471020a13da24ec0010939196621483ec8a7314e41bb465388ea10841f6452f86960dda28ec13f06ed13de181898b0c7e0c544a3448d86ca118a197c47707d9096e291837681cf22244a3405b8e0a016c07386bd065e096c1cc851d076e1dba1b4c31d0681096e197874d0dbe039c35e80470e0a1dcc239805b133e096c47b82511096018c4d0848d0ccd0cbe073870500b6267c2128193065e0e6432c432f81ce064c36f870501ce13dc3b3841d00c60cbc02d84750e9a1af4023899f04b623dc12884e5077621cc3b58317065a188c18a866d06d20c3443a84f30a76134c43b432f8e0a016c4cf84250cb1039e073870500b6267c21289a70ede03a623a849481cf197c07380eb01d21b7c3308767083a1d3402687050ee611cc02d899f084a139419783010ca61da428d850f10ea218412485410b8616e43b0888d0ede1dd4297847509e615944354653873211e41e2866d091b1dbc444865309190cbe1cc832f0c361874313865308fa1dbc1e283c10ec519b6212899307d1199e212899309b519863b9865f078e1a1a32fc70500b6267c21289a90cb311d41f645cf873a143c1ad8377027e189217cc5610b9d020e17c80828cab11fc3b245cb8906172a326c46d107d019624580648c97071c42c4615830e1be20b8c48302e1079e0cd8948832f065c0f341e9832e07a21bcc47f06f10f7e1e683de87b70f341ed43e1879a0f820bac48302e905b6241816c82e7120c0b945a9890216a21bfc47f06fd0df623f837c86ef11fc1bb437b88fe0dea306c6150c1917be32a85ee8c43195431046298cbe18a22ebc65f0bad190e33086428c8b199c32246278cce189a323c66d0c8d127632c849c888f193422346498c96111a323c647088d1916324844687f719141fd46438c860fea47ac12102df120c0b7448d883211f623e848c860f108c23c83068bcb12242f24555890a256226ec48b09b914de2448536835f06640d741ad833206b2187c2fb061d12661e9855481fb0f5407e41a9833206a20d3c199034d06ee0cd81ba837b066c0de4497890a126224ac485092d124e242849487db121424941b9833606e20dbc19b036d06d60cd81b487d30f3c1f44353879e0fb217fc2ff06a50c4617d831086270bec1894393890e0e4a24dc485093507be0ce81ee872b121c1ca4391890e0e421cbc487072d16de24485b68b5f12242d745b3891216ca42bc01910ad09960cf826484c7067c13148f3833e25120c0c48b030105ee245817a82fb122c0be417f891605fa2d8c4890b6116d624485b491e30b844b8487d8afe21f229ac4290a69060e245818291170c7c208476d8a1e261a3b2c16d08860de23b1c7690ed6143c1a5835a8a8f047c20c847d027a222c2a34373869e0dca398c2ed02b117962c085e48be7267c15382cc89ef016c4cf842509ed0f76243831d0821027e30885f480db122c04f405b8eda016c36f8105082e267c1ee89a9090a10bc3b9853511e223dc0c483c70e62124c227811d02a2254409c87630bb60a6c33687650be601b202dc99f07ba26a4217805b031613de29a88f680b7267c1ee89a9085e1dcc47a87690a3623dc28784f7078e016c226894b11e501b624182ad00da1dd4167897491ef26743a648f5890a11dc1e1849491e3267c1ee89a9090a10bc3a6853509360f1c4ce43dd933e1dcc1ee842b0d0f170c3b7463988e6) (ReplayFast.packedGroup 6 0x44a1bfc3cf07a615ba053c0a708be06242268451072610340bd417382e605c41fb83f9088611141bf866f0b510d861a5839f013211c403d815102da19b42fa85f90c4e175c1b04a13824a061c0c044b98b3e16ba041c4b906b2020a1dbc0bd076e0ed43e14a11820a172a507c5c30f0d28362e187a88b7716ec3d44a0b8b0614c417585b492c313ac273887e910f04fc05c896088fb17e423e863307de0df222fc18908bd10c6209888680a710c4029464b8242192a2a1c3a10a85020e00e808293b30e8c4ec4a09823e254227bc41709ed14e61ce853892b325642da48bf87ea16a2336c0990cda0dea16fc2df0f560b6c3c44893898a15ba065c893019622fa132c3d507a60992503c5c30de925c62e187ee8b7f16fc2e187f28fef1fdc3f843b38e9e02743aa43a587660e9247ac42510dd151e02685468cc304fc05c809902e605c41fb866081430efc050449d91ea1b921dbc3b3076e1b1a1a6c34d0939258604c897107ee0df247fc09711fd194625a85a112c114f604c853c88fb17e405c86330ca211f2441c883121a070c49243a5874a1efa1f4c5230e310f7e08283de86271ecc16987a2805700ac08b429787d20c4c1f3419f833e066c14b4a0589c227fe1a589fe898f131c262886a8bc304ec2f089848cdb18d42fe816c856f0c5c336409f813e0ada21ac43502cd280e238807f02cd219e433817081e3013c04280f09233055448c43db86060f6c4c94a01804a02324c9c39b13250c36186886493f70c044fd45f381320d2c2f9816693e317c431a49e180f61d9c358488b85ba27821edc9f107b50de61a5837887b7105423483da8643049c19045858b0a222a327c3ab0c9d142e21489f885ff142c17f494f873e253a4ffc3170c750de61cf837889a3108426849fd88520c741de834281b30eb406c49fb81fe1422433c86701a9267e241834b01320e7c4cf816d07e619142fa49f9877a0fb24fbc3010aae21924fac34b02fd26861ce809d134127ce1ce809d02ea1dc44d049f18c6618f24f7c6330c9127b61a5813f0c8e0fcc29749eb81ea0e240764305805e0c1227ac25b062e141a264c02b03590d9e19f84f486c706d40db803d099101f6127807d11610c86190836686bf0d7c21a836293d3025c12580d493ab02641bc44a38946275228cc5830b69128e25184ad0a31279e1cf8774939b13340d6439581722672054c0a9072926f6243831d06cd1dbe021876e935f02644bc40a1863a02824d0c527139902ce00180050165199621483bd0cc9267e1a5809902da1dc41bc4437886e2682044c2fd07a21042042c0850112005a44cc1dd066e00c2091c3fd0812053a07ec12301f9225e0938040905b225c41681c711312626190804082ff0f34234864480a7049c029814e826305fc0c084510261117e1e0849307fe100c1c9845f02f5221e234888688d7157c23546b188e2262209cc11f02710b7e16f86b0933b04844d748f988ce267a439c48910e503de23b88f8806b00d407b494b825e252a430c41710c114262108508871b135c2994367879e0d9a038c46300e20e322e7c34b08de173a47fc049137921ce1e882fd086615e42084865884211d4435464b8a460b743024439887221cc32588ff039a219232bc5830cad246616c899c90e710e4439890903862462326c64d0b861aac25a49e5884a0fa242ec43307a20bf42be865782521042326c69b0969028605083510725140642e85190a0216ba29cc31708e2107418181051316195c31b813f0a71142623a83e889db0b9c41f44e989d213b20f7c4170c9901be037850903dd1fde2dd87ee8177000c00280ba8feb1fd43fb481b81c208c405b481989aa06da3fcc155132917ee2fd8489090a1fac2df87f28feb1fd43fc81cd10311fd60e787f4902f13640dd47f7902e1fdc0e8881a93c71d0c181873c93c30b643cd49df84e20a5a3fac1d30fe9247626c81b68bf716e424484850bf521ee3bf80990d7d1ac616e87788d5f1e0c2dd87888bf7170c3f64037806e06d20dcc4d503710b562fd85a8828305043af423785ba0b5439c41418b761d7207bc14101ed00e601f8039072507be11b81ee8aab10b40c5855481b71ac4357801680d3007c06d806890bb13fc28c4855897a13142ca48538362246221cc439039e07240e98852887310e40e881c510b910e621c885490bf21ec0e881c510bd21ee48e81c310f523e61dd83ec8bbb17742e681608873072c47c41e792fa03520b4c4d903cd05860b0843902d111f61bd843508f900a6014806980d202324eec02b005e0fa24edc4ab095e14ca21ec2cf0a3e14da1bbc43d06ed27662fc86330bee120c04c83170c86275e21e837891e714c429b41638bea01ec238816281f7108423a80fb0aa623cc4e949d5898a15b24e9c56d09960fa207dc3e710d603ec016811281a701ec1d680d289b7108c26d4025804a00a41f445078c660fea096c9cf030205fc096850693a3258c2da45b380d202d2295c5b10a5616ca4e7c157025605f232fc1570cbd27361a5837a88d7041c235474d88ba16ca35ec12d0d79096e1d5834b062e096a29cc3ab069614e43a649c588ee27122c4c07b11290c9e30e8589064d272e21483c7093527261e08532938f05444ca49c5878a125a3b2c41f00921d9241cc107107126ee17f8462928b0274302c9bb02e9))) (q (ReplayFast.packedGroup 6 0x8c417a80e1053a0db222cc7c706061f921c1c5ab07060fb2187c459080e112c0708179031a064421682310b5e11241f642f385e60bc2127c30f134a227206ac24f01a902de0cd80b68a870c5c2a144af883a12ba147c41712f508e611c828e87bf105c1ef42ff804216a2039c07305fd178620e85e08aab11fc4f641e383c622622a1c4130a8512ce23489c085ef171c35842cb85ee06f401e82ca801f119c00741978242065a0e0c4b30382241c0e4890c838307140e089388967249448b81cf11f90e5e298839682eb0bbc29880b10e9900260ba8008895f0e8c44740d580f20352255c40f10b10fce2b9811f0c81002600484ab07e61ab2255c5b90d550026004868c87e71a8c25784ab0af20fcc25c44b182a205c216ac2dd0aea0b5415643f389da14ca1cfc4e513090d6e23c89e486ab15e427642fd823a05444db42fb88ce257a16cc47113c105fe1a5839b08e2280c03f87668013002435181758b821aaa089c2ed052a04bc32c4045827e262a009c0990b320e9c022400f8ea2269a004c4a50d2611fc00780090cea15540c586910d560d2c1ce850f0cfe165c0a9801301d21a5a009c46f079a1924314835b0606272c34740098012004c0898685024a061c33f886f02a616640ba83550d2105d60898685030e0fca089c6ab090a2174345809902ea17e431985f502aa165c089869106960e7c23782fa8227165c242885d0d1602640ba83d105fa11dc1d3804510de103c0a68954801f003c21586850cf20224089867f0d161a5c08f81050d5600560738638801f1a4c00a800e81b7148c2e740158d5611fc0aa834b0cf2165c23780150cea036c2fa816b056625244ca86ad059e15e42d885b5089e147c08980b5105e1a5a06dc59702fe044c34b4015823a267a007c1550d2612c404c800f0cf204741d389a90bf218cc2eb853505b1003e258815500120054009800f0cf61acc08e89a902261a042fa80db08e604144df44b18d2210ac23b84b10ce90b66347831700920df42a080d6808b17f433985f90c66148c16c88bf06f90006022800089630f141f644a5895e12c425984ab094a19321f9c47712d50d5605e847f06aa0d2c23886b100f602342f387fd0c8d0bee23f864507e62752089c2fb00120054284811310c921a60a8886912fd1326212856906a5077e0ef84c8811315f4245812f0111284620985fe82c705440b189a688ab116422a84109387270c3f849f98ab625b23c4c7df0a4e1e224e1c5c10fe50c961058324937304744dc482f8b9e1c5441786e88b9f0c5c18185ce905f0f34237834b08fe041429c873d0f5a05444e186388b53076c22240c1818220ba08bc117000616a24edc09511e1190e11a825686c304741b0443f93b2190c21f89a892bb10744ae451985da1462446c3a31119274e1e084fc93731074024888c91f311b44af486788861472431c151012e219a0cbc15111f205be2e3816e800300040cb413790c604da193c3270c6126ce4f9839d07ee25e2433c24b00f6219a089c5690225260e024831701360e8c06b898306f919be2bc866f136616c248ec2db1361060e11681828aa3122448e855106c50c4611c891c805b00b418849b188e60fe22f9c1510bfd174e2368a108ba311c42f9428f851e247221ac1f1011d0ee62e885d30772173421a49a388520ef44dc89a292e725cc21849919296118414a4773929611843b9498b862e0e8c1be455188b2261a172c2e50aa125ee082898a92e718dc09f899292e315e441f44f7823a13da1efc46d07bd2566081899102c11d363a68958884311d421089f891eb15a447a494f88e201ec4a749458af22162086c10d07cd240e05c89a689fb062c27e48b98bfa0f34223410f8ad2043a2f9c15100f60e7c2f9489d89821652443c49f09a615bc2ca40e781ce17aa2dbc40b0685129e1c484a685071334141454f8af222e44aa440d8a1e153a0d0c1a111fa072c44141a183420744441439785de02c42db845d08c20e5c206818290e7091c29e45c58b8a25c2437c8730d59206e368824b0f09195e44e80bf109513ee244865683fb07f4481438d882214141c644f189e613c42be84fa8ce3105c0a8810b0ce1172623685c88fef0e9c4434731830a266a2b1c18709f9098625a84f10b42158c1308498852705e440d414d829a050c208419586c60a4c0ca44dd8aae169a249c31712890ad62cb8153056900ee0c3842d025e12142c182ed12961cc450984dd08b6124c20883870075000600086068feb10ac2bc85948fdb05f44b981828cdf15e42da45bf8b7e1fb42dc87ea8cdb0cdc18744fd885a126a0ecc66d0b8a16f43f641bb80ce13f40f4406183b206ec01e84108017002c0028060805300a403483428cb311840c141698312272a05ac3c70cb1029e0c5896a80230f04053400d801a004405a40b7847605a426c80b713b6129c2998295094221fa336c7f70fd1014e001800d022e014a2a9c363036e13543fa406f85d2056c41f8537081e01bc0c144c9804206b626181ac84c7154c131417582aa0484169817485070a0c26446278be205822d4c005016901c603889b0884f0fc41fb832c821f109c087456d884e11e44e9886e8a7b06c4114445f8ade27942b6444584fe27321fcc1030b950ee609f80b90a790da61dc836887270d2c1cf809b06f6260c4bd40f981f2) (q (ReplayFast.packedGroup 6 0x170c3694727928a1a3a383c02113991b8e07e8968846715e44c382330b61017e227805e89e3041c371403d807a13c2117c4c3045d1b7e2e186a680730d3c01c46bd88660aaa359c5b90de91abe2e187208d5b1f4c2e187ce8893112439046a38e4216e439146938e121c0c12386b68d23170436944a98952221a347c5c50fd217043f5430f8daa16e4369427f84fe0c3a045c08b07fe03da094c1870251164e35787868b1b13542c9858d00c11a1e35c824b0e65168e3d2878303621d621c4c3890b45195e3ac82490f0517be36782510eb10fa61f4872288a3114422782ef0bdd1936384824b0d6d17be47b85b0893710a424d4129824a04a204ec5ef10f6025c04e86ca8bdf1ae43a0809b0e65144e35b80990e31144639f850f0e910bce179805b0a261c9a179c51105e516b623884730fa516ae4f1873e884f1eb402483b509c2109a2c1c7b30f6e156c3dc456b8d7201ec39f425b83622292120c07900fe1b2211fc25b13e205920f5c1eb0482205c11f406b879e01aa29ec6d3015a1f1a107c5d10fb504b623b820f041a04b2139c15304e514ae29285230efd109e213895c89b7041405643eb87de222409c43db849214f21d1c50f0fa10e6e28786ea85db04144a3807f0bb9055e09782ed0b06277a095c12b02ae1fb2193c27100de007a157c3db064e264a079c259109500b63b0802d090d03c607880f28263062417780a5026105ee0c483ea82b3083402d412982f62592055c091055d00ee094803b05da02aa01dc1590075007e2cf801e851f11b41474307876a23fa0d0c043034103161d189b8818317bc32b80c5018101ae0358a008503136c14083068707060c329427785de14aa13ac27504ee1342186c56b06190bae13d827d09a10a662c182eb053216c2036c65f00d90a6614c8386804b00944ee8216830b0d2c1cd406d824a061403683828a5716ac2954547884a16521cdc39b0ec5131e18e85ac821b10942b4810c86170c2c1a943a9831203a2115c3cf098e08aa0cec3a90a8d066e0cd819d047d09ce23682728bd3148c4b9457788fe15da20fc15102a61cea056c07b0c9a0582045c3bb0d0d021e043808b0d7a02b2207c2a7058d09ce2f4843083e709cc0f944038b620b3c20f4373830e266a0d5c09d062e0e844bc4181874206aa096c3bb06e502c617780b1139e002409640b185de0e5c058840f030105f6200840302f914de1748536811b2164174840f0ed5007e174815b0585002e00f800b01191a360f981f482fb16c4230817c8d17042c2a144ad895212b2340c20f00b519ee2988009108919d643f89868ce70d8c47344fb85de02aa0bdc45102f512b62568532865f0f1419740e7823a0544082846d01ce059225bc29b05e1107e04e89b287e70bac33940a98a6202a422e898681af01241d180d6845b11fc20f876507460c5c2ed813f13ae0fca0acc187085a0bb40ac894b0ee6284c4c0845b045a13ea19cc33910ed12463f185c10fc90bf64d0877105f9115620f80490dbd060e4c882ed025e160c1e18491052a1464230818308a90e7e1cf804d096e188a249c1210925126e1de849a8c630b6c2d445d98af22154280400f859e003a009c01312310cb604c8317074625e215bc3b5062e262c31886350c3a1764196854b01ad02ae4e780ab030106ae04e82b6810706ac04141d981220762255c5c30fc90fae25583ea80e3167c038467385360bda245c079112901c60ad848b05d221640388536873f1074026839e80e701cc2314487885a061c092814e820f121c08386d68cdb1134228807486db11a41b6420588fe27d20fec1fd0392071c41b41fd9062074c45341fb83f622f40e9883a83f707240e38840839720cc45281cb115d04b6055812c83f30eac181835e83e707cc0fc81fb040a07f20fdc8a103f622a204fc155013e25d20d3c021034d03e612180d1018a032a002c00501f226ea007c11d0832003a32cc12113e5045e08b875c85ef15e41c385b0855b0bdc15641178b861d62006c00d022d177e08285df128d07e60f9890b125e07e44584071880e01c2326c953086119262ca82a506fd191e50787828b5b10bc1a140a9878202a22d5c59b0b3a21144e843f18bce0fc4481456593b226a2262ca0d0f490c3e141830e897f0a8436142fb81ce0bea243c10b02061bba002c0050ed10e46212839088bf157c4b6431f863e05321c8c3910aca1652224c5c30e39102e29889a287a3170438f4107820e1c6a1c8c4c1097e21aa1c3c59f058d045631c811505690e0e4b4814e867302d40c6430f850a133422f42f38a1e1c1a14ec4c10cd90a4e19c87608473202441483d91045075e0eb82388413082402d4213858a016a0d9c21300b502060d98080840707740d6402b879e0f5401541f789a607da100c27d052507fe1e983cf106907de1e983d1097a26aa0fac21700b507ce0f981ff040607d448241f383ee228c0f988aa83ef07dc100889e852713141bf4231861e05e40708231031a09641c88293053a0bd2149c17904620a4c1c380e10322123c203818d085a103c17982bd07050e460bc80e104620c3c224839105ea12e4178439182f208c4070818d053a09621b6c41312cd0c3e0708179031a0db40bc80e10526121c0c8830f085a0fb4226844f072216bc1c7814c8723102c2d683908b530ec4431436d82f2) (ReplayFast.packedGroup 6 0x1b2c36a86d10d8a148c2cc82d5097d004e011842d01ee017c011847712ca04b4087840f0f6e1fc40098746821f11dc01180a7061e008c21680f7021e1f74011842d01ee043c2dc87de821f012c0878151025a11dc011842d07da0e6429a809900f2016c16281730302060c18b81ab08e616e43cc87ab142204843f3816d0bea17e42e686630c6605944c5876301fe14ec22084dd09a106ae3f9864b0f51060e3e485b90f8d0606150802282e71fc42dc87ee821f11dc011896500b1012e0968023085a03dc004847707da0e640538535030205cc38f86b70cfa1c5438c85130af2060c3898155065a166c2ce838705420114087870f09be13a438d81210e06104c025888c830702442cf870f02420cb4221877482e706040968477004610b41f6839901ee029c29a871f0e2a1c64289872307d20c5c1be86350bfa05cc16e82a10e1d060623b802312ca1be20abc1ab0d7d04b60c0815708ee008c21683ed073203dc053853503d60b1c3488183012202642e087c7025a1ea20f5c4770046029c348818102ae049423b8023085a0fb41cc80f70a6a07ac02d82c5030610b41f68399013217043e387b9025a021c3d482990f0d07ae03c81838b821f720c0c02308ee259406ac5c10e9101e604c815100f20ee406a41578b8216f43f9412d862e106c24181210ae610fc32a41258b821c8208cc661087a1fda011c023065e10ac09281190de50496011832f08560f14329811909220cbc21589c503121c7c07387468233170401189c503120cbc21583c50ca612443b58720810f06043b882d680bf1f7c2dc87dc80b31d242dc874a808b09f43fa402388ee008c2158495031a011402c86b50a6a1ba421580f70dda0c5c23f89450dce19dc36b847707da060c37282c705921bd417586ef079a104c02f86e105a2092c0f5405f8af210ac07b800905de09dc2d8856710aa118413d82710fea197c260808700bd016623b842b07da060c4a282c705d6016436686b70da603ee36286c301af047c00a4059928a0b1c175847708560fb40c1839901ee14d4062804901ae01643ee87a10f621f5c08f87e280b3012423b842b07da060c1cc80fb0232054c092811f00b21074152839f0ead04962bc847708560fb40c180f7001214d43d486890ef209dc1c887510f4504664a2879b023e046207dc24b01f504664a2841d054a0e7c3a940d78e321c3c08f80d681f7149c4c140d7883a0a941cf8702818b0b1c3e387150f5a0bac3a887c0808b031402282c708ee008c2158495031a0fb41cc80f70a6a1a8c06b809511e203ec2dc87df0daa1f243d58799062e1074024811f0272282408185e10bb6110c29f851c81f71f743f987c70f521e5c23f8523062e107408f85750272176c09f83770c81035e07d85b90fbe1b543e4841d00920adc29f8541130a175406b40fb8fba1b4c3f987c70a46107402482b6808b0114062c6b30ded011601186a3008a03142dc86d4818b14d406285b905d61f9a062c29b0b721f243d58049023e1f8c09287bb00f2084a022c47708560fb41cc80f70a6a1f743f98523008a02be17587e4808b1b4c3e38049062e0112045c151023a0162022c10508da04d44cc88670bb5008e23b85350126011404583bb069e03dc29884970ca60ffc200818d09220cec42c80af059204b41b783010046044c04d86d10de61f1440d83b5009221c204dc275020a0a3c31e863f0c3e0c542f888f902a6109c36240458a6a01140c680e909220a2404d8105018a1b443e287db095e1d1a062c0c50d7227e436940c5820a17043ee87c7095e1d2204dc7150dae1adc38f8719018a1be2022c289012603ec16380b70226002429a81570fde1a7c36887b70f8a1f6c3d38473076a054c20e8049062e047c08c87e301fe1244284830d060209dc19487850c32026c293804482af024c07d81130b8214d436987b90fba1f1c1da815308aa186c31185cd062a23e43b2849107061ea207dc09308ee14d404880fb031a03a424a8491080213b441f809d059e044c14485d302ae1d1a07dc0930b3e024423b8535090a21640ad808d0a6e100420385710b02118c04a83ed07120d241cc801f01f6124411682898de609d62e086f4845b0f3420b81570f8a1f6c3d3847f062e1d8c08f850682af170436987dd0f8e08b43d4411387a21c8205bc519022602dc0ab40fb84ea03ea049c0931385036e39f874b0e7a1d043a180db0e9108a61e08940826f01ec3d74125882e041409b816080b3105c47c8105026d00ee1d385e2801704940c386d30d4e1aac2c3829305460d9c3ae84e304a2002c02c803b09f61ea43c38259006e214a005c7d30f8e002c18188b483d7026c293898b0c5e18d431986110c160ad4114828905160fea0cdc19b03d6005a1b7c36f042a0dc22f4c7f30fca1f1c3ee85e90fa5031627080c48fc7105c08281370c710b063f187c50f0a1f6c16087d08f1314ac3c44773909623bc0e888de87370e6c37a4237911608da3b5c6f501ce1d223b4c6f701ce1d2a3b3c3a1073d1d8608f85dc846f08dc39b4751820a11cc0a980151332047c024879c802b041400a45dd820a17744a344878e8e0b6437942c18a4e173a039c2c100e5033e06480cf10550336066889085b309ec24341b982a60b6201fc4250ac2165201ec81909aa06e401f803c8e9b15e42df473b8d9e)))) (q (q (ReplayFast.packedGroup 6 0x44a024c05f01d201ac00681130af22554333844f0b5e147c02489cb078201cc37f87010df6173c37e40738cce0f044e5800d008a15e44aa844f0b5e1794031853309420a9427940498226017c37c8667001a011421580010bb203a403582a70e42143c024406385de11440be849480bf017c0c486f880bf01cc08986150df2003417580450af210ac035800105360b2439086b70bb20ec4287804907da209c22785b10bca05e417782cb11821c2432689271276089c103893080931b5c35b871b0af20a7402f87150796012418183971102193403181e11269017e35b867d0cfe13ac277833f04ee1c0c349825900bd01ce162800d064e1be2035c0010e2d017e023887480a710c42598617088219a2025c0df025100fe03d8105007e0584035804a807f023c245805a805b1d042a1873c8053092c3c04023869606e2006c6a3012600042d680230faa1fcc01682c70f3200343a580290f9200fc02986d513a6029c27e87df08ea0e64287834b0fce042c259405382a201ec1d68167142217b42f887e70c5219ac287805f06bd00fe3e4800d0e9605443cc86f7023a10744a840298e961f54215803f05420aa43af80590daa00a42e8810b0fbe10843f340298f5604843ea86d500f617440b187df05be126c4a689a3063a0ef411d82350296051c014882c807f1d2c37b833908ea117c3f3400d8f3200fc094896505ca025423a87e7021600343e484310c6e18f409f8629030a1f7c4e986d500f6143c0fc400d8f32259423a87e70216061c094856302d20ef402986d5094e00342d9807b0f12226a01fc6f7020600fc3f3865301d2062436a807300f617ac2f688890bae18a403c87c9083a012409c80d313b61eaa03cc399077a1db43ef403f8dee040c430863f0be200fc039c62d0da900b6351802301260bac3f3802d054e1da202cc3c709f900b6011809305d61f9c15386a300461bdc00087d5005a00fe00881690fbe14e43e4402d8d46008c04986f700021f5436a807b05361d843d5402380021a8c2d6809300b2008c06c8089005a00fc15080a709fa274c23a83c700fd00fe3598103007e021c32983c7078216e43a487c70fba054411f403f813e157c3b5402d81b20c3c01682a100f100b606c80890d66063433380e9010e00fc04c83bd0abe1f741b0874880471a8c02c80010112008c0088169031203a4043810b0231008e35180590002036416682c701260c3c03d80230ac604a44b2818705ca11d4253808700e600b42dc84590f0e092c2928937041a22da044c5b90f2d01ce1de82a900a614ac00682590b66226c459810b0a05008e00080d900f61acc01185b90f8e012404e403f80ee043a011c6b30002036403d803f0202021c3298399077a16e403d87a90fba1e5c0118523020604fc0b0852f07d617aa035c5570bd6185c1ef403f8d66000406c807b058e056c166842b090a15f417088f1053e0224097819f012a036c04383cf0ca611d4184822b137a255c2c28399067a01cc19885a10b2a00fc284806b04fe03fc10b81610486079a06dc07b00ee05842f385eb027e222430b828f060204d44a38043008e0fdc4fe83790ea902764ac879680ff036c04385b9079a12043e387a90fba104c2ba812109e9016604982a700b101e604e85b902a21b4c15687a880b31acc08486a300f203dc000812d00b20b1402d807f0201016611b85d300b104b63cf873f05ba174a07bc6a3000203dc0088169031203a43598087020a04662dc85e881ef03dc359410f8b7214f207bc0f702130bac04340f780f21a8c07b810100f60c3a080c5dd023e16e43d440f7800203662dc87d2815b0f7c31f85f1020a07bc0b081530482016c16281370d89027e4b6809d8b721d2204cc3df12da041431f856b0c4d021e2dc87e480f30a6c049407787ae0414278405f886e27dc2d3404b820a23242c485a5042a231a01dc4e1083601ec2388303015a193c1b681f906ba04240808319063615742ac850d0699008e03d85e70c4a05844fd894e803701ec23883cd051e111c2bb830106ae1f6c4a6876f13f9004e02480d8800311dc01180a700be0004096840f0da10006011842d01ee017c000812d081e1f6a000c02300be103c02f8013009604b423b8023085a0fb41cc89650a6a1edc20f87c50e8e0c5c04c8079010e1e1414c87a702420b4c30287ef0a421edc3a387a712ea17e42eb85f50c22173416987c50132021c350869d0b2e027c2a086390c260ad401d801b00ee097c000405f8026012c0968023085a03dc23b8965014e14d42cf805f0d8e1ae436586d102a215e41aa815680bf004c2cf8091009604b4011842d01ee11dc4b280a700be1f6c3a087a106aa25c44c38151024202743bf82cf0a3e05b42fc860907b60aa43aa405f8a6a008c23b8965085a03dc02580130b3e0fb41cc80a7090a017c2bc835512e2027415e810f02a201e419689af00b60fdc1f782c50eea1f1c3c583490be6118c1e787c0821f004c2cf805f130e147c4b882cf08ee008c4b280a7085a03dc1aa809d0a6a024439e87370e66262c31a860b07b60aa4397405f8a6a008c23b8965085a04b402580130b3e02441f683990f8a1d1c3d3815100f20464090832d00b6179c2b8857f058a15943f7841308e612440b280ff0ad9004e025812d004610b407b847712ca029c08780130d72) (q (ReplayFast.packedGroup 6 0x104c4a083c113fe1bb2011c6770cf215e4215816b016a13ac4b0844b0cde0b3c01186e70b2e00a437680a907ba0a4417840298af2100c10286e10bea0fcc24e40238cee19e4275866f059e139c33a84ef01220d5413086e50dc214a409089f30dd9006e0a887d10de6174c27b808b11f20b3c3e280430bd610a405a83c70c2e113c14785b1060216da008c0090016004401182eb00361d0a011c74707521242008c0090046002c012800d00020f5c008842b0af21764014824f00361b6c2d5873d0a2204141d58229005900a60068001004a002c00483d7002201141e680230b5a05a427584e70d0a1a0c3a486db0cea19bc08282cf00521ce40a985970c7204540f785e704ba155c2bb887d0a5a1d02014c025001a0244162873700b6047c17640118e8e1fbc098816900220b02011c00b00021cfc3e8801b831201ca004c00b004a0034000800902d605440c680e900261f3424886ef0d9a153c08e86b1059e05ba009c16b031a004c00d89550a9e113c16789870ba61ad42d485d10dc214c4376401b82d6063436880870936006a009c6eb0fa2174c167854e8013012400480af0046143c0058025001a000401f82eb0dde1d0c36687c1128a01ec1d887b30c2606e42f6834b0bae1f5c0098175005100fe36887470de61f14248807b0ca611d41e5807102ea1edc40d861312fa004a011c049001202bc287800b004a003400084290046011417585d909d613bc27387430d2e1a5436682770eae096414d878104a21e8c0db807e80471b443a384910762194c23a83bd00e21f6c01187b6803f092403f40098092002c012800d0012007c36886b90d6a1b1c4a2810504e61b1200fc0090092017c28780250016003403d83b10036007c36d86e9128a07e4373862b0be2184a00fc001085600342ec802509b600fc39e80710536031200dc6f309b61f12004c05f0016009400680090da21ae435a8945053603ea004c4290092017c2878001001600341d880090e8e1b6c19c85d9007d0026012804900be00041d884290a1e002c0068485003e016c162801b0af201142ec829b09de139c004844b089e01842d882ef04b200fc36e86e50dc2094403f403f804a0004082827b007e123c46d4009801a011427384ef09d6009403d842907ae00041f6850b053a0cd4004806b0cee1bb436e867504ee094428f83930dc101ae0068579004a000424280ad0aae09ec2ee82390235006e03d86f30f6e06e40a985970c2610ec2f385eb0bda17c430b85d70035017e024800b004a00343a487ef0dea1b4c4a2829b0f7201ac3d440498016009400680010dd61cfc3e887d305d6251414d87cd0f5e035c3cf400b8b0e002c025403d82a21b4c3d485d10d6218c43ee85e70f0e02e403c89750f71002e046803d0016274c02c84fd0732170401dc41507ae1f7402f87c70a760122005c03d0016009400685c102a21a9435486d30ba201ec35883b10fba17ac2f6861d0c2e175c314803b13d21f1c2058786811b009400585c102d61daa005c5870016012e1758490807b0004037400b8016035401e82d90096158a01ec16900220094000806f0b821f7437a85390f8d002e06a8025001a000401e82d90ac601bc005807b0d21002e2e083d7001501be2e087d2807b01bc012801f00b60b1404f83d7001a00f414a844f0a16026c2e0845880df007c02d82c5013e003405b803d8b0e00f413a401f801a00040f882c9011e146c046853700de190c0f9801e813f009400086eb015a156c3e9409d82a217242e384b0813305442e886b10f421dfc1ca85e6812b00341b982c681271e844b9879c81131f744b987c6807b0f5c0128001015a160c2ad81530f5200f43694087841e1b4203ec74906e61bd2035c153007b047c2ef402580d600f4006838700020b341638087022610ac17b89870bb20af415d851f01120484390870b0e2e009405389d300b211d403e40258dae0014235871a800b12141e7865301d211d41e383c101d614140128005052d022601e82c7001a01ac0bd86f880d71adc000800d007a0494163806b070e021c38b86f90e3e0bdc1aa82cf0c9a1c841d88709012e261c28f899d011217e42eb86090cba26d4439840d00861c0c26f86650e2a0aa418386d68113048438f87190af20d2c4f34087801a00f416380910e1d01ae0488373128a01c436c870d0e5a1c4423a811f08d6124202fc7e508b21f1c3ee8469140901261818413062e0aba01ec06b007a03a402489cb001a044c02284df0cce0f044aa844f130e147c02f807d8e2a1c6c2e7871880bf1cac392872908260c5c4c9898d0c9d012602f803d01d201240b5806b001a1c6c39086b70e260f3423483b102aa165c2e0871f12aa153c22789870a3e01f424185130e320d2c4f7837a80fb14c425b405f80d6003400082c5011e146c17987210d6e016c03e85c104ae0d5438f403d809205ac035800d00be062c089842b0af20114175803d0536021c17885b10b6a113c2ce84d313920fb2043c4830e4211bc05487190dae1c4c387871b0696165c0aa82d311721fe201ec00d02260114000842b0bb20bac2bc805f00d60244162835505e6016c387871b0e12091401e824f0e2a0eac181893501d6250201ec05b0e12091424280b509d613bc225803d04aa1c0c03fc1b1123501e617388f280bf01240b5818d054e) (ReplayFast.packedGroup 6 0x52052c4a30b221762051c68f084a02862df85d90d1d027e0008116813b24342a589068137000439d409980021d62022c0010089025e405880304ce203a04ac80d100a099c40840939202232c13588fa8123000438e408f86aa191a044c005000202243c9408d800a0bda045c0910029022600285c30f2d021e07c80cb017e22b2042c933123608944974065804e0084077405b80ca016a03fc1f1034d01f60f8895a80bb017402d407b8a2a016a03cc1f1035d01de105805a80e7084402d407183e206a2037c51700b5006e0f8801a80db07b402d406b8e4e16fa034c93d11aa09b4483403d807a01b2032c03d01e1018e01e888480c300f4337405f807a194202ec03d0109016601e815c80af00f42964053807a0be2026c03d12c5012e01e887e809300f425a4017807a005a023c03d02921b8a022c3a50f860e843ec40438dbe000434c403f8646028c44b403d8002129201dc1a111060f9442b40378bfe0fc42e440238ee6008c42381d311c100d602b80ed01ea0efc05d402d836e20641b1849f0af60dfc2ca4029806a1042012c0370aa5008e3b981cf039a213a00fc3bf098d004e2038012803700141664015800a0b1a009c3fd0c9100460fe81ca800b0014007c0010b7d00360008448800b0014153800a801312ac3f040058002002400687e905360012004c00505361712002c0110002004c00787eb000a00043a286f10eb2122438e818f01ce1f841e7842500121ed4162805b049a0d542d182550ce50026212856908e600043a286990f4a15e415982d312ea172c2fa80ff0c220d4c1f382b5089e097443e801b0b62261c2608022800b00040078013000a25143da40058566000400787a50de200443ac811f0d321fac00985790e3a0b242398153003e10bc00486cf032617bc02387e313321f8407f83cf0ad2001403280b100ba03ca004c001003e1c743d286f1023e15e400487830cae0054217815308e6165c000869b0d320f3c14080650f9e00943ec8527073a155400d865b09be1032012c8790142113408640098e3a1e94378811f0d3615e4177812b04a602940048015802a1f82004c42f079e15a403280090335007e38e87a50de21d6408f85790f86007c3ac84e5009a10743d2811f0f06168c32b82d103aa1804301860f0a8a1884146813b07ea03fc082832b0fc20c04264401f883a0e5c3b387d8801f281c2e1872108ce10640098579003e1d243b588690fca03fc2b4842511ea0f9c3e9844f075e003c2d8401f88ce1ea408f80110eba1a9c35580130af2122442c87b902a60bec3f283cf0ad2109400d858d132e23d41f383530fa6113c26083af033a16c413b87c70f0e0ccc19b81b102ee23aa00dc5690a8d004e15880118022003400082a50fd1004615285c4801b161c005c0010d1d0026088800588460c2a000c025001a00241c380010b5a0b341638091001605ec00982f7130e0d5416782bd0576147c00280a713a6016427e8475073200440a8801b003e00a43d187810cb21f5a014c1510a1e00a42af810b01260484029877b13e61efa014c78f0b9e1e2a00fc7970fca042c044401b8f3e1f2c3de84930ef9004639f87490e861d042e7873c800b0bdc1678387130e10ac2ec85ad000a004400f80290f461bbc00d87908053054403b80e702ca1b944d685e6803f1e5c37a86710fc9004e05580a713a6016427e84750732124400987950fa21f1434587da8027170401d87d2801700340128009058e02441c38001090a002c2c3857905ee261c1aa8945057a004c014801f079e194c074847508c614141c083cb063e14ca00fc2f7059e0e1c4c3842b0bb216b4016801f007a1e8c3c086310d9900f601e86c10da61b1c2af810b0a1e0eac029403d82a216a401e877714221dea00fc2cf05520c4412c803f0da61b0c35f86bb0a1e007a01fc259076216a401e80990e9e143c1de896e805b1e34364877d0f9a025c04e4029870e261c21585d905ee144415487330d0e1cdc397831104b201fa009c18d01d2004400987a30dde1e443f2801b923a1e02008c6db0e921cdc39a88390e85002e0128009058e003400080ab012a002c00d87468017002c0558133012200442e0803c8023170403e400b80de1f42004c00b004a000400480110316274c02c84fd01d20e6415385ad0fa21fbc1d187db0f8a12441a583170606104c31d84e505461d6a008c00900160094006800100220a9c00dc1510fa21b44043807b07621ac42f385ed0172175c4f4878500f2282c3db89750f4d004600482a70266002c012800d00021f443688747090e01ec0c38063132204a4151803710361e1412c87a700d2096c3ad4009800200942d6800d090a0024008801b015e012c2158579008a0bac2ec86ef0f9a143c08e80290f820eac20e802d0fae0f041f68827089e16c416789c70bee0a9414d82790b1a222409e8757121e070c493402d8756143c0a8848306960bf418b817f0f02016c1aa83f304a61ecc18985970ff217d42fc86450c6620742a0852e80530094000800d05d61f3428786950d2e01140a8816b09d6139c33a866f059e271c2fa85cd0c22198c501805b058a1ecc2cb82b50b4e09742ab887d0536008e33d82f0803700940088151001200042d6800b001a0f5c00d842b0af201142ec84df01ce1bac37a839b0046093c37483ab0606))) (q (ReplayFast.packedGroup 6 0x1c419284450412000c0da800d00920bd400880170032007410d8592803b00042c98223043a074c490401985ea001c0008593005202140d8801d1229005e17a8019002e24b449582870051005e0e481c710d9003615482a10026111400181b5000a1334038837f04120c9414282210b1e162c24484b9001a053400b8065070a135c29984f9000e0acc0448001009a131408b81b100220064012821f119a245448d8067010607a2012c1fb1175006642d891303a6244200bc4b9071e01a2006c4b901da27ac0344009801e0aa40008117001a004c2c5801509720084015801b000a0bdc15e80fd008610cc01e851f0032017400b80310996001c15d868d05520a842c785510066050c244837f029a135c01280570ac200041c5852900be119418085570112002408583e10c7e183402684c504de06c4016402580260014265837f091210cc021838d07c6009a00cc2a108660aa42a880130b1e049c012814f003210e407080eb1312011401d4019800a0bdc16784890026162c154808900021d643ae872f0e06054401b83b302e21d5c3aa847d0642011200bc021002a001417b82bd01fa0aec15084330552154400d80070056010c009858f000201743468017046200e200bc01b002a001417b82bb00420af407e804300ba005c150843305521544009858b09721224015858f0002006403a866d06a20e340a18039822e00ce0448001009a13140d888dd005b217c13388d103a2210a015c015086600140218021007a004c2c582a105521c1c02a804f028a016407e80470036001c02e806d0d1a037403a866d08ae114c22e835105860e342d782f4804305240a38013014e0aa414180bd0b1e0a8421980050002005400d82b3001e154417b82bb013e00cc0ac804d098a06c446e80070112068c015802103a22122010c929114e06ec033801d0c0e248c0d284bb02bd004e037802d007203fc02d80210026005415082a90002051c0a480730036001c04480010082168c02588e511c616943a487a900a61e1a025c1c300962132016c0390042004c00a82a1055210cc0448005000216fc2fd8355028e00b4028403980720084009801505420aa4044800100de018c03084d5036e01ce10c804c80df0aa404f4063800201340d884c480c3024c030826d04ce247a030c8d304d2233a02dc015128a003a01cc2a105520014000874d007100d64b8800e8043005400fc2b90002016a009c013017a006c03b801505420aa4000804d022e13142df805b00d606c412385790972075c0c888e68027006c03b800505520a1411080150866000402685bf00d61cec10c84890af212e42ca822f03be06b4010801f017600d400981430679007600e806703760d64040405b811a16fa028c8dd11d209a4476404b84d22142009c0ef0026026a020c70f03621c2201fc5bf070e261c11e8976805f000410c804d002900ae0158913038621b2015c1d1038a216a014c0010f5616ec3d240278ade012c11984ac8033116c22b80750031008600283cf00420c1420283fd050a076c0178203068e0f0c26783d30ade101c2ca868e80430014014805b0332009c0148021080a0ff40ef83410412014417f8001005601040a58001007d014622d845707aa014406f8075002d01060c9803e805300ac014812307fa10141a2844b03ba0aac24a806080530ff42028345068600ac013802900020224039800703ba07fc03c801500f60994020806300de0d64356407b8542076203cc001031e064c15580e311e20052039c4c300f2078c03e406f8ff6200413587fe80c72024414826b10410106412880704d6207a013c027080a0ff402082030689010620283fd03be0d040728029086a01ca014c01b005100fe1e78813102a02b4401402988ae112c039800706e90066204840507aa0062012c04f007d006602080168027004c00c8063005220f2009c0250025018e03180f9003101a639884ed0175018e07c80ce80b7076c03f405385b6065a026c08f0b7d01260a0809880731af42ca4033837e10e40a482aa805303240618832804b031c0434013819603440664007814e06cc3408005008600042df868f091215e4024804d040216440528063002a12e4035883f0b3e0af4019800708f2014c1ad84d909ae00a40124007800216fc244804d040200543478579107e0af400280a50b3e00cc03582b909721a040d980a70026012403185910086224c25484ad06d200e40128007055205240a2814b022e03f420881c1071e0edc02d873a800f02240028001031e001c08388c50a9a230a012c1e5004900e601c81bc804b045c012843880c70004030c08b0b7d0136000868f009216fc2bc85950866151c00981b30d02022400280070099012600085bf0d1e15e402184bd0b1e0184280807b002a0afc15c85e509320122026c04d00d2152446b893f04da2422026c54d0a9602a404e4013802606fc0028043000216fc3478015091215e41c382f7057a0b8c25c82ab09fe10cc050885506d60d94055805f079e12a2009c001002616fc34780a101460ff421783c90af212240028001002a11ec1c382f7057a1c1425c4013800201bc03d800b0b7e045c244804300c6005402684b903ee004a056c3d9001101360028043009a20fc1c382bd01570dac24640a9928609b446c40a7800216fc000868f06aa) (q (ReplayFast.packedGroup 3 0x2c04682cf0006022423385c30dea0fe43a44005800a1d12003c2e90029001604480010de226c43f540038542004c0028003003e098a001c015000a004c00382a9088a1c1c19282210006000400481910136030401f80b28013000403540078552000c003802f04b1001e00d8009000e07d400a82bb0069002600d80130b1e0aa40ac8009001a0524011809e801b006c21982a90006002400a82a1013600040ac8089000a003c04a809706aa045c2628647032a263a004c0150002000c0c889450b7d000e00a800306aa003a001c015056610cc0028043004200f405e80130b1e0a841548001005600241108285099a) (ReplayFast.packedGroup 0 0x85bf00160234003800b011a0b3c00180010012001404840098d5e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14717 : (runProg 6 (evenMask 217) (s14717,get4 s14717 0) p14717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h32 h56 h64 h78 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s14717 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6094,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1108,(R u107 Z2229 107),Z3508⟩,⟨⟨Z270,Z6865,Z270,Z270⟩,(R u94 Z1352 94),(R u45 (R u43 Z2394 43) 45),(R Z4160 u78 78)⟩,⟨⟨Z466,Z7409,Z466,Z466⟩,Z1731,(R u113 Z2712 113),(R (R Z5071 u78 78) u126 126)⟩,⟨Z775,Z2025,(R u107 Z3042 107),(R (R Z5545 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6518,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1152,(R u107 Z2269 107),Z3658⟩,⟨⟨Z330,Z6934,Z330,Z330⟩,(R u92 Z1449 92),(R u113 Z2507 113),(R (R Z4579 u32 32) u96 96)⟩,⟨⟨(R u43 Z531 43),Z7541,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1819 107),(R u56 Z2790 56),(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126)⟩,⟨Z883,(R u56 Z2055 56),(R u109 Z3150 109),(R (R Z5665 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z6743,Z139,Z139⟩,Z1198,(R u45 Z2309 45),Z3716⟩,⟨⟨Z356,Z7159,Z356,Z356⟩,(R u94 Z1501 94),(R u113 Z2551 113),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z593,Z7819,Z593,Z593⟩,Z1884,(R u64 (R u56 Z2849 56) 64),(R (R Z5270 u32 32) u96 96)⟩,⟨Z990,Z2084,(R u64 (R u56 Z3275 56) 64),(R (R Z5755 u32 32) u96 96)⟩⟩,⟨⟨⟨Z190,Z6798,Z190,Z190⟩,Z1287,(R u109 Z2327 109),Z3861⟩,⟨⟨Z387,(R Z7302 u16 16),Z387,Z387⟩,Z1610,(R u56 Z2645 56),(R (R Z4969 u32 32) u96 96)⟩,⟨(R (R Z692 u16 16) u30 30),Z1967,Z2975,(R (R Z5421 u32 32) u96 96)⟩,⟨Z1034,Z2180,Z3436,(R (R Z5774 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6218,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 Z1126 94),(R u107 Z2234 107),Z3540⟩,⟨⟨Z285,Z6872,Z285,Z285⟩,Z1374,(R u109 (R u107 Z2420 107) 109),(R (R Z4474 u32 32) u96 96)⟩,⟨⟨Z477,Z7429,Z477,Z477⟩,Z1771,(R u113 Z2720 113),(R (R (R Z5105 u32 32) u78 78) u96 96)⟩,⟨Z812,Z2032,(R u64 Z3063 64),(R (R Z5550 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6694,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1173,(R u107 Z2273 107),Z3675⟩,⟨⟨Z336,Z6959,Z336,Z336⟩,(R u92 Z1459 92),(R u113 Z2512 113),(R (R (R Z4583 u32 32) u96 96) u126 126)⟩,⟨⟨(R u107 Z548 107),Z7557,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1859,Z2827,(R (R Z5176 u78 78) u126 126)⟩,⟨Z931,Z2060,Z3237,(R (R (R Z5670 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z159,(R Z6765 u16 16),Z159,Z159⟩,(R u56 Z1208 56),(R u109 Z2313 109),Z3735⟩,⟨⟨Z363,(R Z7186 u16 16),Z363,Z363⟩,(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R u113 Z2555 113),(R (R Z4860 u32 32) u96 96)⟩,⟨(R u92 Z605 92),Z1890,(R u64 (R u56 Z2857 56) 64),(R (R (R Z5275 u32 32) u96 96) u126 126)⟩,⟨Z996,(R Z2096 u120 120),Z3325,(R (R Z5760 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6810,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1316,(R u45 Z2334 45),Z3876⟩,⟨⟨Z397,(R Z7309 u16 16),Z397,Z397⟩,Z1614,Z2663,(R (R Z5012 u32 32) u96 96)⟩,⟨(R (R Z697 u16 16) u30 30),Z1981,Z2988,(R (R Z5465 u32 32) u96 96)⟩,⟨Z1067,Z2203,Z3452,(R (R Z5780 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6252 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 Z1138 94),(R u107 Z2241 107),Z3591⟩,⟨⟨(R Z298 u78 78),Z6889,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u92 Z1392 92),Z2479,(R (R Z4560 u32 32) u96 96)⟩,⟨⟨Z505,Z7489,Z505,Z505⟩,Z1779,(R u56 Z2749 56),(R Z5135 u78 78)⟩,⟨(R (R Z827 u78 78) u96 96),Z2043,(R u92 Z3094 92),(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,Z6717,Z87,Z87⟩,Z1182,(R u107 Z2277 107),Z3683⟩,⟨⟨Z346,Z6978,Z346,Z346⟩,(R (R u92 Z1464 92) u96 96),(R u113 Z2518 113),Z4628⟩,⟨⟨Z559,Z7619,Z559,Z559⟩,Z1864,Z2833,(R (R Z5212 u32 32) u96 96)⟩,⟨Z941,(R u56 Z2065 56),(R Z3260 u128 128),(R (R Z5710 u32 32) u96 96)⟩⟩,⟨⟨⟨Z174,(R Z6777 u16 16),Z174,Z174⟩,(R u56 Z1220 56),(R u109 Z2317 109),Z3758⟩,⟨⟨Z372,Z7210,Z372,Z372⟩,Z1583,(R u49 Z2576 49),(R (R Z4865 u32 32) u96 96)⟩,⟨(R u45 Z622 45),(R u109 Z1931 109),(R u49 Z2902 49),(R (R Z5342 u32 32) u96 96)⟩,⟨Z1005,(R u109 (R u107 Z2139 107) 109),Z3392,(R (R Z5765 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6823,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 (R u92 Z1334 92) 94),(R u45 Z2338 45),Z3885⟩,⟨⟨Z403,(R Z7379 u16 16),Z403,Z403⟩,(R Z1619 u96 96),(R Z2676 u120 120),(R (R Z5016 u32 32) u96 96)⟩,⟨(R Z748 u16 16),Z1991,Z2999,(R (R Z5470 u32 32) u96 96)⟩,⟨Z1095,(R u43 Z2214 43),Z3458,(R (R Z5787 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6332,Z35,Z35⟩,Z1148,(R u43 Z2249 43),Z3652⟩,⟨⟨Z309,Z6905,Z309,Z309⟩,(R u92 Z1442 92),(R Z2485 u128 128),(R (R Z4570 u32 32) u96 96)⟩,⟨⟨(R Z511 u78 78),Z7507,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u43 Z1792 43),(R (R Z2781 u120 120) u126 126),(R (R (R Z5150 u32 32) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2049,(R u45 Z3121 45),(R (R Z5616 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6732 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R u45 Z2301 45),Z3708⟩,⟨⟨Z351,(R Z7056 u16 16),Z351,Z351⟩,(R u94 Z1493 94),(R u49 Z2528 49),(R (R Z4774 u32 32) u96 96)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z7673,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1876,(R u56 Z2841 56),(R (R Z5258 u32 32) u96 96)⟩,⟨Z985,Z2076,(R u64 (R u56 Z3266 56) 64),(R (R (R Z5715 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z182,Z6788,Z182,Z182⟩,(R (R Z1252 u96 96) u120 120),(R u109 Z2323 109),Z3773⟩,⟨⟨(R Z379 u16 16),Z7278,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1588,(R u113 Z2614 113),(R Z4918 u78 78)⟩,⟨(R u109 Z659 109),Z1962,Z2949,(R (R Z5377 u32 32) u96 96)⟩,⟨(R u92 Z1026 92),Z2175,Z3399,(R (R Z5769 u32 32) u96 96)⟩⟩,⟨⟨⟨Z261,Z6833,Z261,Z261⟩,(R u94 (R u92 Z1344 92) 94),(R u109 Z2360 109),(R (R Z4084 u32 32) u96 96)⟩,⟨⟨(R u65 Z437 65),Z7399,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2681,(R (R (R Z5063 u32 32) u78 78) u96 96)⟩,⟨Z758,Z2018,(R u107 Z3031 107),(R (R Z5522 u32 32) u96 96)⟩,⟨Z1101,(R u43 Z2224 43),Z3464,Z6012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6170 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1111,(R u107 Z2230 107),Z3514⟩,⟨⟨Z272,Z6869,Z272,Z272⟩,Z1353,(R u45 (R u43 Z2395 43) 45),(R (R Z4214 u32 32) u96 96)⟩,⟨⟨Z471,Z7411,Z471,Z471⟩,Z1742,(R u113 Z2713 113),(R (R (R Z5078 u32 32) u78 78) u96 96)⟩,⟨Z776,Z2026,(R u107 Z3044 107),(R (R Z5546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6638,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1153,(R u107 Z2270 107),Z3660⟩,⟨⟨Z333,Z6942,Z333,Z333⟩,(R u92 Z1453 92),(R u113 Z2508 113),(R (R Z4580 u32 32) u96 96)⟩,⟨⟨(R u107 Z542 107),Z7547,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1828 107),(R u56 Z2795 56),(R (R (R Z5156 u32 32) u78 78) u96 96)⟩,⟨Z897,Z2056,(R u109 Z3151 109),(R (R Z5666 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z6750,Z141,Z141⟩,Z1201,(R u45 Z2310 45),Z3719⟩,⟨⟨Z357,(R Z7176 u16 16),Z357,Z357⟩,Z1518,(R u113 Z2552 113),(R (R Z4839 u32 32) u96 96)⟩,⟨⟨(R u92 Z597 92),Z7835,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1885,(R u64 (R u56 Z2851 56) 64),(R (R Z5271 u32 32) u96 96)⟩,⟨Z992,Z2086,(R u64 (R u56 Z3278 56) 64),(R (R Z5756 u32 32) u96 96)⟩⟩,⟨⟨⟨Z192,Z6800,Z192,Z192⟩,Z1302,(R u109 Z2328 109),Z3866⟩,⟨⟨Z388,(R Z7303 u16 16),Z388,Z388⟩,Z1611,(R u56 Z2646 56),(R (R Z4981 u32 32) u96 96)⟩,⟨(R Z693 u16 16),Z1969,Z2976,(R (R Z5433 u32 32) u96 96)⟩,⟨(R u92 Z1035 92),Z2198,Z3437,(R (R Z5776 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6234 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 Z1132 94),(R u107 Z2238 107),Z3543⟩,⟨⟨Z292,Z6874,Z292,Z292⟩,Z1375,(R u109 (R u107 Z2421 107) 109),(R (R Z4476 u32 32) u96 96)⟩,⟨⟨Z478,Z7430,Z478,Z478⟩,Z1772,(R u113 Z2726 113),(R (R (R Z5117 u32 32) u78 78) u96 96)⟩,⟨Z821,Z2034,(R u92 Z3082 92),(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6713,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1175,(R u107 Z2274 107),Z3679⟩,⟨⟨Z340,Z6967,Z340,Z340⟩,(R (R u92 Z1460 92) u96 96),(R u113 Z2513 113),(R (R (R Z4584 u32 32) u96 96) u126 126)⟩,⟨⟨(R u107 Z551 107),Z7567,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1861,Z2828,(R (R Z5181 u78 78) u126 126)⟩,⟨Z932,(R u56 Z2061 56),Z3250,(R (R Z5671 u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,(R Z6767 u16 16),Z160,Z160⟩,(R u56 Z1211 56),(R u109 Z2314 109),Z3738⟩,⟨⟨Z365,Z7188,Z365,Z365⟩,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R u113 Z2556 113),(R (R Z4861 u32 32) u96 96)⟩,⟨(R u92 Z608 92),(R u45 Z1892 45),(R u64 (R u56 Z2858 56) 64),(R (R Z5276 u32 32) u96 96)⟩,⟨Z999,(R Z2098 u120 120),Z3339,(R (R Z5761 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6812,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1317,(R u45 Z2335 45),Z3879⟩,⟨⟨Z399,(R Z7314 u16 16),Z399,Z399⟩,Z1616,Z2668,(R (R Z5013 u32 32) u96 96)⟩,⟨Z724,Z1983,Z2992,(R (R Z5466 u32 32) u96 96)⟩,⟨Z1071,Z2204,Z3454,(R (R (R Z5781 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6266 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 Z1139 94),(R u43 Z2244 43),Z3595⟩,⟨⟨(R Z299 u78 78),Z6895,(R Z299 u78 78),(R Z299 u78 78)⟩,(R u92 Z1394 92),(R Z2482 u128 128),(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R Z506 u78 78),Z7496,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1780,(R u56 Z2750 56),(R (R (R Z5138 u32 32) u78 78) u96 96)⟩,⟨(R (R Z829 u78 78) u96 96),Z2044,(R u92 Z3098 92),(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6719,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1183,(R u107 Z2278 107),Z3684⟩,⟨⟨Z347,Z6979,Z347,Z347⟩,Z1466,(R u113 Z2520 113),(R Z4644 u126 126)⟩,⟨⟨Z565,Z7663,Z565,Z565⟩,Z1866,(R Z2836 u120 120),(R (R Z5225 u32 32) u96 96)⟩,⟨Z962,(R u56 Z2066 56),(R Z3261 u128 128),(R (R Z5711 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,Z6779,Z176,Z176⟩,Z1230,(R u109 Z2319 109),Z3760⟩,⟨⟨(R Z375 u16 16),Z7213,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1584,(R u113 Z2602 113),(R (R (R Z4866 u32 32) u96 96) u126 126)⟩,⟨(R u45 Z628 45),Z1939,(R u113 Z2928 113),(R (R Z5363 u32 32) u96 96)⟩,⟨Z1008,(R u109 (R u107 Z2140 107) 109),Z3393,(R (R (R Z5766 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6824,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 Z1338 94),(R u45 Z2339 45),Z3886⟩,⟨⟨Z404,(R Z7384 u16 16),Z404,Z404⟩,(R Z1622 u96 96),(R Z2677 u120 120),(R (R Z5018 u32 32) u96 96)⟩,⟨(R Z749 u16 16),Z1993,(R u43 Z3009 43),(R (R (R Z5471 u32 32) u96 96) u126 126)⟩,⟨Z1096,(R u43 Z2216 43),Z3460,(R (R (R Z5788 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6476,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1149,(R u43 Z2250 43),Z3653⟩,⟨⟨Z310,Z6914,Z310,Z310⟩,(R u92 Z1443 92),(R Z2486 u128 128),(R (R Z4572 u32 32) u96 96)⟩,⟨⟨Z512,Z7508,Z512,Z512⟩,(R u43 Z1793 43),(R (R Z2784 u120 120) u126 126),(R (R (R Z5151 u32 32) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2050,(R u109 Z3143 109),(R (R Z5653 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6734,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R u45 Z2303 45),Z3710⟩,⟨⟨Z352,Z7083,Z352,Z352⟩,(R u94 Z1494 94),(R u49 Z2530 49),(R (R Z4789 u32 32) u96 96)⟩,⟨⟨(R Z589 u28 28),Z7674,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1877,(R u64 (R u56 Z2842 56) 64),Z5265⟩,⟨Z986,Z2077,(R u64 Z3267 64),(R (R Z5716 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,Z6793,Z185,Z185⟩,(R (R Z1253 u96 96) u120 120),(R u109 Z2324 109),Z3826⟩,⟨⟨Z380,Z7279,Z380,Z380⟩,Z1589,(R u113 Z2616 113),(R (R Z4927 u32 32) u96 96)⟩,⟨(R u109 Z660 109),Z1964,Z2958,(R (R Z5379 u32 32) u96 96)⟩,⟨(R u92 Z1029 92),Z2176,Z3432,(R (R Z5771 u32 32) u96 96)⟩⟩,⟨⟨⟨Z262,Z6834,Z262,Z262⟩,(R u94 (R u92 Z1345 92) 94),(R (R Z2381 u78 78) u126 126),Z4092⟩,⟨⟨(R u65 Z440 65),Z7400,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u49 Z2682 49),(R Z5064 u78 78)⟩,⟨Z772,Z2020,(R u107 Z3033 107),(R (R Z5542 u32 32) u96 96)⟩,⟨Z1102,(R u43 Z2225 43),Z3465,Z6034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6172 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1114,(R u107 Z2232 107),Z3517⟩,⟨⟨Z276,Z6870,Z276,Z276⟩,Z1360,(R u109 (R u107 Z2409 107) 109),(R (R Z4216 u32 32) u96 96)⟩,⟨⟨Z472,Z7419,Z472,Z472⟩,Z1756,(R u113 Z2718 113),(R (R (R Z5092 u32 32) u78 78) u96 96)⟩,⟨Z808,Z2028,(R u107 Z3045 107),(R (R Z5548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6646,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1159,(R u107 Z2271 107),Z3671⟩,⟨⟨Z334,Z6947,Z334,Z334⟩,(R u92 Z1454 92),(R u113 Z2509 113),(R (R (R Z4581 u32 32) u96 96) u126 126)⟩,⟨⟨(R u107 Z545 107),Z7552,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1833,(R u56 Z2796 56),(R (R Z5163 u78 78) u126 126)⟩,⟨Z929,(R u56 Z2057 56),(R u64 Z3169 64),(R (R Z5667 u32 32) u96 96)⟩⟩,⟨⟨⟨Z148,Z6758,Z148,Z148⟩,(R u56 Z1205 56),(R u45 Z2311 45),Z3721⟩,⟨⟨Z359,(R Z7182 u16 16),Z359,Z359⟩,(R u94 Z1550 94),(R u113 Z2553 113),(R (R Z4849 u32 32) u96 96)⟩,⟨(R u92 Z599 92),Z1887,(R u56 Z2853 56),(R (R Z5272 u32 32) u96 96)⟩,⟨Z993,Z2090,(R u64 (R u56 Z3281 56) 64),(R (R Z5758 u32 32) u96 96)⟩⟩,⟨⟨⟨Z193,Z6801,Z193,Z193⟩,Z1304,Z2329,Z3874⟩,⟨⟨Z392,(R Z7305 u16 16),Z392,Z392⟩,Z1612,(R u56 Z2647 56),(R (R Z4992 u32 32) u96 96)⟩,⟨(R (R Z694 u16 16) u30 30),Z1972,Z2986,(R (R Z5444 u32 32) u96 96)⟩,⟨Z1038,Z2201,Z3439,(R (R (R Z5777 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6236 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1135 94),(R u107 Z2239 107),Z3570⟩,⟨⟨(R Z295 u78 78),Z6878,(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1385 u28 28),(R Z2457 u16 16),(R (R Z4516 u32 32) u96 96)⟩,⟨⟨Z495,Z7474,Z495,Z495⟩,Z1774,(R u56 Z2737 56),(R Z5124 u78 78)⟩,⟨(R (R Z824 u78 78) u96 96),Z2038,(R u92 Z3087 92),(R (R Z5609 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6714,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1177,(R u107 Z2275 107),Z3680⟩,⟨⟨Z343,Z6976,Z343,Z343⟩,(R (R u92 Z1461 92) u96 96),(R u113 Z2515 113),(R (R Z4588 u32 32) u96 96)⟩,⟨⟨(R u107 Z556 107),Z7570,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1862,Z2830,(R (R Z5190 u78 78) u126 126)⟩,⟨Z933,Z2062,Z3255,(R (R Z5708 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z6768 u16 16),Z161,Z161⟩,(R u56 Z1214 56),(R u109 Z2315 109),Z3741⟩,⟨⟨Z366,Z7203,Z366,Z366⟩,(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R u113 Z2557 113),(R (R Z4862 u32 32) u96 96)⟩,⟨(R u92 Z610 92),(R u45 Z1899 45),(R u64 (R u56 Z2860 56) 64),(R (R Z5317 u32 32) u96 96)⟩,⟨Z1001,(R u45 (R u43 Z2103 43) 45),Z3372,(R (R Z5762 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6813,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1327,(R u45 Z2336 45),Z3881⟩,⟨⟨Z400,(R Z7318 u16 16),Z400,Z400⟩,Z1617,Z2669,(R (R Z5014 u32 32) u96 96)⟩,⟨(R Z746 u16 16),Z1986,(R Z2994 u126 126),(R (R Z5467 u32 32) u96 96)⟩,⟨Z1076,Z2205,Z3455,(R (R Z5782 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6286 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1141 94),(R u43 Z2245 43),Z3620⟩,⟨⟨Z300,(R Z6901 u16 16),Z300,Z300⟩,(R u92 Z1395 92),Z2483,(R (R Z4566 u32 32) u96 96)⟩,⟨⟨(R Z508 u78 78),Z7505,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1782,Z2770,(R (R (R Z5148 u32 32) u78 78) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2046,(R Z3099 u128 128),(R (R Z5614 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6725,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1184,(R u45 Z2299 45),Z3688⟩,⟨⟨Z349,Z7017,Z349,Z349⟩,(R Z1489 u30 30),(R u113 Z2521 113),(R (R Z4741 u32 32) u96 96)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z7669,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1869,(R Z2837 u120 120),(R (R Z5237 u32 32) u96 96)⟩,⟨Z983,(R u56 Z2068 56),(R Z3262 u128 128),(R (R Z5712 u32 32) u96 96)⟩⟩,⟨⟨⟨Z178,Z6781,Z178,Z178⟩,(R (R Z1249 u96 96) u120 120),(R u109 Z2320 109),Z3763⟩,⟨⟨(R Z377 u16 16),Z7232,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1585,(R u113 Z2605 113),(R (R Z4867 u32 32) u96 96)⟩,⟨(R u45 Z634 45),Z1943,Z2942,(R (R Z5375 u32 32) u96 96)⟩,⟨(R Z1014 u28 28),(R u109 (R u107 Z2141 107) 109),Z3394,(R (R Z5767 u32 32) u96 96)⟩⟩,⟨⟨⟨Z244,Z6825,Z244,Z244⟩,(R u94 Z1339 94),(R u109 Z2356 109),(R (R Z4012 u32 32) u96 96)⟩,⟨⟨Z405,(R Z7388 u16 16),Z405,Z405⟩,(R Z1623 u96 96),(R Z2679 u120 120),(R (R (R Z5019 u32 32) u96 96) u126 126)⟩,⟨Z750,Z1994,(R u43 Z3018 43),(R (R Z5472 u32 32) u96 96)⟩,⟨Z1098,(R u43 Z2222 43),Z3462,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6477,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1150,(R u43 Z2251 43),Z3654⟩,⟨⟨Z320,(R Z6920 u16 16),Z320,Z320⟩,(R u92 Z1447 92),(R u49 Z2505 49),(R (R Z4577 u32 32) u96 96)⟩,⟨⟨(R u43 Z519 43),Z7517,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1815 107),(R (R Z2786 u120 120) u126 126),(R (R (R Z5152 u32 32) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u56 Z2052 56),(R u109 Z3145 109),(R (R Z5663 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6736,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1194,(R u45 Z2306 45),Z3712⟩,⟨⟨Z353,Z7090,Z353,Z353⟩,(R u94 Z1495 94),(R u113 Z2549 113),(R (R Z4803 u32 32) u96 96)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z7676,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1880,(R u56 Z2844 56),(R (R Z5268 u32 32) u96 96)⟩,⟨Z988,Z2080,(R u64 (R u56 Z3269 56) 64),(R (R Z5753 u32 32) u96 96)⟩⟩,⟨⟨⟨Z188,Z6794,Z188,Z188⟩,Z1254,(R u109 Z2325 109),Z3829⟩,⟨⟨Z385,(R Z7293 u16 16),Z385,Z385⟩,Z1591,(R u113 Z2617 113),(R (R Z4942 u32 32) u96 96)⟩,⟨(R u109 Z663 109),Z1965,Z2960,(R (R (R Z5380 u32 32) u96 96) u126 126)⟩,⟨(R u92 Z1030 92),Z2177,Z3433,(R (R (R Z5772 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z263,Z6863,Z263,Z263⟩,(R u94 (R u92 Z1346 92) 94),(R u45 (R u43 Z2383 43) 45),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨Z455,Z7405,Z455,Z455⟩,(R u113 (R u65 Z1720 65) 113),(R u49 Z2688 49),(R Z5066 u78 78)⟩,⟨Z773,Z2021,(R u107 Z3035 107),(R (R Z5543 u32 32) u96 96)⟩,⟨Z1105,(R u107 Z2226 107),Z3467,(R Z6037 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6206,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u94 Z1123 94),(R u107 Z2233 107),Z3524⟩,⟨⟨Z283,Z6871,Z283,Z283⟩,Z1371,(R u109 (R u107 Z2419 107) 109),(R (R Z4332 u32 32) u96 96)⟩,⟨⟨Z475,Z7428,Z475,Z475⟩,Z1768,(R u113 Z2719 113),(R Z5094 u78 78)⟩,⟨Z810,Z2029,Z3052,(R (R (R Z5549 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6658,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1160,(R u107 Z2272 107),Z3672⟩,⟨⟨Z335,Z6954,Z335,Z335⟩,(R u92 Z1455 92),(R u113 Z2511 113),(R (R (R Z4582 u32 32) u96 96) u126 126)⟩,⟨⟨(R u107 Z547 107),Z7553,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1858,(R u56 Z2797 56),(R (R Z5170 u78 78) u126 126)⟩,⟨Z930,(R u56 Z2059 56),(R Z3183 u30 30),(R (R Z5669 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R Z6764 u16 16),Z158,Z158⟩,Z1207,(R u45 Z2312 45),Z3733⟩,⟨⟨Z360,(R Z7184 u16 16),Z360,Z360⟩,(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R u113 Z2554 113),(R (R Z4859 u32 32) u96 96)⟩,⟨(R u92 Z603 92),Z1888,(R u64 (R u56 Z2855 56) 64),(R (R Z5274 u32 32) u96 96)⟩,⟨Z995,Z2093,Z3318,(R (R (R Z5759 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6806,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1315,(R u45 Z2333 45),Z3875⟩,⟨⟨Z394,(R Z7308 u16 16),Z394,Z394⟩,Z1613,Z2662,(R (R Z5002 u32 32) u96 96)⟩,⟨(R (R Z695 u16 16) u30 30),Z1975,Z2987,(R (R Z5464 u32 32) u96 96)⟩,⟨Z1065,Z2202,Z3451,(R (R Z5778 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6250 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 Z1136 94),(R u107 Z2240 107),Z3572⟩,⟨⟨(R Z297 u78 78),(R Z6885 u16 16),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u92 Z1391 92),Z2476,(R (R Z4556 u32 32) u96 96)⟩,⟨⟨Z501,Z7475,Z501,Z501⟩,Z1778,(R u56 Z2748 56),(R (R (R Z5128 u32 32) u78 78) u96 96)⟩,⟨(R (R Z826 u78 78) u96 96),Z2041,(R u92 Z3093 92),(R (R Z5610 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6715 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1178,(R u107 Z2276 107),Z3682⟩,⟨⟨Z344,Z6977,Z344,Z344⟩,(R (R u92 Z1462 92) u96 96),(R u113 Z2516 113),Z4626⟩,⟨⟨(R u107 Z557 107),Z7574,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1863,Z2831,(R (R Z5198 u32 32) u96 96)⟩,⟨Z934,(R u56 Z2063 56),(R Z3258 u128 128),(R (R Z5709 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,(R Z6774 u16 16),Z172,Z172⟩,(R u56 Z1217 56),(R u109 Z2316 109),Z3756⟩,⟨⟨Z369,Z7204,Z369,Z369⟩,Z1572,(R u113 Z2558 113),(R (R Z4863 u32 32) u96 96)⟩,⟨Z613,(R u109 Z1918 109),(R u56 Z2863 56),(R (R Z5330 u32 32) u96 96)⟩,⟨Z1002,(R u109 (R u107 Z2129 107) 109),Z3378,(R (R Z5763 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6821,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1333 u28 28) u30 30),(R u45 Z2337 45),Z3884⟩,⟨⟨Z402,(R Z7338 u16 16),Z402,Z402⟩,Z1618,Z2674,(R (R Z5015 u32 32) u96 96)⟩,⟨(R Z747 u16 16),Z1990,(R Z2997 u126 126),(R (R Z5468 u32 32) u96 96)⟩,⟨Z1091,(R u43 Z2212 43),Z3456,(R (R (R Z5786 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6304,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1144,(R u43 Z2246 43),Z3632⟩,⟨⟨Z308,Z6903,Z308,Z308⟩,Z1412,(R Z2484 u128 128),(R (R Z4568 u32 32) u96 96)⟩,⟨⟨(R Z510 u78 78),Z7506,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u43 Z1789 43),Z2779,(R (R (R Z5149 u32 32) u78 78) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2048,(R u45 Z3115 45),(R (R (R Z5615 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6726,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,(R u45 Z2300 45),Z3707⟩,⟨⟨Z350,Z7019,Z350,Z350⟩,(R Z1490 u30 30),Z2522,(R (R (R Z4758 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z587 u16 16),Z7670,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1875,(R Z2838 u120 120),(R (R Z5248 u32 32) u96 96)⟩,⟨Z984,(R u56 Z2069 56),Z3263,(R (R Z5714 u32 32) u96 96)⟩⟩,⟨⟨⟨Z180,Z6787,Z180,Z180⟩,(R (R Z1251 u96 96) u120 120),(R u109 Z2322 109),Z3765⟩,⟨⟨(R Z378 u16 16),Z7233,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1586,(R u113 Z2613 113),(R (R (R Z4911 u32 32) u78 78) u96 96)⟩,⟨(R u109 Z657 109),Z1944,Z2946,(R (R Z5376 u32 32) u96 96)⟩,⟨(R u92 Z1017 92),Z2155,Z3395,(R (R Z5768 u32 32) u96 96)⟩⟩,⟨⟨⟨Z249,Z6826,Z249,Z249⟩,(R u94 Z1340 94),(R u109 Z2357 109),(R (R Z4082 u32 32) u96 96)⟩,⟨⟨(R u65 Z434 65),(R Z7393 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1624,(R Z2680 u120 120),(R (R Z5020 u32 32) u96 96)⟩,⟨Z756,Z2017,(R u107 Z3028 107),(R (R Z5511 u32 32) u96 96)⟩,⟨Z1099,(R u43 Z2223 43),Z3463,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6506,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1151,(R u43 Z2252 43),Z3656⟩,⟨⟨Z328,Z6933,Z328,Z328⟩,(R u92 Z1448 92),(R u113 Z2506 113),(R (R Z4578 u32 32) u96 96)⟩,⟨⟨(R u43 Z522 43),Z7520,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1818 107),Z2787,(R (R (R Z5154 u32 32) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2053,(R u109 Z3147 109),(R (R Z5664 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6742,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,(R u45 Z2308 45),Z3715⟩,⟨⟨Z354,Z7112,Z354,Z354⟩,(R u94 Z1496 94),(R u113 Z2550 113),(R (R Z4816 u32 32) u96 96)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z7680,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1882,(R u64 (R u56 Z2845 56) 64),(R (R Z5269 u32 32) u96 96)⟩,⟨Z989,Z2082,(R u64 (R u56 Z3272 56) 64),(R (R Z5754 u32 32) u96 96)⟩⟩,⟨⟨⟨Z189,Z6795,Z189,Z189⟩,Z1266,(R u109 Z2326 109),Z3830⟩,⟨⟨Z386,(R Z7295 u16 16),Z386,Z386⟩,Z1592,Z2628,(R (R Z4956 u32 32) u96 96)⟩,⟨(R u109 Z664 109),Z1966,Z2965,(R (R Z5381 u32 32) u96 96)⟩,⟨Z1031,Z2178,Z3434,(R (R Z5773 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z6864,Z267,Z267⟩,(R u92 Z1348 92),(R u45 (R u43 Z2393 43) 45),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨Z459,Z7406,Z459,Z459⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2708 113),(R Z5067 u78 78)⟩,⟨Z774,Z2022,(R u107 Z3037 107),(R (R Z5544 u32 32) u96 96)⟩,⟨Z1107,(R u107 Z2228 107),Z3498,Z6058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14717 ok14717)
