import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s20957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 116009215262728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 9740205143287027277830) (lf 113259361976336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34637904994343) (lf 846764700003172360) (lf 34637904994343) (lf 34637904994343)) (lf 53331750395977) (lf 8523833451)) (node (node (lf 44531361898509) (lf 954865381221548060) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 8560226080294565445652) (lf 64324987412517) (lf 64324987412517)) (lf 1777877) (lf 3408153)) (node (node (lf 86871553228934) (lf 112155286831156) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576082975) (lf 8560172059089269456956) (lf 34638576082975) (lf 34638576082975)) (lf 1990887) (lf 3178821))) (node (node (node (lf 1204359) (lf 426019) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 950349691261059092) (lf 1351817) (lf 1351817)) (lf 44535388872717) (lf 61029808201775)) (node (node (lf 10403045515) (lf 11677319192) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221931) (lf 8781496930589865377800) (lf 131403519221931) (lf 131403519221931)) (lf 8265082710607389065360) (lf 16443613373)) (node (node (lf 88520417992841) (lf 14227767324) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638710399019) (lf 1044938478381236284) (lf 34638710399019) (lf 34638710399019)) (lf 2056415) (lf 3178789)) (node (node (lf 12550627467) (lf 112155286831158) (lf 12550627467) (lf 12550627467)) (lf 4362592305) (lf 6778560549) (lf 3440975))) (node (node (node (lf 4630814725) (lf 1597504) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 950352991003951142) (lf 12550758539) (lf 12550758539)) (lf 130306960629957) (lf 8255348851)) (node (node (lf 13758505101) (lf 524312) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 7674692288364302270476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 121510330671253) (lf 1148555360443678942)) (node (node (lf 7674638256168252850312) (lf 900806791725056030) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610987) (lf 9002947946860493013028) (lf 138001528610987) (lf 138001528610987)) (lf 1843421) (lf 3309867)) (node (node (lf 105014166282383) (lf 109963645616186) (lf 105014166282383) (lf 105014166282383)) (lf 125908377215173) (lf 16577798375) (lf 3408225))) (node (node (node (lf 9597689991) (lf 837748699420655632) (lf 9597689991) (lf 9597689991)) (node (lf 15906349233) (lf 1062965522348212272) (lf 15906349233) (lf 15906349233)) (lf 131405666967695) (lf 16443547861)) (node (node (lf 96217938927759) (lf 1008901980485435420) (lf 96217938927759) (lf 96217938927759)) (node (lf 30240126951443) (lf 738678309751390228) (lf 30240126951443) (lf 30240126951443)) (lf 2023641) (lf 3547567)) (node (node (lf 46732801187861) (lf 11677384750) (lf 46732801187861) (lf 46732801187861)) (node (lf 1423172670715232284) (lf 8781496949281563050026) (lf 1423172670715232284) (lf 1423172670715232284)) (lf 1013431976714698912) (lf 3408183)) (node (node (lf 352291) (lf 112163608428616) (lf 352291) (lf 352291)) (lf 1646665) (lf 15638257865) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3244417) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 1004417075240370184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8560262142083443769480) (lf 1639370194860933196)) (node (node (lf 9731907717) (lf 139647641436176) (lf 9731907717) (lf 9731907717)) (node (lf 61027123601455) (lf 6936723444023752441864) (lf 61027123601455) (lf 61027123601455)) (lf 12396576851988690042896) (lf 2056435)) (node (node (lf 26939175837705) (lf 112155286831132) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299797) (lf 936838893184614436) (lf 64325524299797) (lf 64325524299797)) (lf 761939) (lf 3375389)) (node (node (lf 1261056275853262856) (lf 139646432968756) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216672799) (lf 8707800054874742849596) (lf 69823216672799) (lf 69823216672799)) (lf 1925315) (lf 3342661))) (node (node (node (lf 1335443) (lf 1335350) (lf 1335443) (lf 1335443)) (node (lf 1908873) (lf 950362885400789012) (lf 1908873) (lf 1908873)) (lf 100344237589254090412032012) (lf 140203773485263)) (node (node (lf 13624500363) (lf 426008) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 8707800026287440527368) (lf 131403519221903) (lf 131403519221903)) (lf 1008921229187940496) (lf 137455329968316)) (node (node (lf 114909770817679) (lf 783713200205316126) (lf 114909770817679) (lf 114909770817679)) (node (lf 94905178124558541550665770) (lf 1098992669026058320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2056395) (lf 3309861)) (node (node (lf 10478164980977407000588) (lf 1144024264971190326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1614019) (lf 16443613413) (lf 3391829))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 11879669901) (lf 950362886877184042) (lf 11879669901) (lf 11879669901)) (lf 8117504253868195217548) (lf 16846315699)) (node (node (lf 25840603766799) (lf 15033171992) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622097) (lf 6567707501054132387854) (lf 35737416622097) (lf 35737416622097)) (lf 9003002018649834406036) (lf 8523620417)) (node (node (lf 3422773267) (lf 10603724830) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029082) (lf 7231970444888118886438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 794719) (lf 3244337)) (node (node (lf 8191075032088930599054) (lf 116560715481146) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8412634141899923931268) (lf 16040911047) (lf 3539297))) (node (node (node (lf 10134610055) (lf 837748699420852240) (lf 10134610055) (lf 10134610055)) (node (lf 15906152589) (lf 1062972120223285308) (lf 15906152589) (lf 15906152589)) (lf 8781650092566125297862) (lf 7986798647)) (node (node (lf 113810124955787) (lf 109955995041820) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319406406334308386) (lf 936836693356052500) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 2023623) (lf 3162383)) (node (node (lf 14228299922) (lf 11677466670) (lf 14228299922) (lf 14228299922)) (node (lf 35738356244527) (lf 7674692308155511570480) (lf 35738356244527) (lf 35738356244527)) (lf 942181) (lf 3506491)) (node (node (lf 1400995) (lf 9371954905720602493000) (lf 1400995) (lf 1400995)) (lf 57729259970569) (lf 1925227) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 123158389325848) (lf 548883) (lf 548883)) (node (lf 1368229) (lf 950357387305697292) (lf 1368229) (lf 1368229)) (lf 5302214667) (lf 200118431940684)) (node (node (lf 1006739467) (lf 109955994845208) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 6936768480020026228744) (lf 61026049810471) (lf 61026049810471)) (lf 123709085573321) (lf 17114816747)) (node (node (lf 10035389073414974177288) (lf 524316) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716799950764670996) (lf 1071947981517602854) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 679963) (lf 3490077)) (node (node (lf 1946378259) (lf 14227767348) (lf 1946378259) (lf 1946378259)) (node (lf 140200551866527) (lf 8781713131959281877052) (lf 140200551866527) (lf 140200551866527)) (lf 7852597349) (lf 3457353))) (node (node (node (lf 872488965) (lf 12482723875) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 116010423418930) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 114912724082829) (lf 131407143362735)) (node (node (lf 15944059559941) (lf 139646432886808) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015105904783) (lf 720657313635139596) (lf 105015105904783) (lf 105015105904783)) (lf 1728707) (lf 134156258083004)) (node (node (lf 97317584773261) (lf 10603626526) (lf 97317584773261) (lf 97317584773261)) (node (lf 105016045559979) (lf 7674638258362913259556) (lf 105016045559979) (lf 105016045559979)) (lf 6510321749) (lf 3227943)) (node (node (lf 10478164998020038557708) (lf 14227767350) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 46734412161093) (lf 15369543845) (lf 3359063))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (node (lf 15906201765) (lf 1044951123436044330) (lf 15906201765) (lf 15906201765)) (lf 8707854109071898083468) (lf 64328208916533)) (node (node (lf 81604190059559036492267526) (lf 918821190502694940) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369129474381430800) (lf 6936741461720796839950) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 974937) (lf 3187075)) (node (node (lf 12013707411) (lf 8265096195010743402526) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 8781496947082539794470) (lf 35738222026805) (lf 35738222026805)) (lf 1843423) (lf 3195187)) (node (node (lf 123705863954577) (lf 954873077803057216) (lf 123705863954577) (lf 123705863954577)) (lf 5302198343) (lf 1908841) (lf 3342691))) (node (node (node (lf 13356032135) (lf 1143993478645465104) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280492531852) (lf 1062965523690389572) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 8781650092016033906830) (lf 17114783987)) (node (node (lf 7600770206283894702214) (lf 426012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102266595197074) (lf 7674593213570546450452) (lf 102266595197074) (lf 102266595197074)) (lf 6510288981) (lf 3408145)) (node (node (lf 1237015) (lf 116553870131252) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 9002857881465015205936) (lf 35738356211743) (lf 35738356211743)) (lf 942187) (lf 3277117)) (node (node (lf 1315106070263537698) (lf 9371954907919625748556) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 128106595147973) (lf 7449960523) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 950357387439915022) (lf 1368201) (lf 1368201)) (lf 13893197963) (lf 1941733)) (node (node (lf 9597722763) (lf 229400) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 7231970428395444469768) (lf 61026049777679) (lf 61026049777679)) (lf 114912724066449) (lf 16846332141)) (node (node (lf 79724190736521) (lf 954875276826345500) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503578646) (lf 1098976176351641650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1810643) (lf 3440927)) (node (node (lf 10671579283) (lf 102258876825654) (lf 10671579283) (lf 10671579283)) (lf 139650796044446) (lf 7315693637) (lf 3440973))) (node (node (node (lf 2483134469) (lf 123151745310784) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 950356289404665892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 130306155323589) (lf 1076488969238724782)) (node (node (lf 9731940491) (lf 109955995140120) (lf 9731940491) (lf 9731940491)) (node (lf 131404458746023) (lf 6936714439023520940044) (lf 131404458746023) (lf 131404458746023)) (lf 64327135043605) (lf 8523735103)) (node (node (lf 114910844690577) (lf 1144001175226859550) (lf 114910844690577) (lf 114910844690577)) (node (lf 138001394393267) (lf 7674692301558441803812) (lf 138001394393267) (lf 138001394393267)) (lf 6241820701) (lf 3162411)) (node (node (lf 10551960982613777399822) (lf 900822184887844922) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 97926681115941660810297348) (lf 7986864231) (lf 3440987))) (node (node (node (lf 1006706695) (lf 9663873040) (lf 1006706695) (lf 1006706695)) (node (lf 12685025445) (lf 950362887279837232) (lf 12685025445) (lf 12685025445)) (lf 100948774286038799349235726) (lf 16443662549)) (node (node (lf 113809185431691) (lf 10603446300) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 7674692289463813898254) (lf 11879702673) (lf 11879702673)) (lf 974871) (lf 3252619)) (node (node (lf 1220629) (lf 95661807009838) (lf 1220629) (lf 1220629)) (node (lf 11658630518499585720348) (lf 7010609518202224869418) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1843297) (lf 3424565)) (node (node (lf 123156108132496) (lf 1008922871206674496) (lf 123156108132496) (lf 123156108132496)) (lf 15503843527) (lf 197919140266056) (lf 3309929))) (node (node (node (lf 13745036271621) (lf 9664200720) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 6936615357632695353352) (lf 1433647) (lf 1433647)) (lf 44535523155985) (lf 2007257)) (node (node (lf 7600842271574514024582) (lf 442396) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834789) (lf 7674647256766074994708) (lf 33538661834789) (lf 33538661834789)) (lf 6510288921) (lf 3391763)) (node (node (lf 3691192343) (lf 954865381221548084) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956063) (lf 8560145037491505184828) (lf 69823350956063) (lf 69823350956063)) (lf 1925349) (lf 3408193)) (node (node (lf 1351813) (lf 123159530176596) (lf 1351813) (lf 1351813)) (lf 128107668906181) (lf 15906726091) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 950352988990685192) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 7969930299079227113608) (lf 16846250155)) (node (node (lf 9740205143287027277828) (lf 116557896908816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941189316623) (lf 936836692550746120) (lf 26941189316623) (lf 26941189316623)) (lf 44535388905489) (lf 8523833403)) (node (node (lf 26939175854089) (lf 1008908577555300380) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 9002947938064399990804) (lf 64324987412501) (lf 64324987412501)) (lf 15101272265) (lf 3424537)) (node (node (lf 1261021641035644936) (lf 116553870213172) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216705567) (lf 8707746011679214305340) (lf 69823216705567) (lf 69823216705567)) (lf 1892547) (lf 3195205))) (node (node (node (lf 1597575) (lf 548916) (lf 1597575) (lf 1597575)) (node (lf 1908901) (lf 950352989795991572) (lf 1908901) (lf 1908901)) (lf 59928820162573) (lf 69826438094895)) (node (node (lf 11476787339) (lf 102258474123288) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 7674701293364533772296) (lf 97318524477583) (lf 97318524477583)) (lf 941365585509941392) (lf 16443482301)) (node (node (lf 97316511015049) (lf 15033171996) (lf 97316511015049) (lf 97316511015049)) (node (lf 33539064487979) (lf 1062952876890751036) (lf 33539064487979) (lf 33539064487979)) (lf 1728715) (lf 3195173)) (node (node (lf 837756402512576650) (lf 123151745286198) (lf 837756402512576650) (lf 837756402512576650)) (lf 4362575921) (lf 15906709733) (lf 3457359))) (node (node (node (lf 9463472261) (lf 954873083104755784) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 950356289538883622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 121509793800333) (lf 7852679219)) (node (node (lf 918813498284261508) (lf 13690830872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 8560136003903971360780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134704470204565) (lf 1148555360443547838)) (node (node (lf 7674638256168252833928) (lf 918821190502973470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816351084699) (lf 6936741474914936373286) (lf 102816351084699) (lf 102816351084699)) (lf 14832804045) (lf 3326251)) (node (node (lf 105014032031895) (lf 112162668904506) (lf 105014032031895) (lf 105014032031895)) (lf 125908377247941) (lf 15638257863) (lf 3440993))) (node (node (node (lf 10134560903) (lf 9663905808) (lf 10134560903) (lf 10134560903)) (node (lf 15906250893) (lf 950362887414054962) (lf 15906250893) (lf 15906250893)) (lf 131405532717255) (lf 16443547861)) (node (node (lf 113810124972175) (lf 11677319196) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225610018867) (lf 792721505279934484) (lf 63225610018867) (lf 63225610018867)) (lf 1777815) (lf 3178761)) (node (node (lf 83418980840616371454885892) (lf 837765192497971246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548475) (lf 7674647272159237783600) (lf 1548475) (lf 1548475)) (lf 1013431976446263456) (lf 3424567)) (node (node (lf 417827) (lf 113263120072776) (lf 417827) (lf 417827)) (lf 44535120453701) (lf 1908965) (lf 3260781)))) (node (node (node (node (lf 548871) (lf 3277185) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 950340894631034892) (lf 11745419399) (lf 11745419399)) (lf 8560262142083443753096) (lf 200118431989860)) (node (node (lf 13490069641) (lf 86863432089624) (lf 13490069641) (lf 13490069641)) (node (lf 61026184060943) (lf 7674593206973476683784) (lf 61026184060943) (lf 61026184060943)) (lf 114912858317001) (lf 2056427)) (node (node (lf 44531361882121) (lf 113254932676636) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 1098968479770247204) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 3391773)) (node (node (lf 1261056275853246472) (lf 954873077803057204) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96114251527134608856825886) (lf 8781587031169715273788) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1990851) (lf 3375433))) (node (node (node (lf 1597587) (lf 548918) (lf 1597587) (lf 1597587)) (node (lf 1044931881714614408) (lf 116009483894820) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 100344827939109294114947084) (lf 140203773485231)) (node (node (lf 7453250302387237781643) (lf 139646432870424) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 8781587002582412951560) (lf 105015105904807) (lf 105015105904807)) (lf 696403) (lf 137455329837244)) (node (node (lf 114910844559503) (lf 6862972508620426952734) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124558541550665754) (lf 6936723459416915230756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1663131) (lf 3326245)) (node (node (lf 10478164998020038606868) (lf 13690830902) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1630403) (lf 15906676933) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1008922877850550356) (lf 11074117765) (lf 11074117765)) (node (lf 15906250923) (lf 950363986388828202) (lf 15906250923) (lf 15906250923)) (lf 8707800064226900869260) (lf 9224480056519836713138)) (node (node (lf 43432789811215) (lf 1144037459110920216) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381430800) (lf 846764700405825550) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 9002984002601856041108) (lf 211114689036352)) (node (node (lf 82814444134824463330082835) (lf 109961766567966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150619963546) (lf 7674692302657953431590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 778319) (lf 3260721)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412670170696942895236) (lf 16040911015) (lf 3162467))) (node (node (node (lf 11208351879) (lf 9664102416) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 1071972722408276028) (lf 15906349197) (lf 15906349197)) (lf 8191291231262545068174) (lf 2023667)) (node (node (lf 113810124955783) (lf 112155286732828) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031301390908245950482) (lf 1098966279941685268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1630359) (lf 3244303)) (node (node (lf 116558232961156) (lf 116559910174766) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244511) (lf 8560136023695180660784) (lf 35738356244511) (lf 35738356244511)) (lf 827459) (lf 3178813)) (node (node (lf 1466531) (lf 113263388508236) (lf 1466531) (lf 1466531)) (lf 57729796874249) (lf 7449976939) (lf 3211631)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 950340894765252622) (lf 11208532105) (lf 11208532105)) (lf 13893214411) (lf 15906726093)) (node (node (lf 2885787659) (lf 112155286536216) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585067) (lf 7674638242969750470664) (lf 61027123585067) (lf 61027123585067)) (lf 114912858284177) (lf 17114816699)) (node (node (lf 10035389090457605750796) (lf 927851479636181020) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638307680295) (lf 846770199171924010) (lf 34638307680295) (lf 34638307680295)) (lf 614427) (lf 3522845)) (node (node (lf 1946378251) (lf 15033172020) (lf 1946378251) (lf 1946378251)) (node (lf 140200551768223) (lf 9003074060844199149628) (lf 140200551768223) (lf 140200551768223)) (lf 7047258181) (lf 3539273))) (node (node (node (lf 2483101701) (lf 12482797626) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 127557510103144) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 130305886871749) (lf 140203773255855)) (node (node (lf 42333143965709) (lf 102258876825624) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746027) (lf 6936642381429482881036) (lf 131404458746027) (lf 131404458746027)) (lf 1990867) (lf 2089087)) (node (node (lf 114909770817677) (lf 837756396002263070) (lf 114909770817677) (lf 114909770817677)) (node (lf 105016045559963) (lf 7674647265562168016932) (lf 105016045559963) (lf 105016045559963)) (lf 6510321741) (lf 3260711)) (node (node (lf 1302559) (lf 15033172022) (lf 1302559) (lf 1302559)) (lf 46734143692805) (lf 1892455) (lf 3424599))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (node (lf 12684976269) (lf 1062965521945559082) (lf 12684976269) (lf 12684976269)) (lf 1695823) (lf 1675403390463279156)) (node (node (lf 81605370723237347941498886) (lf 927828389891653660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369129474381430800) (lf 6936768483318561112078) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 729111) (lf 3195139)) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 9002857875967457067046) (lf 35738222026781) (lf 35738222026781)) (lf 1827023) (lf 3227955)) (node (node (lf 10805821584) (lf 13422362688) (lf 10805821584) (lf 10805821584)) (lf 13893181639) (lf 197919140266084) (lf 3178857))) (node (node (node (lf 7305658333200028598407) (lf 837748699823554576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877965000844) (lf 1062965524495695952) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1712209) (lf 17114783975)) (node (node (lf 7600842263877932630150) (lf 139646432870428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053390676130) (lf 6936768486617095995412) (lf 133053390676130) (lf 133053390676130)) (lf 5973385289) (lf 3440913)) (node (node (lf 1677910035) (lf 442420) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956087) (lf 9002947954557074407474) (lf 69823350956087) (lf 69823350956087)) (lf 876611) (lf 3162431)) (node (node (lf 1315106069256880132) (lf 139651667968076) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 128107132035271) (lf 7449960491) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 950362884998135822) (lf 1908903) (lf 1908903)) (lf 8634004080183119200394) (lf 1941709)) (node (node (lf 10403029131) (lf 86865713807384) (lf 10403029131) (lf 10403029131)) (node (lf 61027123585039) (lf 7674692286165279014920) (lf 61027123585039) (lf 61027123585039)) (lf 123709085556881) (lf 16846332093)) (node (node (lf 88520417992845) (lf 13690830876) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512784544503480342) (lf 855787294031331388) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1810635) (lf 3473695)) (node (node (lf 10671579275) (lf 12482723894) (lf 10671579275) (lf 10671579275)) (lf 139650795946142) (lf 7315693605) (lf 3457357))) (node (node (node (lf 4630618117) (lf 524323) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 950357388916310052) (lf 12550791339) (lf 12550791339)) (lf 114912724033677) (lf 1144045712696787118)) (node (node (lf 112709673787531) (lf 112155286831128) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 6936723446222775697420) (lf 131403384938639) (lf 131403384938639)) (lf 102762974726248130400632900) (lf 115457101795695841518534718)) (node (node (lf 6493974569610265067656) (lf 837756396404949022) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015911276715) (lf 8560136017098110894116) (lf 105015911276715) (lf 105015911276715)) (lf 6241755165) (lf 3195179)) (node (node (lf 10551960982613777367054) (lf 918836583665762362) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 97926681115943859833552900) (lf 7449927719) (lf 3539291))) (node (node (node (lf 2617319431) (lf 1143993478645219344) (lf 2617319431) (lf 2617319431)) (node (lf 11879620749) (lf 1004406082808283184) (lf 11879620749) (lf 11879620749)) (lf 100949364644900102929432590) (lf 16443662549)) (node (node (lf 87420906365063) (lf 95661135872028) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 8560136005003482988558) (lf 11879702673) (lf 11879702673)) (lf 103367511432038938879508502) (lf 3293443)) (node (node (lf 29139004497941) (lf 11677368366) (lf 29139004497941) (lf 29139004497941)) (node (lf 1423172670715281460) (lf 7674692304856976687146) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 12986944728738600517712) (lf 3506485)) (node (node (lf 15033704592) (lf 14227767360) (lf 15033704592) (lf 15033704592)) (lf 13893165191) (lf 197919140249672) (lf 3342697))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 7674485120582419595272) (lf 26941189349415) (lf 26941189349415)) (lf 53331750412361) (lf 1908953)) (node (node (lf 1187857) (lf 900822184887795740) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 8560136008302017871892) (lf 33538661834773) (lf 33538661834773)) (lf 5973286937) (lf 3227925)) (node (node (lf 3691241495) (lf 12482723892) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148527) (lf 8707718990081450033212) (lf 34638576148527) (lf 34638576148527)) (lf 1990885) (lf 3440961)) (node (node (lf 1876133) (lf 9371954912317672259668) (lf 1876133) (lf 1876133)) (lf 128106595131529) (lf 15906726059) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 950362884595482632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560226109437932765320) (lf 15772246187)) (node (node (lf 9731907719) (lf 123154966773776) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060967) (lf 6936714436824497684488) (lf 61026184060967) (lf 61026184060967)) (lf 53331750395921) (lf 8255266875)) (node (node (lf 44531361898505) (lf 12482723868) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661720085) (lf 801730904363253796) (lf 33538661720085) (lf 33538661720085)) (lf 1843417) (lf 3473689)) (node (node (lf 10330573011789929414664) (lf 123151745286196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307647519) (lf 8781532987974186729532) (lf 34638307647519) (lf 34638307647519)) (lf 1892515) (lf 3227973))) (node (node (node (lf 1204363) (lf 1597492) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 950356288330924052) (lf 1450121) (lf 1450121)) (lf 59928551661581) (lf 13503584176538450182190)) (node (node (lf 13624270987) (lf 4295393304) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 7674728314962298044424) (lf 131403519221927) (lf 131403519221927)) (lf 1008921229322190992) (lf 15906611389)) (node (node (lf 114908697059465) (lf 1144037459110920220) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 1071960076145508412) (lf 34638576115755) (lf 34638576115755)) (lf 2056403) (lf 3227941)) (node (node (lf 33537050976269) (lf 524342) (lf 33537050976269) (lf 33537050976269)) (lf 1441187619047702576) (lf 16443580645) (lf 3211601))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (node (lf 11879669925) (lf 950356289807319082) (lf 11879669925) (lf 11879669925)) (lf 130305886822541) (lf 16443662515)) (node (node (lf 1171471) (lf 1144026463994478616) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 8707709956493916209164) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9003002018649834406084) (lf 1148555359906676926)) (node (node (lf 1204243) (lf 954849988058808350) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 6936768496512700645414) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1810645) (lf 3178801)) (node (node (lf 105014032031887) (lf 9371864826031473524794) (lf 105014032031887) (lf 105014032031887)) (lf 8412670172896167502018) (lf 15638257831) (lf 3473761))) (node (node (node (lf 11208302727) (lf 783705503489703952) (lf 11208302727) (lf 11208302727)) (node (lf 12684927117) (lf 1044951124644003900) (lf 12684927117) (lf 12684927117)) (lf 131405532717199) (lf 2023543)) (node (node (lf 113811198713999) (lf 102258474123292) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439150206995) (lf 801728704534691860) (lf 32439150206995) (lf 32439150206995)) (lf 1728711) (lf 3293449)) (node (node (lf 10000416900) (lf 102266258800686) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 7010609521500759752752) (lf 1564735) (lf 1564735)) (lf 843877) (lf 3359035)) (node (node (lf 1351843) (lf 116561655005256) (lf 1351843) (lf 1351843)) (lf 57729796874309) (lf 15638241481) (lf 3309933)))) (node (node (node (node (lf 155659) (lf 3342721) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 950349690724188172) (lf 15503581351) (lf 15503581351)) (lf 1663051) (lf 1639370194860933196)) (node (node (lf 900799099506311300) (lf 3489890328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34637770743847) (lf 6936741458422261956616) (lf 34637770743847) (lf 34637770743847)) (lf 123709085573325) (lf 2056379)) (node (node (lf 44533509398541) (lf 116553870213148) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363464594523139899412) (lf 765703206855852070) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1007709) (lf 3440925)) (node (node (lf 1269787) (lf 13422362676) (lf 1269787) (lf 1269787)) (node (lf 105015911243935) (lf 8707908141265799938108) (lf 105015911243935) (lf 105015911243935)) (lf 8929278100447367282850) (lf 3408201))) (node (node (node (lf 7158066364012550996100) (lf 1597494) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 116009618112550) (lf 1400875) (lf 1400875)) (lf 114912724082885) (lf 140203773452495)) (node (node (lf 1155085) (lf 4295409688) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 9002947931467330224136) (lf 96218744414351) (lf 96218744414351)) (lf 679955) (lf 137454792966332)) (node (node (lf 88520417976457) (lf 783713200876404766) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550600218) (lf 6936741473815424745508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2056347) (lf 3162407)) (node (node (lf 10478164998020038606860) (lf 1144026463994478646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1663171) (lf 15906676901) (lf 3490133))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 12684976293) (lf 950367284923760682) (lf 12684976293) (lf 12684976293)) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 43433863553039) (lf 17046683672) (lf 43433863553039) (lf 43433863553039)) (node (lf 167130062790702) (lf 6936714440123032567822) (lf 167130062790702) (lf 167130062790702)) (lf 9003002017000365523092) (lf 211114689036352)) (node (node (lf 10134659219) (lf 112160789856286) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 8560136018197622521894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1040479) (lf 3326257)) (node (node (lf 8191210140627843104910) (lf 9371954898024021098554) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8412670172895966150788) (lf 15503777959) (lf 3228003))) (node (node (node (lf 13355835527) (lf 1143993478645448720) (lf 13355835527) (lf 13355835527)) (node (lf 846773498378748044) (lf 1071979319478042684) (lf 846773498378748044) (lf 846773498378748044)) (lf 8781650092566125297806) (lf 2089207)) (node (node (lf 113811198828687) (lf 113254932578332) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031319405306755432466) (lf 7674584206371291693076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2023575) (lf 3293455)) (node (node (lf 116558232961156) (lf 123156980039726) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 8707709976285125509168) (lf 69823350956091) (lf 69823350956091)) (lf 876647) (lf 3195197)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (lf 99135164195684672269221896) (lf 7315742763) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 123158389325852) (lf 1106053) (lf 1106053)) (node (lf 15637733541) (lf 950349690858405902) (lf 15637733541) (lf 15637733541)) (lf 15772262603) (lf 1941739)) (node (node (lf 1812062219) (lf 113254932381720) (lf 1812062219) (lf 1812062219)) (node (lf 61026049810447) (lf 7674647250169005228040) (lf 61026049810447) (lf 61026049810447)) (lf 123709085573265) (lf 16846315707)) (node (node (lf 10035389090457605750792) (lf 954873077803057180) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11437260579116744491030) (lf 1071950180540858410) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1007643) (lf 3359007)) (node (node (lf 3959660571) (lf 1144037459110920244) (lf 3959660571) (lf 3959660571)) (node (lf 105015844126878) (lf 9003083068043453907004) (lf 105015844126878) (lf 105015844126878)) (lf 7047258149) (lf 3375437))) (node (node (node (lf 4630585349) (lf 13087752250) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 129756533358700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 112713566560397) (lf 1144045712696983758)) (node (node (lf 81000833945388945089052676) (lf 12482723864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 7674512144379207122956) (lf 131403384971407) (lf 131403384971407)) (lf 1728659) (lf 8523833407)) (node (node (lf 97317584773257) (lf 86865714003998) (lf 97317584773257) (lf 97317584773257)) (node (lf 103916399648939) (lf 7010609514903689986084) (lf 103916399648939) (lf 103916399648939)) (lf 6510321693) (lf 3309863)) (node (node (lf 10551960965571011592206) (lf 1144037459110920246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 46734412128261) (lf 7449944167) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 17046986878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349227) (lf 1071972721200316458) (lf 15906349227) (lf 15906349227)) (lf 61028331806735) (lf 13724904574675183108148)) (node (node (lf 87420906365067) (lf 954849988058529820) (lf 87420906365067) (lf 87420906365067)) (node (lf 167130062790672) (lf 7010609502809062080526) (lf 167130062790672) (lf 167130062790672)) (lf 974919) (lf 3219847)) (node (node (lf 12013756563) (lf 123155906297886) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 9002947947960004640806) (lf 33539064504349) (lf 33539064504349)) (lf 2089183) (lf 3277107)) (node (node (lf 15033704606) (lf 13690830912) (lf 15033704606) (lf 15033704606)) (lf 15503794375) (lf 1621353597059760200) (lf 3211625))) (node (node (node (lf 1122313) (lf 102264245534736) (lf 1122313) (lf 1122313)) (node (lf 1062952877562298508) (lf 6936606350433440595976) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 44535523156041) (lf 2023657)) (node (node (lf 7600842271574581174410) (lf 109955995058204) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133052920774802) (lf 7674638249566820237332) (lf 133052920774802) (lf 133052920774802)) (lf 5973385241) (lf 3457297)) (node (node (lf 2080579607) (lf 139646432886836) (lf 2080579607) (lf 2080579607)) (node (lf 35738356146207) (lf 7231979464182001549372) (lf 35738356146207) (lf 35738356146207)) (lf 106994141370981130044981282) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 123159127523406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114912455614601) (lf 16040960235) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 11678277678) (lf 1597573) (lf 1597573)) (node (lf 15637733513) (lf 950373880114577422) (lf 15637733513) (lf 15637733513)) (lf 1679437) (lf 1957999)) (node (node (lf 11476770955) (lf 1008893184392282136) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 8560136001704948105224) (lf 97318524510375) (lf 97318524510375)) (lf 123709085524113) (lf 16846266557)) (node (node (lf 97316511015053) (lf 954876376337989660) (lf 97316511015053) (lf 97316511015053)) (node (lf 1531963) (lf 882808891795603516) (lf 1531963) (lf 1531963)) (lf 2056413) (lf 3490079)) (node (node (lf 12550660251) (lf 1144016568389681206) (lf 12550660251) (lf 12550660251)) (lf 1144019321196232862) (lf 7852564549) (lf 3359055))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 950362886474530852) (lf 11745452171) (lf 11745452171)) (lf 121510062301325) (lf 1144045712428351662)) (node (node (lf 9731940485) (lf 116553870213144) (lf 9731940485) (lf 9731940485)) (node (lf 131404458745999) (lf 6936768482219049484300) (lf 131404458745999) (lf 131404458745999)) (lf 102762089264516544363790356) (lf 140204578824383)) (node (node (lf 7674638247921714299016) (lf 102265185058846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015911276699) (lf 8707709969688055742500) (lf 105015911276699) (lf 105015911276699)) (lf 15101305045) (lf 3244331)) (node (node (lf 105014166282395) (lf 1008908577555349562) (lf 105014166282395) (lf 105014166282395)) (lf 117111747322053) (lf 6912794663) (lf 3318163))) (node (node (node (lf 2617368583) (lf 79168327090192) (lf 2617368583) (lf 2617368583)) (node (lf 15906250917) (lf 1044951123838697520) (lf 15906250917) (lf 15906250917)) (lf 131405666967755) (lf 2007269)) (node (node (lf 96216999387271) (lf 837765192095219740) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450129) (lf 8707709957593427836942) (lf 1450129) (lf 1450129)) (lf 1777875) (lf 3326211)) (node (node (lf 46731190542357) (lf 837765192095285294) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423172670715281436) (lf 8560136020396645777450) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 1013431976714764496) (lf 3522869)) (node (node (lf 303139) (lf 15033172032) (lf 303139) (lf 303139)) (lf 15503777927) (lf 15638257865) (lf 3178861))) (node (node (node (lf 9739988966106397196292) (lf 112159850332176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941189349391) (lf 6936642379230459625480) (lf 26941189349391) (lf 26941189349391)) (lf 44535523123217) (lf 135256306680024)) (node (node (lf 9346855575561) (lf 918836583665713180) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 8707709960891962720276) (lf 64325524299827) (lf 64325524299827)) (lf 15101272277) (lf 3277077)) (node (node (lf 10671546515) (lf 1144016568389681204) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 8781505966376422457404) (lf 34638576148511) (lf 34638576148511)) (lf 1876131) (lf 3522881)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 128107668971721) (lf 16846282987) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 950373879711924232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 13490004103) (lf 9371954874934276915216) (lf 13490004103) (lf 13490004103)) (node (lf 34637904994319) (lf 7674584199774221926408) (lf 34637904994319) (lf 34637904994319)) (lf 53331750363153) (lf 2089211)) (node (node (lf 44533509398543) (lf 109955995140124) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325524299813) (lf 846766900637040676) (lf 64325524299813) (lf 64325524299813)) (lf 1777865) (lf 3522841)) (node (node (lf 1261056275853262868) (lf 524340) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216672815) (lf 8560226102284798001212) (lf 69823216672815) (lf 69823216672815)) (lf 1990891) (lf 3293509))) (node (node (node (lf 1597579) (lf 442403) (lf 1597579) (lf 1597579)) (node (lf 1908913) (lf 950357387842568212) (lf 1908913) (lf 1908913)) (lf 100344827939109294114947140) (lf 13503516619794991923246)) (node (node (lf 11476885643) (lf 116553870114840) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 8560226073697495678984) (lf 131404458762415) (lf 131404458762415)) (lf 1008921229322158224) (lf 137455329968348)) (node (node (lf 97317584773263) (lf 17046683676) (lf 97317584773263) (lf 97317584773263)) (node (lf 94902964506261946789871642) (lf 1098981673909780540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1728667) (lf 3260709)) (node (node (lf 10478020865789331144716) (lf 13422362678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 565315) (lf 15638241477) (lf 3375445))) (node (node (node (lf 13221568645) (lf 1008918479804039244) (lf 13221568645) (lf 13221568645)) (node (lf 12685025451) (lf 950357389318963242) (lf 12685025451) (lf 12685025451)) (lf 8707854109071898132676) (lf 16577880243)) (node (node (lf 43431850270727) (lf 14227767320) (lf 43431850270727) (lf 43431850270727)) (node (lf 1450033) (lf 9002947933666353479692) (lf 1450033) (lf 1450033)) (lf 8117540287063797563540) (lf 1148553160883421374)) (node (node (lf 3422724115) (lf 1008893184392560670) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 7010609516003201613862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1810637) (lf 3211569)) (node (node (lf 105014031999119) (lf 113262180548666) (lf 105014031999119) (lf 105014031999119)) (lf 7822338331541218279556) (lf 16577847527) (lf 3514795))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 15906349221) (lf 1062965523153518652) (lf 15906349221) (lf 15906349221)) (lf 131405532684431) (lf 8523800631)) (node (node (lf 96217938911371) (lf 4295393308) (lf 96217938911371) (lf 96217938911371)) (node (lf 92484965266054652776169490) (lf 846764700808478740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1728663) (lf 3244301)) (node (node (lf 116558232961156) (lf 1008901980485582894) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 7231970450385677025328) (lf 35738356244535) (lf 35738356244535)) (lf 876645) (lf 3391803)) (node (node (lf 1368227) (lf 123158724870216) (lf 1368227) (lf 1368227)) (lf 44535120437257) (lf 1908937) (lf 3342701)))) (node (node (node (node (lf 548875) (lf 1008913528579162128) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 950352989259120652) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5302231115) (lf 1639370194860933196)) (node (node (lf 1138699) (lf 4295196696) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 7674611221371986198536) (lf 25841409253391) (lf 25841409253391)) (lf 114912858316945) (lf 17114816755)) (node (node (lf 44533509398537) (lf 123151745286172) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950764785684) (lf 846768000148668454) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 761883) (lf 3473693)) (node (node (lf 2080612379) (lf 13690830900) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866543) (lf 8781695117560772362300) (lf 140200551866543) (lf 140200551866543)) (lf 7315726437) (lf 3424585))) (node (node (node (lf 1089541) (lf 1008913531397734458) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 116009886548010) (lf 58827831894059) (lf 58827831894059)) (lf 130306155323595) (lf 140203773452463)) (node (node (lf 15944059559947) (lf 442392) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 6936615359831718608908) (lf 131403384971431) (lf 131403384971431)) (lf 1745107) (lf 1126034063100707004)) (node (node (lf 114908697043081) (lf 86865042898974) (lf 114908697043081) (lf 114908697043081)) (node (lf 105016045559987) (lf 6936768495413189017636) (lf 105016045559987) (lf 105016045559987)) (lf 9224371956932425629850) (lf 3211559)) (node (node (lf 85837127663780156267462668) (lf 13825065014) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1613893) (lf 16443547845) (lf 3539285))) (node (node (node (lf 11074183301) (lf 1144030866671910996) (lf 11074183301) (lf 11074183301)) (node (lf 11476967565) (lf 950373881993625642) (lf 11476967565) (lf 11476967565)) (lf 8707854107422429315212) (lf 64329148440629)) (node (node (lf 43433863667727) (lf 900806791724777500) (lf 43433863667727) (lf 43433863667727)) (node (lf 167129056133136) (lf 6936723447322287325198) (lf 167129056133136) (lf 167129056133136)) (lf 729159) (lf 25770590272)) (node (node (lf 10403094675) (lf 113260301500446) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 8707709970787567370278) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3162419)) (node (node (lf 8191210140077751713934) (lf 139650460008506) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630279) (lf 9076870068535266164902) (lf 3309923))) (node (node (node (lf 11208417415) (lf 9664118800) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877965000868) (lf 950373883738456132) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 8781650092566125265038) (lf 2023655)) (node (node (lf 6420178585566483398790) (lf 116553870114844) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133603213598867) (lf 6936723450620822208532) (lf 133603213598867) (lf 133603213598867)) (lf 9076798002143725928598) (lf 3375377)) (node (node (lf 14228299908) (lf 139649654702126) (lf 14228299908) (lf 14228299908)) (node (lf 35738356211759) (lf 8781496952580097933360) (lf 35738356211759) (lf 35738356211759)) (lf 942183) (lf 3244349)) (node (node (lf 1315079680977813508) (lf 123158993305676) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 99135754527527676485877768) (lf 8255299691) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 1335324) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 950352989393338382) (lf 1450151) (lf 1450151)) (lf 13758980235) (lf 15906676941)) (node (node (lf 2885804043) (lf 116553869918232) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585063) (lf 7010609499510527197192) (lf 61027123585063) (lf 61027123585063)) (lf 123709085556937) (lf 16846250171)) (node (node (lf 10035389090457605734408) (lf 13422362652) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512784544503578662) (lf 846773497706807344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 104576584825608356753915930) (lf 3408159)) (node (node (lf 3959676955) (lf 17046683700) (lf 3959676955) (lf 3959676955)) (node (lf 139650796044462) (lf 9003056057440805912656) (lf 139650796044462) (lf 139650796044462)) (lf 7852630117) (lf 3391821))) (node (node (node (lf 1409392645) (lf 123151745286179) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 950352990869733412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 130305886871693) (lf 1144045712696983726)) (node (node (lf 9887797105876965343236) (lf 1144016568389681176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 846764700271607820) (lf 105015105872015) (lf 105015105872015)) (lf 1744981) (lf 8523800639)) (node (node (lf 114909770817673) (lf 10603642910) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648923) (lf 7231970443788607258660) (lf 103916399648923) (lf 103916399648923)) (lf 6241820749) (lf 3326247)) (node (node (lf 10551960982613777399830) (lf 17046683702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 97926681079912863791333380) (lf 7047274535) (lf 3391835))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (node (lf 15906201741) (lf 1098994318964588586) (lf 15906201741) (lf 15906201741)) (lf 100949364644900102929465414) (lf 2007283)) (node (node (lf 96216999387275) (lf 1008893184392282140) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450159) (lf 7231970431693979353102) (lf 1450159) (lf 1450159)) (lf 581655) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221977629) (lf 6936768498711723900970) (lf 35738221977629) (lf 35738221977629)) (lf 1826975) (lf 3375413)) (node (node (lf 123156108132496) (lf 13825065024) (lf 123156108132496) (lf 123156108132496)) (lf 13490512007) (lf 1621353597059760200) (lf 3228009))) (node (node (node (lf 13745036271623) (lf 9371783738148436525072) (lf 13745036271623) (lf 13745036271623)) (node (lf 1062952877964951692) (lf 7674476113383164837896) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 53331750412365) (lf 2007273)) (node (node (lf 7600842271574581174406) (lf 113254932594716) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1089973376418857106) (lf 6936777493816350752788) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6510288969) (lf 3522833)) (node (node (lf 1677910023) (lf 102258876825652) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956079) (lf 7674701321951836094524) (lf 69823350956079) (lf 69823350956079)) (lf 1892581) (lf 3375425)) (node (node (lf 10773348927598900822020) (lf 139651802185806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 128107132035269) (lf 16846266603) (lf 3228021)))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (node (lf 1450149) (lf 116009215361044) (lf 1450149) (lf 1450149)) (lf 59928820162629) (lf 61030076637231)) (node (node (lf 13624254603) (lf 10603446296) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 8707709954294892953608) (lf 97318524510351) (lf 97318524510351)) (lf 1008921229322191048) (lf 16443613405)) (node (node (lf 114908697059469) (lf 13825064988) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638710399027) (lf 936852087324147772) (lf 34638710399027) (lf 34638710399027)) (lf 1810587) (lf 3522847)) (node (node (lf 12550627475) (lf 109955995140150) (lf 12550627475) (lf 12550627475)) (lf 35738356260913) (lf 7852564517) (lf 3408207))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1004406082002976804) (lf 15772016811) (lf 15772016811)) (lf 130306155323533) (lf 1990771)) (node (node (lf 112709673787525) (lf 123151745286168) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010555477762724118670) (lf 7231970430594467725324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 102762974726248130400632852) (lf 140204310388927)) (node (node (lf 7674638256168252850316) (lf 9371783745845017919518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015911211163) (lf 8781496945983028166692) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 3260715)) (node (node (lf 105014166282391) (lf 12482773050) (lf 105014166282391) (lf 105014166282391)) (lf 125907840344261) (lf 16040927463) (lf 3375457))) (node (node (node (lf 4765048839) (lf 79168461307920) (lf 4765048839) (lf 4765048839)) (node (lf 12685025421) (lf 1044957720908464176) (lf 12685025421) (lf 12685025421)) (lf 131405666967751) (lf 2007253)) (node (node (lf 113809185431687) (lf 900815587817930780) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 8781496933888400261134) (lf 32439284441139) (lf 32439284441139)) (lf 1777863) (lf 3350935)) (node (node (lf 46732801155093) (lf 95661807026222) (lf 46732801155093) (lf 46732801155093)) (node (lf 1423171021246464028) (lf 8707709972986590625834) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 1013431976714764448) (lf 3359031)) (node (node (lf 319523) (lf 17046683712) (lf 319523) (lf 319523)) (lf 8486430125394151096454) (lf 1908967) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 9371864802941729341456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060971) (lf 7674512142180183867400) (lf 61026184060971) (lf 61026184060971)) (lf 53331750412305) (lf 2056315)) (node (node (lf 26939175854093) (lf 927843783054671900) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 8781496937186935144468) (lf 29140480991253) (lf 29140480991253)) (lf 14564368585) (lf 3375385)) (node (node (lf 10671546503) (lf 109955995140148) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705591) (lf 7674728343549600366652) (lf 69823216705591) (lf 69823216705591)) (lf 1925351) (lf 3547567)) (node (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 128107132035209) (lf 16040943819) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p20957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd046024c27843e2a4c1088a8b05c62aac142895a90cb29dc171821f152629ec09e80ff05062192612c1c1150530161088a8b184a0944126824f03f2081c1898aa303be0b8c6138c05155a190c17681450d5e15140b64c2794ee2a6c53f81a511e130463e982111516088c55385b704a22aa42c785d2840f30941118aa704222a2c2db81df05c60ba45fd82e70ad215c43218a7f00122ab402782070e5a094412786d1155229dc3ee8c10984b08445458223154e16dc3a786d10fba1f4c128824f155229dc2c785d507c2184420e842517f22a92611c1c701dd30860ef827904060814189805d15460ac453d46038c0614ba169cbff05a5307e25b84b9154a30761d48441888a0f321ddc3a70b3a12e41dd4433888210cc29747078ffe1d3a370c6e10e0d303e32a841d181d304e2f585b50c1615d43ee87ff0f951ac615c8aa28d531aa428e86b0981f12dc25c83cd154930361d483cc981701c42774c078fde1fe21aec5ed03c2024c212835c97fb20043a34bf384f2087c54981e5050a0a0c5558a7b17d3028c31e435d97d208d2171c35d05c6087c0f28bf3151e2ff454a821104462f6c5538c0b153609941338a771552024c2f6858f180e08d2605c31d05e60bc43228151155a0c2453f4bfd97e62a3c1ae82e305be0c8c54d826504ce29dc55480930bda2a3c10f821104462a2c5ed8aa70b6e080c5fe823497e707e41ae82e304a209341278aa9153629dc5f98a9505f6302c17e82df14fe2ab41088223181e2a2c55385b70406163c39b8c098c221b7e36f87e697e70d74171831d03ca2fcc0a88a7f06122ab432282f297e70d74171831d03ca0bc23c0c7ff0e590d760ef8c0885c7304c1ae8a950422088c5458aa70b6e07e43c0824d04a2093c54d8aa905f60bf42c78a7f155a0b8c606800b074e15cc1028aa50e5a2f34368841d17e50b8e2b882e30406306e39686d10fba182a606c223154e2aa42c78211151616dc606820318071cb43688c02981b088c5538aa90b1e084454585b706262a8c60186d10e5a1f2c2ba85e9180a081402e8a7a980b087c0f280a30562090c1a08c0c98071f4c2e9478184462a9c1088a8b0b6e304c1ae8a95151e300c60082e30e761b54397820500161e04554858f0fa11e061088a8b04462a9c2db8c13151e300439d86d50e5e081400580010e721b441ae8a9503f2087c549826704d22a6c53b82fb05fa29fc5568781154a186c5e647818f02164c60283bb096e05ba602c76b0e8a30141ab80b3059530663508aa8982f1b6439847d18eda17b43a185750dbe1f4260ac6a11559304e1ae8a95043e302c1088bda98231834607c41d084a2f345524c0b84f2087c54981e518162a8c1088a8b050a0a0c5558a7b0c02028c1218331068207e41278a9b05f60bf453f8aad04a2303653b8a9b15260e8c55486ad0a8e2f344ea84251549302e10f8a93050230261088a8a8edb17b4119435d86ba29fc10f81e50eda2a3c108822315162f6c5538c010b6e2e7439c86450da22ab43e985918b22174a2fcc5f70bf214ba601ca8f043e300a3b6c35d14fe05440f282f1049a2a6c0a8804f043e2a4c0f2833b04822a8c1cf876d0b1600b402b821104462a2c55382810b6e08141668bff8e5a1ffc3a2476d83ca2e721aec21f15262ffc547824d049e2a6c53b81a506122ab41088a8b18120cec5518281073e0b343a386d50eda0d72604c64503ca0bca5ffc22d043e08441118bdb154e2ffc55485ed0b1e08cc603c7390da21f745d94bff843e2a4c1338269153629dc5ff87390da21d141d182cc980b0e8c1ae4c038422088c5458bdb154e16dc101872f0daa1cec600cbff046629dc2f6826915512ffe049823097fb1cbc400873a97f7051c1734359834a024c1ac823117ea1daa5fcc3a900a616c41e44bf78752014c2d883ca97eb1ffc39c44518e5e20043a8444b88a2146c2254bf38fba183a3c2c6e70ff61e125f8c7e117df1fec3924bed8b3600f40fb4beb8db21f342ba4be98c1a1ce43ff87dc97cf078402e828f04092f963778be3900e1c5207bc5ab0d4d03d607a801f01ed2f865438a9b060a29fa440cbe317c221f423a888097c721ec4f0847913c52f86241847d13d52f7e054852e886f17d41d684370b1a18b420d4bdd814617ec12147918fe61e425edca8b152609ec5474bd9804600542d783ca97af0b244504bd58aa212bc27e84ee97a71544282855e88df1544246841308d50fe62a9846e87e30fe41f884ee97a3180431c4bcf8bfe18d234bc6970d2a1632205cbb1039e066c01644058816137c2024bcd8752130c2d783cc8bff17fc2fe852e97971f042edc8030f5117662ed85650bb12f2629c84bd03522f1e3d587fd0e192f1629a81a90ab62f0e38588030f812f062078428977f19bc335868b0b192ef62df86368917154c1e98413091611aa5ddc68d04760d8c1a5446f87a611ba5dcc3d3176f1544248846a976b154424b853f0ab918f630082428c7718f42bf863a8f4b1c5440386fe8f0706541aa832a868f1e0c40087a4868b0d1c2968344976717b43054bb182fa06640e74baf8576083a5d6c6130c2e16325d1c54f031e2e8a5d5c6150c3216325d4c19d03952e9e1b38ba585be0c625d1c371174305ec0db409b8136027c2974b9f83c20a4c1908232973b054417a4b9b83ba07ca5ccc0490185) (ReplayFast.packedGroup 6 0x2c54381dd06461ffc390835d15361f440f9802f007a29fc0a881648fa3002c543859f155a002c54387cd8b3630621aec00b150e07741a787cd155a1f44554859b03e207cc5f0802f008205441ae8aa48fa307ac322800b150e077422081ef173a2f82220c5a900162a1c0178041007a00e45528a7f14ee0ea426184408f9b07742cf830703e11b562f5860a86472a2c54981eb06460bc417a8645155a002c543859f063a07741b08a8f06760cd45518a9b073e0c1c32381f086c31ce43968233046215b4003820486471ce454981eb00162a1c0ee8019005605140aa815114fe00f41b086d505e615ec31f86490c8a2ab42cf830b03ea1c9439387fb0fde1f8437e87f906461f3454d82550fa11f5e20e860c8f9b002c543830b0b3e1f343e8caa9181e183a3e6c00b150e0c2c01e8a071412095c53b81a502c612dc25c86d9954a0f3621983cc8647002c543803d03ba0c2c2cf81f50e4e1fbc3fc8739151e08d40498a77064609bc60f86548647002c543803d03ba0c2c2cf81f50e4a1fec3f0826b06451b5618e800b150e29fc01e81dd04662a3c19d833515462a6c5f0839f03de1b4639188010e8e0b321b0c00b150e054453f803d0e721cb45458a9303ba159c2b68203040a001c02e8a7b06c20c742cb8a8f06760cd45518a9b17c20e7c0fa86478e4a1fec3b7835a8b2f077411843618016054453f8153004a2a4c0f582f30b0219243238645155a165c55483610455165e2f485ed0b2e1a561218a8e86c3002c543830b0bd2281c504836104862a3c2f98aab0c72119c2b4436180162a1c01e81dd0ace07d439287fb0ede28241b08a8f0be62aac11882bd15460d9c1bf86c313110d8615882571546095453b8a9b034a0e7c1b045978bda17ac54782b5155515ce33b8aa68ad319ec277435d898605b21acc1f70b3e19dc556432397662aa2127c24f15490b8e2e684ee849f002c54382ff060229fc556820780a22f32005c2110015003e11a800f0ae906863fd87d6806f06840cf802c8017081c5478a8b043e2f6c1118aa70b6e00dc07386d10fba002c1348aa90b1e182a005c24f1536087c54982e315060e7c5518207151e2a2c5ed8223154e16dc01b80e70da21d1400581e114ee024c11a873b0daa1cbc3f5820517ce015c53d81c106462aac167862701f6114c07843239516088c55385b7040e2a3c10f8bdb03c200dc53b8093046a1cec36a872f17ce29ec549824f15360b8c1cf8aa3057a0c8a171c207151e2a2c10f8bdb04462a9c2db803701ce1b443a282cd1525093e1038a8f1516087c5ed8223154e16dc01b80e70da21f743e9826704ca2aa453b858f06ba17543068aa507c210745fc4037840e2a3c2f98aab0bda2aa42b9824f1516088c55385b7043e2f6c0f0826704d22a6c53b809306460b8c55182bd14f601745f3872f18261b540a281510da600da171c1f9049e2a2c1118aa70b6e002c103821f17b62a3c0f082e315260794190839f18020d6439d8a7f0daa05445ce872f0b16081402b802c86472a6c103821f17b60b8c54983a312b1093e5458223154e16dc103821f17b62a3c0f08a95049e1cec36a872f04062f9c1898a7b15460c8c2f98aab057a2fca191ca8b152a081c54781e1043e2f6c1118aa70b6e093c39d86d50e5e080c1898aa317ce29ec10280570fd61ce4368874500162a4c5f982bd15560b3c31380fb08a63094078424f840e087c5ed8207151e078460085970646024c54d826514ed039e0f0872d0e7208140038234806f004c01b8a7e80172a2c1278207043e2f6c047800b152a165c39e86d90ea61cec36a87eb0e5e1ce436887d317e62a2c54781e105c6080c1028be70626002453d8aa301ce088c15e8aa7155617cc31286b307320c7417685690ba5165e1038a8f03c2300411a83230bda2a6c1338aa88017023c103821f17b62a2c54781e10b2e1f440058aa904e617b404c823514f6029639e8c1717cd002e3e8859703f62fcc0478027004a005c103821f17b62a2c54781e103ca281c5048c13040a2f9c0058a7b05e20bd405280a1063a1a541a5863f0c8a14bc11882bd155a1cf455586d90be61f342ba859d154a10cc2a283cc9827081c54781e103ca1cbc36a873b18251f461278a8a8b2f023c0128207043e2f6c54781e104ce2aa42f682350e761b5439782671552081c10f8bdb15162a3c0f282f105ea0c7431f8645155a165c12781e1040a002c3e84c1398020c741784c118d1a0d325f9c207043e2f6c171895a97d317cc55548658b0e18da127c5b704462a9a11ec2890599081e10f8a9303ca08441118a8b154e077c2db8207063a2fcc5f48601049a093c54d8a77047a090c15982b5154629ec1cf805d01fe0b4c102423d849e0844545823d014621925f4c21f15262aac10382e3049a09441278a9b1552309c53b8be9152a0c7c55182b114f6301609e80ff10d52fa61718223154e208c2c7831d04222a2c0ef81e5182618fc17948698c8a2ab2103c207184e0b8c11d897a840f081c54a821115162fa46028a7b05c6087c549824f047629dc09e80ff10d13016127886497d3084454582e3043e2a4c0f280a3056a18f419d8aa30502256a103c223154e084454585b703ca3044368872d1842093c4328c2717d208445458223154e16dc60886d10e5a30846138601049e219410383131546)) (q (ReplayFast.packedGroup 6 0x39c54582ab05720adc5478aab14f617cc130873d0e861fec3ba87250fce07bc18082f9155a2a6c3e6800f152a002c54381ef06022ab417f8a7f03ba07cc017804108822a9455487d71799039e13c800f152a002c54381dd03e22a3c1278aa90b3617b40738301155a0ce416f833d0ff61cf411a8003000e07cc2fb8200867b0774392873103e60004100433980162a1c2cd81dd0eda0d8439e87ff0ff61c8439881f30002081412fc5b70ae5093e12f824f1535097e0078a9500162a1c17c80e6849f003c54a800b150e093c073c1f1151e002c54381ef04be1c8453d87ff057a039c555424f860230520f8c00f152a0acc55585bb18421cb43ff87dd0e422aac0078a9500162a1c0ee81ef06020be45568a9b0d422aa42cd85eb0c1a07cc20e8041049d07be0058a8703ba07bc0f8802f008200f401c859b0b3e2a9453f8a7715522ab42228bcc866b2ff4391431d814e14ba183c1eb12b10bce13c829d023a2a3a073c5f301cd09862f98295012e08d212fc05d051e077412f82050aca15b40f8833d0461097e0ee872d0e5e1ffc40087210e7607c42b38230846f03bc03484ee8463025c147823481cf0a442dd80e6826314f4264411d80162a1c0ee8b9f04622aac04b82a914f5024e2f5860e811f15b4104400f84c22aa40058a8702621bec556859f05e60c740ee800f14ee00e40478a9b066a2a3c2f680930d6208da047c00b150e003c53b803902621bec556859f05e60c740f581dd060e07dc39287270ff61fbc3b787f906be06941e68a7f096e2e7431f8654801f0984554800b150e04c437d8aad0b3e0bcc18e800f03ba097c1248a9b151e0c1c2f6834303ee1c8439287ff0ff61ce43f0876d046e183c13c8339011e025c20e8aa314f604740618015184a03ba1a1c2611552003c1248a8f0bda04c437d8aad04be2a6c183800b150e167c179831d03d60774001803d046e29fc39e8b9d0ff618fc34a433d97ea1c82130c00b150e04c437d8aad0b3e0bcc18e800f03ba1b64130833706860cf454d8a8f15460c1c19c878703ee1c843ff87390462024c26047d1802a03ba3c3c00b150e00e426046fb83d6191417a46d98d1a0bca368c7bd0f0d0f360d2816914fd0986179831d001e002c54381dd04c2092c131834b151e29dc04983cd0462085c16e8a8b051e29ec54181c103a50c1e0f5800b150e0c1c43482f48d2b1fdc32943cd80162a1c01c873d0ff61c941e68aa7044e003a2fbc7810e410f360058a87028b16545cd413180162a1c0a88a7f007a0bcc1778155028a00ac00c831d001e07ac0ee8a0714121a5454d8be102622aa436883cd155a16a4346835f0ede1fec39286fb03ee058c2d084b70db10f360058a87007a07742cf81f70e4e1fbc37e8163096e12e41e68aa50bee16ac1e5858d0a0e089c1ea84088da30694260c26314ed04c60a8800b0d2a2f8454d8a7f00320094179831d001e2a1c0ee859b17da1c943fd87e10ede0d7c0d28a8314ee04c412480c3151e1074260469580162a1c0a88a7f007a0bcc18e800f03ba1f4419a832f151e2a8c19c869506162ab43508aa90eda1ac639e87fb0e4a07ca34ac00b150e07740fb87210ffe1ce43b6826115510f365038a09096e12e455285ab07990ce6146821715150bce0058a8703d60bcc3228aad05e2054453f830b0671171602e8208898317b4307435d87ae00b219cc63f00162a1c0ee859f007a07dc39387ef0ff2194a191c3a709720ee2007ca9303d6002c54381dd06461a5418e86b104f2262454786d10b8a0d7454d821b0fa20ce45538bdb0b1618fc1778645155a130439087ff0e721f2c2cb800f012e2aac15d8a7a8983002c54381dd140e28240f881f3061600bc020803914fe00b45528a77013613040b64bdb80162a1c13c81eb03ba2e746028a7f155600f415d81f314f61c8404b87ff0e7208c22e2c00b150e16042e585c515562a9c2ca8c048da30c7400a802100d6300453d86450da22ab24c4ca9306461a54358827905560cd44c48aa28d630c740f5800b150e2f6c600820f0436172c5538aab0b2a3014547833506762a6c55182890d6130160f5800b150e077413f85f304661cf43fd872503e600f45ce8a7e980307ac01082f497e7025c2cb4bdb863a07ac2c082ef0c8a083c556801500d629ec3688a8f066a0cec54d8aa3050e1ac2368c00b150e167c0ee827d012e08c439e87fb0e4a07c4185816514fd1a5619181eb0d2a2ecc2c086d1041d2ece0f582f2925f07ac2bf8587041e008417b46d180420bc234aca9306461a540f5800b150e0774504821b154e16543688a8f05e60bc431f864502aa054c0a88aad14fe00f418581ef0e421c8c3ff88010e721f2c3a3800f15560ae415d8aa3039e29ec04b8597059a0dac1b3892e801f17cc2da800e86bb07ac1ae87210ffe1ce4190809714f62ebc15b8aab15462e7e2f98b9e8da32a4c1918695055a0aac55186d113131ac454d46d1952629ec0f5800b150e0bcc178864502a22ab453f82530616301453b46b186ba0e7c368432180162a1c0ee82350b2e17cc19086b115551a560f582790d2a256600f8025041e160417b469584f207ac4ac820f004201ac17b8a7b0b0e09f434a495984f215fc2e58243155609fc5474323952607ac545832304f20a0c5ed8285050229ec5558aa30146180419d82428647) (q (ReplayFast.packedGroup 6 0xb227bc4f7090e156a264c545099104c625781308c8f1dfc38f463f8a5a1aaa312c7fd0ec517ce3e185c58ffa1c0a2cbc67d0ae719bc335858c8ae3136c37f88070f610bae17587148ad71a44347858c8acf12cc347864a89830a545b7445181c611aa222c4af0a861322220c4af09910f361de84c4871712bc262436182a20bc21afc19506a606aa1adc1ab06b307dc38041ef831e05d40f781b686871e940c3433d8d0e150435543398c5618bc2c6432580f60fb2190c15d049f12ac12743138cda0bce2aa86870d850bae40387be85971544165429d89ea12ac14e42e9895613d40ba815f030e1bfc380880710061c543d481b70a1e12fa173c80710090b8e07e81a885a306742ab8ba9069205f417a42cb8a0214f42af42558aa20952152c3d308110a8e3fe87aa853b12fc0c382618f52200c380425f8f52200c38b42558a0a07ca127c4bf0f561ff438681aa847316fc36042338cae19742c642098f8e1c720fbc8030e1507ce2a0855e83e3063c5d181ef8356047638a88070e11039e1e883ec811f13e42ad4011808207ca006c6010c6d002633782e2800b023c0028a9301ce2a8c13c800f152a002c54381dd0472002454581f1154e16540f787210e461ffc40087390e9e1f2c3a3811d05da00440068597151e0abc55585b50aea0b342f5839f04122aa208ec239000a2a4c0058a8703de1c943fd87e10e4620043a387210ffe1fa43a7873900122a2c04780e7154609e40078a9503ba15c42b78233151e0abc5558625059a0dcc5fd811d14fd07c60028a93047209540738aa3049e2a6c1cf808f001e2a540058a8704be29fc0fb81f106b61dac3b887ff0fde1ce43f1811c83e307742b3857103e107de11c8255049e2a6c0048a8b04f2002c54381dd0eaa1fbc3f1873f023a159c0fb800300720c8453b8a8f055e095c55585eb1551047611c80091516047407d808f000a2a4c13c800b150e07741198a8f055a29ec07f8a77009202740618257083a2aa42cd860c84bf08e412a800b150e077401e835884ab08e40738aa3000a2a4c1278a9b073e023c323424f8472023c0028a9301ce2a8c1d0836312ed08e60078a9500162a1c1808aad0cee003c54a800b150e0be454d808f000a2a4c0738aa304f20774553859504021d243a287fb0ffe1c9439c81f3000600e42cb8a7704a62a3a100c3a1059904760028a9301ce2a8c1d0811c8013002c543800f152a039c5518313011e09e40ee81ef0e421ffc396874f04020024173411d811e001454980e7154609e40078a9500162a1c0ee811d14f608e454582bb055a2aac54785f304661cec400874705a108e618982cb0e921fec127833c823b001454980e7154609e40078a9500162a1c0ee811d15160c4c02e82cb17fe080208ec08f01ce2a8c13c800b150e04743a2874b0ffe1fbc39c877310162fcc54782af15561ae41c581b3150607542ac86cc823b0014549827905a1023e0738aa3001e2a541928a8f011e0abc55582ad000a0474549800b150e29dc53d80ff04722aa42f5859b04f20954168874710021f7c305425581ce2a8c00283a1152508e6551800f152a0c94547831f0413095454d42038e4a1fec3f0860a823b039c551800f152a0c94547831f04a62a6a047c0e71546003c54a8325151e0c7c54d827900162a1c0ee8a8b0626023c53d82b5155616ec101872d0ffe1c8408e825314ed04760058a87001e2a540ee803903de07cc180859b18322ab2047c00b150e2a2c0078a9501ce2a8c189831f15360c94547827903ba0174100872d0e5e1ffc40087210da607bc172825314ee00e404881f30ad6004a002c0e7154609e40078a9500162a1c0ee811d155a0c042cf8643011e0c94547829f053a0a8453d8a8b1556017418985bb04121cb439787ff10021c843a8800505d5023e0078a95023a2ab4321800b150e167c180827903ba0984547808f15160a8c12f8a7b012e08e439e87fb0e4a1d4c0f8c2ed000b00140fb408f84c22a3c0078a95023a2ab4321800b150e0c040738aa304f2077418982e90eaa1fbc399873f011e29ec1548aab0be616ec0f8408f812e0174047823884c3003c54a811d155a190c0058a870602039c551827903ba0a7c14e82a114f62a2c555831300ba16ec17484510411093e2b281dd0e62080a08ec00b150e047412785950ae504760738aa304f2003c54a800b150e07742b6825f15160c4c1308aab05420aa41798a8f14f62aa4192805d04121cbc400873b023a0ce2130c00f152a039c55185eb1552098418f833884c309e40058a8703ba097c545856d001e2a540738aa3062617cc547829f14f60174104872f10021d442f58aa90ae20ba417c833884bf0a741528be9151d093e127826115560a9412f8a8a84c316d42b9424f849e2aa4179826115550bce0738aa304f2003c54a800b150e077415082a505522a3c5458a7b06860c4c02e873d182e0822130c24f1552039c5518279001e2a540058a8703ba0bcc400873b06862a3c14f829d14f62a2c02e831304c208221a1c1dd064a1db2179c0e7154609e43f582f286731a8454d42f38d721892130c7310d721fec3f68624849f11043508a9b001e2a540058a8705f2039c551831f04f207740fb87210ffe1cb439c823305e62a3c545829f0626171453d41f18412001c11c40e7801e2a540058a8703ba) (ReplayFast.packedGroup 6 0x1d6e1d884bc8e631db43ad437f82f20b7c1bf86670f621cc418c4c618dbe1832175c15b030d05be17585e482d305bc00c816885c705d40c784f502ba14e440084bf0f4e1ebc5f1871305c606d262fc6f90e112a1e3268a8684bf06dc12f84be98bb02cc0578789876e1e240094c5b88c2129a62cc5e70951315e0af818698ab1c7c37f4c53875a14ba2f2c5310ab517862f085e50b1931462d48c4f8bea1632626c2bb0c71312e289842a9893032c0da4c478f121caa622c62d0c521632621c5ab079131060c781b6987f0ebc2274c27984e06d261ec3650d8d30ee0c781aa97a30ad45e84c39809a0f1a61bc3d10ff530d606f802c98670f2c2d5844c846b01ac11a46af980a1aba618c687185f19b436045e38bc61632616c6870cda18cc36045b18b6230323e2c6d90f8930a661484be985712f4614c5db0f82156a613c4d708b1309623b87fa98430df40cb8a82983f0f4c252462b8c5e18ac1194c1980f6060a60ac68d0d592f260598bc897fb0f3c5fe4c138a521aba607c04d0791200640084be899b140c2af44bb8c9a12ea0c4c4fb0c9a13341d7818907d93016294844e9803011c0464bfd80ea101a5fdc5e710052fce030808c97db0e445ee4be9811a2f86010816497bb1a4c3614bdb8db21c6a5e6c15f05392f2629d81f70f2e06a42898428882b10542c64bc58bd6163c2ea860d176b1f2c3ea4bb1833a073a5d7c04501192ea601281648313135c0c44ba38a02132432f8159071606141d78ba189ae0fb25cfc7e70d552e760bc8188955b0f4422c4aab882a14ba554c5050ab91a7634e852e90d3022c28385e710d12a9e1c98312954b05f40164aa3815600b22b1c5050ac52a565cd833505a92a4e2078458951f144c22c415782fa055a545c5ff0c712a1e30386a8901b1a1c36247df8a7605743ef47b58db61ed2405c541100f140c2ae48038b4e0f22400c26103091ffe29e84fd0ab91ff634386c08ff7103c22b47f38a6a29ea3f8c05107911fbe209846a8fd3098425e47df876212f43d786e10d991f6e29f855c8f9f05e436647c78a7229ec3e187958b8a1b322a7c5e70809019e03384ee886f0f0c1c54427884e115c0c58794849f14e412741ef8a9e07ba190c5390641027e04f84368817155c205477f89562f2227bc54917890ba62a782e885db152427b40118b420042118c58f0da9077e0ef82308373153c0dc423583ce2eba0f1c1e305d908160ef820483c3078411a43b7874e0eda1dcc3a7077111662a58458897f12ac25f44bb895612ea0dac54f036906ee2a781ba8d77153435d445b8a96116a22bc54b08ad07d60ee81f48ebb1dfc3ae47118f8e1c4236bc7fb0dad1c8e40087228f9720043ef479b8fe61e6a37ac7f30de9136e3fe84da8eb31ff43ac46dd90061b720a5c80302951e5e40187968df3201c37c4765900e1d923bac77510191ef63ba87f08f771dd43ed47898eea1e22376c7bd0dd91b963de86e48f731fbc40546fd8fde1bf22bac7ff0ae91ede3ff87e88dd31ffc37445758f9615d23dac7cf0ae9145e3dd85168f671ee428b46f98f6a145a36ec7b70a2d136e3d984da82971be40a540138dba004a36bc6d700252a0e0bd81b78a9e06da53dc4f90ab715242ad4a778c8a054c17a43cd89fe150c1e644c58a8a131211cc55504710d860f5836083e715540f943bb807e0eea504c1e917b918f60f4863c878b0ea41e243cb87520f2a325c4b30c95055e25a8156841f079c10745618aa215822afc5510abd15762a8855c899b12bc26644c7895e131a265c4af0995106e1d6841a878f0ea41e343c987520f22235c55308d5158e2a8856287bf0eac1ef424383d2090a236c55308d911a62a9846888e3154c23846c18aaa1b02362c5550d89281e0058a86801f003c54a42f783d60bda17ac1eb05e90bc60f582f08393155c0e446c78aae2ea20e5c557039507362ab81cc8d87155436146718aaa1b1a2b3c6710acd26262818bb492ef155c5d841cf8aae073a4acc3d509dd21a61e98493081119ce010816a811f13e42a481890be6023a262c4af0cc6131211cc673047120162a983d309dd1cb639687168f531ea4401870103051fe61ad81828fef153c0ba81b68fdb14e40ae835e8fd705640c147e78d161a242c6478f8ffa1e3a3f1c58d046619ac33e479d8f3a0e92389c77f0e251f5e29c815d03060d641af47cd8e1a17140c147b18d060dfc35844518aae0f4c24984508f5b02fc01644bd895612f23d5c0b303591e9629c87a382ba0a723cec1f70ef10fbe1e883ee8f0f062c377473b8a761cea264c5010991093e0b0824e8f0705840d546db80261ef436d477d8b4616323b9c175030d1dc62a7838917411dbe0fb86f08ebf14ec3af476d8f8e1eb237bc77f0ded1dae2e286f28317201c3ce41838316134c0c147678a2a14340d547638b8a1dea264c4af09910f3625783cc8ebf02cc0d847558a8e1a9a262c3c109891d4e2aa866d0d85132632f84c88ea303840ed46cd89ea1b323a7c5470d591cfe1ac81868e7b06541aa815b03551cee05981a88e73104c297473388c203d2195c19706320cac398c7610e5b200c3b3472589560ec425d471f900e1d7a38ec62b0e151c5640387b109b51c2e33886730b191c0e3bf877c8db31fcc3d146d380f60622366c15d030d1ac616f87828d2b01ec0c246558332)))) (q (q (ReplayFast.packedGroup 6 0x842c0820e994b06546524c6382ba3192269c15d03dd0b6e36489fc837306ec0dc84d305b510de3308501086d2e8e68f8938925f13c4631475b89e61d6a302c6051a010c1e155833b060e24bc121458b8a8a2e8a0a8c1510b151f7e27a87de900313d440042d19a360b422eec5dd0cf934ce32f83cc9a6321e436488889a5f0d241a682b10735314e2ee83d5080130a60af8c2885b308ec16c8272933312d425982f48aeb15d432947c58f8a116220bc2c910dd0e061c089988157105c0554c2785922592609c4b118a51ce6209846c8987112c22684c3182511fe23f89ae8a1f154c39c42db8a1e156a065c40f0196309a06bc2db01ae04ea696c385031e2a0a695c15d097d34a605681a69a4f05744c14029803600a40b24d25809e05b24aec37112b9348e26f846a8f7b1ef439b4d2184760e6a15fc2d904760afa68fc379127d13860f984e105e534760c7815b18c9346e0f581e9068906be05681ae809301240b347ef891e1fba396c72d06593466030802c9a2f02cc1d8877e9a2b00cc0fa4c339866112261cc43b187115d62ba87f497cb2f940dc4d13859204524aec37512b903be03580ee986f11d461b4bd797ae2162688c2c910d50f0e1e18cea952711dc5494d098b560f12281c5031a11343e302841a978311e45e04bfd875e2ff2686c47908b104c627e81309a17140c1e9849108050d761d5835c864b120c1924be597ca044a684c4910ab91cd61bc837113691b6e36d87349a0f124c1fc4ce98b060eac2c483ad19d1341603080ee8b63014c2d8431182be0c42681c4db0f6534060548242900707940f4826c87af0fdc401408787ae021c2034cff8b5e01346064c3581b230d267ec6870d59307e414882d005910162038c1f0809170e2d585c299f711b423883d30951335e03d818890f7120443d493f86e20dac4ce493999ae24e449f4cf9802a005c07742a58a0612441524cf7875612c42774cf5817202f4016431186220ff265ccb6716e212e45794b7596f62dd420f8b7692730dac49c40838812100c2d38c0c8103020400080828d8f0e343634c3b8d0e0e4c361475b8a6e1d6a49cc36706da24e23d5c53b0f550bae0bc82ea985314c461444ad8a6a30ea0a5c4ad029531d629f8c7483bb01bc65c401183ba0042615c4f10a6230aa1c7c4fd071d2aa62a08aa8898b13fc2624cf388f60f4422b4bd597aa17242318638884f103c2134cf1833a155c34685470a5d33be0ce81c899db103c65d4ceb89fa14f41c54ce98c6e11c2673c52d0d59339619f852e849f1934279824e996732cc137425f8a72097a671c355032a06aa572c7f317861cf20b7c16f036d097e0b0818f04bd2b861ab81610a7207c228acae506022b8220cc0d9083211aa1c7c53d098d0ca61c78bdc864f0ca428a83268bc7177c2f1432189ea0c8260ec04d0b563072670c64b0b192ffe02e8bfe99bf32142e947f7832e1fda66ec6e50e51336e03280610585329e2f681e085370a6c35c896e8b1707ac1058ca70b1600b266cc59f0c86194a66bc37906e60db44994cd580b63322078c5530aae02640784cd3825e1292078c11901e133462da85d4999f017414c8cc8999b01746644ccb8b7e154c2aa85f50c6933262dd8204998f154c2aa863a998b1d1c3e582308f0b028c31e45e589e2179218bc2050baa1eec39b40f180c203c218ac31709b20c5205ac03b076e1e1405a4cc380662e6a660cbf10c19321e2da8595190e32fa626c5f50b9611846264cbf80722e6a65ec05d0b6e2ffe14182cf17fe08122b2c5650ada183265dc3d108f6116265cc4ed0d821b0c64fc5cb0572083a4f5c0430232327a4f1c9e313c211ec4f549e388ee12044f14cb78a02151432f838a8b53168c2d4867c996b053c050802c9967090c04e827687f7011c2d383fb079132c62a28547181932be2d585af0d5132b621083e513c11f463e880c2995700640614ca997561aa2653c15105ed18262c78608985313c4614416f89e205ba652c355049d31d6246855c81ef151433180f707151d7638081f7034d0c463d7875d062108d60bc84f918e906c62e58234834f069c28781b09947100411484029943013464fc0990185327604e80c29937079c0f2822a993315e431c4c938716324c2204c9797561ab264ac44107160544649c05102c9324628e851f0695323e2a28440991b1a342974c8b8b4608aa338c70b0ce1035e06b80dd00593226044808500591c7604c80f28ad715ac362c6c30e3a1b12643c5d5190b1eec3954c838f861fca06fc3db01be11aa640c2fd063131fe62383b682af06640ab429d82b60a7263ec4f10a6a1c5c5f181f70bb61efc0d484bd0842156a63dc5470c361ab263cc2850d752a1e2788539090a02cc2ad84f70f82144c3cb85db08562a1c25f4c5d8162317263bc5d500fe1b943ec4c7582b614d439f4c73833214ba39fc73f0e7931c623084a498df0274552c04301850a7629c829c82ff05fc5524c698a7e31a2558c0b315610d0e0ae84f5031e0d0a636c49d0116140c20447a38a7205e43d14c6b831e1fda634c49b0ac1319e20d852e868705ec1a18a828e6312fc398830e8dcf2fbc3734181829a0602339c0150ce531960ba83430fed170e0288c0c87fb14dc25f43f387fa0fcc27745c18b8617042774c638a6212fa1cec5570aaa0e723b6c179030d) (ReplayFast.packedGroup 6 0x357a089c86f0226354c20b442d915e1b3447c4111915e0d144d884f511f205740e680c510de20ac41385590bca30ac3f587c30f9216744cd85c50dee10b408889a503b6110403d807718ba05cc3664441915e061468981710d8e2582088c11109ee01e403d80770322064c3c4442d91f222bc4378345136217943e081f702ba0fb605981a7069e2a1a1a2c1cd018a193447c88af10de0d144d983ed01da100c3f987c30f9226943c785c50dee105c0c48113016626aa201c487090a35921f6c8af1366193447c886f135e11fc49587f30f8617141f68159080626ac1e6878a880722bc47c87f30f921bdc3e087970f7e062c059840f07de34346768111075e0f3c4d3807509fe100a1f6c8af11f211fc3f987c30b8a1e3c3e087970f7e062c4d7864d031226ac1f78ced075e269c27f84ca8313193445783cd0a8606221a2c34519ba26921a2c64d19d604c40ac83af0a7a13f40e680c511f221bc1a281a70e1e039c37a89af01da269420b811308e615721a2c64d0262056447c88af10de02cc4d583cd134e01ec3e6864d10de23e405989ab079a269c0988159039a0fb44cd81950356142c1a289a487db21bc3268ceb026214f42ab819d08590d1643788af00f603140c186ff0e0a062c37a834501da26bc23e8aac868b21bc4b08c8d1a25073632681cd07da0d12216c4af0d1a14bc47c80ad016626ac1b1842d0866130a1f6c86f07da266c675813102b20ebc29e84fd0aae110438680e70b8a26bc457855d09221e2e60c89a6888323e40ca8ceb026201440ac853d105220b439d89ab15520f0c21c86a71a6e1f9c3378d5c87db04c40ac8ceb075e14f447c88af10de20a4416819d134a317c66e81a70ece02cc4d583cd1782269c4d784fb00f611f41e883ed0f161e343c982e70dc211040c28bb109b20d941c8838d136e2584677c6230d7533766b488f898bf067467583af0a7a12bc2ab886f105220b4387879b01ce26bc5e089ab18be323623987fe98bf23e4059853b085210346464325915e0f3c1e989a709f60c925e0c53d095e0f0c66e850f08de172434b40e78e1e1e6c386878f115e23e41f789ab079a269c27d807b08fa039a1f7c53b01662f021a2c1cd0a8207344d889a50c9a21bc282855d08e623e4457815d068a26dc62f89a700f61f5c0c18d4d13361c144d586f5091a26bc1f7817117620e344b080cd1a25317e282855d08e623e4457815d131212444d589af0166103c62f899b19de069c6b4c35712e533be45788f90e121c340c585c50d9a05c426b8bb10ff60e34311896098bf153429c84ab032a1fb43418c5e868b22bc47c866d17da19f44cd87d700f6179c4d341cd839a26c443789b3068a1fac4cd88f9115e14d427c855b0f8617140ed8cef02e21b323f5c8f9115e14d427c855b0f8207dc3f689a48313269c03d87eb0311359e47c88af0a6a13e42ad87c103ee065439d8159099107360e689a4888305c427188f9115e0e2c22083af02b206145e4807b1acb26ac1e689a699af151429741cd936621bc1a288f9115e14d427c855b0f8617143c787c103ee076c66b899b033a07341c88c0299af193447c88af032a0d4c1af87ab02b226ac1e6854319ae269a1a5c3630d5d0d161a28487134d0d16242847f091626aa0cfc3450696067c37d4d6382b21cea6b0c51909dd357e4c489aa8c5718ac6184d5d899232dc028865f0a0212bc33e85a70bbe2fec3f384330d4d34560af8c6498071b244db48058bfe178a3cac507100914ae3ca870c86bb13c436489b706260d94632418d91f214d40cd81990a56149c0c6851f0aae20a422889af1806156c23984771356312c38682a3134a1b244db85071a6619b44d884ef097a0d741d780bf0891312e0d480ad0c361132601c19d133623e43e081f706be2692357c5470c361aba5fac50708112f9e21d8ca08adb118431d41df8f022fd45f3856d03bd258e601820492bf0e44189495d8a860ef4223493389021792496c0b3189613da495c4a5079a129a052c5ed014924a625982f6882f105c4b04801900224ac4998369125124ae1b3836f125520061b5895c8ba3167c68a454b92c624b41be895e8a230fb41d78cb687df0f442a584fb0956057429c8801030a193437f87050e2a1e4433283ef0ba219f2284c17905d6056c1ab86ff0e021c540fb85110a1206aa58dc3a11635356e27a818f02c231923c1c5390f05356622885231009355e1ab853503e135562cd8cbe82db01140b64d53833a354a555caab0b19354e1c68bba99bb123439c4b0b8d1a0d8c356473f82b61cfa3a8c15f1a99072e0e58751039d029605281de93ef169c1e549f5883e0f9c1db43c587ee0f123a1c2ff06062c2a39bc9d713ea1b244fb41e1806a337403f40078e6e1d0c102800703c107be1bc81ee900f127440346d389f61b4a6a8c533090a29ea38ec0610e39353e0cc81c89a9b1ea43ad40cb83162f8c0c780ca880b352420284a89a970f5420345af8b5e303a6a4c5070a0a12a26a3c021004a03ca0d1c14f0345246629885330a6a246266eccdd00211a76352869c9a8b10e41394d438c8a2eca6a0c58f0b6e0fac2ea4d3f82122a0205bc091016d34f602e828304090c6e333831a9a77056c0f74d398a8a1a1c3534d37829e059269ac6930d81347e018858f084a0fa41db4d1b867618f2680c2f11766)) (q (ReplayFast.packedGroup 6 0x266c3ad8bc70fd903a607389b701d20d9418940e991f2063c4578095136615040028807134e13ec63240e791f222bc04a89b3000a039c49b8aa9093626ac29d8cdd03dd039e04a89b3000a02fe0e88254812b269404a89b10a8a20a441686c9136e15542648cb70cda014469b8d5c812b22bc47c8095126e063c1ae89a4812b025438081f7017d025645780950e1a10b40ba8937017f269447c853506be1b244cd895f136d025645788f9054602544d786cd0aa623e429a88af09f212f41d78005105220b40ba893701c6039c4d3875b1356151c247841308da11ac06f8449088e172427280bf0176185c3f386550a5d039e00288af02ea24dc071817109f2124c1fc818d039e269436489b70d7e141c6ac4095934a300c07489a7054624bc32688f90a6a22bc27c84bd075e06d43e081f70f7e062c0d4859d01ce26ac23b83b50f8e135c0b98177184a116404a81cc81cf1a1c47c8535105220b42a386a70d56185c309834f0e1606ac256819501ce24da0dac68708a623e429a88af105220b43f9847308ee26ac2a386a70d56185c309834f0e161b04361836509a624dc61d863907aa08e4283840083530014206840f1356151c24c861b088d03a647c8535115e13e415184bd075e24bc326875b08f626ac3f987c103ee03a428981ab03520d3c05686ae81d322bc47c847b0fe61f040fb87bf03160f4429a84f9054612f41d9892f0b3a33cc65d81b5012a07340b987c6812b024404a80e8839b187425588f90a6a152400280fb115e20ac41386d70dd6073415287b50c821be40c78c3101a2188c4db42a58a6a15242f7861f0df2063c06841cd89f2152431085b901a205d426d41b580b205dc0c241898f4e062c61b41878cda2f72088c19d0a5d03162f1867c800b21bc0628473000a1ffc4d98487090a11fc4d389ab0826186c4ae4005818a21bc4d88111136612144d5847f082623e4457800505c624dc0ae8547030e266c678816903b6287a0c3c0c510de04444d98485135611fc20988af09ea001447c853902ba12fc3d7871308e60654625411182220312073cbed1335032e29c8d2a818b269406288f9115e21bc06589ab016614144b9835702b6069c384870d0e1e07dc0c585c50f361de40c1807500f6269c2f382a5135e103c1f783af080e0f3c6868457020618741d283650d7220344db40cb818a26244d380cb136213f463a89af07a221bc457807b09f623e44b9815b03061c143c88510819721bc45780c51312269c03d84fb000a23e429c815d0f5234aa062c0c5136621bc4d281db12e622bc47c87f30f921c0c3e185c50f8207dc27c853506ae056c57281a71336061c0c1810902e230f41d240c5819626ac45788f913661fcc3e185c50f7e2f8c437893702ea063c62481b5135e031424586d3134d032e00288af11f226cc29a84f90fe61f042ed8d2b136221bc0658d671335032e45788f9136614d427c87f30f8221bc059879703ee032c49681a70c0e0d3c60a88f9115e26cc3f987c109f214d400285db1a5615144d840cb915e23e4047c15b12e501de021808d003e030a002c8f9115e21bc3268077126e05d40c781cd000a01ec4d3808f136614d43f987bf0f822f8c0fb81b501fa03a40d489b102b213fc647408f90de22bc002807b134e01d40e68077126e19346af88f9031e22bc059808f1362057427a877f01d20ebc3848d0b019626ba047c8f9016614ec0c788af02ea33ac09883af02b22f2439d87170e1e039c0da879b135e0314214840d177100160e688f900ee24dc0c788af02ea19344378345136200144d5853b0166023c6758131075e05645e4873b0e2e1e34380870f01ce06d40c2879b135e031427d8429064a269c2068bb6811f23e400289ab0a76073403b8937115e05d404789b2800b21bc03b8937039a0d144d888af02ea193447c83cd134e13ec002818502b204c40c489b30f1e320a002c86f00ee24dc0e68345136219341e688f9031e22bc0ba86ff0b8a2f8c3e18c49036a1fcc4d780c5019226cc237848d12c204c41ed8baf00090d1647c818f115e05d429c815d09ea061437f87010b8a2f8c0fb85db0f863124074873b097a1fcc4d780ad13560ebc4d984130a7e123422441cd91f201dc49b818f115e05d4326886f039a0d144d8815d09ea061437f870117c607dc0da810101d10d16437864d08e6100c3ff89b2839b23e40c788af02ea01ec0858105134e06d438b81f701d226c420183cd136626ac6b1813081d314e40ae81a880ef21bc457807701d201d403d89a708e6073440589b2839b269c239847f07a603ae2f38bf481d326944578345136223e407487d7133503a603b88f9115e0d144d8815d039a21bc08889b303b6121423f89ab01d203ac2098cf1096a287c5008045183d04462398aa880ef23e445783451362193408889b300ee26943eb85411336044e346807986c61aaa03bc9a510de22bc03d89a700ee01d408889b3068a26c427a88f902ba14e40e680c51056209c03c87ed1336044c37786f10de6062c2ed85c5097a10b41d7859d09ae05cc6858c5d135e2a3c0d44079915e01ec4d3807700f201d427a88f902ba14e441588270e121c340c585c5054610b425e84d702e61042089c11113660734062811288230ebc2ce8d0b135e116420784110f11044e43788af00f6269c47c81130166) (q (ReplayFast.packedGroup 6 0x4d6310807c810704d4517407d80fa1bac52240818256316a03eca030066167c390872b0f021eec0408a4f00fa29543788a41043629442ca83eb19a101f65018081149e00cc2cf872b0f7601f42ec8a5080fb280c0408a4f021e00cc2cf87290dca12bc2df807d0d5e079c00d8a4100b601fc1f083e713ee293203eca030102293c019859f0e521b44163807d03da12bc27284dd14a609c42eb8a4d0b4e01341e580830182076c5174081940600cc2cf87230e8e0b1c04083b714a207ac50b81030de60a0c16741eb810217441f0807d08c207ac25345d194060b1c04083b70dde2942040ca030066167c39486e5058e07b432a8a170102283c138810900fe016c52086d7189a1bd2040ca030066167c39486e50caa285c03e811f0102174463886f594a2280c377c6f714a90206019859f0e521b9432a8a170e561eec2ca80808a5b16dc2ea407d940600cc0f686eb148a167c394872b0dca1eec377807d14a216541db8655142e08ac36b852d19a2295236bc1ed141e09c46268c8714a90ede0f686950dae09c20f5c129145d02062ea85b70b6a29042968a5480fb2914019859f0e421e0403e81eb0066167c39486e50caa285c37786d108c2086c520805b00fe03ec0848a0f0092288c04083b70ba3107421d8041149902061fb8a4d007e19dc52b407d80fa016c379407d87c2291437780330b3e1cac36f87290dca1c843c0807d01f60424081807b141e285c0408a4d0b42174452986f714aa16fc230852d14820edc20e85650c1a08142f482790c711746019859f0e421e0421f84a308c207ae37a8a5480fb2914019859f0e521b943938c0700fa1bdc52a85bf0df21abc0f58677148e174452b46f98dde07b413884af0a3213742af81330092220c431815d14451bde019859f0e421e0437ac6f10de7086c52046f1850a3352377c51909ba15722ecc3eb0bb11bae5018227042e294452085b70066167c39587bb0b2a174a36bc4af07c20fa452684391a11167e5cd859f0b2a295c33b8a508d8f16fc3574695895e1a52320cd3d040a190450b46af896612c42d18c4e8d2b0f841f483eb149a30e4527465580b2040c03f4081895e01344fb832507c2293c08780808c83070413c83948c4312bc25a816c878f148c257851918660f1a244c043096212d404c8d18876f128c4408a4e809312bc25a8048868f0edc1a384888c3f16ec66787bd0c4d185e2128a6e8af315dc2bc86368c27108c538460b890e2782093c1c1024e074a0ebc4f30e49009e01381d68bdf00442858b8286830d046724561988a30c2296c099023e1184035852c8463163c2da8231176a17522a5c8010a9501060208560897f028c25f41b5808206d204ac4f50129175e2cc89f48ba30c0466c43a387462c6a2dcc11f17cd032e27a80ca807f167401f458b8566346a2c4cce9003902a60548d0e886f150c21b456f89f6162a1d3c3a718b901be1ce820f00de302a08ec17b02390e86455815d11e508f61d0823c8ac3168463f80108a17166c5cd44ff84fa025c65344f78b36330a0e8c2b50f09059e0b38b1104fe2c320b3c28504f62c52015cb0f162e0a1459240278a82074c2b0401d82ce206c420801d0056009c0118c1f10320ea465b884d15c220920b3c56f09ee20442b781d109ee13fc41781db102a203c00e83ad096200ac013850b096e05746788167108e030c55844f789fe20d42a084f683a3074412a856f10a507462b781d110a515d629f81d117a515be2ba84ff0ade20d22bac8570d9221022b7c5890b0619b461883290c71156e3368328898f15141d4801d00560594263452d857603ca295c52d0d4d13fe42088130a5613fc2a9c3a9196e213227fc4471031138633684ff09c114ae0bc800486bb11dc1ae4511875232dc427450b875232dc42544ff862606fc12a438f875200740158165071d0d6e0c7835b0ee513de3468557033a304a270c5510a0a33da269c5eb0b36182c5f88cc28997147c67344c38a6a2b9225fc1c10562341225ec3550d6205843b344ad82be29f2249c65f0d55122e06580950b3a15d223fc179174911ee0af877288df13ec34a446d86f20fe2190c1c101e906de0c78320823b063c256811d036d116e25a8c7287ff0ffc2544045808a2fa222bcbf10021111e29587ec888301ec1e880cd08fa04543c3845a83df07bc369442d8932113220bc1f70f5510465a28ad3051e2d5a201c5c904650fe60c784f518c50fbe27c82ea8413082461043d38f6206541aa87690e221e0a1e7c53909a5073627a81cc877301ec3a843b58cce05ec1b883510d060cae16f832a864f1f3c1ac87ec862b1e0c38481f70e3e1d943bc8315064e09ec1d243b38dfe1c042e2871f05ce07dc3bd831b0ece31e41d2436b82be06221aec5330ab50d161978bb2868725a44b686c9186225ba192c43b07ad0c8e2d38c0e807f00fc19143178b6e017418b42e38b3e0fa42e887270e56301c3dd86530ade175a165c5b712c50a960238c4283df1d8c1d241cd86d6065c68a41b58b420ee46238010831306243ad41ab86e20d0a0d4c17f09dd06361e8847d08b503a62928c2e81cf151c30d8b0a812b057425e408f8a8a12bc264865f196e1a9c02884331885001645788f9011e269404a89b30a82001445788f901ce26dc40389a701d224dc0e884e1059631a41c889b11356) (ReplayFast.packedGroup 6 0x7419c41f386d21e720c3c19506ce0ca2064c315030e07cc42c841717ae22841f681d3113e2f4c2b1818f01920dd429f847317ca02cc46143ed83e60fb420bc1f310b2156c45a8005032a0d4c1b38aa703a6227c5e98a830a7e1c5c20b88c288a30d4c1ab88a283e7141422881d303e511460ae84f512be2a9c00281790eda1e9422385c50c9a259443a877b06de309c1d2834f0679061e0c384510dfa227a228c187062a2a9c1f6c66d11422fb445a800506de0d4c1f687770ef21d940fb84bd11510fb6450836f17ae0e92194c79d0f05061e18a83ed08a2061c1b283f90df20ca2228c005035605e4223893c87db057427a866d17da00140bc876d0f46111c380864d139621d40fb83ed0d0e1c0c4e14315893a02fc24e866d17da114445a8313154e06541a983651142001445482df06291c46283867c8b0f161c31c44518cda2fb4388800502ba13d429c81790eda1e8c22387c70e02171432681f70bb61f0c34380950e06270c1ae854b0842271c4e081a708a20d3c28d86aa8e23057427a866d17da272c3f6870d0e1f17143b680048e0b038c3f7449d893a1c1444f8329862619b44a6832901ce0e52382c31306ca0fe437e47038c361d5224dc49b0fb5127624e889f093a1bf60028ae111511bee3ce8ce2893b30c430e831306ca05741fc86f91552127424a894b0312253a37cc31306ca0fe44aa815d0a96252c283866d000a1e8c326847d8bce19f2194c32908f913363f683530f3911f649e83270009045603d847d02290636066818c835b06541a981ac873f0e7c26646f799f6129237ac23500091bce28d85290d55045e0d3876f022d1b8e37188c7000a08d44c846ef88e2007236bc6d713f91b8e37189ec8dd702ec3d646e381ce272236bc6c913b519861ab866085eb02a41a041118aae0bd417889990c92044235fc8e7114a26044c2897f130605742a5459f9a4e2292212c59f084a223a169c2330d51011e14182d3008d1abe02d85b718ed1a565b0828b15a111a61d583ad08d200720ebc53703ad196e2a286890cb61aaa347c283168519c62578cd68cc314d469d46558bea2ef2322c1970e5a30822a5c3b1090230aa265c57d1a6e319a1a6c0e70d1a098c12486a909960d3437d8385804a32aa1c0c58110c90dee400854b07020dec1c2893a87030e0449a43458c8a0d12320cceb0fe204c230bc0a301e5184e4f383b113f1176632b864a8b4f151c226443382c231f21f8c1e90b1633821e5c50109dd02862df85f50c6e1afc35e8ccb0b4e0f2c0e3806919f20284658852e8797169c1f884ef0a020f2c6848cf9038a10ca034c069184515ae00e86390ad618d21e1caf705be00121e0cceb07860f0425145d18d1e1a4419c86708b4b13f46494015802a2f822cfc16102b622f22bec017175112c616f89a2871714041c586610cf910960af890c8717169c2d2838a84030df410086b085db2f0c29a82ec878b34444ad406f801201ba1ddc32d04fe0e921dbc5c907bd0e7e40381d2863f0a3c14a8b5085ef16b4645420985d6134423f420184121da20fac4b512510196032861714e507ae25984b506760bda0d2c36f06e625ba0b5c5a70789051e14582ce826b17ac101408383d212cc25880828247148c25785190b622fdc1fb844c810717ec3be407d8502080200fc01f0c7901962108612809712cc2588c50807f07040ea4031807e28dc110803f146e088c01f8a370062280c0328a4514a2012c507810904ce294c2c7807d149a0fa468f84250da21f943ec85650ba901f601f8a370a4612bc25a85190b622fdc029844d02d61264511885910d6057c441404b807e28dc1328031896a12cc292852700620bd41a640319492019452284b3096a0bdc523803114960e7c18f804b00fa280c01f8a370446294404186951371012e25a803f146e12bc6928a0f149212cc25a82f7148e00c4525831f1446069417d88e4806312cc25a82f7148e292401f8a37095e00c4507804b02460bec0b58a22824700c4507807d007e28dc1118a03007e28dc5288695131a020e25784e509ba101c204843b0b6101f601f8221146d00c601f8a37006208845014031807e28dc0188211148100c60188065148a0424056806500ea00fc51b84af09ca137403e80830b622fdc6a28408810729442db8065148a016c52683e900fe1b8c51787810c8101f601f8223146d019601f821f146d00fe01f8135144500fe03e822500fa00fc50b803d03d62944522859f0e421e0404180478b6e34f201fc03f14ae00f40f58a5100fa07b403281230b3e1cac3dd8047008612245f981e707c2058c5204123844a01f2041c219148101960918119008f09b43508270807f01f40a3803f024228ba01fc147007a07ac5288595061607d439486d100fa020c0238a4d007e0f945278137145d011e03e85270a4612c425a8047077629040f3806519ea2a8a041c147010601f20a3c03d03d629442ca830b03ea01f40a38a4d076e290411283bb83d629442db807d008e1cac3dd87210f0207b42578a451a7a285c1dd83cb07c2058a1ddc57d0b56122413843b7843201f20b1c5950a59051e01e81eb14a2165418581f50e521b4439386fd0e421e0403e84b3095e12d425c83bb007e220c1f082250432291452085b71a7a285c5f98043141e02cc0b1814705ea291a0f5c22900f9))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c1b289f912a6264433088c6829b140433e40c980be03240c981a50226132465b8051075e05640f9865f071e2aa423985410a0a155c0fd839702ca00a40c88021035625dc1eb849117e619f45fc86650cde19ac0ff820f06360c3c11582c7029907ee08984c9196e01441d7815903e6197c1c78aa908e615042828557005206441eb867d0cca19bc33581ff061e011418d814d829a07ec1b683a50ef22f24461431b869e32a20fdc14d06da0e943bc800517920dfc4c7414d800a0dcc1d287791792270a022c65f0a0a132465b80511552155c2a0838f03220f5c33e866b0cde13a40148165058e2eac3538529029a13141e081fb008a03b4238822b057225da187c8cd08e600144e789f3132e05e45e48761174d07fe0ff885910ea21ac176c37f000907fe43b885b10e221b443f8179174e14ec19c87608323197c21b8190834b0c3c1768883155209542ab81ff0cda13841898c310d0e0d940df81bd038205a418d8327118e06942a08aa90a0a056c1d287790ef607dc2e281a7030602cc07e807b13da284c24b870309de17fc4218402864f0b244b5431b834a220c453897912e20f140ca8179074a1de43bd81f70b8a1eac36989ed092e262a187c2ed12be27f4187835713210c3e4c888c71106056c4b580050592112c073877913da07dc3af42ed9aa62a9c0ffc9fd118e2724002837f132107ce553853d095e155c3368bd30d0e0c4c36081bd037e17fc5ea852e835b0c3c3ac877a8357351c4bb4193832606ac3648209119106ae0c9805f0355064e064805f03fe06b40c984c902b2197c28081f30a6a0c6c19389cf06be07dc3e088b105da35444d64327832623344e78235132d0c6e0c98d3083e7064c2648159139a221c46581f31a6627a403d84fb136a0d4c0ca83670eda1fe437f850d0eca1ac44ca41ad910627e429a86e3016627240d681f70f82354446342ed8a6a11141e6815913520bb41af42e18ace0c520ffc05f022607fa036c06d08ce185a16dc4af086e150c34b8aaa83ff257c4fe40c9817e03240ff86c9119107fe06481ff0d920826002899306fe272a0ffc05f019206ae08981aa834b0d4c0d241ab8d9227e2064c0bf0192017c0d581ff05b6044c2648159119a0b84104800485c314d438081f706be273a104c4f90ed907fe4fd8113139a07ce4f8853b099205641af870d0b8a1c2438f88cb132a07cc4da41138cbe151408941f386ce08220e5c4ed043619f20d5c05f0326257c00289f91322272411a88c6834b0d5c4bc41938a8a197c2648cb70752064a0c3c46b0039032602f8575083a155c0c380c9086e150c32f851103231c0c0a6c68b0992197c28084af192600a40a687e70ae6170433e4187830e06420c9c0290d0e19b45f683610d82140425785570cfa324c2b38199100906462ba841d0dc627e20c3c65f0d0e1c0a0a4c49918a5032637189fa80f3147c31f405f80be072c12a81d30a0a126c2a0839f0355017e0e58193019214e405f8187089a01e402f837702920d5c0d282c903221bec45a419186ae14e41d287790ef607dc2ed85c50fda1e0c0d380cb012a1b340c18831032106961ab83770a7221d442c81950d06338c27a831a829303240c981cb030e02fc03c805f06ee22a44bd83c50999017e433805f000901e60e5844d0192064c0c380bf000a069403c814906ae07fc5eb8859074a1de407381f70ebe230a0a4c8a91042208c0a4407980f222820c3c0bf12de222416480bf0a820b840c381f2832306443288177074d07ce1df899d03e610520c3c3bf030e0c9c223887685c30e8425b8169017e0b844ba887106ae0d8c0738af3069a26b40598ab285c30e841b782e106ae0e943bc877b03ee17140d387cf10b602cc07388c485c322ac03cc68d0a821e8c32680788397032417086c91192072c06482e1132607fc002431b8e7e1c240fb84d90eca0b9c3bc83bb0d7507fe1ab815d06ee199c3e78179076505261bb86670f9e1e8c0bc83270dfe1c042e282610e3e0b9c2ed859d06360c640ff814885c3265c1ab816113fe233400287cf0f4605e419387010c9a1f1c13089cf03ee0ebc0d380ad08420d2c4f941cb832603244b786c912d9064e064838d04aa1504282819303a60e7c24d81ab800a06ac570889f1296072c4a64193817e11b400282791aa6114402fc05f07a60c9c454405f86e6199c2a6844d116a20c4419897b09ea1f3c0bc850906ae1bfc380871f03ee0c6418d8783034e0b842de805f032602c436d820488db233400283271aa6273a228c859064e21d20d5c8a9035624c2226c16102ba22a21c6c0c90719112e1b983a4871b112c1c686c912aa11b4464438d919a255c1c689968897354c22586c91396264c1e980048897354c4ff88cd132e1bd44e744478742061c3e787a302f21c04130864d088e07dc1d781a7015a02cc4e2861b180a1c0a20ac975133a06543c1418788a222ac4588187116d0efe1a9835712f9078e5d6844b089a0efc20a41498c8613d42a685390956122c32986810fea1aec38385f103c605243d943a780f60e9a1d0c1610741034637680d0871b063c27a83570939072e0bc87de833b06741c681ca897b13cc68b449d88f60d643c142618a721b341308094882f2b9c58e84b9164d0fb63fe86150e150da656984c116ad0ce60fb8ce2865316042c343158c66) (ReplayFast.packedGroup 6 0x17ac14281350a16000460d8cc8805f09dc017841d0876015c5c88b3f170a166c0088c090e55015e13b802f087a10c421d841d006a09bc04e80c100ae28fc51e8b3d150a2cdc2f585990c1a1f7436f87810e9a08f459a834100ea2b346678b2b05560f0203ac2b100ea341202bc02f04ee10ec20e803504de080c118821900ae2b740e28b4e8463086402b8b4f17060a1400888e30e460ac43a3823d16f5015e02b87dd0fc21e045f780110a162d240008205850a3322101ca9f1532115c02b402f806a09bc13b809d005e2a84021812f018500be01a8277005e04cc0978a80805f00d41378277013a030c0178043009a2a1454f85ef0bd6166c10141fd850a0a2c56741f18b6a16ec5a641c59706051e66785f7002101062448a04806b00d4020814680ff2b4c39c835e8083010401a827700fe2e2c08780c110c501fe020803504ee10740608863021e2ce403f8b888083010401a814796de10745978b6d00ff17ac03ec59b198213da020c03500fa09dc21e843108761074060807f171e2cfc5c283e9008101f601a8277087a10c421d841d04de0274060807f17222cfc2cd84f70e421cac39187810dbe1d1c2b2860d0bd201f410d8b5080fb29ac536805b040a01f413c8b7d0682090a03fc26f04ee02740e28a3f147a2cf459b85eb0b3218343ee86df0f021d343788147047a2cac566807f166907161378277013a00cc2f787210e561c8c3c086df0e8e1bc40a3823d077e015c5338a69169e2dec03fc0ef055a0d0403ac1c50659015e2cd8092806b00d41e9807503e22e445c58b8f167e166c27b810f07d600cc394872b0e461abc37287bb0e8e2d4403f85d5059e015c2d98279041d07c60f88b3d16762ce41f5823083e3134c5c48b8d07d616540a28c8519a103be15680ee80eb00d41e9807503e207f411541f1806a09dc0f882a115be040c592813310c50a861508b3d15ba2e340a3833502890a861508b3b159a33140a342a189ee1c8c3a38147054107c61378277023e0d4c0f88b5086a700d413b838d06a62e342ca85b5028a1cac3dd8cd10b220f841f48b930b5e2e0a1c6c27704de2cac15683c511c50d4e13b811f04de13dc3918747047a0e340f8c2ad078100d613b81f106a609dc1e9805b07662e445c58b3f021e00cc27b87290da21b9401a807f170a0f8419143b38de20a1439787810e461d14167810f167213dc5c4435386a6086c5a2435386a60eea1c7c10f02062b621a9c27703e2086c5a5810f10c6046c58741f1871e016c0f8826f07662cbc5b780330bde1c843c08ccf19922b4c14b8b6506a62c5a1d9c3fd07ae100c56f8b3f05060ecc01983350bdd100e378872f0f021c8c3a284f7028e2b321fecb91167a1bc401985f70bdd0f5e1eb8b37167e16642f58c1b0de10f5e13780330bde1c8439187810e8e1bc403e8b7d06a62c921e9cb2f16da134c5b7438f871e0eee10d83ba871f0e3c10d8b2a878b0a2459a8353160d0e3e0f8826f006617bc391874704362d141c78b508783218c47182c912210efe56b8adf15ba168404943bb968a2cac5a78b51159e13dc19a81468767040c16743a796da1b545b743a1993a09ba1c7c23d071b2d1c58783538562047c04e81c10fa10a8656f84d315b904ae150812b06a615b42e38bec800f17b413d8c61000d0e0e2cd8093050a1f743f0878117de3324000850a82c716542db81630fa61f543c08723040a00045cd437f883e01021bbc37706fb121430541478206051a05ac163190a3552048c091020202d21bcc1df0e4200421bbc87b10f902d61f284210b2602d21b7c5ab181d0d7e22a891e86af218c48b807b11310d4e2308bd0803f007c64f434d8a8233f21a5c4b113790d260af84f507f90c7618e824286730d2419c893f13bd0d2649c894886730de41c189be865b09bc65983258c0a180a0d7c15d0a7207dc0d78324862f01ec27d878f0b8a0c5a195c9d307622752193cd3f156d0c9629c84ab0bb61b7404a840d187d0c6e32f8168862f2e84237430f964a0a44589414f8826123c06f814e80f30d8c03c8bba858f2d745bc828d169908be54880fd15a508b6342822f0659082629c853b13d907fe30a8bab0bc2352a0e5c4e3039501b615a806c828b00cc0a241fb8cd617620f9c121097d025629c8094806b00d42eb41f1809a0c92095c2a902561cca0d5c37d065506962ca8316831b16d45e2416588aa0a6430f414f8dd604f209cc623031903261d583ad0ddd017e2e886c48053059402f853d095e14142a880c9071e069412a8aa90cbe132465b8191073e074c24a8129027216940ac802900a2126c09b8021029e0f245fd8bf9011e15dc2bd822b0cfe1a345e7831b041e0e645d182c5045a001432281f10a76270a0d2c16500be14f42a880c90cbe13241cf85a50322053c047868d000a227c498895706fe24f202fc1650a82032402f839f12a6001446389e506e213ec68e899083272f6c61b416580be03240b284c902b206440c986c9000a255c6ab8996832706440c988c9041227fa0c9c4c9196e014469b865f0a8a140464a819102b2255439a818f0326001446481f118ca14ec27d89ef1a66279a0c9c68d069e30446908348832332dc1d484c90cbe1514280866d062630c43438d39071619f435585f5047206442ec80290b190646197836082cb059436b89f882cb)) (q (ReplayFast.packedGroup 6 0x3ce04e838c816b0e84542407d83e22da2033c2dd00ce076c587406785ba01f411380f3048a019c5c68ac504f62cf2033c225044e01f40798145038a091414b831f00ce074409580b503b60dfa05aca75150a2a6c24380b480cf0a7c122838d00ce076c58384d31649019e5408aa1024e019a0e2c29f048a0e345618b3b1642166c6aa81270e5609fc36f81d102562e1c1508610828b03cc03e8227048a05141128297038a076c1c741c5852a2a120a2c1db164103ce124807d80fa09d2052c68718f501f6052807d16be0b5c146407d844e02940a2809905ae0e3403e85b90462118425380f30a0e021a03ec2d7071a096c11281df038a049c03e8b2d16b613dc6428d4083bf0b4c1c6414585ae0e341d382c6814b029456e8b5f051e0b5c1c640a5843e089c05281df0b6e0b5c1c681450509077e5ae8adb03be2cea052c3b30b6e089454680a514f10ece1128a9c874f049c5904275843e09d2146c38d051a2dec0938b2283bf077c39084f68743004454c438f956e03f45654105820a2b0407e8ad8820b042c0828aae80fb0a342f68b3500fa10746508b74838b2c1c58985ed00fa107465081c485a70b4c0938a80871b238c0148968852f218c014887880cf0a5c54b406380c6019a04ec09d08210e0e540837f956e042c58f435f837e0752153c66d185e0a9c36143538a3a301219ac9f313aa1b244f7432d923600a44ea431f93ba00a4491431d98620a9c189431189722bfa187c9670052238202ecd4900ba101211bc0f1046d0bd6428883d0d922152169ca8d051a2a5a165ca9b14ea040453c42a1971a108c5614299955e2b3c56d827b15990a5613d85b7028a29d2140c281161d0a4e5908a81161e16dc0a24285965a2cac1478acc840f081c118c22f024e08c2140cab704f62c1a13fcb8f052e2de213dc5b70b2a174c6428cbe828b165466f8144847b12bc1e54231861e2c3a117c231045e2d441468b6084632d645be8291168d08be14b8293168508761ec84a0840f081c5a88b43052a2b3a103c207063e0a4456f420796c20a6456842058a0a126a02fc2b300bd080e0ea8b1683fb08bc55e41f1820a2b4a000c1f100021aa40fe85510a821ab429285fd0d1a197432f850510322414478892105a615cc2e484ef14ee22640b4815f078507f6354865f124223c432b865d1246206432681f103fa33f42b08547123e246c23b8c29113107f649181f3924e1b2448841f183ca07a413741c596462c7420f8b1e835707a430082d2815302a417a831c801701140054163960e2c840b18b0e83532d6c13d8b4a82cb2cd45bc8163168d04d65908b0f197a2b2a084cb8115ae32f45a440f589022dfa078c557035103be07a8bed03a1027604e8ad104f62b3a069c0ff05062aea04ec27d0d1d01160878109158100d61c78a9b020e29e2000c035083a01145b68b6f0bd600040f288190a8e1aa432e86570d5a1a2c3f385e30b662dac2c785d3176a1822049c6c91862249a03fc84110ae1b244294045800200d4488807f124614fc4c4850509360f04478855f044222640e98357008a24840b484ac80ff1b24493854719f901d60bd81aa80bb081c33e405793aa276c4e9854b13b901065a98b4909722bba005ca75021a002a01ec03d14ea03fc53c403d82060424557403592360004354864d03da23c432f8921113213d4188402f83820762001c69504fe09f456f400180022db45b78b2f0b3617ac01a8a9104ee000c2348b69005e1074060860d0fc22fbc008850b16ce00f421a844315e601fc13b804314b2296c137809d03d2018402e8cb516ca14bc35c8687124d00be5b68b6f0bd62cbc13b89eb15a605945a2802f043a2daa017cb6d16de166c2da81c516ce00bc3ea859119a22dc41f085ae805f2db42cd87cb074d000e13b803500022a440218b6d16de17ac597826f013a04bc061859b083a10ec306845716cd000613b826f006a00bc001805700861074060886300022cf459f8b39020e2b340308229167602341f0818c800300bc00182770182218c137803500ae010c0008b8b020e2c9456f81f300c22df410c822916a22e3c046828101a50006017800304ee0304431826f006a015c20e804100ea166c04987dd0fc21e045f7850b0002081410c8acf020e2d2a03acb89020e2b72020c2770182010c20e826f013a07a402080f10462086411484350886017403a8b4f171a0a140b183e117e501d62cd80930fba1f8436f878117de1d34285823d000208145a3405d868201d202bc41d013a2a1454d8a9f15420e0c2cd809315121b7c060874d10c608f40838a97150229e40e080ee800700bc01a827704de000c59e8b3f16722a142f58c6f02322b340b282191655000e01782770006080c02b8b9117162b7c02e812d16490176083887d083e2e141fd8b8f197a08645a84057805e000c101805d01f6246c0458917043208a40fe81f1059e1d243a28c170f6e015c5a78ccd15b9015e0fe85eb00ae11d4313405d84ee010c1d040578b3607f45a58ad900ba04d40088b7f07f6015a101c9eb04ed034e1f0816280af2e1c1658b4a800700bc01a8a9b153e2a8402b8a790516041c22a82cf0e921d145f786e90a16000400180d280af00d413b805702362a0202bc035005e2a6c54f8aa100ae2a2413b821b153a07146508a98838b0f941bf40578b36) (q (ReplayFast.packedGroup 6 0x384110861b071a03ec15283350022048408c80b68023027412b80dd02020a64008828300522d3455d80911695038631d822b04d2050c09e80e303a9035e000861b0002030c005808901ca038404580d681c308ac1348143027a03840ea40e58112002c072812f044204dc05b40d7854a035a07fc25101e503b600e85f5008e127c33c865f0b6207fa072c0010c3602240618c9b0456000417b800b005617d407288690a0e18d40238d4b0cbe16c2072c0c3011208ac5fc80d7996e0232044c0010056195400585f50b7e18d40728ccb018601dc11482230cf619d409e826d08be07a4159808309de022415f868903f6034e0a982f0811b0c7c02b801f8052007a02bc05b00ad01de0568061863e04ac0f9401f8d92249a005c0010056002c00f856d03fa051c0c6401f8002186c061801f03fa00f4000802b00161954017822109520f8414c80d701fe034c55d8ab9034a2b0a00fc02b000217d400586370b8e17242c285830caa331c0618257071a027404c8269045601840218489011a141c11b400b8186000401581fd00ee0ad400f826d044217d4005846118e218d425384390b7e141c6a5401f80ee000430d89eb005601dc000861b18e209a40fe80c30bea08ac2df863501da076400f8b1e80ef07f40618001005617d403b803d005e186430d880307fe35242528631021501de0fe80c3000200ac2fa82690c32186c084822900ee3524252863105ea042e03f87e280ef030c0fe800104d2186c08480430452186401585f501260bd42b980770a0e19f432f8233181a172420041098456316401a40c385ba00ac06182a90ada00040fe8263044a076c1c140c38002098c16e81fd044a0712044c07f0bc50156134822a8023004402a404d8fce192c5d54047803a127c2b98710808b000401e8035087e101460e804d099215f4061401180720b54084874917de00445958b3b008e2b32017c02f008a022206bc0d7157900ce2ca80331529015655e8abb00aa2b0a080cabf16922cdc13d8b8081bb058455e40b582fa353a049c3ab075a061a017c10d155d00ae0158001005e203404982b114121a4c61740938056000401780c903d20512044cad302022da2020c9e3063d00ae000802f04a202d4000802f00820374115808b0112186430d83350792024c0908125021600ac1a1410b84f208ec07282b101c21cdc19c816508ea2dda049ccb7066a03ec08581090c261b5c1958029012502d600080dd03fa02d4134822100f902d60fe8001005e07a42fd804101ba01fc11586190c3615cc19a81471a9202d4119867c828f076c18f8485163d03fe07f80d6821b2af40838ac082172d145978b6f15a6051c5b340d7968a2cbc13d8b6a816f0a0459040b58b9e0fd410e4055808e2aba020c02f00020944114804080732cbc0b08ad316ce00e400886e7016d011608680ff15b1010603f802f0002168c06e85e70bbe020c33b867b0cea011430d84a901f6127c12b85fb03d216343f381fb0cb61aac0b5851b02d20154085813b08e2075427583db08160cec1cb82790081016e21286be80830c7c36b8cb900820b3c3a48bef182e02d466a805b01ad042e0f480e5186a0bbc5044045800217ec0f484690b1a1f9c32d8c7b04ae3424022816903fa01540a1813d03aa028c07180db07be03c206ec001049600ba06bcb4919aa2e12022c0d701ba2da40228a9a81bb042c0868a9081af2af40228a7480b70c445ca4037882e220a017c02f04420004017816304d230c410385ad03ca07c40b3861b0c2a07e40d581b5099216c401f814300b60d0c06e80e101ca0e6400e849f0d1a00dc69780d70a0e0bbc0ff41b582d2197c28084c70b2d06ae160822f0685059e000802f02c609a461882070b5a07940b3861b0c2a10141d485b10ae601742644167801607f20b1c223005d05865b3842116d1002e0058a91157a042c5b4402f840e09b401781f1023e046c08c822b0cee179c0b080c104d90586136800106de32dc087c169163e2c745838a81082e0f9c0da405b82ce0582017c20703e2043c02d8343045e05840178166821f186c000405b840e0b0413c826d03e20004017805b045206ac021808d07c2058a02dc02f0456179c254836f15022c3c5838b1d163e2c5c1f3805b021e0782103c2d7040e0d0a0fecd31110907c604e82c3068506ae0308cdb013a0d0a0c6c61b066905865a28b5705222dba0a2c61907d9007e00f831e80cf08cc5cf401f890a0cd2006c2ab003d00060338211001a051400080291082019c13781610b9606aa0b0c66d04de20346178d3505561a44659400d828a000401489dd00ce1aa432f864d13b6261c0b0892f0f5e1c4c0f88d2904e6003410a8213118205a46148afd15fe29f45598afb08460fac0c641f19a5209da03ec1db064e2c5a006c5cb055e0032001c00306d100d601a807d152107160ed838f1501041608282ca828b085c033403d807a07f2033c067028a09dc11081c483bf14bc1a080a70c7907160338001063e077c0e286a883bf0c7c0a28067000200a44ea81df118200144c384f9046a0fbc4df86ff0b8a0b645f187c3071a34b43f9835d129211cc4eb80e30279077e01489d5063e0a5c059812a838b1934014865f0a8e1ab44ed89870d1a13c465289be828b02b40338001063e04ae01488c1000a261c1f7815b0eb9) (ReplayFast.packedGroup 6 0x80c1d18b07164200cc5404009804e002c00181b118620e6c0e081c701c6155c035820f0afe15dc10d821103ce000430d814300c2011c24f867907c200245358a65190e28f2015c029122d009e001800b055a084413680ad05760adc40680608047026c552400380160864001401b82e22f32001c0010036098c0118003006a0a5a011c01b005e000c00581e7000210fc20284a5075216ac60e865b042e158401f401b8072000c00581e7000200bc00d8093020a07f461885f50b9618e4013802b0045006e017800b042e000c0058001007a07f461885cb003500e6005821700160864005820d0006079c0008045186207f401a80390079011600582b9005e000c189803f808a07f201cc0c9087e1bdc30a802a805f086c005402b84661bca011c02f08d500864ef8029124d000e005821700060084064800b03ce051400040218016000400180210d0e172c336831301ba008c64f40218016084400085f50b96000c015863904da0864108821b0d0e07742e580010bea15540f3866d062621a464f8021004601c40a78233047a0dbc379867308d604cc58e8b27160e2c845408ae706160b8a015c00b0b9600042fa81e70c660ae430c856a80070004005802b0b1200e401f825700060d0a01fc001001600ac2c48039071a000c10d8219027a015423986190c3617ec2c4803903ce0c1c1cb803f02260c7c04686d7123213c42f28d070a0e352c3e08047075e176c25d405580aa2b4c56f828915a9015602a8b6f05362d9202ac28b050e2df201fc5730466013201cc1e70bea172c2bc83810b1900be26f84e90b5100ae005820d0416079c000802b018202f412b802f01920b1467a86150c321f9c5d5823300ce196c0fd81cb0a3e32c41778399039204cc096854f011900be015800b041a00042fa82b90c6a21a403f80bd000203046218cb70c32095c05c800b041a082c0f38cf50fce2eac033897703f632440a881d504062b9c1d1805a8057002c10681e7000200ac13685fb055e0aac06482330c321f9c0e586ab0a3e073c10c81d5027500ae108800a804f024c31c87e3046600fa005c001004e098c013800b000200bc015825d044a0c4c0938293160d00ae0138225005600e408282968057009c112802b000200e430d84a5001618b4017801b8c3612a430c866d00ba101400884c90752303432b801b175500fe3798d2280730b74013402f844e009e00580010056009c01785bf0c5a18bc12b838d013a015408c871c805f000430d802e806f18cc00e81e900bd00be000802704d200bc12b8037045627ac0794037800200ac2fa802f0c72009c01b803908ce026400586870aaa19b418980690cee19ec6b086aa80730004013802f006e09a411480270002095c04e810910cd00be01b8001004e09a401c822b13d600bc0058aa703b22c7c58b8acb020e04d201cc02b001618cc01b8001004e09a4017825700720af418940398bce0c8c4408b4b16fe2ce456c837916b500de000802704d200bc01b8039045604b408c80c3071900e60008037004e095c134802f017a0e3404e811b02322fec65b8677021d00de000802b0016009c134802f0c6600dc115808b025a010458f40378056002c0178aa706260af411481d5028100be013800b000200ac21f8269005e16fc3168cd3045500be0008027087e002c01585f5005e129463884a90c66095c04e881f0cda35242f385a9103a1f8a017c001004e047c12b809d071a009c000843f005609a4097822b001618cc2f3849e804f002c0158027006e00fc01c826d00da18b42e380ef005d01b601c826d000200ac00580270c3600fc01b80d903a2028c4af806d1a0a08aa036c001010600ac30c81d10bea18e4232806d03d2002c3368313016e0cec050808901ae1a7c02640d9800200ac01c826d00161a1c01f80930cda03741894039807e00dc01380010c3600e2017c02f052d00e6128838d065a0a5c18f8485007100fe01b802700160004015803f04da186c25284a90c5a117405bc1e90626179c008869f0096022201fc1e5006e009c0058001005617d430d8251094a31c4254862d013a207c2f38233002100e60d48b68806f03ec013800b000200ac2fa8313006e00fc13680b70c7216fc11580850116186c01c81d101460e4407c40398b660a9401c810105322ffc5a68abb195a2d2a05bc03f04da07a401b800b06261a1c2aa8001005617d43168869016e036423281d10b160cfc30d861903f619c42b08d0901ad02de3368093027a08cc379846b09be16a411487e2807f00dc00580b70626088401f814281af21242a9884510a60ec407a40b7844204f201bc027000200ac2fa8037016e18e42df822b0116186c24f40b7806e09b40058001005618b4230845f01ae04dc11480b681bb18640f485f504660fc4026802504820bc206bc3130cda1554115813b010619ec1af84ee806f009c000802b0bea00dc31c85810b7e186c2d681e5093e022c0764037800200ac23080fe804f00ac0058633003a18bc3438555000217d4553866d0ab60c4c15e82b304da07942d6831500ce08cc259865b03f6151c2d8836105e2054c06b802f01ba009c01b40dd83aa04fa06bc49f07e6011a01cc0391579030e04e8257027d024611081428113155435e81de802319b4388400b800200ac061800b0112039406b863b10d2)))) (q (q (ReplayFast.packedGroup 6 0x310a02dc009195e198c6754047863e011c14b805b017e252202dc029017e2362023c021052e141424d80f301ea12ac0d98541155200f41cf84950146011c0148d5b13a627544eb86b500b5011e48d8047122d03ce29e81b3073e141424d80f281eb248401489da81e7002432f8cb7195e1902078c61900dd030e29785f90835026630080c280f7026403d4077813201da033c09900cd01be04c806e809b026402640ef813203c2076c09905b503ae04c814481cf026437540e581321582071c0991911038604c817e81bb026467a40d98132178a06bc0990c55032e04c8c448193026411940c781321c2a062c0991755030e04c858c805b026401640b7928600a44684039813200e411940b1813201fc06240278a62009a057c5771931028e4c3802911e102862a08502813b057c0c14099903200a44204093887e1f6a046c687092502260bc8c56810719a45f5407f907a00a440b407d922223c41a8890480cf03042a1806680eb01d41bb888480f7149429085c10fcd01de3f38c9680eb0df44f3848313dd01c619282428073141c01c406f8c2a2eac2b985dc80d71a0c333807480d30f541ec84a280cf0ef41e68067093219640f1403b92662f2c0eb40398cde256201ac039006a00f427c8559007600a40fe89a505d617143e18d5100d2039c022403b807600e64af80350072011601486f5137d00ee29a85590a9200a401e84f913be00ec03789a5008a1bfc2e281790cce067408987c309c613ac36b8a7b095609842398715075e0f8c65189d2807700f4014898702b6277c27c80fb0a6a15241c6806f134a011437f87010b8a05e4333838702261c7c17381f70bb61f0c18c86d7012a032c53d82fd095616740d387670e2a00ec210806b07c60d1a037c029130e0bac002406d8a8e1c14272850e80d7199c1c38cee80d3156419a40678a0e0522030c68903f5017e004833c80bb0e74037402f8cda141c23e401989e213e444b4013928e00a446b4009805e0064009834f001202fc0c8820906260d94014803500ab00e469d8948801300bc00c8013069e09540e9895f032200fc01482971182001400489da807f08240148981117626844f689bb09ea0bac1ac873c806b00a44c3402f806a006434380130a82201c6178aa90c3a1254017890911ce0074483890b03120644486402f806a2aa424a847300321a1c617861d0a82201c0098191005e224c4488897112a0ec461b84f30a6e0152017c013006a150440380bf00321a1c617861d155212540c8847300ba00bc189836506c6017c01f891d120224540c987f6807f073401f405f91fa07344f6402f91a2222c00788d306d600ba02ec8eb111a23a447688ef0a6e13ec1d88c3700ab01543cf86070bb612ec353403f808e23ea01ac34f002600641b1805d000a246c48888f10d0e0c4c617819115522a9c1b2861d08e60f041d287770ef61c7c0c585c5007e124401a403f807e136426884d50ff6225462b891c807f00fc44c4055876214dc02a40359132218c0028905006a245a02dc17509f6063c29d854d081e0f4468185170d6e191c635400982f202cc00440198032016c01489de80bb074c12a405b80320d8c022c029130e230417689be8033249c48880190a0a02fc2a088070026246c44c88f111b2001448b83b5008e2414490868d0cbe011200cc9270032244200ec1590992109200cc29711322aa42a0805b0026006448f849106ae245c1b188f1120a0ee41b689210cbe132432081590716060c33286ff00be001200ccaa90a0a004c229801d0946205c4788363120a01744908cb70cbe131400c83f7177e19f202ec36d09ea057c02e800480bf1c7c23f405d8cce1db462a847e808f13ec023405b8026246a02ac3d1084d011e29b815f07621fa423d4019895e15042a885a502621a9c00c86150995011607b864080270814009402782f22f32009c53f0a0a157c4c4834f03a6004c4af8027008a223c45c88b3032a1a1c0c888a5117a093c381404592be262434381910e061934488804509f6261c4df8ca513b501164cf897f13a205e414e402780522264014853f0a0a157c0e9801312be0d3c022802710be0d9c3438aa7032221741e088830e060e9416f815f0c9a06b2022c029002619b429f85050abe074c4af8c7513120d3c34382f30ffa2a9c0e0861d03220f040b487031a860114023844111fe00d447b40478052237401a88da808b244c47d88f511d2237c48a82df019a057c5644013807a01142ac80290a7e14142ae847318ea262414b89df13a6275c36787b90eea1d2c0738029130e056c03d854d107e20ec1a789bf0c36065434180470026015409c82cc80ab00a43cf87a1035e1e3c2e2856f13b5004e03d8117015e02c40098177018e11bc3b58114808f05cc172846f02961c02022c9111312245c493835711e213ec0028667173a0dcc37f80e70e3e00fe23f8904807b226401cc029118100d60bc836703dd00ce27a815d030900be4a2802911a9009e439802910c1003e4a08029119d002e3a18b1906162c12004c15d0eba1b32001ca0714fe0bfc00740018002085c005400180160864000800b000606c461880770016000c0d88c3100fa07f2000c0fb0016009c001806b041e17342c0821b036208440008c3100ee09b40048a090c3600bc09480eb02260232017c68d05a2) (ReplayFast.packedGroup 6 0x14455480ad014a185403b80a1094603642e48d4b0132170c051804b12be00e45d9809500d2289c1828a3a80d30bec17c8a20809702741894023815a023402585050a821574007809309461a1c004807f00be195c33685a900ee08e4034805119fe101c5e985551862027c0118621096a035c189832104d2074c088807a811b141433685a900be01fc32b80e48097012c28285410aba017c03f80090aaa023413680a9085e1a1c0558312815317ec2aa86870626035c05440ab811e30ba046c54100120234282855d00be003c03f80090143088433b80a51862195c06285b109461724203404b8a0a19b42d4800f00fe002428c84b301d21574065804b01420294251404b81d2141402f807f0096003c2928753096619b42d483150a322f4c06583210b961b1c25784b5001209b40f5822b02da01ee051838d00f60a5c06680ab14b228e41828a2481570b244eb400f8a0a126c02f864d00fe15040288aa9017e0e7c24a8c310c3a0c4c1b2800f005202aa007c0a3001e03d401e82e902be234c0c480b6801f003c48a82e9112102b6004834c8157252401e83f901e902760df81d2812b298c51e82ff145101ee50d8a1905f22852003c21100f6027404a824d0062099400c81230a4612bc2d88519085a002420e81db146628b451a858f0b6e001a03dc4af013a0254126803104ca006409182590b6210741f085270a4a148c28c807b14c2163c2f6860f04221f8452181a10a59028625780950b6210e4292874e813b025425785b10a4a139426e82210446102421c874e8133074c63681d480b309f427f810300b203443a0409589ca13741108223080d01ae207847706ea033c03581bb0372135c3e2404d8d220132039c1e900e502362a2808c811f0acc0ef407b94ba297c29740738b7e0262035cbe30f7e1c6c36c835d099e2a4a033c3130035015e326865f00670d3c019803d01ea24440db8948809b15542ff8c2e806700a4015c01f11b1002e005851515d50066035807f0d420d8c30c86150036155407580c7003216fc363804d0c7201cc069869d08c615a200cc0190d420d8c03f86190c2a006c0638033007a186c196806b04ce09ac0518011029a03d40af802b00b62bb468080668057002418f84810056015a019c07f0c32185400d80c70d4205340b44019803601ec01484730c360cb40518191006614cc00c803d01ea0224002407b80120c7c1b184730c360cb4035853300f62442044ca7b0be6022203dc0a3069e00d403d815b09f2130c1ad893a80f700d4051834f06f622b400e811d113501ae30d806a80e70cdc0aa82f080df0c2c574406d96622d8c17f8af480d701fc03586a10036186417080ea80d701fc1b181f505e22ecc01281550c921a9400d855501d618cc061406780ce0c2c5788ab504f62c0202dc05b16822ccc1818aec80cf2b1c5cb827b16a9016e02d8b7305fe2c0a02dc30106162be2029c01f121d011e0fa8a2b143e0bfc518401f800a014c023801e80a7011c051802900120d3c492806b06c6240a023c0330d0e1d4c0bd8371036600a403f836303220e544828921185a035c0cb891f0e0605bc23b832c8067002418f402180362a9c00d804f03ca155c2a380210652257c336819106262ecc126861b0182096402d803300a606fc0de804702ae019c09e849904222fdc0fc844f005a148c03983dd1515019e0f280e280b7006c4af802106522ecc189866d03ca155c06d80d5038e011c0ab81f90059014e0f280b501c604ea027c0a500350086209848f01be006c2a3868700da066c010404783ca05a40278d3700ce10dc32f8501011e01ec33e40338176066c05540218aae116c0f2802d01ce014c224401b8042006c4888987008e26fc3418033006a25241008004808f006c4c3891100421a340028667006600d44a4818f02f61dc41c487170e3207dc312804713b613c412f8c810f05011e2a284c90cbe0564355834f0239006e010801b0d92011a00dc0210d92006c18f4033863e011c00dc07f0012154401980290a822aa4028803d08e603d402d806f1312028448d891f0a6e103c051815f012a1e6421586070d5a1aa4292868b0c9a006c01c409589ea1c3a037c07f004200cc02880f5005200f448b80950052245c554807f00a2123448f83d1014603d4255803d09ea057c037405b80fe00cc02880f5005200f42a0800900b61ab4051809d122e0ee430d891a813b00cc014803d0012150402d86ab0146193403f805101ea2aa423989890142246c48f85370692103c5e687a70f5e135c0c586e108b203f404e405b80fe014407a803d0a0a00a400485510a4a1a2c02d8989123614dc05686a90c9a00e400d80a2815b1a2434c80f080b702b403f805101ea00f40148009122e016c30d809592360ee4051405b805203ec1ab89170d1a03d401e86a9014605a403e83b902be29f448d835317b23002019c8c10a0a244402d8539095600842a684f502ba03cc4e9898913aa02844eb8479081e179c002866702f202cc2e282a309b600cc5fe8094816702cc004870d0f321cec21581950c0e26fc2a08c1481e70574282853907c203cc4eb8c7513aa0cac05984bd09060c5c2898799085103ce0ae84f509560f44037c0050a9a199c0bc857108dd016e03f80f500a31ffc27e80090992197c65b865b00b61aa4028843900de)) (q (ReplayFast.packedGroup 5 0x1a1c617866d000609940518009001606fc0ed80211236248401e8005063e005427885310112001c3ca80388017002c00180a30012248401e8005063e13c4298815f01122b8c23980910781003618983650032005c006802b12210036264800d01460d3c014853500a90036004834f00a6004c02583cf0012007c4ec400b84b2000e00d8011062619b4006807f0146002400c8271004602e406080bd0016005c26480270c9a19e433b83450cae197406b8cff0066055c07281b301c2037406d8085010e08ac24f804100ba01b4001803114e6009450e40278016006400b84c9001a00441388023018200bc00ac0a3001200f418f80f5065a01140af854b122d002e3438c2f001a00640088271062619b42aa80a30012257c19781d500ae002c2b38169002a0124280814d030202c42f384ef0c520eda011c00d0032004413883130cda155403f80a30012076c0118027065e0ccc02b800b0ace05a42be814d1732177c07640278032005c011800903b61a1c0068019002209c4264803f0d4e1934019402380120c4c0ed8687001a006400882710cda155403f895f072606440b48047007e008c35380270cf219dc0e1819900ba010c016822a807f028c351854700160e1417840278d0e30bc00c80110cda003403f86a7009a19e433b80c90b96172402180ee8023028c00480110c9a197c01e831f01ea009c00240118cda00440b482270299004616e8687185e0a9c18980a30012076c113800b00220cbc1788395016a1c0c040805e807311dc48f4037801222fa012c09700b1005e18d8d3902d100361b180630c0a00dc00d806f0aae093400c8253048e028c004806700c200940c88c310cba0c6c0e8863d007201cc0068017014e139c02d81c903b608ac09b808b0b4e0f1c032803f1235018e01b8aa7003500de1b180690afa05a40d1801b0a8a0d8c00c807f0d0e34e40318663047e00da034c06900df0d8c1268d43004901a600481d5049a028c02b800a80c71554038863d01d1016e5058a0d05fe2842012c2470032028c004801b06261a1c3368331185e18040e882b3001a0644381806904860e540b4802505e2159c05884df09c619ec28381c90456076c09b84190082016a023c047014500b6031802c80d3147c29540538012014c009401f803e2542025c0090095017e03a8b2900de2c22021c271008608aa028c0a300120d2a025c8bf003e2272011c09b004609c201cc1e90d46035c189869b06c618140474037818e00dc3604023814e2f7a00ec029003a167a007c023001e02340564023863a008a007c023001e017c03f8505001215541128687185e02bc194854104aa) (q (ReplayFast.packedGroup 3 0xc014807d0001001600d8005000600bc01488d90cae01fc32e8c31062a0394014891f123601ac1c6400380060c7a002c31f000a000e00d80010006028a002c01b00020c7c0c88029123603d448b80090145000e343891113aa0d5401a89bf1292063c00184330322276a001c00502f634b4620838d06ca08ec0018078801300ec184854a8007000c0cf40078006013a000c0010007006c18983650d66000c0f680a300120d3c0068391072606440038029003a00d441b8839006e268c4de830f13b21b2c02881950a7213d43988809061a194432787570e3e1d9423f822d0105001e00683130722064400c80170726) (ReplayFast.packedGroup 0 0x2003c00d4001800e0c7c002801b12be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20957 : (runProg 6 (evenMask 217) (s20957,get4 s20957 0) p20957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h86 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),(R Z5966 u16 16),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1884,(R u113 Z2720 113)⟩,⟨⟨(R Z166 u20 20),(R (R Z4885 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1153,(R Z6770 u16 16),Z1153,Z1153⟩,Z2060,(R u45 Z3119 45)⟩,⟨⟨Z357,(R Z5142 u78 78),Z357,Z357⟩,⟨Z1316,Z7278,Z1316,Z1316⟩,(R u124 (R u107 Z2271 107) 124),Z3433⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5609 u90 90) u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1586,Z7777,Z1586,Z1586⟩,(R u113 Z2512 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4453 u56 56) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z6174,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,Z1956,Z2806⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4975 u56 56) u76 76) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1178,Z6853,Z1178,Z1178⟩,Z2097,(R u126 Z3202 126)⟩,⟨⟨Z384,(R (R (R Z5179 u56 56) u78 78) u120 120),Z384,Z384⟩,⟨Z1468,(R Z7365 u16 16),Z1468,Z1468⟩,(R u109 Z2320 109),Z3488⟩,⟨⟨(R u109 Z664 109),(R (R Z5664 u91 91) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u64 Z1634 64),(R u49 Z2532 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1076 86),Z6350,(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z1986,(R u49 Z2898 49)⟩,⟨⟨(R u86 Z289 86),(R (R (R (R Z5017 u56 56) u76 76) u96 96) u120 120),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1196,Z7003,Z1196,Z1196⟩,Z2199,(R Z3258 u128 128)⟩,⟨⟨Z404,(R Z5268 u96 96),Z404,Z404⟩,⟨Z1507,Z7477,Z1507,Z1507⟩,(R u126 (R u109 Z2358 109) 126),Z3524⟩,⟨⟨Z758,(R (R Z5721 u56 56) u120 120),Z758,Z758⟩,Z1771,(R u113 Z2603 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4757 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1136 86),Z6478,(R u86 Z1136 86),(R u86 Z1136 86)⟩,Z2032,(R u124 Z2986 124)⟩,⟨⟨Z334,(R Z5110 u78 78),Z334,Z334⟩,⟨Z1257,(R Z7173 u16 16),Z1257,Z1257⟩,(R u107 Z2229 107),Z3339⟩,⟨⟨Z478,(R (R (R Z5528 u56 56) u91 91) u120 120),Z478,Z478⟩,⟨(R (R Z1545 u22 22) u62 62),Z7602,(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,(R Z2485 u128 128),Z3574⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5792 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1837,(R u84 Z2664 84),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,Z6008,Z962,Z962⟩,Z1888,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u84 Z179 84),(R (R Z4900 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1157,Z6797,Z1157,Z1157⟩,(R Z2072 u56 56),(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z365,(R (R Z5149 u78 78) u96 96),Z365,Z365⟩,⟨Z1326,(R Z7301 u16 16),Z1326,Z1326⟩,(R u45 Z2298 45),Z3451⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5616 u90 90) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1591,Z7783,Z1591,Z1591⟩,(R u113 Z2516 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z6198,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,Z1965,Z2827⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,Z6870,Z1184,Z1184⟩,(R Z2101 u120 120),(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z388,(R Z5223 u91 91),Z388,Z388⟩,⟨Z1488,(R Z7386 u16 16),Z1488,Z1488⟩,(R u109 Z2325 109),Z3495⟩,⟨⟨(R Z693 u16 16),(R Z5679 u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2553 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4636 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1124 86),Z6414,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z1991,(R u113 Z2937 113)⟩,⟨⟨Z308,(R (R (R Z5047 u56 56) u76 76) u120 120),Z308,Z308⟩,⟨Z1209,Z7042,Z1209,Z1209⟩,Z2204,(R u64 Z3274 64)⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5273 u56 56) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1515,Z7532,Z1515,Z1515⟩,(R u45 (R u43 Z2383 43) 45),Z3547⟩,⟨⟨Z772,(R (R Z5739 u56 56) u120 120),Z772,Z772⟩,Z1780,(R u113 Z2613 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4827 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1140 86),Z6588,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2043,(R u43 Z3019 43)⟩,⟨⟨Z341,(R (R Z5118 u78 78) u90 90),Z341,Z341⟩,⟨Z1276,(R Z7182 u16 16),Z1276,Z1276⟩,(R u107 Z2238 107),Z3382⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z5547 u56 56) u96 96) u120 120),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1574,Z7654,Z1574,Z1574⟩,(R u49 Z2492 49),Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5810,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1853,Z2681,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4104 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z6058,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u45 Z1905 45),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,⟨⟨(R u1 Z195 1),(R (R Z4912 u76 76) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,Z6820,Z1161,Z1161⟩,Z2080,(R u109 Z3145 109)⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1333 u28 28),(R Z7317 u16 16),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2308 45),Z3456⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5639 u56 56) u90 90) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1614,Z7791,Z1614,Z1614⟩,(R u49 Z2524 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4537 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1063 u22 22),(R Z6250 u16 16),(R Z1063 u22 22),(R Z1063 u22 22)⟩,Z1973,Z2832⟩,⟨⟨Z258,(R (R Z5001 u76 76) u91 91),Z258,Z258⟩,⟨Z1188,(R Z6901 u16 16),Z1188,Z1188⟩,(R u109 (R u107 Z2139 107) 109),(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z393,(R (R (R Z5243 u56 56) u90 90) u120 120),Z393,Z393⟩,⟨Z1494,Z7428,Z1494,Z1494⟩,(R u45 Z2330 45),Z3501⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5694 u56 56) u91 91) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1742,(R u113 Z2558 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4694 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1128 86),Z6430,(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z1995,Z2966⟩,⟨⟨Z321,(R Z5065 u78 78),Z321,Z321⟩,⟨(R (R Z1225 u22 22) u56 56),Z7098,(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,(R u43 Z2213 43),Z3318⟩,⟨⟨(R u65 Z440 65),Z5298,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1520,Z7536,Z1520,Z1520⟩,(R u109 (R u107 Z2409 107) 109),Z3555⟩,⟨⟨Z812,(R Z5755 u96 96),Z812,Z812⟩,(R u43 Z1789 43),Z2628,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4848 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1144 86),Z6638,(R u86 Z1144 86),(R u86 Z1144 86)⟩,Z2048,(R u107 Z3037 107)⟩,⟨⟨Z348,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z348,Z348⟩,⟨(R (R Z1301 u90 90) u91 91),Z7209,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u43 Z2243 43),Z3393⟩,⟨⟨Z512,(R (R Z5592 u90 90) u91 91),Z512,Z512⟩,⟨Z1578,Z7658,Z1578,Z1578⟩,(R u49 Z2499 49),Z3602⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z5831,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,Z1866,(R u49 Z2693 49),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z6126,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u109 Z1931 109),(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4917 u56 56) u76 76) u78 78) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z6849,Z1167,Z1167⟩,Z2088,(R u126 Z3189 126)⟩,⟨⟨Z380,(R Z5166 u78 78),Z380,Z380⟩,⟨(R Z1383 u28 28),(R Z7351 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2314 109),Z3463⟩,⟨⟨(R u109 Z657 109),(R (R Z5653 u91 91) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z1621 u91 91) u96 96),(R u49 Z2528 49),Z3674⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4571 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1068,Z6302,Z1068,Z1068⟩,Z1981,(R Z2836 u120 120)⟩,⟨⟨(R u86 Z276 86),(R (R Z5012 u76 76) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1192,Z6937,Z1192,Z1192⟩,Z2175,(R u64 Z3220 64)⟩,⟨⟨Z399,(R Z5257 u91 91),Z399,Z399⟩,⟨Z1499,Z7455,Z1499,Z1499⟩,(R u45 Z2336 45),Z3517⟩,⟨⟨(R Z748 u16 16),(R Z5708 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1755,(R u49 Z2586 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4747 u56 56) u76 76) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1132 86),Z6458,(R u86 Z1132 86),(R u86 Z1132 86)⟩,Z2018,(R u124 Z2975 124)⟩,⟨⟨Z330,(R (R (R Z5069 u56 56) u78 78) u120 120),Z330,Z330⟩,⟨(R u86 Z1230 86),Z7139,(R u86 Z1230 86),(R u86 Z1230 86)⟩,(R u43 Z2224 43),Z3322⟩,⟨⟨Z459,(R (R Z5511 u90 90) u96 96),Z459,Z459⟩,⟨(R Z1540 u22 22),Z7597,(R Z1540 u22 22),(R Z1540 u22 22)⟩,Z2435,Z3566⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z5774 u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,(R u107 Z1827 107),(R (R (R Z2653 u20 20) u56 56) u60 60),Z3799⟩⟩,⟨⟨⟨Z152,(R (R (R Z4864 u56 56) u96 96) u120 120),Z152,Z152⟩,⟨Z1148,Z6739,Z1148,Z1148⟩,Z2053,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨Z352,(R (R (R (R Z5134 u56 56) u78 78) u91 91) u120 120),Z352,Z352⟩,⟨Z1312,Z7242,Z1312,Z1312⟩,(R u43 Z2249 43),Z3403⟩,⟨⟨(R u43 Z522 43),(R Z5602 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1582,Z7771,Z1582,Z1582⟩,(R u113 Z2507 113),Z3615⟩,⟨⟨(R u86 (R u84 Z921 84) 86),(R (R Z5853 u56 56) u120 120),(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,Z1877,(R u113 Z2713 113),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z958 u20 20),Z5978,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1885,(R u113 Z2725 113)⟩,⟨⟨(R Z167 u20 20),(R (R Z4890 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1154,(R Z6773 u16 16),Z1154,Z1154⟩,Z2062,(R u45 Z3121 45)⟩,⟨⟨Z359,(R Z5143 u78 78),Z359,Z359⟩,⟨Z1317,Z7281,Z1317,Z1317⟩,(R u107 Z2273 107),Z3434⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5611 u90 90) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1588,Z7778,Z1588,Z1588⟩,(R u113 Z2513 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4455 u56 56) u90 90) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z6182,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,Z1959,Z2807⟩,⟨⟨(R u65 Z232 65),(R (R Z4980 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1180,Z6857,Z1180,Z1180⟩,(R Z2098 u120 120),(R u126 Z3203 126)⟩,⟨⟨Z385,(R (R (R Z5183 u56 56) u78 78) u120 120),Z385,Z385⟩,⟨Z1471,(R Z7366 u16 16),Z1471,Z1471⟩,(R u109 Z2322 109),Z3489⟩,⟨⟨(R Z665 u78 78),(R (R Z5667 u91 91) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u64 Z1640 64),(R u113 Z2549 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4598,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1094,Z6354,Z1094,Z1094⟩,Z1987,(R u49 Z2902 49)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5032 u56 56) u76 76) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1197,Z7004,Z1197,Z1197⟩,Z2201,(R Z3260 u128 128)⟩,⟨⟨Z405,(R Z5269 u96 96),Z405,Z405⟩,⟨Z1509,Z7492,Z1509,Z1509⟩,(R u109 Z2360 109),Z3525⟩,⟨⟨Z762,(R (R Z5728 u56 56) u120 120),Z762,Z762⟩,Z1774,(R u113 Z2604 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1137 86),Z6498,(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z2034,(R u126 Z2989 126)⟩,⟨⟨Z335,(R (R (R Z5111 u56 56) u78 78) u120 120),Z335,Z335⟩,⟨Z1258,(R Z7176 u16 16),Z1258,Z1258⟩,(R u107 Z2230 107),Z3351⟩,⟨⟨Z484,(R Z5532 u96 96),Z484,Z484⟩,⟨(R u126 (R u86 Z1554 86) 126),Z7637,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,(R Z2486 u128 128),Z3575⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5798 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1838,(R u124 (R u84 Z2669 84) 124),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3890,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z968 84),Z6034,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1889,(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,⟨⟨(R u84 Z186 84),(R (R Z4904 u76 76) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1158,Z6800,Z1158,Z1158⟩,Z2076,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z366,(R (R Z5150 u78 78) u96 96),Z366,Z366⟩,⟨Z1327,(R Z7305 u16 16),Z1327,Z1327⟩,(R u45 Z2299 45),Z3452⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5619 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1596,Z7784,Z1596,Z1596⟩,(R u113 Z2518 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4499 u56 56) u91 91) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1038 84),(R Z6234 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1967,Z2828⟩,⟨⟨Z244,(R (R Z4990 u76 76) u90 90),Z244,Z244⟩,⟨Z1185,Z6871,Z1185,Z1185⟩,(R u45 (R u43 Z2103 43) 45),(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z389,Z5224,Z389,Z389⟩,⟨Z1489,Z7402,Z1489,Z1489⟩,(R u109 Z2326 109),Z3496⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5683 u56 56) u91 91) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2554 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1125 86),Z6418,(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z1992,Z2942⟩,⟨⟨Z309,(R Z5050 u76 76),Z309,Z309⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z7059 u16 16),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,Z2205,(R u64 (R (R Z3287 u60 60) u62 62) 64)⟩,⟨⟨Z429,(R (R Z5281 u56 56) u120 120),Z429,Z429⟩,⟨Z1516,Z7533,Z1516,Z1516⟩,(R u45 (R u43 Z2393 43) 45),Z3548⟩,⟨⟨Z773,(R (R Z5743 u56 56) u120 120),Z773,Z773⟩,Z1781,(R u113 Z2614 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1141 86),Z6590,(R u86 Z1141 86),(R u86 Z1141 86)⟩,Z2044,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z344,(R (R Z5119 u78 78) u90 90),Z344,Z344⟩,⟨Z1278,(R Z7186 u16 16),Z1278,Z1278⟩,(R u107 Z2239 107),Z3385⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5573 u56 56) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1575,Z7655,Z1575,Z1575⟩,(R u49 Z2493 49),Z3598⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5819 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1856,(R u49 Z2682 49),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4108 u56 56) u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),Z6102,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 Z1918 109),(R u126 Z2768 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4913 u76 76) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1163,Z6823,Z1163,Z1163⟩,Z2082,(R u109 Z3147 109)⟩,⟨⟨(R Z377 u16 16),(R Z5158 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1371,(R Z7323 u16 16),Z1371,Z1371⟩,(R u45 Z2310 45),Z3458⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1618,Z7792,Z1618,Z1618⟩,(R u49 Z2525 49),Z3660⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4539 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1064 u22 22),(R Z6274 u16 16),(R Z1064 u22 22),(R Z1064 u22 22)⟩,Z1975,Z2833⟩,⟨⟨Z262,(R (R Z5002 u76 76) u96 96),Z262,Z262⟩,⟨Z1189,Z6908,Z1189,Z1189⟩,(R u109 (R u107 Z2140 107) 109),Z3211⟩,⟨⟨Z394,(R Z5247 u91 91),Z394,Z394⟩,⟨Z1495,Z7438,Z1495,Z1495⟩,(R u45 Z2331 45),Z3503⟩,⟨⟨Z724,(R (R (R Z5698 u56 56) u91 91) u120 120),Z724,Z724⟩,Z1746,Z2575,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4696 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1129 86),Z6434,(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z1996,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z323,(R Z5066 u78 78),Z323,Z323⟩,⟨(R (R Z1226 u20 20) u56 56),Z7109,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u43 Z2214 43),Z3319⟩,⟨⟨(R u65 Z446 65),(R (R Z5299 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1522,Z7537,Z1522,Z1522⟩,(R u109 (R u107 Z2419 107) 109),Z3557⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z5757 u56 56) u96 96) u120 120),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,(R u107 Z1815 107),(R (R (R Z2650 u20 20) u56 56) u60 60),Z3793⟩⟩,⟨⟨⟨Z139,(R Z4849 u96 96),Z139,Z139⟩,⟨(R u86 Z1145 86),Z6658,(R u86 Z1145 86),(R u86 Z1145 86)⟩,Z2049,(R u107 Z3042 107)⟩,⟨⟨Z349,(R (R Z5126 u78 78) u90 90),Z349,Z349⟩,⟨(R (R Z1302 u90 90) u91 91),Z7229,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u43 Z2244 43),Z3394⟩,⟨⟨(R u43 Z516 43),(R (R (R (R Z5594 u56 56) u90 90) u91 91) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1579,Z7721,Z1579,Z1579⟩,(R u49 Z2500 49),Z3606⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5834 u56 56) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z1869,(R u49 Z2694 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4240 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z6134,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,Z1939,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨(R u65 Z225 65),(R (R Z4927 u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,Z6850,Z1168,Z1168⟩,Z2090,(R u126 Z3191 126)⟩,⟨⟨Z381,(R (R (R Z5168 u56 56) u78 78) u120 120),Z381,Z381⟩,⟨(R Z1385 u28 28),(R Z7362 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2315 109),Z3464⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1623 u91 91) u96 96),(R u49 Z2529 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4573 u56 56) u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1070 86),Z6306,(R u86 Z1070 86),(R u86 Z1070 86)⟩,Z1982,(R Z2837 u120 120)⟩,⟨⟨Z277,(R (R Z5013 u76 76) u96 96),Z277,Z277⟩,⟨Z1193,Z6950,Z1193,Z1193⟩,Z2176,Z3237⟩,⟨⟨Z400,(R Z5258 u96 96),Z400,Z400⟩,⟨Z1503,Z7456,Z1503,Z1503⟩,(R u45 Z2338 45),Z3519⟩,⟨⟨(R Z749 u16 16),(R Z5709 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1756,(R u49 Z2588 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4750 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1133 86),Z6460,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z2021,(R u126 Z2978 126)⟩,⟨⟨Z331,(R (R Z5103 u78 78) u91 91),Z331,Z331⟩,⟨(R u84 Z1233 84),Z7140,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u43 Z2225 43),Z3325⟩,⟨⟨Z471,(R (R (R Z5517 u56 56) u90 90) u120 120),Z471,Z471⟩,⟨(R (R Z1541 u22 22) u62 62),Z7599,(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,(R Z2457 u16 16),Z3569⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z5775 u56 56) u96 96) u120 120),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,(R u107 Z1828 107),(R (R (R Z2654 u20 20) u56 56) u60 60),Z3800⟩⟩,⟨⟨⟨Z159,(R (R Z4872 u56 56) u120 120),Z159,Z159⟩,⟨Z1149,Z6742,Z1149,Z1149⟩,Z2054,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z353,(R Z5139 u78 78),Z353,Z353⟩,⟨Z1313,Z7260,Z1313,Z1313⟩,(R u43 Z2251 43),Z3415⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5604 u56 56) u90 90) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1583,Z7772,Z1583,Z1583⟩,(R u113 Z2508 113),Z3616⟩,⟨⟨(R u86 (R u84 Z922 84) 86),Z5856,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,Z1879,(R u113 Z2714 113),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),Z5994,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1886,(R u113 Z2726 113)⟩,⟨⟨(R u84 Z173 84),(R (R Z4894 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1155,Z6784,Z1155,Z1155⟩,Z2064,(R u45 Z3125 45)⟩,⟨⟨Z360,(R (R (R Z5144 u56 56) u78 78) u120 120),Z360,Z360⟩,⟨Z1324,(R Z7296 u16 16),Z1324,Z1324⟩,(R u124 (R u107 Z2274 107) 124),Z3436⟩,⟨⟨(R Z587 u16 16),(R (R Z5612 u90 90) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1589,Z7779,Z1589,Z1589⟩,(R u113 Z2514 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z6186,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,Z1962,(R Z2809 u56 56)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4981 u76 76) u90 90) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z6863,Z1181,Z1181⟩,(R Z2099 u120 120),(R u126 Z3204 126)⟩,⟨⟨Z386,(R Z5186 u78 78),Z386,Z386⟩,⟨Z1477,(R Z7367 u16 16),Z1477,Z1477⟩,(R u109 Z2323 109),Z3491⟩,⟨⟨Z688,(R (R (R (R Z5668 u56 56) u91 91) u96 96) u120 120),Z688,Z688⟩,(R (R Z1646 u16 16) u28 28),(R u113 Z2550 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4608 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1122 86),Z6402,(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z1988,(R u113 Z2928 113)⟩,⟨⟨Z300,(R Z5035 u76 76),Z300,Z300⟩,⟨Z1198,Z7005,Z1198,Z1198⟩,Z2202,(R Z3261 u128 128)⟩,⟨⟨Z406,(R Z5271 u96 96),Z406,Z406⟩,⟨Z1513,Z7503,Z1513,Z1513⟩,(R u126 (R u109 Z2361 109) 126),Z3545⟩,⟨⟨Z764,Z5731,Z764,Z764⟩,Z1778,(R u113 Z2605 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4813 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1138 86),Z6582,(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z2038,Z2999⟩,⟨⟨Z336,(R (R Z5116 u78 78) u90 90),Z336,Z336⟩,⟨Z1260,(R Z7177 u16 16),Z1260,Z1260⟩,(R u107 Z2232 107),Z3357⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5538 u56 56) u120 120),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1572,Z7652,Z1572,Z1572⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5803 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1849,(R u84 Z2670 84),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3892,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z969 84),Z6042,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1890,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4908 u76 76) u78 78) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1159,Z6809,Z1159,Z1159⟩,Z2077,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z369,(R (R Z5151 u78 78) u96 96),Z369,Z369⟩,⟨(R Z1328 u28 28),(R Z7307 u16 16),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u45 Z2300 45),Z3454⟩,⟨⟨Z618,(R (R (R Z5621 u56 56) u90 90) u120 120),Z618,Z618⟩,⟨Z1612,Z7787,Z1612,Z1612⟩,(R u113 Z2521 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z6238 u16 16),Z1042,Z1042⟩,Z1970,Z2830⟩,⟨⟨Z247,(R (R (R Z4992 u76 76) u91 91) u96 96),Z247,Z247⟩,⟨Z1186,Z6872,Z1186,Z1186⟩,(R u45 (R u43 Z2115 43) 45),(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z390,(R Z5225 u96 96),Z390,Z390⟩,⟨Z1490,Z7414,Z1490,Z1490⟩,(R u109 Z2327 109),Z3498⟩,⟨⟨(R Z695 u16 16),(R Z5686 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2555 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4680 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1126 86),Z6422,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z1993,Z2946⟩,⟨⟨Z310,(R (R (R Z5053 u56 56) u76 76) u120 120),Z310,Z310⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z7073,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,Z2206,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5288 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,Z7534,Z1517,Z1517⟩,(R u45 (R u43 Z2394 43) 45),Z3551⟩,⟨⟨Z774,Z5746,Z774,Z774⟩,Z1782,(R u113 Z2617 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4837 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1142 86),Z6592,(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z2046,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z346,(R (R Z5120 u78 78) u90 90),Z346,Z346⟩,⟨Z1279,Z7196,Z1279,Z1279⟩,(R u107 Z2240 107),Z3388⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5577 u56 56) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1576,Z7656,Z1576,Z1576⟩,(R u49 Z2495 49),Z3599⟩,⟨⟨Z883,(R (R Z5824 u56 56) u120 120),Z883,Z883⟩,Z1859,(R u49 Z2688 49),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4172 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),Z6110,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 Z1924 109),(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨(R u1 Z205 1),(R (R Z4914 u76 76) u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1164,Z6833,Z1164,Z1164⟩,Z2084,(R u109 Z3150 109)⟩,⟨⟨(R Z378 u16 16),(R Z5159 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1381 u28 28),(R Z7329 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2311 45),Z3460⟩,⟨⟨(R u45 Z628 45),(R Z5646 u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1619 u91 91) u96 96),Z7794,(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,(R u49 Z2526 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4540 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1065 u22 22),(R Z6278 u16 16),(R Z1065 u22 22),(R Z1065 u22 22)⟩,Z1976,(R Z2834 u120 120)⟩,⟨⟨Z269,(R (R (R Z5008 u56 56) u76 76) u120 120),Z269,Z269⟩,⟨Z1190,Z6911,Z1190,Z1190⟩,(R u109 (R u107 Z2141 107) 109),(R u64 Z3215 64)⟩,⟨⟨Z396,(R (R Z5248 u91 91) u96 96),Z396,Z396⟩,⟨Z1497,Z7453,Z1497,Z1497⟩,(R u45 Z2333 45),Z3505⟩,⟨⟨(R Z746 u16 16),(R Z5701 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1749,(R u49 Z2576 49),Z3733⟩⟩,⟨⟨⟨Z87,(R (R Z4718 u56 56) u120 120),Z87,Z87⟩,⟨(R u86 Z1130 86),Z6438,(R u86 Z1130 86),(R u86 Z1130 86)⟩,Z2006,(R Z2971 u62 62)⟩,⟨⟨Z328,(R Z5067 u78 78),Z328,Z328⟩,⟨(R (R (R Z1227 u20 20) u22 22) u56 56),Z7137,(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R (R Z1227 u20 20) u22 22) u56 56)⟩,(R u43 Z2222 43),Z3320⟩,⟨⟨(R u65 Z449 65),(R (R Z5303 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1525,Z7555,Z1525,Z1525⟩,(R u109 (R u107 Z2420 107) 109),Z3559⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z5764 u56 56) u96 96) u120 120),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,(R u107 Z1818 107),(R (R Z2651 u20 20) u56 56),Z3794⟩⟩,⟨⟨⟨Z141,(R (R Z4855 u56 56) u120 120),Z141,Z141⟩,⟨(R u86 Z1146 86),Z6722,(R u86 Z1146 86),(R u86 Z1146 86)⟩,Z2050,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z350,(R (R Z5129 u78 78) u91 91),Z350,Z350⟩,⟨(R (R Z1304 u90 90) u91 91),Z7232,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u43 Z2246 43),Z3395⟩,⟨⟨(R u43 Z519 43),(R (R Z5597 u90 90) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1580,Z7769,Z1580,Z1580⟩,(R u49 Z2505 49),Z3613⟩,⟨⟨(R Z907 u20 20),(R (R Z5843 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1870,(R u113 Z2708 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4406 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1025 84),Z6146,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1943,Z2787⟩,⟨⟨(R u65 Z226 65),(R Z4932 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,Z6851,Z1175,Z1175⟩,Z2093,(R u126 Z3193 126)⟩,⟨⟨Z382,(R Z5172 u78 78),Z382,Z382⟩,⟨Z1466,(R Z7363 u16 16),Z1466,Z1466⟩,(R u109 Z2316 109),Z3465⟩,⟨⟨(R u109 Z660 109),(R Z5662 u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1624 u91 91),(R u49 Z2530 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1071 86),Z6314,(R u86 Z1071 86),(R u86 Z1071 86)⟩,Z1984,(R Z2838 u120 120)⟩,⟨⟨(R u86 Z285 86),(R (R Z5015 u76 76) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1194,Z6973,Z1194,Z1194⟩,Z2177,Z3252⟩,⟨⟨Z402,(R (R Z5264 u56 56) u120 120),Z402,Z402⟩,⟨Z1504,Z7457,Z1504,Z1504⟩,(R u109 Z2356 109),Z3521⟩,⟨⟨Z753,(R Z5712 u96 96),Z753,Z753⟩,Z1768,(R u49 Z2591 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4755 u78 78) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1134 86),Z6474,(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z2025,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z332,(R Z5104 u78 78),Z332,Z332⟩,⟨(R u86 (R u84 Z1239 84) 86),Z7141,(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,(R u107 Z2226 107),Z3327⟩,⟨⟨Z472,(R Z5521 u91 91),Z472,Z472⟩,⟨(R (R Z1543 u22 22) u62 62),Z7600,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,(R Z2482 u128 128),Z3570⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5779 u56 56) u96 96) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z1830 107),(R u124 Z2662 124),Z3810⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4879 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1151,Z6755,Z1151,Z1151⟩,Z2056,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z354,(R Z5140 u78 78),Z354,Z354⟩,⟨Z1314,Z7261,Z1314,Z1314⟩,(R u107 Z2269 107),Z3417⟩,⟨⟨(R u107 Z551 107),(R Z5607 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,Z7773,Z1584,Z1584⟩,(R u113 Z2510 113),Z3619⟩,⟨⟨Z936,(R (R Z5859 u56 56) u120 120),Z936,Z936⟩,Z1880,(R u113 Z2718 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z6006,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1887,Z2734⟩,⟨⟨(R u84 Z177 84),Z4897,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1156,Z6787,Z1156,Z1156⟩,Z2067,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z363,(R (R Z5148 u78 78) u96 96),Z363,Z363⟩,⟨Z1325,(R Z7298 u16 16),Z1325,Z1325⟩,(R u124 (R u107 Z2276 107) 124),Z3439⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R (R Z5613 u56 56) u90 90) u96 96) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1590,Z7782,Z1590,Z1590⟩,(R u113 Z2515 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4497 u56 56) u91 91) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z6190,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,Z1964,(R Z2810 u56 56)⟩,⟨⟨(R u65 Z237 65),(R (R Z4985 u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1183,Z6869,Z1183,Z1183⟩,(R Z2100 u120 120),(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z387,(R (R (R Z5189 u56 56) u78 78) u120 120),Z387,Z387⟩,⟨Z1487,(R Z7368 u16 16),Z1487,Z1487⟩,(R u109 Z2324 109),Z3493⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5676 u56 56) u91 91) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2551 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1123 86),Z6406,(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z1990,(R u113 Z2934 113)⟩,⟨⟨Z307,(R (R (R Z5043 u56 56) u76 76) u120 120),Z307,Z307⟩,⟨Z1201,Z7025,Z1201,Z1201⟩,Z2203,(R Z3262 u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z5272 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,Z7531,Z1514,Z1514⟩,(R u126 (R u109 Z2363 109) 126),Z3546⟩,⟨⟨Z767,(R (R Z5734 u56 56) u120 120),Z767,Z767⟩,Z1779,(R u113 Z2612 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4822 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1139 86),Z6586,(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z2041,(R u43 Z3018 43)⟩,⟨⟨Z340,(R (R (R Z5117 u78 78) u90 90) u96 96),Z340,Z340⟩,⟨Z1275,(R Z7179 u16 16),Z1275,Z1275⟩,(R u107 Z2234 107),Z3375⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5546 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1573,Z7653,Z1573,Z1573⟩,(R u49 Z2491 49),Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5807 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1850,(R u124 (R u84 Z2674 84) 124),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4032,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z988 u91 91),Z6050,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u45 Z1892 45),(R (R Z2759 u22 22) u62 62)⟩,⟨⟨Z194,(R (R (R Z4911 u76 76) u78 78) u96 96),Z194,Z194⟩,⟨Z1160,Z6812,Z1160,Z1160⟩,Z2079,(R u109 Z3143 109)⟩,⟨⟨Z372,(R (R Z5152 u78 78) u96 96),Z372,Z372⟩,⟨(R Z1330 u28 28),(R Z7311 u16 16),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2301 45),Z3455⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5628 u56 56) u90 90) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1613,Z7788,Z1613,Z1613⟩,(R u49 Z2523 49),Z3654⟩⟩,⟨⟨⟨Z35,Z4536,Z35,Z35⟩,⟨Z1057,(R Z6242 u16 16),Z1057,Z1057⟩,Z1972,Z2831⟩,⟨⟨Z249,(R (R (R (R Z4998 u56 56) u76 76) u91 91) u120 120),Z249,Z249⟩,⟨Z1187,Z6892,Z1187,Z1187⟩,(R u109 (R u107 Z2129 107) 109),(R u126 Z3209 126)⟩,⟨⟨Z392,(R (R Z5235 u90 90) u91 91),Z392,Z392⟩,⟨Z1493,Z7425,Z1493,Z1493⟩,(R u109 Z2328 109),Z3500⟩,⟨⟨Z696,(R (R (R Z5689 u56 56) u91 91) u120 120),Z696,Z696⟩,Z1731,(R u113 Z2556 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1127 86),Z6426,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1994,Z2956⟩,⟨⟨Z320,(R Z5064 u78 78),Z320,Z320⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z7086,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,(R u43 Z2212 43),(R u64 (R (R (R Z3290 u56 56) u60 60) u62 62) 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5294 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,Z7535,Z1519,Z1519⟩,(R u45 (R u43 Z2395 43) 45),Z3553⟩,⟨⟨Z776,(R (R Z5749 u56 56) u120 120),Z776,Z776⟩,Z1784,Z2626,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4845 u56 56) u91 91) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1143 86),Z6630,(R u86 Z1143 86),(R u86 Z1143 86)⟩,Z2047,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z347,(R (R Z5121 u78 78) u90 90),Z347,Z347⟩,⟨Z1299,Z7206,Z1299,Z1299⟩,(R u107 Z2241 107),Z3392⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5583 u56 56) u120 120),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1577,Z7657,Z1577,Z1577⟩,(R u49 Z2496 49),Z3601⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z5828 u56 56) u120 120),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,Z1862,(R u49 Z2692 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z6118,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(R u109 Z1925 109),(R u126 Z2777 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z4915 u76 76) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1166,Z6848,Z1166,Z1166⟩,Z2086,(R u109 Z3151 109)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1382 u28 28),(R Z7334 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2312 45),Z3462⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1620 u91 91) u96 96),Z7835,(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,(R u49 Z2527 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4569 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1067 u22 22),Z6298,(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z1979,(R Z2835 u120 120)⟩,⟨⟨(R Z270 u22 22),(R Z5011 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1191,(R Z6923 u16 16),Z1191,Z1191⟩,Z2155,(R u64 Z3218 64)⟩,⟨⟨Z397,(R (R (R Z5254 u56 56) u91 91) u120 120),Z397,Z397⟩,⟨Z1498,Z7454,Z1498,Z1498⟩,(R u45 Z2334 45),Z3506⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5704 u56 56) u91 91) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1754,(R u49 Z2579 49),Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4720 u56 56) u120 120),Z88,Z88⟩,⟨(R u86 Z1131 86),Z6442,(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2017,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z329,(R Z5068 u78 78),Z329,Z329⟩,⟨(R u86 (R u84 Z1228 84) 86),Z7138,(R u86 (R u84 Z1228 84) 86),(R u86 (R u84 Z1228 84) 86)⟩,(R u43 Z2223 43),Z3321⟩,⟨⟨Z455,(R (R Z5309 u56 56) u120 120),Z455,Z455⟩,⟨Z1531,Z7569,Z1531,Z1531⟩,(R u109 (R u107 Z2421 107) 109),Z3563⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5770 u56 56) u96 96) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u107 Z1819 107),(R (R Z2652 u20 20) u60 60),Z3795⟩⟩,⟨⟨⟨Z146,Z4858,Z146,Z146⟩,⟨(R u86 Z1147 86),Z6725,(R u86 Z1147 86),(R u86 Z1147 86)⟩,Z2051,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z351,(R (R Z5131 u78 78) u91 91),Z351,Z351⟩,⟨(R Z1306 u91 91),Z7239,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u43 Z2247 43),Z3399⟩,⟨⟨(R u43 Z521 43),(R (R Z5598 u90 90) u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1581,Z7770,Z1581,Z1581⟩,(R u113 Z2506 113),Z3614⟩,⟨⟨(R Z908 u22 22),(R (R Z5849 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,Z1875,(R u113 Z2712 113),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4408 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z6170 u16 16),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,Z1955,Z2803⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4933 u56 56) u76 76) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,Z6852,Z1177,Z1177⟩,(R Z2096 u120 120),(R u126 Z3201 126)⟩,⟨⟨Z383,(R (R (R Z5174 u56 56) u78 78) u120 120),Z383,Z383⟩,⟨Z1467,(R Z7364 u16 16),Z1467,Z1467⟩,(R u109 Z2317 109),Z3467⟩,⟨⟨(R u109 Z663 109),(R (R Z5663 u91 91) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1627,(R u49 Z2531 49),Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4575 u56 56) u96 96) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1072 86),Z6316,(R u86 Z1072 86),(R u86 Z1072 86)⟩,Z1985,Z2893⟩,⟨⟨Z286,(R (R Z5016 u76 76) u96 96),Z286,Z286⟩,⟨Z1195,Z7002,Z1195,Z1195⟩,Z2178,Z3255⟩,⟨⟨Z403,Z5267,Z403,Z403⟩,⟨Z1506,Z7458,Z1506,Z1506⟩,(R u109 Z2357 109),Z3522⟩,⟨⟨Z756,(R (R (R Z5713 u56 56) u96 96) u120 120),Z756,Z756⟩,Z1769,(R u113 Z2602 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4756 u78 78) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1135 86),Z6476,(R u86 Z1135 86),(R u86 Z1135 86)⟩,Z2028,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z333,(R Z5106 u78 78),Z333,Z333⟩,⟨Z1255,Z7142,Z1255,Z1255⟩,(R u107 Z2228 107),Z3328⟩,⟨⟨Z475,(R (R Z5522 u91 91) u96 96),Z475,Z475⟩,⟨(R (R Z1544 u22 22) u62 62),Z7601,(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,(R Z2484 u128 128),Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5785 u56 56) u96 96) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1833,(R u124 (R u84 Z2663 84) 124),Z3811⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4882,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1152,Z6758,Z1152,Z1152⟩,Z2058,Z3105⟩,⟨⟨Z356,(R Z5141 u78 78),Z356,Z356⟩,⟨Z1315,Z7262,Z1315,Z1315⟩,(R u107 Z2270 107),Z3432⟩,⟨⟨(R u107 Z556 107),(R (R Z5608 u90 90) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1585,Z7776,Z1585,Z1585⟩,(R u113 Z2511 113),Z3620⟩,⟨⟨Z954,(R (R Z5865 u56 56) u120 120),Z954,Z954⟩,Z1882,(R u113 Z2719 113),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20957 ok20957)
