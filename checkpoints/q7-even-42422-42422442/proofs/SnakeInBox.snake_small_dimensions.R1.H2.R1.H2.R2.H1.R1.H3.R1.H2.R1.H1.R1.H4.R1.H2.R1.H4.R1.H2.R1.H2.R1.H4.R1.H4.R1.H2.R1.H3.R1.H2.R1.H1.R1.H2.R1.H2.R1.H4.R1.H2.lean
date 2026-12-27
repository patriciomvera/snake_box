import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s25186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 6715425577628246376478) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 87970057486344) (lf 4094074909) (lf 4094074909)) (node (lf 15503777959) (lf 8707718980185845383210) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 107213927219244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 900814489917128748) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 9002812825677532119052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577896691)) (node (node (lf 6420178585566483398790) (lf 7084306408210998558736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 954875277631717452) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 9002812830075578630164) (lf 1728659) (lf 1728659)) (lf 3285391)) (node (node (lf 10330573028832560988180) (lf 9150449835259330035736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098981675319574676) (lf 116009617195046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321693) (lf 8707628904894762926116) (lf 6510321693) (lf 6510321693)) (lf 3227955))) (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7084324435803647606824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 8781496930589865377800) (lf 12953575599) (lf 12953575599)) (node (lf 16712016073) (lf 1062952873400696880) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 1116999922052169780) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 864786792409727022) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 765699907113009166) (lf 13490495625) (lf 13490495625)) (lf 134705544077493)) (node (node (lf 9731956873) (lf 7527136352371890192400) (lf 9731956873) (lf 9731956873)) (node (lf 91880723694654925561987088) (lf 950363984107126792) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 729111) (lf 1044925284241702948) (lf 729111) (lf 729111)) (lf 3457297)) (node (node (lf 1302683) (lf 864783491727163420) (lf 1302683) (lf 1302683)) (node (lf 855784546461073558) (lf 950363986388828202) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 1062939679261130788) (lf 942183) (lf 942183)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 100066497314844) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 9150404808059149271080) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819226783) (lf 846764700271607820) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 1098986069003108408) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 1116999922857476160) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 9150449850652492824628) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7231970431693979353102) (lf 130305886871693) (lf 130305886871693)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 83569326391320) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 950349691261059092) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1098971778305130538) (lf 1777753) (lf 1777753)) (lf 3440927)) (node (node (lf 105014166282383) (lf 95663954444316) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953542169) (lf 1062965522482430002) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 1098969576328527910) (lf 1597603) (lf 1597603)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 918841536971112478) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 7084333445201925619756) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953567392) (lf 9002758782482003574796) (lf 12953567392) (lf 12953567392)) (lf 16040943823)) (node (node (lf 7527046280383705464964) (lf 9150269686876188377104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61027123601455) (lf 9150539923744552026166) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532717199) (lf 6936714443421567451156) (lf 131405532717199) (lf 131405532717199)) (lf 892989)) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 64325524299813) (lf 116010423418930) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711884953) (lf 882808891795603516) (lf 16711884953) (lf 16711884953)) (lf 3162411)) (node (node (lf 303139) (lf 1116998268757737500) (lf 303139) (lf 303139)) (node (lf 12685041819) (lf 1071972722408276028) (lf 12685041819) (lf 12685041819)) (node (lf 16443613413) (lf 801734195516145706) (lf 16443613413) (lf 16443613413)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 125905424130181) (lf 7084369466302363254814) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559213) (lf 747672308692598792) (lf 12953559213) (lf 12953559213)) (node (lf 13282196222757368004648) (lf 97860293378096) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 110512261111943) (lf 819750794189783086) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 9150512896649229615148) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 1098955282677432332) (lf 5302198343) (lf 5302198343)) (lf 7852679253)) (node (node (lf 7600842271574581174406) (lf 774698307187736592) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1071961176664260774) (lf 9150539936938691559502) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 7231970434992514236436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3547567)) (node (node (lf 88520954912905) (lf 9150539907251877609496) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930803) (lf 950362886608748582) (lf 34638441930803) (lf 34638441930803)) (node (lf 6241755165) (lf 846766893926055972) (lf 6241755165) (lf 6241755165)) (lf 3391797))) (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 7084333443002902364200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372703) (lf 6051198665889813790732) (lf 106115691372703) (lf 106115691372703)) (node (lf 9150634525732254580904) (lf 1099005860212703280) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033271307) (lf 107214598307894) (lf 5033271307) (lf 5033271307)) (node (lf 33538124849165) (lf 927837187193028654) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 1044923084010487822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150688575524852891828)) (node (node (lf 10805715085) (lf 9150449830861283524624) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 950362884863918092) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038938879508502) (lf 91270202982438) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3277077)) (node (node (lf 10478020865789331144716) (lf 783720896249823260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107989974220062870) (lf 1071972721200316458) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 8560136017098110894116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 7822284270745919422504) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 1062937482385784844) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906726061) (lf 8781505966376422457404) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 1117004870861127756) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 927840485727911988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 738678309751390228) (lf 15906480269) (lf 15906480269)) (lf 66528306077753)) (node (node (lf 83418980840616371656237060) (lf 711652310450946072) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864371) (lf 950357387842568212) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 104464342564912) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 855771900802154638) (lf 927840484519739420) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 66524279119897) (lf 116011227922488) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 1044926379994841126) (lf 7047258181) (lf 7047258181)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 1116999920575774750) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 7527082324569524437036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 6936741460621285212172) (lf 1630403) (lf 1630403)) (lf 1958095)) (node (node (lf 1171471) (lf 810727101253779472) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 9150485886046581620800) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695945) (lf 765693303735009300) (lf 1695945) (lf 1695945)) (lf 2015422)) (node (node (lf 10268893331) (lf 7084360455804573614104) (lf 10268893331) (lf 10268893331)) (node (lf 103915996995749) (lf 130856044986478) (lf 103915996995749) (lf 103915996995749)) (node (lf 679963) (lf 1098981673909780540) (lf 679963) (lf 679963)) (lf 3309867)) (node (node (lf 1351843) (lf 113256140750876) (lf 1351843) (lf 1351843)) (node (lf 104466222563498) (lf 1099005866588143720) (lf 104466222563498) (lf 104466222563498)) (node (lf 16443547813) (lf 1098971775351783466) (lf 16443547813) (lf 16443547813)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 7600923336363444011038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 846751500763267080) (lf 1564735) (lf 1564735)) (node (lf 13282196222757233557544) (lf 103358120001584) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 110512261177481) (lf 900827139535339566) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 7084360467899201519662) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 8781496932788888633356) (lf 1646665) (lf 1646665)) (lf 7852433461)) (node (node (lf 26939175854093) (lf 783705506442493968) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365801) (lf 950340894362599432) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 9003074038853966594068) (lf 134705007206549) (lf 134705007206549)) (lf 3326217)) (node (node (lf 972865490711134356) (lf 864777994168942620) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638307680295) (lf 1044951123167608870) (lf 34638307680295) (lf 34638307680295)) (node (lf 794719) (lf 1071946878650023972) (lf 794719) (lf 794719)) (lf 3178809))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 7600869298665473605672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 666609714423037964) (lf 12819292335) (lf 12819292335)) (node (lf 7449960491) (lf 1098976173398360114) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 900825489529700416) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 7084369478396991160372) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 6936723447322287325198) (lf 15772278987) (lf 15772278987)) (lf 8121147447)) (node (node (lf 10403094675) (lf 9150539902853831098384) (lf 10403094675) (lf 10403094675)) (node (lf 11289650596080848748562) (lf 950352989393338382) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1777815) (lf 801734202898137130) (lf 1777815) (lf 1777815)) (lf 3424537)) (node (node (lf 85837127663780156267462668) (lf 94564442800156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279136309) (lf 116011093688368) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 8707718976887310499876) (lf 1876163) (lf 1876163)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 756694358199435294) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 9150485872852442087464) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575929) (lf 738667307924226060) (lf 4362575929) (lf 4362575929)) (node (lf 15906480301) (lf 8707908141265799938108) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098436) (lf 116561319559252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 1116991671688233012) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 87970862792724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905708437736)) (node (node (lf 117110136316053) (lf 7379454317788934766616) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412501) (lf 950367283447365652) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 130852622024752) (lf 8120901705) (lf 8120901705)) (lf 3309861)) (node (node (lf 106113677910161) (lf 918834384642424860) (lf 106113677910161) (lf 106113677910161)) (node (lf 66524279021593) (lf 130856044576824) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 7231970444888118886438) (lf 7315693605) (lf 7315693605)) (lf 3539287))) (node (node (node (lf 40133315338247) (lf 878307491728326696) (lf 40133315338247) (lf 40133315338247)) (node (lf 10994466657705893576714) (lf 7084369473998944649260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 97926681079912863791333380) (lf 801717702841729036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040714415)) (node (node (lf 43433863553039) (lf 79171279880208) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 7822347334334842257472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679505) (lf 9002776801278559600660) (lf 1679505) (lf 1679505)) (lf 991329)) (node (node (lf 10671546515) (lf 9150395792063801491480) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 116009483042852) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 6936723459416915230756) (lf 1810635) (lf 1810635)) (lf 3506479)) (node (node (lf 1351717) (lf 136347495694364) (lf 1351717) (lf 1351717)) (node (lf 104465551409306) (lf 720652915320127496) (lf 104465551409306) (lf 104465551409306)) (node (lf 7047274535) (lf 846770192461004842) (lf 7047274535) (lf 7047274535)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 927828391100006430) (lf 1368103) (lf 1368103)) (node (lf 34638307647519) (lf 7010609499510527197192) (lf 34638307647519) (lf 34638307647519)) (node (lf 16712016101) (lf 134148203675696) (lf 16712016101) (lf 16712016101))) (node (node (lf 7379454313395251101828) (lf 864790095440904244) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 9150404811357684154414) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123534344) (lf 9003074034455920082956) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 134706483601589)) (node (node (lf 79724190736521) (lf 810727104206766096) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189333009) (lf 116007603929096) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002018649834406036) (lf 801730904363253796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293453)) (node (node (lf 2080612379) (lf 1116979577059786780) (lf 2080612379) (lf 2080612379)) (node (lf 93696104730989123407757334) (lf 116009885630506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 9002812838871671652388) (lf 843877) (lf 843877)) (lf 3277117))) (node (node (node (lf 2483134469) (lf 107212987154460) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 7084369471799921393704) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564847) (lf 765699906978791436) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 1044938474622779448) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 927848738507571264) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884139) (lf 7379562419573154644020) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 846754799298150414) (lf 59928551661581) (lf 59928551661581)) (lf 16712130743)) (node (node (lf 46731190509587) (lf 783709901133414424) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 950363984509779982) (lf 12282405043) (lf 12282405043)) (node (lf 2023623) (lf 882798996190953514) (lf 2023623) (lf 2023623)) (lf 3440925)) (node (node (lf 10551960982613777399830) (lf 864786790262095900) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 950362887414054962) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 9002776811174164250662) (lf 1892547) (lf 1892547)) (lf 3457357))) (node (node (node (lf 1105927) (lf 878301993499017246) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 927833888658145320) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421857) (lf 7010501415318493364236) (lf 106115691421857) (lf 106115691421857)) (lf 13503516619794991923246)) (node (node (lf 112711552868493) (lf 6198790635077291409424) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994343) (lf 864791190456238134) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339945998) (lf 6272631656766815633428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905574121688)) (node (node (lf 954862087250813074) (lf 6641602569237720039448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339638464533) (lf 1098994317488193556) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885013) (lf 107762877497400) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 105563922088088) (lf 918839882200645660) (lf 105563922088088) (lf 105563922088088)) (node (lf 94300641436780481642561560) (lf 1044951124644003900) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15906709733) (lf 9002857875967457067046) (lf 15906709733) (lf 15906709733)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 1116999921246863400) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 7600923344060025405484) (lf 11745468587) (lf 11745468587)) (node (lf 125908377215173) (lf 1062926485121531916) (lf 125908377215173) (lf 125908377215173)) (lf 1941737)) (node (node (lf 87420906365063) (lf 7526983229984559317008) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971431) (lf 9150539929242110165056) (lf 131403384971431) (lf 131403384971431)) (node (lf 696403) (lf 1062930883168043028) (lf 696403) (lf 696403)) (lf 3162371)) (node (node (lf 1253401) (lf 7379562404179991855128) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 1062965521542905892) (lf 134702859460757) (lf 134702859460757)) (node (lf 120960373571738) (lf 6567806592340562624548) (lf 120960373571738) (lf 120960373571738)) (lf 3260721)) (node (node (lf 88255274378863047984037892) (lf 774706003769131038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221912093) (lf 720657313366704136) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 7231970447087142141994) (lf 15638257863) (lf 15638257863)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3244399) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 7084360459103108497438) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 846764700003172360) (lf 4094009373) (lf 4094009373)) (node (lf 9076870068535266164902) (lf 8707908131370195288106) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869320014209030) (lf 1116987276527599660) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 7822338316140471222316) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 846753699786588172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443662515)) (node (node (lf 7600770206283894702214) (lf 7527028265980833103888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 9150539935839179931724) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 846758097833099284) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 10330573028832560988168) (lf 900803494800850968) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098977826827436180) (lf 950357389050527782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 9002776810074652622884) (lf 6241820749) (lf 6241820749)) (lf 3277107))) (node (node (node (lf 1335435) (lf 878307490117713936) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 774711501327269928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 720654015100207116) (lf 12953575583) (lf 12953575583)) (node (lf 16712016041) (lf 1071960072789655600) (lf 16712016041) (lf 16712016041))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 9150449847353957941294) (lf 33538393350157) (lf 33538393350157)) (node (lf 119310502109321) (lf 87970460073998) (lf 119310502109321) (lf 119310502109321)) (lf 1117027414004498644)) (node (node (lf 10805715087) (lf 7600923328666862616592) (lf 10805715087) (lf 10805715087)) (node (lf 11215908654132681343016) (lf 1062965519663857672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 974919) (lf 1062939682751217700) (lf 974919) (lf 974919)) (lf 3522833)) (node (node (lf 1269907) (lf 918826688060915740) (lf 1269907) (lf 1269907)) (node (lf 1107989974220161190) (lf 950367284923760682) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942187) (lf 1098968476816965668) (lf 942187) (lf 942187)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 107214597963804) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 7379562412976084877352) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 855771899526365196) (lf 1581121) (lf 1581121)) (node (lf 7315497005) (lf 1099005860212703288) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957921293) (lf 918844288233209928) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 900818887963639860) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 8560136005003482988558) (lf 15906480325) (lf 15906480325)) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 6641539518842936737816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286643) (lf 950350790772703252) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510288981) (lf 97867272699952) (lf 6510288981) (lf 6510288981)) (lf 3473695)) (node (node (lf 720663361889681550) (lf 1116988373152940060) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 66524816023605) (lf 1071972721737187378) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 801731996895559718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 954870333990141982) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 783720899605282860) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953551008) (lf 765688905688498188) (lf 12953551008) (lf 12953551008)) (lf 16040943791)) (node (node (lf 918828891648401546) (lf 756683904920027152) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026184060943) (lf 1116992771199860790) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071970524325265550) (lf 8707601874500905631764) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 761917)) (node (node (lf 2080579607) (lf 6641611576436974796824) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299797) (lf 14161281080) (lf 64325524299797) (lf 64325524299797)) (node (lf 761931) (lf 1044938478381236284) (lf 761931) (lf 761931)) (lf 3195179)) (node (node (lf 319523) (lf 109957605818396) (lf 319523) (lf 319523)) (node (lf 12684976283) (lf 1098994320172548156) (lf 12684976283) (lf 12684976283)) (node (lf 15906676933) (lf 93462246850602) (lf 15906676933) (lf 15906676933)) (lf 3162467)))) (node (node (node (node (lf 548883) (lf 3178869) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 819742000042917918) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 6936723444023752441864) (lf 12685058221) (lf 12685058221)) (node (lf 13282128667113555558440) (lf 846774590507466800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92918464454789) (lf 878301994572759086) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538393350187) (lf 954857685445673004) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 7231970430594467725324) (lf 15503794375) (lf 15503794375)) (lf 8121131093)) (node (node (lf 7600842271574514024582) (lf 9150359758868735950864) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071952929991475342) (lf 1117005965339394126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 8707709960891962720276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761)) (node (node (lf 119307280490633) (lf 1116976278525444120) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772796967) (lf 846767995786592294) (lf 31339772796967) (lf 31339772796967)) (node (lf 761885) (lf 855774093315014692) (lf 761885) (lf 761885)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 878300893584719896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 7527055300772736909352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575607) (lf 6272559594774731063308) (lf 12953575607) (lf 12953575607)) (node (lf 1925227) (lf 1099008059235991600) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 1116992774085738550) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 954858784957300782) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 1062937482520002574) (lf 5302231115) (lf 5302231115)) (lf 1103514964915290292)) (node (node (lf 10805715081) (lf 918813495263854608) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132547092496) (lf 950340894765252622) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777875) (lf 846768000148668454) (lf 1777875) (lf 1777875)) (lf 3326229)) (node (node (lf 10478164980977407000588) (lf 810742494416699420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 1098994318964588586) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 8707709969688055742500) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 10939531292) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 864783493874843688) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592313) (lf 1071944681640542220) (lf 4362592313) (lf 4362592313)) (node (lf 130307900154029) (lf 8560172059089269456956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 80999653353768227677749252) (lf 113262784675918) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 9150512901047276126260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 765699907515662356) (lf 121509793800333) (lf 121509793800333)) (lf 8121032761)) (node (node (lf 117110136283283) (lf 6641584554839210524696) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 116008409301012) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288969) (lf 107762877497392) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 855771350710796430) (lf 98962489376796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953443865) (lf 116011630624824) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 1062940778772758566) (lf 7047258149) (lf 7047258149)) (lf 3473749))) (node (node (node (lf 11208417415) (lf 810740296400142376) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 7822230229749414133804) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663171) (lf 7010528436916257636364) (lf 1663171) (lf 1663171)) (lf 1958063)) (node (node (lf 43431850270727) (lf 864770297587531792) (lf 43431850270727) (lf 43431850270727)) (node (lf 61026049810447) (lf 7822338327135587500096) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893181585) (lf 6567806583544469602324) (lf 13893181585) (lf 13893181585)) (lf 1949886)) (node (node (lf 10671562903) (lf 7379508360984463310872) (lf 10671562903) (lf 10671562903)) (node (lf 103915996995733) (lf 950350791846445092) (lf 103915996995733) (lf 103915996995733)) (node (lf 614427) (lf 1062953976402378814) (lf 614427) (lf 614427)) (lf 3326251)) (node (node (lf 1368227) (lf 1117005965339246620) (lf 1368227) (lf 1368227)) (node (lf 104466222563482) (lf 1071986467847127148) (lf 104466222563482) (lf 104466222563482)) (node (lf 15369543845) (lf 801734195918815274) (lf 15369543845) (lf 15369543845)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 7822284265248361283614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211759) (lf 6936777487219280986120) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016103) (lf 104457765847088) (lf 16712016103) (lf 16712016103))) (node (node (lf 110512261243017) (lf 918841538044854318) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 810743596881182766) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 9002857861673805905932) (lf 40136939708425) (lf 40136939708425)) (lf 112434528969722038816768052)) (node (node (lf 26939175854089) (lf 9150368766067990708240) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 116009215262728) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 747687708834709540) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 972861642219094152) (lf 900806791724777500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 65425170161703) (lf 1062965521677123622) (lf 65425170161703) (lf 65425170161703)) (node (lf 778319) (lf 1098968476816900132) (lf 778319) (lf 778319)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 89620398997528) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 7822230227550390878248) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 8707529812508821061644) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 9003074055346641010738) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 900827140743299136) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7527091336166825705524) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 7010510423617259749390) (lf 13893197963) (lf 13893197963)) (lf 16712130803)) (node (node (lf 12013707411) (lf 1116971880478933008) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158069854242) (lf 950357387439915022) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728711) (lf 93469226237994) (lf 1728711) (lf 1728711)) (lf 3522841)) (node (node (lf 10478164998020038557708) (lf 1116987273641295900) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35737953558569) (lf 129756532932656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 9003056033251550101540) (lf 1876131) (lf 1876131)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 878294296917508126) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7822338313941447966760) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575921) (lf 6567779557548658819084) (lf 4362575921) (lf 4362575921)) (node (lf 1067481769849749676) (lf 8781695117560772362300) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743115) (lf 136350381572192) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994347) (lf 7379562420672666271798) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 882793497827508244) (lf 1695823) (lf 1695823)) (lf 136905708437720)) (node (node (lf 117110136283269) (lf 7527028270378879615000) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538930286629) (lf 1044951121959649300) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973286937) (lf 134151156957232) (lf 5973286937) (lf 5973286937)) (lf 3326245)) (node (node (lf 106113677861009) (lf 954863182198259740) (lf 106113677861009) (lf 106113677861009)) (node (lf 94298575369917379513745432) (lf 134154579509304) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 7852564549) (lf 8560136018197622521894) (lf 7852564549) (lf 7852564549)) (lf 3539291))) (node (node (node (lf 22541666164743) (lf 92369916264488) (lf 22541666164743) (lf 22541666164743)) (node (lf 90068884478223274941366282) (lf 819749696624312364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 76969572433932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960233)) (node (node (lf 43433863667727) (lf 1116971880478375952) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 927847082797678656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646737) (lf 801722100888240148) (lf 1646737) (lf 1646737)) (lf 991297)) (node (node (lf 10671546503) (lf 7084369463003828371480) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573461) (lf 950362886474530852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 8560036937906308562980) (lf 1810587) (lf 1810587)) (lf 3178801)) (node (node (lf 29140078370853) (lf 7084306415907579953182) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 6936606350433440595976) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 1062942977796014122) (lf 7449927719) (lf 7449927719)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 954849988864278558) (lf 30239724216359) (lf 30239724216359)) (node (lf 1432179870104207406) (lf 7231970428395444469768) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 15638241481) (lf 855787287454646320) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793297612932) (lf 98966986031156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 7379562416274619760686) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 720657313769357326) (lf 110514274869385) (lf 110514274869385)) (lf 136905641205973)) (node (node (lf 88520417992845) (lf 9150395787665754980368) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416622097) (lf 950357387037261832) (lf 35737416622097) (lf 35737416622097)) (node (lf 9002984002601856041108) (lf 90170691354660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326221)) (node (node (lf 1946378251) (lf 783718697226534940) (lf 1946378251) (lf 1946378251)) (node (lf 105015642841255) (lf 950357389318963242) (lf 105015642841255) (lf 105015642841255)) (node (lf 876645) (lf 846766893926121508) (lf 876645) (lf 876645)) (lf 3309885))) (node (node (node (lf 4630618117) (lf 107214061027356) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7527091329569755938856) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564831) (lf 87970325856268) (lf 1564831) (lf 1564831)) (node (lf 16040943787) (lf 1062952873400696888) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 105564055797824) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 7600923348458071916596) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 846754799298215950) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023667)) (node (node (lf 29139004497941) (lf 810731499300290584) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1062965520066510862) (lf 12148170899) (lf 12148170899)) (node (lf 1630359) (lf 1044928582776586282) (lf 1630359) (lf 1630359)) (lf 3522845)) (node (node (lf 10551960982613777399822) (lf 900815587817930780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524279136297) (lf 950363986925699122) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 91263223595046) (lf 1990891) (lf 1990891)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 864780749256523806) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 954855486422417448) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624304800) (lf 8707601870102859120652) (lf 106115624304800) (lf 106115624304800)) (lf 1648378493627121710)) (node (node (lf 112711552835717) (lf 6346364587667236257808) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 9150449851752004452406) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339913230) (lf 738671705970737172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1007725)) (node (node (lf 7822230218758660702340) (lf 6715389545532692463640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 116009483894820) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 127554087092280) (lf 14564368537) (lf 14564368537)) (lf 3260711)) (node (node (lf 105563922088080) (lf 927847081589604380) (lf 105563922088080) (lf 105563922088080)) (node (lf 12819341491) (lf 1062952873400885308) (lf 12819341491) (lf 12819341491)) (node (lf 16443580645) (lf 8707718977986822127654) (lf 16443580645) (lf 16443580645)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 864785697394393132) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218878664843) (lf 7822284272944942678060) (lf 96218878664843) (lf 96218878664843)) (node (lf 125908377247941) (lf 1098955282677366796) (lf 125908377247941) (lf 125908377247941)) (lf 15973843176)) (node (node (lf 96217938927759) (lf 9150296708473952649232) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904783) (lf 1116998268757999680) (lf 105015105904783) (lf 105015105904783)) (node (lf 1745107) (lf 1098959680723877908) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 31337759301641) (lf 7600923333064909127704) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 1071972720797663268) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 765702100364902436) (lf 6510321749) (lf 6510321749)) (lf 3326257)) (node (node (lf 88255274414891845003001860) (lf 9150359766565317345310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 6936642379230459625480) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 8560136020396645777450) (lf 15638257831) (lf 15638257831)) (lf 3309933))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 810734800788160542) (lf 99517145063557) (lf 99517145063557)) (node (lf 11658630518499183001628) (lf 738665109437841416) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1908841) (lf 9003074050948594499626) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209028) (lf 1116999921515298860) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8633859947400709554314) (lf 9150503889449974857772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 1044912086343680012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108019665060905138)) (node (node (lf 7600842263877932630150) (lf 756683908678221840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1117004865827766348) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 1062930883168108564) (lf 64327672045637) (lf 64327672045637)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 7822338305145354944536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675319459988) (lf 116009617260582) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761941) (lf 801730896981262372) (lf 761941) (lf 761941)) (lf 3309875))) (node (node (node (lf 1597579) (lf 1116999919636250640) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 9150359772062875484200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 6936615359831718608908) (lf 1581247) (lf 1581247)) (node (lf 15638012073) (lf 1098981670956531760) (lf 15638012073) (lf 15638012073))) (node (node (lf 1812045835) (lf 878307492667850806) (lf 1812045835) (lf 1812045835)) (node (lf 59927477755949) (lf 900815589428756526) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 87970460139534) (lf 128106595131529) (lf 128106595131529)) (lf 1117027414004498612)) (node (node (lf 88520417976457) (lf 7822284257551779889168) (lf 88520417976457) (lf 88520417976457)) (node (lf 11215841098488869093392) (lf 1071972718918615048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 581655) (lf 765703206855852070) (lf 581655) (lf 581655)) (lf 3178773)) (node (node (lf 1269899) (lf 954855485616750620) (lf 1269899) (lf 1269899)) (node (lf 1107989974220161174) (lf 1044951123436044330) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876611) (lf 7010609514903689986084) (lf 876611) (lf 876611)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 105564055535644) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7527136365566029725736) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260913) (lf 882793497290637324) (lf 35738356260913) (lf 35738356260913)) (node (lf 13429720636300764741676) (lf 1099008059235991608) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143965709) (lf 109964249792584) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 7822338320538517733428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 8707709957593427836942) (lf 13758931085) (lf 13758931085)) (lf 8121131113)) (node (node (lf 83418980840614172431630340) (lf 6715326495137909162008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 950352989795991572) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 10737877040) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 855771900802187414) (lf 819754091852234780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 31339638497305) (lf 1098994319501459506) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315726437) (lf 6936777503711955402790) (lf 7315726437) (lf 7315726437)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 89620801650718) (lf 11208302727) (lf 11208302727)) (node (lf 92919873962120) (lf 9150368781461153497132) (lf 92919873962120) (lf 92919873962120)) (node (lf 565315) (lf 6567806579146423091212) (lf 565315) (lf 565315)) (lf 1958119)) (node (node (lf 918828891447050372) (lf 774698303697944592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770743847) (lf 7822320312737077985344) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214409) (lf 9002749779680795328532) (lf 13893214409) (lf 13893214409)) (lf 16577847487)) (node (node (lf 3691192343) (lf 7084333434206809341976) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 116011094507580) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 1062952876890751036) (lf 761883) (lf 761883)) (lf 3244331)) (node (node (lf 352291) (lf 112156629106716) (lf 352291) (lf 352291)) (node (lf 12819259563) (lf 1062965523287736382) (lf 12819259563) (lf 12819259563)) (node (lf 15906676901) (lf 846770192460939306) (lf 15906676901) (lf 15906676901)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 7379562407478526738462) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 6936741458422261956616) (lf 106115557138605) (lf 106115557138605)) (node (lf 108807751456828358694338600) (lf 1062947375842476080) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92919001325701) (lf 864786796906020910) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 8560136003903971360780) (lf 13490512007) (lf 13490512007)) (lf 8121131061)) (node (node (lf 1187857) (lf 7084333429808762830864) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 1117009263874277460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726246480931749908) (lf 9002857866071852417044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227913)) (node (node (lf 119307817394313) (lf 783713199668314140) (lf 119307817394313) (lf 119307817394313)) (node (lf 65424767508531) (lf 950363986120392742) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832804045) (lf 1044925280483147812) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 783718700582027304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 666609713886167052) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 1099009158747635760) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 1116992771199623222) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 9150539919346505515054) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 738668407435853838) (lf 7181295691) (lf 7181295691)) (lf 1117027413064843444)) (node (node (lf 720655664502898824) (lf 9150503874056812068880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 950349690858405902) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 1044926383753330726) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 10478164998020038606868) (lf 864785690750451740) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 116010422517808) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 8781496945983028166692) (lf 1925349) (lf 1925349)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 13087014940) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 9150449844055423057960) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592305) (lf 1098966279404814348) (lf 4362592305) (lf 4362592305)) (node (lf 15906676941) (lf 8707746011679214305340) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 1117005970372755534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 954862083492184116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 87970862727188) (lf 130305886822541) (lf 130305886822541)) (lf 136905775554793)) (node (node (lf 99516071190661) (lf 6715371531134182948888) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 950362885400789012) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 127554087092272) (lf 8120967257) (lf 8120967257)) (lf 3227941)) (node (node (lf 88521357598865) (lf 1116991671687872540) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524816023593) (lf 127557509644344) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 1098969576328593446) (lf 7852630117) (lf 7852630117)) (lf 3539285))) (node (node (node (lf 13356032135) (lf 819747502097350696) (lf 13356032135) (lf 13356032135)) (node (lf 127554691563656) (lf 810742497369554988) (lf 127554691563656) (lf 127554691563656)) (node (lf 1613893) (lf 8707628891700623392780) (lf 1613893) (lf 1613893)) (lf 16040943791)) (node (node (lf 25840603766799) (lf 918813493921284112) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 918839883542921280) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695889) (lf 765693304271880212) (lf 1695889) (lf 1695889)) (lf 16510730430)) (node (node (lf 10268893319) (lf 7822230218754297856024) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460787) (lf 950352990869733412) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608356753915930) (lf 747687701318516772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440943)) (node (node (lf 1400995) (lf 116554675683356) (lf 1400995) (lf 1400995)) (node (lf 104466222497946) (lf 1099008065611399276) (lf 104466222497946) (lf 104466222497946)) (node (lf 1892455) (lf 8707664936990316838954) (lf 1892455) (lf 1892455)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 864777996316704798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211743) (lf 846751500763332616) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638257833) (lf 127550328602672) (lf 15638257833) (lf 15638257833))) (node (node (lf 6198790635083801870468) (lf 107214061436974) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 9150395804158429397038) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 8707718963693170966540) (lf 48933166948361) (lf 48933166948361)) (lf 136905641320661)) (node (node (lf 26939175837705) (lf 7084360451406527102992) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 950350789967396872) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406084) (lf 765702107344224292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195149)) (node (node (lf 972865490711134344) (lf 927828389891653660) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93694038668630720082395158) (lf 1071972720931880998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778271) (lf 801730897383931940) (lf 778271) (lf 778271)) (lf 3178813))) (node (node (node (lf 4630585349) (lf 107212585041944) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 810740298346299432) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564855) (lf 9002677717688710758412) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 855787287454646328) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403045515) (lf 918841539252813888) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 819754094670823476) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 6936741461720796839950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2040055)) (node (node (lf 1220629) (lf 711652306021744664) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 116008006647822) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023635) (lf 846770199171924010) (lf 2023635) (lf 2023635)) (lf 3375389)) (node (node (lf 1302559) (lf 810743593928343580) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 130856044576816) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 9003074047650059616292) (lf 1925351) (lf 1925351)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 878297595452440606) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 918826689403387944) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362543153) (lf 738667308461096972) (lf 4362543153) (lf 4362543153)) (node (lf 1957999) (lf 8781713131959281877052) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 136352529055840) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349391) (lf 7600923349557583544374) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879339946054) (lf 1044923084413141012) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1121531563521933528)) (node (node (lf 810731505810817156) (lf 7822176175558769311768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286613) (lf 1062965520469164052) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901657) (lf 97867272749106) (lf 8120901657) (lf 8120901657)) (lf 3162407)) (node (node (lf 864779649745617040) (lf 100062001020956) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94300641436780481776877608) (lf 950363987596787772) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7852564517) (lf 8707709970787567370278) (lf 7852564517) (lf 7852564517)) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 107213658783784) (lf 40134925950983) (lf 40134925950983)) (node (lf 10994736873683535806474) (lf 9150404810258172526636) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115943859833552900) (lf 846753699786522636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1958125)) (node (node (lf 81604190059559036492267526) (lf 6420178585559972954128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904807) (lf 9150512907644345892928) (lf 105015105904807) (lf 105015105904807)) (node (lf 113263389507728) (lf 81367618945044) (lf 113263389507728) (lf 113263389507728)) (lf 794689)) (node (node (lf 12282224791) (lf 7822239225953552613400) (lf 12282224791) (lf 12282224791)) (node (lf 103915996881045) (lf 950363985986175012) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 9002758795676143108132) (lf 1728715) (lf 1728715)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 756691605259616286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 720654014831771656) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 1098971775351849002) (lf 16040927463) (lf 16040927463)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 9150539910550412492830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1432179870104141854) (lf 8560136001704948105224) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15638241449) (lf 882808885621522480) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793767399558) (lf 107214464090164) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 7600923345159537033262) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 738678309348737038) (lf 13490512009) (lf 13490512009)) (lf 136905641205941)) (node (node (lf 9731956877) (lf 7084369458605781860368) (lf 9731956877) (lf 9731956877)) (node (lf 35737416605713) (lf 116007603994632) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 846766900637040676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 10671579283) (lf 810740295393411100) (lf 10671579283) (lf 10671579283)) (node (lf 100617327796375) (lf 116009885696042) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 855774093315080228) (lf 942181) (lf 942181)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 98966985670684) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 7822239234749645635624) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 801728703997820940) (lf 12819292335) (lf 12819292335)) (node (lf 15772246187) (lf 1071960072789655608) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 107215269396544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 7822284277342989189172) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153036) (lf 855761998687174670) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2023655)) (node (node (lf 46731190542357) (lf 864774695634042904) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 1071972719321268238) (lf 16308936883) (lf 16308936883)) (node (lf 2023575) (lf 1062942981286101034) (lf 2023575) (lf 2023575)) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 927837185984806940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136281) (lf 950367285460631602) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 846767993437683750) (lf 1990851) (lf 1990851)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 9150539916047970631720) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953567420) (lf 9002749775282748817420) (lf 12953567420) (lf 12953567420)) (lf 1648378493358686254)) (node (node (lf 774698310208405636) (lf 7084234350616960499728) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 927841585239539766) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 6567779561946705330196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958573)) (node (node (lf 954862087049461892) (lf 7822194189957278826520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864341) (lf 116009886548010) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885001) (lf 129753110380600) (lf 16711885001) (lf 16711885001)) (lf 3309863)) (node (node (lf 864779649745617040) (lf 954868679756480540) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819341483) (lf 1062965523153518652) (lf 12819341483) (lf 12819341483)) (node (lf 15638241477) (lf 9002866883166711824422) (lf 15638241477) (lf 15638241477)) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 878307491996762156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 864785692898099244) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377182341) (lf 801717703244398604) (lf 125908377182341) (lf 125908377182341)) (lf 1990771)) (node (node (lf 113810124972175) (lf 6420223621556246741008) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746027) (lf 954873078608461896) (lf 131404458746027) (lf 131404458746027)) (node (lf 1728707) (lf 801722101290909716) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 31337759285257) (lf 7822284261949826400280) (lf 31337759285257) (lf 31337759285257)) (node (lf 846776247694688404) (lf 1098994318561935396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 6936741473815424745508) (lf 6510321741) (lf 6510321741)) (lf 3162419)) (node (node (lf 88255274414894044026257412) (lf 7084333437505344225310) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33538661785629) (lf 765699906710355976) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 8707709972986590625834) (lf 16040911015) (lf 16040911015)) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9150395795362336374814) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 6936714436824497684488) (lf 12953559221) (lf 12953559221)) (node (lf 13282196222757368004680) (lf 9003083058147849257002) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 92918464454791) (lf 819750800632234030) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 927836087681400876) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1062926485121597452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007157)) (node (node (lf 7600842271574581174410) (lf 9150341744470226436112) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 954876377143345230) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 1098959680723943444) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 88520954929289) (lf 954846690329395224) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 846767994981285926) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 90163711967268) (lf 6241820701) (lf 6241820701)) (lf 3326259))) (node (node (node (lf 1335443) (lf 107212584484888) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 6715398561528040243240) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691372719) (lf 720657313635139596) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835670185) (lf 1062953972912341040) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885787659) (lf 100066497658934) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 918829987938271278) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 846764700405825550) (lf 15638012041) (lf 15638012041)) (lf 1117027414004367540)) (node (node (lf 9731940489) (lf 864770299735310352) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 950352989259120652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 974871) (lf 91270202916902) (lf 974871) (lf 974871)) (lf 3227925)) (node (node (lf 33537050976269) (lf 92365419511836) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107986125593821334) (lf 1062965521945559082) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942147) (lf 7231970443788607258660) (lf 942147) (lf 942147)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 107215269134364) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7600923341861002149928) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 1044923083876270092) (lf 4362592317) (lf 4362592317)) (node (lf 15906726093) (lf 8707718990081450033212) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217707533) (lf 1117002671837872200) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 9150503893848021368884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738445) (lf 8781496933888400261134) (lf 14832738445) (lf 14832738445)) (lf 8121131065)) (node (node (lf 83418980840616371454885892) (lf 7084261376612771282968) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339638579221) (lf 116008409235476) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901717) (lf 103364830920752) (lf 8120901717) (lf 8120901717)) (lf 3522847)) (node (node (lf 855771900802187406) (lf 864790088797028380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 66524279119913) (lf 116011093688376) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852597349) (lf 846767993437749286) (lf 7852597349) (lf 7852597349)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 107212987695134) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580068) (lf 7084360466799689891884) (lf 127554691580068) (lf 127554691580068)) (node (lf 1614019) (lf 765688906225369100) (lf 1614019) (lf 1614019)) (lf 16040911023)) (node (node (lf 918828891648401540) (lf 783705503086903312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841409253391) (lf 900825485033406528) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695949) (lf 6936723450620822208532) (lf 1695949) (lf 1695949)) (lf 2015470)) (node (node (lf 3691241495) (lf 6715425574329711493144) (lf 3691241495) (lf 3691241495)) (node (lf 93091568025198314593222676) (lf 129756533358700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 680011) (lf 1071960076145508412) (lf 680011) (lf 680011)) (lf 3260715)) (node (node (lf 417827) (lf 1117004865827602460) (lf 417827) (lf 417827)) (node (lf 12819194011) (lf 1071984268823871592) (lf 12819194011) (lf 12819194011)) (node (lf 16443547845) (lf 1062942977795948586) (lf 16443547845) (lf 16443547845)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 7527136360068471586846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105565801316524) (lf 74770549178376) (lf 105565801316524) (lf 105565801316524)) (node (lf 13282196222757367775272) (lf 1098976173398310960) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 92919001391241) (lf 878307492130979886) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416811) (lf 1116987273641721900) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 8707709956493916209164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528305913909)) (node (node (lf 9346855575561) (lf 7527055287578597376016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 116009886015530) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007239381) (lf 9002866873271107174420) (lf 134705007239381) (lf 134705007239381)) (lf 3293449)) (node (node (lf 720660063086346376) (lf 819741997224149020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638441930791) (lf 950367284655325222) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832795852) (lf 1062939679261065252) (lf 14832795852) (lf 14832795852)) (lf 3424567))) (node (node (node (lf 872488965) (lf 864780748853870616) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 9150368779262130241576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 6567707499954620760076) (lf 12953575583) (lf 12953575583)) (node (lf 7315742763) (lf 1062947375842525234) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 1116999922186387510) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 1116988373153349678) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772262603) (lf 6936714440123032567822) (lf 15772262603) (lf 15772262603)) (lf 2023543)) (node (node (lf 3422724115) (lf 954842292282884112) (lf 3422724115) (lf 3422724115)) (node (lf 63225610002451) (lf 950350790370050062) (lf 63225610002451) (lf 63225610002451)) (node (lf 2023641) (lf 93469226172458) (lf 2023641) (lf 2023641)) (lf 3408153)) (node (node (lf 10478164998020038606860) (lf 954857684640038940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 14160429104) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 9002857874867945439268) (lf 1990885) (lf 1990885)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 136352529055772) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 900812290893873192) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 6272631652368769122316) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676909) (lf 8781532987974186729532) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136196747268) (lf 116559172075604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 9150539922645040398388) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 801728704534691860) (lf 130306960629901) (lf 130306960629901)) (lf 1121531563521933528)) (node (node (lf 117108257235077) (lf 7084306412609045069848) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412517) (lf 950363984912433172) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 129753110380592) (lf 6510288921) (lf 6510288921)) (lf 3260709)) (node (node (lf 106113677910169) (lf 864791188308672540) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023577) (lf 129756532932664) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 7010609516003201613862) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 1122313) (lf 864783498371137576) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 9150395803058917769260) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 9002776796880513089548) (lf 46734412161093) (lf 46734412161093)) (lf 16040911023)) (node (node (lf 43432789811215) (lf 927820693310242832) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585063) (lf 9150503900445091135552) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679561) (lf 8707628896098669903892) (lf 1679561) (lf 1679561)) (lf 16510730430)) (node (node (lf 12282175639) (lf 810731502253277208) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 950357388916310052) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 747687701855387684) (lf 1810643) (lf 1810643)) (lf 3457327)) (node (node (lf 1466531) (lf 1117009263874179100) (lf 1466531) (lf 1466531)) (node (lf 103366039781530) (lf 1099009165123027054) (lf 103366039781530) (lf 103366039781530)) (node (lf 7449944167) (lf 9002812842170206535722) (lf 7449944167) (lf 7449944167)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9150449838557864919070) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356146207) (lf 1098953083654176776) (lf 35738356146207) (lf 35738356146207)) (node (lf 136904835915945) (lf 129749620293680) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379382255801213173892) (lf 1116999921649516590) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 819750796135940142) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259970569) (lf 9003056020057410568204) (lf 57729259970569) (lf 57729259970569)) (lf 136905641320629)) (node (node (lf 1225005488064806924) (lf 7527082309176361648144) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 35737416622121) (lf 950352988990685192) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117540287063797563540) (lf 90170691289124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244301)) (node (node (lf 972865490711117960) (lf 86867861291036) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93696104730989123407855654) (lf 1098994318696153126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348696) (lf 8707664933691781955620) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244349))) (node (node (node (lf 1409392645) (lf 1116999920173121560) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 9150395800859894513704) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819226783) (lf 738678309214519308) (lf 12819226783) (lf 12819226783)) (node (lf 15906726059) (lf 882808885621522488) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 927847087293972544) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 9150404814656219037748) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 78069084061710) (lf 1679437) (lf 1679437)) (lf 16712130791)) (node (node (lf 46730922074131) (lf 756688302966538264) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920812058490978322) (lf 950362884998135822) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728663) (lf 855777398426681386) (lf 1728663) (lf 1728663)) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 819750793317302300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524816023607) (lf 116010422566962) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 6936741474914936373286) (lf 1990887) (lf 1990887)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 819744752982736926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 9150503887250951602216) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568176) (lf 6936714439023520940044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1648378493627318318)) (node (node (lf 95117487743109) (lf 684626310076760080) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060971) (lf 7822284278442500816950) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322848423038629232654) (lf 1062937482922655764) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 136905708339416)) (node (node (lf 954846693886673028) (lf 9150341748868272947224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524332597) (lf 1071972719723921428) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564368585) (lf 103364830920760) (lf 14564368585) (lf 14564368585)) (lf 3211559)) (node (node (lf 88521290481808) (lf 900825483422728220) (lf 88521290481808) (lf 88521290481808)) (node (lf 94300641405253634983526424) (lf 950367286131720252) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6778560549) (lf 8781496947082539794470) (lf 6778560549) (lf 6778560549)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 1116985077504344104) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 7379562415175108132908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117111747322053) (lf 855760899175481356) (lf 117111747322053) (lf 117111747322053)) (lf 1958121)) (node (node (lf 87420906365067) (lf 7084261372214724771856) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 954868680561950784) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 846758097833033748) (lf 1728595) (lf 1728595)) (lf 8120967233)) (node (node (lf 6715326495144419672198) (lf 9150404799263056248856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460773) (lf 1044951123033391140) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728667) (lf 765702099828031524) (lf 1728667) (lf 1728667)) (lf 3244337)) (node (node (lf 88255274414894044227608610) (lf 7084324430306089467934) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 6936615357632695353352) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 7010609518202224869418) (lf 16577798375) (lf 16577798375)) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 1116979577060327454) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 8707709954294892953608) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899561) (lf 1044938474622779440) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767399556) (lf 1116991674574110772) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 7822284274044454305838) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 747685508603494414) (lf 15638012101) (lf 15638012101)) (lf 136905641074869)) (node (node (lf 88520417992841) (lf 819734303461523472) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416572945) (lf 950362884595482632) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 855774099891798052) (lf 729159) (lf 729159)) (lf 3375377)) (node (node (lf 10671579275) (lf 819747494782369820) (lf 10671579275) (lf 10671579275)) (node (lf 105015642742935) (lf 950362886877184042) (lf 105015642742935) (lf 105015642742935)) (node (lf 876647) (lf 1044925280483213348) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 98960543219740) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 819747497601056808) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 87970325921804) (lf 12819292319) (lf 12819292319)) (node (lf 1071986469458493610) (lf 1098981670956531768) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 864790090944610356) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 7010609502809062080526) (lf 13758980237) (lf 13758980237)) (lf 2023607)) (node (node (lf 46732801155093) (lf 954846689523630104) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 116009215361044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004269683425430) (lf 1071950180540858410) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3408159)) (node (node (lf 86441664369572064459407374) (lf 954858784151683100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 1044951123972915250) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 1044926379994775590) (lf 1990819) (lf 1990819)) (lf 3440975))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 1116985074618466344) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304800) (lf 6936723446222775697420) (lf 106115624304800) (lf 106115624304800)) (lf 1958123)) (node (node (lf 918813498284261508) (lf 684626314640162832) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994319) (lf 954863183003811894) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 738671706507608084) (lf 16040714383) (lf 16040714383)) (lf 958525)) (node (node (lf 954862087250813060) (lf 774702705234247704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661720085) (lf 14161281072) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564270233) (lf 855787294031331388) (lf 14564270233) (lf 14564270233)) (lf 3326247)) (node (node (lf 105563922038928) (lf 105559559241756) (lf 105563922038928) (lf 105563922038928)) (node (lf 12685041835) (lf 1062952873400983612) (lf 12685041835) (lf 12685041835)) (node (lf 15638241445) (lf 9003083055948826001446) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 94568939520044) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 9150449846254446313516) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 8707664920497642422284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852679219)) (node (node (lf 113811198713999) (lf 6641584550441164013584) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971407) (lf 1117002666804510792) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990867) (lf 8707664924895688933396) (lf 1990867) (lf 1990867)) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 864774697781821464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098981675319574692) (lf 950352991003951142) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794717) (lf 7010528450110397169700) (lf 794717) (lf 794717)) (lf 3195187)) (node (node (lf 99517413531813) (lf 783713203023888414) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 87970057420808) (lf 4094074925) (lf 4094074925)) (node (lf 16577781927) (lf 8781496949281563050026) (lf 16577781927) (lf 16577781927)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p25186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15742a1887b10fa1ad45388f6f14ce3dac0cc8f2913ed29865308a7a94ef1a447b54a6194fa29dc53f858b0d6a15145304a718d6a1b4c36b86971e1929862c88f191ebe1b9c3748a7114c219a421d8a7913ee03cc0cc81670b2e1cf40db4f6f8d0e1b4a7b6c0f701f200aa0a9c5550b16054a7b5c58b08023c427b4c16b1cc529fe53f86f114f93cfe2ca816303711f7e0f48f3e8f6b205c3da47458e8a1f7c22b47a5862e164c3d2473b8f4e1cea3d2c0f30f493d9e2208f509ea70ecc7a94781902a1e027b2c6b90dad3d8e21f8ef48a1313e42844f61818a06ba7afc4390dd13d7609e8f168f4b1e9422b4f5b8f761c7a78fc5610da53c460a08f109e0f1ad43694703801a1f543814e5b886a3c1a40fc5950832396a391c7a70e451eee40f87ba830b07b478f417f830a14840bf4f598d9e1a1478647218b0216442558f550e3e1c8440f88090f761f7426b851f0b2d3d5e27c854702821a3c2c3850a88ef13ec23b4f55818a045a77cc4fb1df1126624484989ea70c5c20984569ea319ac3754f4f8a6214f43694f0786723c1a798c6b50dd139b635f8e6d1e613d3607d81de944b15245124e8184360e623b7c8090edd1cbe2c5813b1e821cbc0c04e6d886a06840ba83ed1cda3a020a9c4f9027a3d320a5c153029600aa0bac175074706840e543a1874214f41d14f4d8d16142a7a5c4df020d1e3640f878c8cdb19b47a4c6bb0d7a170a3e0c8090f813d1e03c8182944b04f40c04a238d163c5a510ca2314421bc45124e638876398a7a2c33907013d0e27f85789e8304ec20081ac9e7f177c1084f3d8a96165a79dc4231cc51d1e3d387468f1f205c3c74f398fb61cc640b87309e6f1adc35985c29e4b10bc374473d9e4a1cf279ac04b02aa0084072468589fe1a12799c2eb1c453cc621d86ee8a3313ec2c685188a2b13ec28c447788ee14523d2c7a51e1606ea797c4fb0a293c0e0d6872f8e6e1cba735c19902c63c0c0dc409f9cd6060204ec09d001e027a786c6191e1919be336866f0b853cb634b869d0b853cae09e8f1189f23c42794c43b0dd13c9e32f86650b853c9640f87d69e2f152427c8f168fbf1f7c3d24f238d723c862ae86210dad3c7e31b82849e3b0ce41d24f1b886605d47314f19886a3bd23e4c8170f913c5e28581810f8f1f1c40e872e9443288c5108f158d6a3c4e21286e89e23142c3e488170e7206b2787c5f50dcd3c3635a86130b86197c3734a218dea2882785c7df0e891cde40e87369e131cf440f87a09e0f05bc35f83a49e0b06647328f03835a3c0639e881f0e693bfe35a869f1dfb15643694efb8a9e165a0cfc19f038907e602081f89df3163423b85169def18042ff853e9deb1afc3744ef38b8e1b143044ef180960392401c5d10c891d8e3998748864f1d8c40d8775064d1d663ac88151006195a757ceaf0e953b8e1c785f31dc53bb62fd8eec81cf178432940e381c600440734eef8ac2064a747c5fd0c763a3c1184eed80d208c2775c4b90c893ba62f386a49dcf18c417580ab04e51e6640287989dcb02ac17382729dc7078411b82ef043d3b8623284b908e93b7e74a87489dbb003c08047b18faa1ec276dc7550e91130626084cf0af13b6602581549daf119428384729dab069c769c0a30222032a409c0530a260572382c6490b851b6638288128da31b4429786d89da30c8c3048ecf8eee1fbe40a87ee834706940d1802a9d9b07942228e9c8e2b206c38a4ecb8eca1bfc73d46f98df20032764c11106413b1e17083229d8b078c1c583329d8720543fc4ec19d4a0ca2243c467099a121a75fc4650ba6141c23a4ebd83d201441ba82168efb1b24307473390321df2384c7090e653aee3c088150ec93ae6233848680db01b429f480f8f5e20144074eb786463ad675787f68e0318dc32946fb825e19fc0f387a90f5e1bec380877d0e52203c19a8693077a0512759c1e9009a0af41074ead8c5e079405384b91d593ac6034822c9d5f206c3ba4ead9cfe09ca3fec7050ff91d5640c87549d57029c25c8e7f04e93aa60f480550bd60852744c4b71d111bfe37f87588fd316a438287e88ec31d8437d877306453a9e1918ea58eaa20643b94ea38eae3a8640d87629d3f04bc19847838e021e0a74ec1a7014e0a5c20282711d2a1e5274dce950e253a6623380550bd6120a74bc46700aa17ac2424e9590321d823bfc75710361dfa738c1e7048a0e2c7384e939cf63a463aa86fb0fd61822738ce71000e0cd2747c01905091fee3fd87198faa1c62746c7171d1720543d64e898fea1912743c1e900aa17ac1094e858a0e2572741c7f90e9b20543a647e78dfe1f9c2d44e81816e18ec1424e7f8c8a1d8440c87f49cfb12e45774e7b83ca017c17382208213207c39e4107820e006408443d187760f444b94e7980ba17c41104e778d06176c3514e759cd2072c739c19f005539c62f882228c7318e42bc4e6f8abe064a3e1c55f0329184640e87c68c1f18442cc860e896712cc27147078e0e1f0a736c6bf0dde0bfc1f64e6b8e7a207c39641978c7a15e20c7c1970a62063a734c171033a072a733c305046139962ca81991cb9398e0d081c49cc314e42978e5f812612a272ec4151cb525de4bb8e5d15b60ebc5604977930225dc1d589709cbb0f041da8ab69cb7059c0dc40b3815e02cc2bc4e5982660cfa72bc1e103f1) (q (ReplayFast.packedGroup 6 0x401638787f0a007010c06f5001895613627ffc27907d13ff63488ab6813f04f42a48199013d3fee335867a9ebb161c0b28f5c9e7f066479f41838aaa01e40c14f17827e3c5a7ecc0f31fb206fa687c6911a1d027e0b3809f1edd3fe663d82931bd13fce7f98ffb1ff237941548c629ff70a2414f829d18d13fe6148829318e93fce7f98d8918a20a5c6bb4ff39fe6313c1518d7c9fef0a24150829d1bf93fd614882951c413fce146828b18ad3fc6144829f18dd3fbe0288fed8bd2085a2fcc4ef012d17de2fc85f70a7d3fae2bd84f89307150c2a4854513053fa62f282c1042d3c5e2c28f169fa702ac16a827085770aec0c24fb38502170a750cea10ee92fd66118bf5022a328a511c81d14463eca7e6c3af0e5d3ece7d98a8a9f9319ac3764fb39e2a3f220c0c13b03013dee39b81ae82bf0f24683415982be004c0ac4f1782ca1a4478b4a23903a288c4af8f151f99288e78c8fd31f6620747f3813d0b0e3dec5398a8f02ca0ef45114f7b8de229d47f48f7b13f610bc3754f7b9ef6299421686ea9fd31bc409e85870caa19ac3348a6515123dec4fd81d1121603c47e287d70fb21eec39b861109b213e42b586df03593dee09e8587033210647bd4fe79e2a20727f2cf0d0da13f8e203845c9fc317ec1184f7b903e203439f86df1ef514262a285089fbf013406e4fdd883e1172214c429080e068419c83ea9fb718ec17c82849fb33cac26d4f17875e3c5a7ebc42708b906061d781809fab02c41424fd3903a26c43788f1513653f4607981b69f9f257c7e6c6f112c13f2e2128f509f931bc45464fc7884211727e2c57b0b2d187e30f86d09f8714f40e54227844e00aa7e0c5f50bb6170a7dfc41901da06f27dec04d042d3eee11282669f7317847dbc6330b853e0e0778f8309b1189e31386d69f6b03bc0db4fb39f6625742a78a8a9f6715242a1895e9f6301dc4d64faf8f661d4a7d6c53d0dd13e9e37386e90caa10447d384da9f5706640dc4fa9891e14fa7d3c7c50e8e06ea7d2c10903753e8e2db86a49f4305b404c4f9f815a03727cec19903593e6e02784809f3314f40c84f978bce121226ac48909a93e562b08f938c461b5a285c0690a153e4639e85969f1f023c0c74f8d8d6a1b9a7c5c61f0b853e262f58eb89cdf024c7374e7786fa39dc1c247dd8f821f727c3c4f90c221f642cb4f8581e606fa7c1c56b036d3e0603282669e733ce47354f7f82ca0ef45124f7d809e120a7bdc61109f13de631186d09eef161409f869109f13dd603080969ee7025c7a0c01b02a93cf637486e7082219540de84d91e571f043a14f11899203823e3c04b01b905fe3e3817e85070a0c1f64efb81660382772c02102a93b863dd84da8c731d043df859289c318e427084b4830705941de81829d9b122426b4ec38c121f3c3f64ead809212023e5c4af0af11ee60b18199036d1ab63eb8109036d1426237850909761ee43e541c38342070a353c6ad0b5e1a9a755ce571d5e0caa74fc4ab09ad3a762b584d69d1f17742414e7980aa17ac10b44d589561352735c5811ed5399e19c83a093ef27dc7974a7f8a721b5a4fbc053090526b61dc8ec290fb019c29f487b88f63cba40ec9ad13ee21ec53f481b80a2146a2c9c5931df520662e78eaa902f158453848158b0e3c42406c5951cd520262c38f2a8df70d2437d480783ca3a72402c58b1e811ffe14d8eac85a70b4c766436386c621f22c8c5911e7907e62eb81f88fef078c77247f38b9e3b823f2c1ed1d1d0f461e683d08f4f079c74f4247848e39e20ddc595037508760f1821c8a1707ac733433583ce0cd2199c1e706650cde0f383368663079c198422183c6088210fc1e3043d09ce0f2827284e30794138427583ca09d213bc1e504ed11c6232847088e71194239447588ca11d20fbc1e103ed07f60f081fc89af164c26b44f989f2142a286c4f90a1906fe2ca81be836f16540db41bd8b2a06f226ec59309b9136e2c984da89ab164c26a44d98b2613620fdc1e103f507d60f081f48f171e9c3c5400d902a0032393c8150e4d1c3640a870c8f9f206c3e747e3903620323d5c81b0f551d2e40d874a8fab206c3fb47b990121ee237ec8170df91ede40e87b68f1320743c4479f8f3e201a3e9c79f0fe51ece3cf87b28e3b1f5438e470f8faa1c3a3cec8050f391e4e40287928e53201439445a9903216a237cc8190df11f4640c87fe8b531f8c2d447cf8fca16a22b6c7d30ad914a63e885288dfb1f3c294400d8dfa00327b8c5f10447078c1114f6f82ce06e62ca81b89ed7153c2cbc5910b2d11de2ab858d08ed39762ca8e5c9ecb15847b24ebf807e3afa776c1eb1dd93b9e0f28ee69d6307ac758421783d2085a10ac1e9042911fe233847e890b119c242421183d20842109c1e90425083e0f4820e845f07ac117423183d608c2116c1eb045908ae0f5822a845307ac114451d89f6147228bc4fb0a2d146e27d851a896b11ac25a448188ce1202241c4670905123e234848e850b07b4142433f83de0cfa72cc1ef1cb105d621981749e1f1aec342448b891614fa77dc1b70ad6135a761c1650a9e16440c18f391df51b3e31086ce94fb04ac04e4a7b8d7a3c3a53cc5f70c5121f61ae83651b3521ee2ac887b10fa299e35a86d30dae1a547864a618d6a1b5a4fbca7f14f629844fb8a7c8f5b191476187ac93ef) (ReplayFast.packedGroup 6 0x44de33a86e6a26b014410a513380a2446a898c0ad020144be2ec826c80d708a4115806b1ded44b60ff82c4869738441a58e08a25707fc1664e8f893e3a3a246c5e5042902262468089095144a62d685bb0d49449e03080949deb10ac77a45e78bce013c75c512582c63ed2891d0551a0a338c890c34519fd447e35f86eca23b1a0c88445478a8e154457e511b8bca085a88ccfcb1555445e05880e0a22b17a410a5113884a1baa7c0c26d1f02025a821d0430cf54446212845e844f0c3c113830ca21f190c06384bca21b109422e510b80ca0262884c5e90d49441e0f4837ca20b003c0088100a2073cac26b4e678862399a880c68d0d162af287fc1ff04c943f66f986c91c0943ee23484fd0a7d43e606980d7005536d66da90f905420a2470250f99c560a546f450f78b5a16d43144f998a5e3e6242ccc3318520a84616484383de07ac1d3484180c2010c04c408590862104015408381060004042485790ae2164015505f886e4032825c6bf0d760cfa807c24d201d40f6120905e9ec316247b0418182ca06027c3c04520793b161a48ec48af715ec7c3452786ba149a7fac2891fe93efe0b38fbe9f3b16047ce45138bce144a81ac5fd206940de0b59036873f01ac1cf4f778162412a2a4c5491eed07e60f081f88fe700ec3f947e585f21f92879c16b21e53fbe1bd8feea1eb0cf478750f3839e3cea270c6bb1e4e1baa05cc57901721382878c38506fa1a0c35150ef89563b32876c6f50de22302875c4fd08d2158435a853ea1d338ec64184b91c6d439e20684628f873374683834519c914ee29d87c2a1cb188c13550e387ce15e2870d0df1be60a846f150df85120a5470b4e5f8abe119c23486251cbd437670e8cc105aa37e286dcc73190e0a3c63350d98ab2145a86bc56109fa11a435c816f0a7d3e2e1fa8f8a8c4f15743134f8b8282161c78245138a26121230bc6171f1520262a48808a0c302dc31d9060a1ab003c00c80e0890f013c2f18486a1a7003c008810a857702c415d50d183de07b41f750cf8d0a170a866c63f0b85091e0f182468ec71d8c19b50cb80ca0252864c5b5050940e60269038a18f177c0268212a18b3b7c83850c384ca2882860c5fb045542fe33f8336a17b177c1318047042542d613090b4a1771d44387807ca0cb0a3483250b98bfa08ba76ac0371da942de2fd822e84f70194030830a844f09ec11347ff8b9e1ffa85ac5fb00ca08ba859c62f04e542c62fe822aa15f01a41144a9d953a03bc48650ad8c5a1912855c065045942a60328228a14f17ec11650a582220caa851c05b00fd428633c826ca13f043c02d807c9d4b017c752509d9db6421a84dc54b15c9426602e9080a12f0e241995095871e087a849c05d04454246032908f84c242362538098900718b4401508b8c6209ca807c5cb0bde403c0fb50898bde182a843c05f05e24202842cea7043d420e20582c6a10317cc110507f8c62418a83ec5ef0cad3a962f98ea4835706642c081aaa0f715fc2cb4fc58a863f1283cc36f07dd41de30590758fa61d7a831d063064141ce2fe8eb0a0e300e40fa4d0f8ac21b5a293c35506b236ba1cbc1411a1d0e561cb8527072941be05b82f7050941b60198e56a0d73a0c3225065814e4192834ce9909060124136506789423a62832c63105ae0c94831cea104e5417e02f905ea0c30bfc142505f8be23a9616d83251d4a088282ec5990b3e191282dc7b30e210e7e29e86e70dd217f4181839f04614166341833ea04b010c08c9024a0af0d641a38d84a0ab41541ac83471b2d41566d0834d1c5d129625285dd009212127d6ca151cc7398c21d8fac816b04c405a802aa0a701a437750518a3e14942cb873d0371413e63a8d89055a3882762c67f1d89413602485dd094a120a825c2b3009a03927aec8a9106a21347ae88d0a093005401180dca08f364c1548c7a9dbb3b7406f50458c763f52821c66909e9410611d82411b1140fe012801701c940f60c48094a07740ec81e8db1054a369281ec29d0542391a81dcd8b1c4e0aac70d50398bca084a7c3c5431f0d1f863658c828e471c8c3f05037839e071281ac2f9045540ce2f482109c631a3c718503198720a4461b4f7b9ef61cfa285c6330bca142c10b4f5785120a3c1468d951c5e3fa463e4e319eae05043c5c7cd0f160d9a6dacd831b6a0a3c6c94d9998ba36d41538d9299fb33f46cc8e0d0512365a6ccc28f052a3612680c02102b933f66f68de1054235e266eccfd1a0236641ae8cdc9a030d6c1ac8d0099fb38c467e83651b2940be8178c53051231c2817c293051a3612816cc651bc20a7c6bc502b8bca0842285c015002e3d220d8c589019206c20d9c5fd0a1506a60d48565036540a626c85638ac6165a2b3c5670df9409e0279025815a037a811c0b101bd408627a901f89be19ea80ec0510a391bbe11886bd0bfa1bba80dc403035d40663a187c10e82165407784890dfa159c26b46718ce21baa80bc5e10d49405635285e70a2d3db63b983289df3003c06f41c78aae3be20b8c171038d39ce72884971c99071e7b681710392071c0b98e72810f022c043802a9fd301347f45013815a041279ccf391449404629c86e68cdb1ba433686eaa01f182c3e98752a01b06840e3453b8a6214ec2544171833a05c40e2500b9f5e11c2804c29f055a33e2803c60b00fe))) (q (ReplayFast.packedGroup 6 0x48361538c1ea417023c0c940fb81f6417a904c55d0dad409e262902686f717a41bd43a183de07ac1d04d038b92340a8e7c1a108760fb2748c5f30c620ba48e747f78eaa3a5473d859f0fed159e748822089bb1d0c3e087410b2a1224079856709b946b618c91aca40f3fcc162881ca40b0d14719520383de07b41f8487d9876043c5ff416d82da21f2880d1011a2d47f614d8d76a20334bc1498c3a9fef440457c86911581127624e8067091d3fd60f581ed061535f63348f8c8a531cec294436389aa152c2be87dc86c30d847fb8ff51bc90d866c48dab051e35f21afc36106c60d7a377c0650ddd1e2e1fb83c1027e1e2c2a4519d839a3da281bc6771f193f6601885c7092e141c23991830c1924c601990931db6395a497c2dd0cb1249649289310de224ba492d1fd1e2a249226bc21b1b9d073e2448fd883931d1c26b40b5885e073c0b59037016a0722405c15d03251f763ee85968f8b202c34945238a4613723a3c5950f7e1f1437e874723391f2e3e585c2a4030b2c1ba82c89e3b1ae478e51ff8d6a3ca2784c41308ae3c240de51fd8dea24ba8fdc7030ed11d161d587451edd47e619c83f0a3ef19342e151f58bb21b427a6c0d501b600aa0e2c1c51e9a072a8f9c3230eee1bfc84351f188420a12765cecb0fed47be35a86ec8ec7166c2d1876303f947b617b85fb1d61433627e84ff0aea43328f5c5dd0909203e2838ed7101e1a4a8acc7650e9a1e048ac416f82de157c24551e98c5e09d28f3c66b0619479610d8c9ea3c743b445e86f311a947868f08aaf0de62a828f0c6f523bf1bc45514a2f945e1bc4516509da13a07ea8eec019002202628edc03f230934268ed803d008234228edcce1007e369a8ecc12f0289475e33f833486cb17541b2803d03f547562e581faa0b70e2c82d51d3846e07ea8e8c75f0ed6473e110800504e506f607981670379473633491cb9e921b9a7a3c5531e8d4726030901282ff04fc0bf8548a20703cc20b81bb20a2440a7d0c1911f42063a8e3c2bd218d46160a2918508e9050e0978142a38b12c427151c38036008408251c183a611827adc4211eb546fe20484628e471c8c08b51bd84da099c0328230a37710ec0d086e90dd614f483081caa0b71d5439990930b420cd2792c5c9092e020c82d8470816b3c9429781950322018402280b4a373011c8dbc5df04293e3e7c7808f1d7a099289ac50109f605721bdc37b226946d602d802f021e01fa8d9c5c9048e11c43d58756a3630454601504f8022041262bd04f18ad3f0e05c8fc282e71bbc82981730395425611e9094a35f16141fd9196a02b156c2c690150a3146b610d82f2a1b31aac86c86a4a35700dc0d380caa35312e48d3c0a30199469602f82db0441468e6c38d9f048235ba66fccdf06a2368a827d1a3209e0a7414f8c8ea09f468c63c82a9209d468e15582ad054231d262bd1a318ae3144157904e98af0a9462b51a39b1e316c1518daa9f533bdc7d443cf88860f3c4bb480d827620327adc40908b53d5625580f109b23d6c7aa51a189f613fc355519f8d620eec740519d8ad206fa814c5251fd61f5c814519b805e171425c8d03892e11c21b0cd031a0e0d8466f51998d6a3e5231ec63d0509465e09e880ca2fb228c421c16f0d72210a814c1bd037614848be4f838f7604247c14feb8e8640a43e0851f09b521ee34d855910f53f362a18fea8a8f15342a348418232210253fc1651f9920660f28818895f12bc31f468386e21a0c355452d8a5a29fa8cac6190da9464e07985648b2704fc2bd456381de152c2c884890fae158c3dd8592a32319ac7c64c57854e315a8c7c5df231b014410b518b87b60ea223dcfed08f6085a8c4c50109fe0cfa896ca2901e6291a30bc61704d926b62ac851880f701ec4d64e9d84f244b2292c7bb021203bc0de81bb0a4a3a72733ce6712d20ec44b95187831209aa883c1ef220d461639487aea3071eac3f64f8381de3e0c29284daa30310e433645638e8604243e087d70ac6135a2b2c6e70dd219542089029037615942b585970fba13628bfc57d0b2d3d0e7a185c2a2fb15942cb46bf8d7e10ac37650298e8604243e087d7205106c61fe81b0a2f710640cc8f6ea2f33c3c793428383460a0c015517789c21ba28bac0330ba207ea8b9c05102b9144e0298512a2e317ac242516f8f3e1d7a8b6c051041d20063ea8800a2d70a748074431867210c28b4c23f21310fa60f781ed07d1459e1fc915aa2cb1944166516380d208ba8b0c6e721ea3c9a740c16708323a028afc04b02ad420e0ff82792105457632090db05360a9c6f1414d80c200aa046c08d029a063a7cdc4c51f35202e2d4880aa2b7162406481ae8ff703343fd86448a3b1a8423dc47b0a39456619b859d03f93ffe06181ae886310c47ff515780d204027ffc40b1ffd3e967d287a09dd3145c7748514a2ab09e416443cf876e0f0c1e78966955319a48a546c18cd219ac554448b8d82122a8a9c2b3222d454637f8716896b18f425a514f8a6a1b9a7a8c4391ea1399e1e483bd156108961128e66a29b1afc21e8fc8a2971afc37351498cd60c2a8a3c7030eb945162d985bf0d493e8e02691149c7f16ac7d1435f9c7e0d7c6d151438b6216f435251419dee08ba89fc2651dda09b289ec0ad22770184080513980aa3e22240c48108fe3a6402485dd04d9) (q (ReplayFast.packedGroup 6 0x1ec42d087f10c0d084636485cf006a096c8c1864308e1024669989511a72173c23d8491205634543208287012211dc6a089170d1a083c1088051008e177c6658bfd0a7634ec1ae825b02fa252a23bc287187217a43468213009a16ea048c917205634544a88d390b9e11ec248868d04661904143921f243a01349118d411f7a177c69d86c90c1e1fb43d58c4b1996132c5fe80910126489423b8158989700fc76b468d8d1a0dd401f8cca92a311ec248902b1a2a0a1c2f580551d0e085c11983411a6625445fe90bd04ba34ec6978d250b8a17c4152860b1a6a1fac91183690eaa1ccc6a08d310cfe39c24a8cd332056345402a828712a23504911891692a340ac68a8055050e17ac743823308f6124432089511a4a097c90f8d2f1a76487415286c91a6a183c75e87f119961c3c018817d189525468158d1500aa0a1c2f5821706823a1c119847b092201744a88ccb006205f4040870b194234c41b48916994304bc82d4951a056345414385eb1d7a245e69a82a51a5d1c463d584ca8d1b0dd41bb8ccb1a821a3476b46d98b1a4072346c3771a82141c1b48d310df634ca23dcca117fa40ac68a8641050e487c697921d054a013469a847b238e3a1c1078d3b1a720dd424b8259199634cc0c7817d12a111ee143902b1a2a190490f921d009a34bc1528d35244635042e68ca117fa08cc23d8ebd06ea177c2f58d3b1a72125c26587b10fe21a3430744cb806a125c2398d030a0612dc0ae80211de111ee119828720563454320921f243a013469782a51a6a488c6a085cd19422ff466580310e2234e474c91710996140c23d834106d234c4699812f0cfe05f40a287250e56416c36c8d250d26097c48b4711806208cc143902b1a2a190490f921d009a34bc1528d35244635042e68507217e1ecc3888d3302fa1bec6258d31092e0da469d85df1f7942fe143902b1a2a190490f921d009a34bc1528d35244635043218ebe994340ac68a8641050e011c85e8d3b0b8a487c697921d054a34d49118d41217e08cc12e8d251a6617c436486090fd61d548d28ca1244304647cf50bf850e011c9118d41243e4874743820f1a720da41ba8d31199634cc01f850720eb1bec75f84b7024e4892815c2a1052a34ba79dc01901b9354625b80e2989b04bc85f4c4b8102020c02d810d1f3e328261cc2870bd23ef490f921c8b7716ec6208c3905323122623c5f10acd3116283803b0df61fca61ecc3d1a2a0aa469a4c3d852e0a4c68e4985a0ea18323e2c4b90a0e2612355c6ab0186031c4f3468d8d9234ca2ddc5bb1a7a0a5c6b245bb855e0a6c69a42eb850e48949148277187a34fc2f282eb1d7a00b402a80470f8a0a346658d3917fa04542dd8d410a0e249428d85570ab2194c2da86ab0d1a08143148d33122f1b2469d468d988a03243468916988b1a3447446ab925a032447945bb8bca0ddc8198653046616ec89486ab0d86188c281922d1a751f1691482771a7e30f4175804700aa00b491285e5050e31145f887c5189a0ddc8198653046616ec89486ab0d86188c281922d188d1f1691482771a7e30f4175804717e201546228287244a179475e8c270d0e1f1481582330cea19e46258c470bde1b147ec4d3f9a7e30e41448c369a7f0a7c1468d14987b1ebc1518ac5851a34d23d7cc41051630e2175c287244a1794109823322360d04914922306d21ebc61f8c4d187a19fc3e28e991f1212442818625188e171c36482eb0c1d1f166268369187a19fc0f385e5050e3af461f8653189a31142e98c270a0e11943198c4b0c560d0433c8c470d8e17bc3e247afa44a0a1c88d85e51d7a488c1098277051a350466587e30c6634fc3d785030a0e48823f1c2870bca194a3d7c277051a34cc1b48d31244a17941438ebd199635041a0812f0cfe079c01b85e5050e194c31587af1d3234e423285d30df63afc06481470e4a19e42d485ef1a751ebe11984910c4a34ec2e385ef0d920bac3054277a45248941438d2f18760a5c1498d471a2e179475e8ccd006e194c3198d51245e354c13b8e991d0e01547c484910c4a08cc88d85031a9a0d041b485c70bde350c6a2860b0cfe1b24175c7ed0fc61a4a13bc287052e351c1498d170bca3af466680370ca648bc6a986331aa218ac2da8d4b0a0e09dc49280c3018e3afc3d7872905d62b141ae8d4485d70d041b48147025e350a13bcd531a96174c1498d17052e351c14385e51d7a33342838037014e146c29885570ab209dc88d83691a86351437d8ebf018e032436388f284ef174c2f28ebd199a141c0238bff04ee0da41028d431a8a18a437d8d4d092e3b5a13bc04717fe174c2f28ebd199a40ac20782331e760bac13b87650dfe3a2c84c8ed71a4e125c12f8d4c85d7004400782cf05d60404651522f8b760ddc819922322521aac1198055008e1b0c31185031a962ffc6a6922d8b92125c2399183a306183a915c5bb0ca548a614380e2a44f1fbc3b25225850e487c071921ca4470ddc7f652219f1234e290fd21f054e0a6c697521f9a7a0a346a7521d987631241478c389f5f175c2398faf03f1486e6938d1704722ffa80ec055203948660ef81db02d60e8a04fc415076a027a90bc48909b53d6635a8f5897032ebc5d6838b170148561fc831308ad484e34f89aca423006406f41c382d607340e1520f862e115a80dc0c32035) (ReplayFast.packedGroup 6 0x19721e4c55507921a32537c12901c51b1653786c50d8e38546cf829f190929be5378a730d96368c14f8c8894e736cc14f8c9694df38a43658e188e0b193c38246838bd21a0a536c45d08c6047c0e082fb227529ae0888bf094c70574007904e945331cc62a828918cd27ee1bb91148fd3078c2f987e893f3415468249b384ca3f8413649ab846e38524afc579097e3bea4a8c1750342452c736906123f2103a485c1510a3524260a8921291cb3b6c8364569a0321bf42b48fb488bf101c22f48818d723e4a43fc43f223d203e0628c2290131b2c65447f183d607a413347ed8b1203140cc8f7b1cb91ef620887108f6b0eac784478b8382041a397c39f00db01b47d4470783322022309c1991f3a3c040dc4197832e0fc22c2cdcd1ade0d3c6e143998b0a0e62306cd2d04a2344a302c6b70c261b5a2f5c41f08c115266078c09046a301228bc40708c513860e8846089b701147b9449983a62392215ce8303f10f162128460841316040cc8f91103d04c601a8d02816b197c31f4077826201dc306881d1ea202d44fc842f08c211740e88f130dd646ec0d084070a7a19a41f881cb2386412a05acf510262298c03b860d103a02d47e78f19221a101c5398a6d0a4626c2098c0770c1a207405a8fcf0fe21fb47a8857f0de2299409889fb1e324434203872f07e626cc5378419101904c640e842f08c2288c0e8890b078a3c64789852f0d7a1aec270861d237a17a42f582070412146c72c8155026246ec1f843c594423ec47b18a7480ef1c1c03b417f8a2e1a7c0aa408b803e00a40bb90fa80ef01dc81b86d080ef02d44af86b5011624240bf807700f228843138a8082ff3e3432a808b121202d44af8f5114c6220443f86b51e421994334865f15023cb4543855314da122407884db0f7a1efc30887b50a92126454586050ab21b5a045c08b0b6a16ac30986650cf613c4329408b910221fc3c5808b02fe3f9a179cdc9049a36ea0bfca21016a257c53683c51ea2298c18b86b51f1a1ba478c843b0caa19a420882f2811702d44af888110fe022c40e862314c21564545842b04da01bc3c58a6d078205fa3c5c69d0d2e15167938f8c88571a1c440887f03e21e2c5368f8d0cbe3cb2045c6b5016a3d4422186230dae1564511846108c610ac8de83771fda003c045823104d50e662a284f8816b02d47a88951110221fc8cc881714da288435a8a631e323c4c5398399103a086c1d683171b7502d67a8895114c6220443f8a8f0c1a207405a89f9101e26ac78c84250dd629cc3348419020e32f41d88fe314d926ae30689851039254637a86f1103a1c1c4a8890b130b10948e049519ea21c1c37887f10dea20743f680b513f629940768f19084a1bac39786550cd210648148a88837b10640de47718cd2444a290c1b70fae14842cb476d884a3f8a383c6f51fcd148e20c888285cf36f465c82e71bc90e668588f8c85e729cc4fc8a870436059c40782f30ee21db478587070f1e06fc1cc856b0a451a4e18190b08b771a4c2dd89aa922f153c0c048838b1610044064811845642c42ff86ec901f03b4079890909da2a1a3f8c87f0de2220a3f6c8810de222122dbc5db0d4616dc314472f94ea1bc4539469382761a4a38ecfa508ad1c462c391968d2704f4535468d8332058c397460d8dea1bcc54746078d36173634a8f268b7704fc09d89ae88f7016c24b807f200a183a07ac2e700be39ec07a871d0eb9024651486f5145901568158091051e015468b4477898a3a3a13bc6cb0c1d062e2f882451d2501560c58091051e01546a54211809a488c1ba85ba80ab11ec048829b051e0a1c2f580551d7a085c9118369187635146a98ccd1a86173433f8055050e17ac10b83411d0e08cc2628e8f1d323e2483382771a9a12442818bff021a1b24349817d01061c3c408418b81220a3c8158d17031602441478d4d042211ec048829b051e190490e82870bbe3af401a85cf009a3ef4911834106d235146668d531a8605f4283812f0c864612108c18b01220a3c1088bff050e42f46a64211a05602441478d16831711ec236809105360a3c81582870422124424b84771a2e01447f7837518762ffc09380e301ba131c00c8021012e05740c58f2e8b77038c06e84c7004205740aa853b8ab63cba23bc091051e3334048828f2056345c108849708f6173c048829b051e190423b8c391aa630ec5ff8d451d66049c364823304ba489469384b70be23afc3d887f10c1111de23d8091051e0ddc6a98091051e351423d836908ed132e37d8d5108e911de283803f0422125c2e7809105360a3c3208c3b17fe41d46a1421188f6024414d828f20560a1c1088d1718760134759922306820dd46a98ccd1a8a1b2423b421188f602448158211005a00d411985cf05360a3c1438d1717fe488c12e853b1aa6349c6a286c90be2261473d421188f6024414d828f20560a1c26585f11a2e30ec693804d04ba488c6a28bff0422354a265c23308f6173c048829b051e40ac14384cb1a2e30ec29d804d17fe488c6a28d530d923f643068ccd0fda0dd438844cb846616ec2e780911cf6132c3f687f10f561c3c23884b704660244147902b1a2e349c13b825d021a428c5ff44cb8466132a2ddc5cf20ed14ee1438d171876328c02392208997173c305447b81220a3c14c8d4688ef00fc2e78c4b101e)))) (q (q (ReplayFast.packedGroup 6 0xa3c233482d86a23132415c11d204d20a608c913c904f174c62544b5858240e205dc0bb096918f605d863c904b163443d458389da00a218ac31b062a2072113cff5044d14262c18508903318bc40c480f81b245923edc37500a20552384c5b504611ab62c08a8a8ca3066480d43f987f23ffa2fcc1670c2517ae0218f9e8b73315c2bec2cd00ed15ae02180b1024e03722b1c44d1d8d15260be80808a4b175c80581f889b30c1483944bd8ba2395a233c2d5015642ca21ad21b08ce10d46894467847e08f42a44437853e01da21ac2491a5110c66d082a718a90bce1798431234608f41228d8c85e710d4179824904a236fa21acd6f1ada095c6b94431846a08ec4d544298722365220bc63701cd072666d8c2919c60a9c03b41c5986230d41a48c2e8387174483641618a6e15e20afcd6d1b220bc4656410b869a2a0203ccd2b1a8e0b746b3402980f21b0c01490ed0215054e07984170375042e03c81c50053444c32a84251e3216e40e1802902be06640da88b9004a007c0b088a91ea2042c118889501e6106440f8cb30e86086c3e08875242e054a0e1c0790d860724789852f0eda070a0e4c4291e320724378883483931bc40e48f5c88531bc4611422583fe39da0e4c3bd1151057e0b0884c82a7397c46240fb82ce12ac07984890aa20722014c161109a089441a80fb00f21b0c00b85bd005216c421888d10d46055c345813d02a61f3438486f3117a3dfc454842902be2272218c161044a01e407d86c3038a108c21881c30a5e1ba2218c0fb00f2058446381c4844b03ec879816100f2071637988bc8387119c00b802902aa450c28d417fa43240320bac43b03423d7c29e81c482c31bc403c40fb80f21bc44334085833206ea03cc17f00f203ec0428439086a225478a88bd109a22a435a886707f6399408487a11ea621d48cc88350116027c2ac88d0810b3cc407d407981f647fc07d8079010a3e3427988b90caa0584430836310bd058627981611186152c45c91910d6a224a0b0c8b91e2a19541b1857d095613cc0b088b30332440c335889082c31bd4423408581f622e4042817f02c23e3432a88b91e2a1ad43748411205205d20b0d19102c105fe8ff80fa80f303ec03c84f1010b3c5437a882280f303ec27880791196021478a81da810b464400f84f1004a232c08188b9002e00a42dc816121ae08c464f90eb0a7a070c042885704363e5442940859172070c0b08225002e00a4012801f1e2a22944668085082e05fa112cfbf1fd6195437341c382c221544458f15111e233441d841502ff06648288fa682c303bc607407981f601e48ff88b902fe20c47e287d70212005c0148157104e13c4012801f020620a40eb80ef0a4a066464d84111f6a05040b0816710563c74416407981f647fc27888b9119a05fc277854f0b2e1f5c08480170052055c0eb801f012e01e40b18fb50ac60664424407990be20e44318079027a2fe20bac6f510b903ee0ba84f111aa03ec7e586f5118103ee46a884f02ea03ec8ce8869033222e40ba88c901f6225c8ce88690afa070c25591031182074c2f58897115e207c7958224838703a407981c310d103ee45c88c9095605d441b88d5109e39ac3eb81090f76136407d8897036221a411280e908764032112cecd187106c60b181991fa103ee464884f1cd61f643db87370fae04242be84ab01f621a40cc81b1114208944578e65086e2302112c84f1192005c2d882250862084c442903f0192456c25e82ab186d06c60cc857d027606b40d883f5110a3d6c46044d9906e22e40ba88d5109e30240e88869086f39ac3eb810902c606640db80f31f96225a0bac825101e20dc46a88b90afe3dac3ed87310d5a21a421b80e902ea22bc7d8887901e2225c82f884f03be245c450840709b202fc06185f889b3203c21b80e90d5a21a445c882501e2225c82f81df106e23542bf8f6b0fb61cc40ba88af109e245c45084071f6221e43ec87b7002e009426c88c90ad6037432890828ad715ac2fcce9d110915ae4128017003e100c63a81130bf22fca26cc825002e009425b84ab097a037c88786411512221221bc6ad10d2203c45c8025003e3214082883711aa136421b86ea89b3195417f884f1cd61f5c3ec87bb0e6e13642b588051142473c20390ec990b1ab44348175115e2354427880f106e39ac3ed8731122e43b445088c788463f8a356c825101e20dc46a88b901de058c42781990d5a39aa407c8b9004a007c642810310d22094427880f03b6235429086552225203e46a884f0b0220944078c970ac613bc4634c97904a213c290865502ce452c45745218b0206640778feb1f061482407c84f104a005c012880f119132160b581a1004a007c21d81cb1ea20412633c33f07e1203e06f880e987313cc4634c238d162342607c0f110a9302687688d4980b1f5c5ffc7bb242d2ff618281049127464c44944e1885e13823e1c7c319ba0d241a78cde97e3152c1044a8b9f223eaa540c3591aa923362bf858b1099203e077880e919705ac875417f88ce005c01485590b1a05fc79748b99196233437a88b892171a7c48548cd9e2a2a044664a89881a44aa543c0c31881242e2ad890a95031bc446547c399ba1f0c1a3834d1b4529d613191b894e718dc83747238d161c1a32ecc5518ce0a54643465b8e46165a2aac65b0b3e) (q (ReplayFast.packedGroup 6 0x21d41a943d989f60984519813d13390f5e19a8b17032a2d1401e821d01022dfc27f84fb173209241ec8261094a42d45198ba3070e175c28381fb17561d3c2ed879307ae1aa21ecc195173209245a2803d043a2e948ea874f0f262e641b9cba506cb1b2c22a83d8827306545a2803d1732092410e8ba523aa1d240408b7f066a2c5c03281eb03e2078427e84fb0a0221ac519837310ea2e9c1508a21059243e4021814d11fe00ac04c8b31133a0284274813906ca28c21b9cba50a6a14ac5d586d50d9228da1b2c0eb0df10cd60ca8b45043a02045bf81eb09fe13f427d85370a5601bc127817d0326252c4b6833517560d94283875117461c3c1b985fb0bba2e6423b85c30a922c9c08a829f01062564248864b090115265cc81f1174e0a84164895888ef013c23b4373975614d42958ba50daa1b244b84335843a14ac0ca853700de064c5a2817d049e252c01e808116fe07c443a8ba722ea1d443878373164e1524598805b066a01f22a4c06f03d615d4423863f09fe13f427d826d0c2e21821b9c875174e07c405f82ad06a70b2403b419589f61404289815d00a60d4c43a819517550d4e5d1821d164e07c42ba856f174e134415684b9059229a20cac21d09f605640bc85370a5614040ae8045032a2c5c12780531746175c2898b27007207ec3a7879306e61d44387871906a6103a1b9c4430d8e0f621a9c837166213ec1438b99022a01f40418005019a11bc305421d86820d641ad8345168a2eac5cd821d174a09442898b270a02204c1b98ba306a62c5a289c04b22690d4e43a8ba7043a2e9424b82ad10a908762ed91a0810316640408353068a2e7c1ed8b9a810308dc27d86730ea21c3c04085d70ba217542e58ba3174e2eac5d28487094a2c9c58b803900ba152403f807d092205f42898b44810308dc0408b27043a0e2c5cd81ef0b42053458b811d015a16641ed8b9f043207c429b852b17320994227829d14422d7416381c10992037c0259105168a064c210817d129d168611b86731662166410e838b17360f6c5cf874b0eea2e64227829d05b60c8a19ac113173108760408b270ce61d2439987550b3208dc4618335162e0174849821d0be62ea42d088af1661168608e88c51e950cd64618b991192087c10e85a1000e017c19a8b31173607bc0a648c985b62cc441488c583822d72461c2cf043e08742f9805f17520c1c59848af85b62e62040c6730e9e1e4c3a487330b3208dc04088c311922eac457838708a21b1c1ea48af96ba02042cc86730e921ccc46183f303e2232428084ff118a2e6c19f8385008a13ec45748c98b3219cc3a4873301021d3c46182a9118a2e6c3cc8373168a069c228840486e713ec280804506e60572462c3f30aee0cb41f748c3973e230c5ae43d78d860f5a461c509168a0f6c5cd838b0f4d224e27d850702562492284c4fb0a02011445740818ce602045d180410ea21c3c3a48733046e086427d8b1700ba1524449807d168a05e4284815906f20dac5d58ec51735142605f81f1173e0aa416290c2819713ec06580d1014602a425c85091662182e091892481031d443878081164e182c3a987d3046e13ec4618b17094a12845d28f970be23bcc5d548c3807208dc27d850100ba1524449807d168a05e40ab460b8092014c58b8b4500ba224c2a4c115173102063a987d30ea21c3c11b84fb009e182c5d284a523d62c5c248803300ba02042a48179117322a45a2460b89f6013c2f8860b0c1212443648f97175519ce339823709f623122ccc237043213ec29a8537075222e42cc87570e96230c462c5d70ba22e8c5d38487164e41c414f8b98918716643ab874b0a6a14dc10c83a9117219ce8e9802d006600f458b8b4511662d722ccc5350a6e08641d488b917420e3c11b84fb0ce61ccc3a488c31ee2088c5d2859923a601040198ba3094a2c5a461c23709f6000402e91d323aa2c5c2eb8ba5094a2e8a176c05f05da087245cc341068a46245cd467397420e3c11b8673118a087a339c8b9173e2e841c782370b4219cc5cd8335000e2322339c5f1174a2e847718ba9071e14d429b8219075208dc27f850103de0cfc1b5836d168a2eac3398365174e1d443d888c311930874462c2d91731230e27d805f00ba2cc458b84a5029a2e8c59384b91d7d22e62bb83f307d9053602184fd0a0202b40a648b389f61404457c18902ad22a627d850122bd22965a7817d164122865a6817d163d227658a817d1685225e5a3817d1631225617d878a912708e4019835902fa42ec8e94659a2de1962448c28b191d0a66448889318c60a6463a4893855e0a6c6f2489198f2379c14b8e20911f457486d828d1be5222e8ae8e16910b221414f82a7051a3602442c88518b60a246364885851e0a84627487b853e0a9c5bc487986b6481243ac5e12341217e00f802502010d7e1af83db0f85149e37a8a1e86bf0d7c42f852719c20d6c686486995de1bc457648638036008408048618bb61aa242fc35f0a4e0d4c1ab8ce490bb1bfc3fc485783f212f4726485589721492139c63105d24264751827290a728a44298d87051a35ea429c29f0526378a427cd3f2201112668f8d170892346a424c1a107d5211e056811d09be01a45fe483b806a46ca41cc0351e4914960208524906f00bc84f483580823eba418c0ef2051206614d881888cf) (ReplayFast.packedGroup 6 0x5f40188ba505920cd4593804d057a0784040922312d60d745d5433580122db427d8335227213bc74b433597322c5c08a82c900622e940048b6d02b60c845a2817d0a5614dc0c982550a662e8c2548839092e12e44b58ba706ba21d45d542c980622e9458b800916da056c1908b4502fa14ac29b81931732095427d853506ee2eac36a86c91312255c28381ff1746258489c8e9703c22c9c26182a7174d00c658b800916da056c1908b4502fa14ac29b81931732095427d8031164e0b2412f8955066a0ddc5d5850717460d9624f8e96866b2c9c0ad800916da15d42b787df1d520afc5d184d1174e12e44a9432189f61404028837502b90b265bf805d005e2e6408a825502b605f403e870b05920c745cd834719410c7627f85010a6a14dc8c5833e85932e6412a815b00122db41a0836919422e6a018c00916da177c58b8b9904aa056c29a85370a56013415e91c7042e3af412f834106d22d140c98b7f074e2e6c018817d194201741c5870b0f22256c03e831d07a50b0e25b913882b700245b6815b043a0dc45d586df173d09de2018076843b15dc1f741f7823e449a0adc00916da13ec2809173173e140427f857707de0cfc1c383ed083e0e6c5bf815b164e2e645ce844f168a0d540d389c682b72e645ce844f047a00245b681e91fd22e9c152815b14ea05345d28b310be20b6c842415b80122db40268b99173a113c27d8501162e07dc0ad8b4502fa0d544b441f789f6140429b852b1015078627d85330a5612a4262913882f717c48d24139824e0b2209bc2dd22d102962fa81e0810313ec09b40538a0e12e45414049892e20ea004cb9d03e202045bf81eb043a00245cf8b99089e0a7412480490bf6014c3a7874b0f261dd409c8321059e05ec59882e3175202940f0c4ff09fa17647db417b8bf62e7c5cc844f09f63bb4758838704c20f4c58b817902fa2d145ae88a9058a288a09ccb9902f62cc40348b9f089e04e4167832282f704340888113164e2c5c0219090827317ec116823104c20e1c58b83d3022a05e40be88b9164d014e5cc824900122e7c14e821d03ea07dc02985d1174d01265cc8009173e0a740f88049014b0b1c03b404980922d72029c4fb008200e45d18487164d01260298b171732092410e8009173e0a745d285cb03ee1d4c3e987fd014a128402440a580a62c5c5cc8009173e0a745d281f117460294075c2c500ed02960408b7f00ca2e64124821d00122e7c14e85cb03ee1d3c3c98043024a22cc5a280a50922025c0bc8364814b2e64124821d00122e7c14e85cb03ee1d443d8808116fe07ac27f84fd22d6209c5d48bab0bfa3ee2029cba5173209240048b9f053a07c427d806f04da288407582c5092e121c5d1403d892e2ba2004cb5d173200240298125007a0a1c15080e309922e9a01ec509168a00f4092808116fe010c0328249043a07d43a987d3014a04e48478ba48273092413b40a58a122d1401e821d049207d43a7879301022dfc0328043024a124404c809704c205e41b9405380122e640f884fb162e02940298ba504da03ac09bc491092e3e6c5d140eb8066087412481f50ea21c3c0408b7f201e032c5d484d91661029615080a5174d032e02d811300fd014e0758053168a0de45d580a50dba2e9a029cb1701022dfc2fd80eb03d614dc295813502fa064c02981131662211c0528ba7219a176c36e8baa814b0b0c2648a6e80a704a446d840d03bd00265cc824901d608740408b7f09f62c9c01c829f03ea1d243a8874b0e661c643878775026e04e458b811503c212440048ba30bba47ac23f8053096e2d14066817d000a01f2004c039043a07d43a8870f0f621c643a787290e921ccc075800902fa01f40028007019a11bc0a2400987e62c3c27b8b4501960de41b58bab173600243f98679174d002624984950a0a11bc06680050012029403e91d7035a05ec1c6852883c304548da808300fe2cc40be8007168a0de41b58bab1736475c1c383b51dda0b3c19041398bf62e64593829f03d607c427f84fd04c2288438282c8826f2c9c01c821d1732092414f81f50e9e1e4c5d2813706c9012602484fb1f2e3ab42428bab096e178c3648ba720ba182209bcba51732092407581f109f6140429985350a5605e409b8b1704da05f45a2837902ae2eac36a80530d922e8c254849714a104de0bc8b2701022dfc0f585770aea13f42808065026e04e45d18049005602f408f84a11ee904e62e58b2700720874124829f03ea1d443d880eb09f611d40958925018a102c4d741378a122d140bc85cb00720874124829f03ea1d4c3e987510e321d2439980eb01022dfc09e81371da62cc408f813900922e8c2838bab06da2e6c0f08ba90bde18241de833083c314d429b81b3060a0e940cac1c1220904e601c821d04920a7c0fa87510e323b4c598808116fe01940f584fd0a0200ac7ba80a10922033c8078ba9094219d45d184b9174d03ae10e808116fe13ec29a852b032a2d1419a8b1707ae2e6412483d9174a03ac5d586d50d922b3c09e89cc81d706545a2803d07ae2d745cc8249043a07c40408b7f066a2c5c1ec8ba523aa1d443d887490b9604e40bc806503d6078427e84fb0a0221d45d382a10902010c0a6812500563e0459885bb0142124406a80eb0bce11cc5d140eb827a04dc47484e9139203ac41f86f88903))) (q (q (ReplayFast.packedGroup 6 0xe412481f480a71e043a6828d014e07941a08037025e20b43d38337070e0e2c1c4859d0b4e07f4006805900a608cc85b807597122e5c1bb8b6a80a73b240298b2d16d62dd41808eec80170a3416b80a702b63a543b9845500e61d943c0874d0c6207941a0800b16a62f645f48037025e0ddc19b8b770b3a092472b407384ae0c8a005c67f105a0cdc5a9800b04ae17bc2e386c91d85014e029825f03fe08145c49223172d014e51090b704162e244fd8b96807f177c2bb803f0062014c12f81ff00e63af483c4073975e13ec29a85370a56064c0398b47112e0da42838b81074e25d2029c031007e002405385df03ca014c143821300a214ac29b81930ba600ec232834109f62c645d78073168e05f41b4850712aa2eb409786fb23b2209c39280750df1014e018803f0012177c0298081042601442958537032613ec5d78b47112e3a12040c1e9014a174c23280a703ca13fc27e82bf176a18c4039836f175a19fc040827480e72ebc5d884fb0a6e14ac0c98b47112e141c0d3893e80a700fc01880bf0ade11b42ba84d109f614dc295805303262d1c5d78bb3112e1f12029c03f0062014c05f920080a7177c29b852b042601440c98053168e02fc2b7846d0aea134427d850712ba2a0c0be84b9179d014e05f856f08da15d426884fb1646014c5884031807e11b405f85df001215d427d856f051a01cc26881e103ee2c8c25c803104262a0c0288507162100c659184b9017e15bc236857509a200ec00480a7059648041b4840d162200c458d41f7817e002414685d309f614dc295811503ee0b2c9008369081a064c10e8255043e2d54283817d12a9087e146803b014e12e431787fa843b02fc2b7846d0aea134401d80a7179e2d2c5db84b90063141c01841f7817e15bc236857509a213ec1098a2100a209545a58053179d078600481ff018f0a3403b407380120a3401f85d308ca029c0f484fb0a6e14ac05280730466097c0ff80c703c204d4283819312ba05f444e8b2516260b442f9815b14461d941da86ff043d078612f823300120a3405381e106ea2d5c58882731685078612f823300120a3405381f70c62056c3b581e116222c541b787e90cfe2c6a0f0c28d014e04540f041f78aee41e45ab41e184e60b242278b88818f2c745e88273170901ce0f480a500120a3401f85d308ca029c2ef81e509fe13f403981e116962f44028836f0c62056c10980c7176d078601f8009051a07a4052807303c2029c0fb827b022a08741b78b4d16ae113c164421d807e07a4052800900e60a340f0821c85930b5c83f427b8aee41e458841f783d2177c27f84fd04aa08f45888b1500a217ec382821283c30dd415f8b4b162209545104073851a1a1c01d8465014e13ec29b852b026a141c0c981e106d20afc4ae8a2100e609541e58a23162501ce0f28b1d176e2f44039812f23f6056a0f0c52b0a6e04d40c9828d014e0d0427d838103c2069c16989a5127e07dc58e8bd1022a056c74d91aa83ef13ec12a88a5047a0ee458a839b13a507862958537032613ec5e38b1f114209544aa41498a0e00ec00480a709f6069c0f087b3104e12440fb91ab0e2e1c4c3938e950292056c0bc8a7d16d107de4d2810d0632026413d89be83c3029c38d872b0ed63b4c0a4815b16d22cf40bc81f6807f19e401f415b85ae422a063c67f01031d943f385ed0e0900fe01f90bd017e0b2a01fc263217a11b405f857509f615bc1ba8369057e10342688081007e2edc5e08b4917062eb425c8507047a294a01fc5350a6e02041d380bf0ade11b42ba84d104c600fc2838b4b168e2d5425c8b43047a0e2c51d408184c6177c0f485350a6e17ec85590b5219a0c0c1d2403f817e15bc236857509a242f414382630076002405384fb007e294c5758031168e2d5418b87fe807f098c27d85350a6e12e45d98bcf007e0e9c5c9823d071628f201fc2630bbe07a427f84fd0bf642ac2e18663219900c62e984fb14a63afc57587a90df63a545d78bcf062e42ca004c4fb00122db40ad8031007e42f453a84a5057a0afc1bb837506d22e8c5938ba717562e745a28b9b0ba6311201fc00916da056c01881e11756031c0408ba3007e0b241ba8b4511262d7201fc00916da056c0f08bab174a2e743648b9904ae14ac29a86d5007e2c9c0408ba30aea15bc2f28ba709a20a9c25c8a5704062a12164c00916da056c01881e117562e945ce86c90a5614d436a803f164e02045d180470aea15bc10b8215057e09745d384d1063a12e45cd8349158d078627f84fb0a6a14ac2f483770591031e0048b6d09fe13ec29a852b018e07845d585e905931b5c35441e181022e8c0188b5d0a122d142838687018e2e9427d85350a562e7436a82c8818f00c40ad8b99007e2c9c5ae8509168a02045d1803b174a17240048b6d09f614d4295837706d22eac5ce86d51736141c12b86c90df6297475f81ff018e2a3201fcba501022e8c2e4800916da00c4023815b057a488c5d5832106ea0da40f08b9d168a2e6c0868507007e132a190c00916da00c4023815b057a488c5d5808117462e9427d85350a56144c5a28b9d0daa141c164c35d0d922b3a0f0c00916da00c4023815b057a488c5d58081174613ec1ba8b450a0e049c492408180122db401884fb09423a5a018cb9d162e056c0048b6d0a6e14ac1908b450326) (ReplayFast.packedGroup 6 0x13fc27e85350a6e0db42f08b6f074e19bc1c58a268073001c004863b03da0df41c283390fca002c039829f05462dca005c4ff09fa3f02003c0bf0016001c1378039018d002e005803f000d01ce13382f3144100fe1b4803e80a7102c40e403f851a09bc01f40398cea0b2a018c039006e2d02005c00b1692001c018828d04de02fc33a821e806309bc053828d006200fe05f867506a500c627d85350a560ddc5db8bc500622ef401f85070daa2efc12b86c914ba07fc5464031806e13ec89c8e97096e124401880cd0e2e1fbc3868053163609540be808280a7124427d84a5177e095c3be4031822a128458d400780160a34053834109f614dc02980eb00620fcc1b4837717862d245c18bb7178a0b5c318815b006e17cc11e876504e63b2c37f872716362ccc84a90811776001c5b08459023e07040ea8179028a141c5de8e97094a39bc05e8a208063014c005828d014e00c45e18bb917060b5c0ad8e950ee62edc227823d064500c60758053051a029c137834109f60dc406381ff041607f40188b4b17a22e145e98037034e056c3b287690dfe1c6409b80cf163a12dc0a49139179500c602980eb03fa0d04227803116ae2e5416888068063014c07581fd089e0dc414680a704de13ec16b815b0ed23a5438c877300e608145a18b97172200dc0d3803103c2033a102c28d00a603ac0fe844f05ae029c0ad8e950ee601cc3b286ff018e082c0ff826f068208f409b82c92102043402c880716a6423413d41fd86e20a34053826f09f62e245f08be3178e08f415f827317b22c7c01884a517ad03ae029800b051a09bc05f8341040a07f40754205851a029c5e18b8316de056c11a90c483fb0a34053834103fa2dec5b88b6b05ae056c2f987650dfe42541ed8b7483fb0a3401c81fd0e92020410281f483fb0a340538e9502b62e54168827080a7002c14680a706820b0c0298b4d16922d5c5a5836902b60c0c5a0405380160b0c029828d014e0d040fe82d306420db45f78bd3063a2df2190c28d014e2f845e38b73063b056c181cedf01010b4e1b8836917c507f600582c300a607ac13784ff09fa13ec0fe82d306d22f642fd825f0bbe00c486685c317ae44e43258e8685a71a1c1c2828d081601da0fec03700a60a340538341057e0da40fe8bd116f6095c04087490ea63a543e98ef30b3e09d20fec5c702b61d943a687ef03fa0b4c5b842bf8b8e2f845e3815b244e0b4a029c28d014e09bc1a08bc31772056c3b2874d0fde2edc0408b6f06ee2f1415f8bbf0bde171c02942bf86ee2f140f585fb04be177c01890cd177a0afc74342d38bde014a161c00b0586113c5a58bb7089e2f440d38037088a113c1f9828d014e09bc05f834109f60b5c0ad87650ed21d3438c91ab1da6033c08a831f096e41c4169837122722c745e98bcb04ba011c0a442d396ea0b14596830113510b0e14680a7058617ec1698b5716a60b5c0ad8e950ee601cc5a542d3834e00dc1f9828d014e09bc1a08577080a201c3cb87950f360fbc19c82cf05ae0b543a68e950e322cf413a91ab215e166c08a81fd164a09745bd42c38aee0fcc137834105860fbc19c8807059e0b5c16a823100d22cf2161c3f3051a029c5ab82d702b63a543b9800b16920a34137857707da0ce41618421046208ac03482331d922caa161c00b16920ce4137857707da0a3405f881d240e07fc115822f16960c040328b2b16220954764400b84de15dc196800b07e60fba10fc2cb00ed081611a8b8483ef13fc27e8fb883cb1904319821e83c30b0c5c740bd841a19540f4826f0a6614d430180bd057e433205ec0a7051a056c74a877305ae2f6422a8072801b09045bb400b851a029c005800d017a2dc45a58bc7170a0ddc1688bd3105a3aec13840bd80160a340538341007202f40978b4a801b002c14680a7068200345a58b71006e04bc05ec76322b209d2006c00b169607c4005832d051a029c01b812f001a1e0c3b3815b05a62f42006c12f006e0cb414680a704de079405f8341105a0cdc3d385a70b4609d43b2800d00b202f40f081ff040a2f1c9118bd283c309bc1c380590aee08a418083f0817b07ac2bb857509fa140405e802b041601da005c32d051a029c13781e5017e0d042bb857509fa140400581e10e9202040fb8037025e0b4c41683370f4e169c2d1838707160e2413a8765001a016403a81eb0bfa06cc118822f017a0c0c015820516e90b4e0f287850f061d9c8f4827504e218ac2d282cf05a21c0c02c821f17122dac5c982bf00ed087e27f84fd03d617f411685c3040e0e0c2f08b7883ef0d0414680a7001607843a4808109fe13f45a68b4103d20ddc0fb87830ece47a413a827116aa18ac16885e5168608762fe85c283ef2d6433f8341051a029c0f0874901022d043b985350a563b14199909716860e1c5a781b30d260c0c595823304be07fc16a8ec90daa0edc53241e19d2a1ccc13a82711fa6168c1688333066e0e1c0978b2b03662d0a005c00b051a029c1a08b5717c204bc0f08b7b01021d2474a873304ea168c19b41e1851a029c27f84fd03d20ddc5f7882d0f0e1e0c3e9876723d209d41388beb0c56166c2cf82d10bca170c5ca85fb17ce014e12b86c90c11002e14680a704de0d0427d82d702b61d9474a874d0ee611540058053169a02045a0837716b200c41b28b508103)) (q (ReplayFast.packedGroup 6 0x336a1ebc021002603721e9cf2101390e161c28c768023004468043a581623bc2022c04502a909be137828907490ede2188d8687530a9c6d043a78bbe3af21d2c39106b233a41cdc29519f10e4686f8de2871b33bc67482a119b10e1664a82a118b10e068df80771f96109414383811ad60e140f485e5071a18dc8bb802505090e361c28425070235ac1438d37071a310c14b8d5f1e26444c203850a871b109422f8fe8870b109468f83851a6e0a246a44385884a347c1c08d6b1f960aec621829f1a910e062128fcb1a92015414382a1054e0a9468f8c431abe02c420382850b5a3ef21bbc27900ed0dd635a9208847708ec3068d28847708ec6ad82371a4108ee11d82451a350dce0b1854f0d590dbe3788906867b0cf43424365934e1bd44d0408f83a6023c7c782650bbe09aa1b0d1c314c50ce64428d8f1bce0a4c63c41a5850a18f40d28578866f0cdc19c8d7f0536316219cc2ad052a31aa19bcc951b620a4c70043358cba0a6c1568d7a866714d47e1431d863a0ccc70783451b250cce1ad83491b090c86638834918f50c7670c8d87069e3822184c55d0d6a1b3a181c43b10910bfe17f806109be048408242ed8b9e00ec2384105816e041216fc1ed07ca433a169c6f115290b26147811305aa119c7508324858f1a8428a42c39aca1b746b442bf83d607b4184427b9f3e003c8094271801e3d02126c6f112e1088e3788ab6843f1bc448d421d8a8629da10cc141027625f2105c0111dc9081e3788980840b2bdc0fec6f115f107de3788ada83eb2b043788abe83cf11a4014858310be19a427141e58de2277a0f0c13f13b905ee37889cc829317742ed8f2e828b16042c840eb8dea2b42067c05f0be20b6c2b340c78dea265a05ec6f5161902963798ae280eb0b147f9807680e70b1c1b08076807f104c26b40398382048c0ed403785c60c92018c4551341001e003914e801b18b4775400b87be0e92003c00700162d2a003c00b000e002401c906108162f1c01c81a708a600dc003800903da418405f840b059a02940058031050e01cc01f800d0682101403a8796801b08d4006403f868200fc5b581f50e9e1e64229840480e717f40fb8384807f08cc26c80c6807300fc1f981a700e602f401b8007001202fc06782cd0071033e0f680a5070a07dc2fe80c796d609345c840bd854600dc018800b06822cd4769871700eb1d348388b7080e7002c01b80310546001c00481ed00ea08d41a081f50e961dd40398b3480eb0a8c05f8b2d1da61c5c37f807516ee028e120817a80eb0fcc052857c80e7044416d8324807f00fc005840b178d00fe01b800b086e2dc201bc007001207b431d80a300160d045a58bcd006e2f2401f8bc705620f7c1bb906100e62edc5e98b35170a04bc1c8824102f61dfc8eb403f801600dc5e48b4b000e002427d83f30546069c222803f20c2207459a845b02221264511403f83da18ec0518bcd09fe13f40ff820d0b8617f45c2824105b219bc4cd4037800e00240f6863b0146002c5e68b4b09fe13f428082fd07ba2f1c15181a7006e07fc106820b0b8617f45c2824113360b6c59a80b70056018458e811511c6048c5b1403787ba0bf431d81ed09fe13f483089a9166a0f9416d8381170a17a410e400b800e002431d81ed0a6a14dc00581f1007e0a1c15182a720c2028c03a82fd050a0f741f2801901422d345ee8b3717b22ee40f2803704ae079c0978b89074e0b6c02f817b071622248a34075801615dc03a837706e20faa051c4ff09fa17d42ef85c280eb14d429b80070012002c01f828705460a9c03a8219075208f429584550da6028c5f18bd508ba1b1c1c78ada814741841ef86750a6a14ac369853704320ea40f18be516762d545f68bc1071e0bb4051805f006e1b1c09788ad228d01d683081f103da13fc27e85350a6e14ac05e83df00e60e9403a8b83171a2e4c36986c70712179459782df0cde2a6205ec38117120ce43f2403f8016001c004803f01030ac403b40738a6a14dc039403f8016001c004863b03da13fc27e803f0bfa170c10385e91e8a40d201fc00b000e002431d81ed09fe13f401f85c3040e08342ef8081144100fe0058007001207b41a084fd0a0217d4040803f17122d0c067844f034e00dc3cd87990e321de47698b2f016e4184105802b00c20cac08a8b14807f17d42f6800b00ee0204003800903da0d0427e8501056a07fc105827f04f200ac02c803f00c202f40638b4d16a62d54588844f0b8a0454017832b0eee1fbc37f870d0c12088c1de807c818f14ac29b8193034e2c7c4508b65022a048c46c40bd8a5614dc0c98535133624dc16c88a507ca0e9c4cf838b169205f458d403f81d6051406381a70f2e1e6c4cd86ff0e320b64111803f070e0f9405e4145966e020c5ec40eb9656020c5a940bd933e266c1c582db1665020611e8257172100fe5ea8b4f1daa2ce2005c007001218ec0f680bf007e0a1c05e8385059a002c0fb85ed0bfa099c179837d000e00241a0833907ca03ac0408b7316822dac5ba81a7071e267a075c7490e9e1d543cc80cf01d62f540638b4e81d70b6484a40cf97122d0c063c44f034e101205ec40b007d020e088903c807f001c004863b03da14d429b906100720f7c1c1803f00e71f941ee83a4807f002c039826705e60a7c43d803f165a0b6c5b5403f96d6) (ReplayFast.packedGroup 6 0x10ec0d08f5102e602e420582250dea4784571803f14bd02e67a8843b0342480c04f816b0746467404d84430a061bd48f191e100ee1ba42cc91bb15c614d435d86bd0cd2473c2b38413017209ec1b485c7066d168637a8932813f026c2d08f190b3a026c37a809f15c5168637a898a8b3b110c731857d0246077a04fc09f143d166e65c8f331bc9166621d86ea861f1104187457d9e5210ec29e83a28acf10ec0d083f08a8f010c8ee80de8a671724067409b886a026a21fc4bf098e15e221acf8d0d6a19dc687415782ae355a1e5c1db1f410f0642190d7102d079e14a835282af11546a3409b8136055c78c850302b23cc42088443036a07648d78f8d0cd61ad47908983078205047c58cd107960fd40f3894c878325bc4b1820912cd079e35a8f2113063cc420891af03323de434388150a65055e04d8f3102ae10fc22181d9086a140c0ac813d19a211546664157813647fc2818159088607640ab8945128605041d58cd082af04f466883c1076a280204dc09b02ae1a1c0da85031f1a464432f866503ce3cb41aa83f30e0e1bd44194157836a140c8c890f503ce055a258c3171e11055e0ab8fe483cf11ac0f344358dea25221c1c43f1e61055e0f78015004e07a40ab838281373e3433480290d6a110c79481d90cca197c04d86d109623cb204dc6b51e423e3433480290cca197c3748f191e52186431186930b32007400a81e910a2026c21a44b18dea21921d9c3b3075628d205cc58f01710f260d883c903fa2c321e4c6f3036208120bfc43b02fd0746258863e83630f2478a854703a243cc2ce81b08a8f3c540e881b11e323d4488985670caa19a41c081d3124a14842d041b183a243cc0d8855d143606642a389250eda2b342008f610e6a042478c8adf22f644622a3c98503a1145e007921083a307441e4c5a713d907460e889871e2a15f20e8c1b10b1e0ccc0e88f191e2a153c2ce8fcb02c6159c35641d18362163c1998a1b03a21db456641d18792166a0d8c4b70a2e06c44f690f3143606642cd877109de2c1c57e85471e323c4c8898fcb15be1abc32a8aab02ce137420c8f84836312dc28b81d113da06c44c3459b9e2a2c320d8c77109de2c1c57e8e630362286a0e8c1d1096e145c2a9c4ef15f9074627384b70a2e2c1c25b8517130e154c50d81d1124a108c78a8f191e26444c5868adf0a7a19540c183a30e5a03a45ff4553836a166a0d8c1630aa63c4c88986af0caa3f2c55584dd0361175660281448ba704546a245cb876a48522ddc42f03ad145e28b85a70dea27722d3cf150de227ba28bc5170b4e16ea2e3c64723ed16ee2dd81fc844b102c0ff90ff04ce062411245bb8dea47fc50945a78a2e169c8c881fc8b4f07f478c8f311f1a104432a86690dea066456b8a9f15e23dbc0798fea8b4b0c5c3a245a389c600a228bc5171e3243cc78a91131f961954334859d0ace0e040e98925106216863788b088acf1bc42b38ae08b3b1bc450e45238c9609f416545179e32157428b852303b247fc0fe45238a2e148c46385170b3713c40eb45999e5a0cf42e145238a4607442c8c42303423ca48898fcb0a7a19a41d191c320960c0c1f884092375148e78a91130cd615f43788acf15c227bc50e8523155915f637889888aef46ec8e745179cc6145a2b7c0c30351145e28b856f0aee07f637a81fc8aef3cc420886f513ba0dcc509456788322ab228bc517078a15bc2a786f513ba2b5c5098567157915be37a897c8acf066453f455d960215745758f150de22c0a199c1a108763ca419986ea8abb1bd458045498176438a29bc2351b8d14ce37a896e843301348db41e18432078449e43cb87660efc1e58966866b33d470c83511c110a4e19a8df30cba0a4c6d045298a5214cc14e829f192514ce8238e248a5336bc6c982a318b9142e2858509054221e2285c34506923662284cc531b0a0a9c6cb426f84de33f2283d02f205909be1c8834704dd1416429831d068a0d2420645018252347227ec00f0032039227bc05d0be2401a26fc12508c5135e6ff82e3196911ee01a847a89a33b3c194429189a2135c148829d1a5d135e68b828b1a29134668e8d350512351a265c12908c50a6614c80768987130c2658c73054a321a265c2af0546385a261ce1119060a9c71d44a98c2a170a1aac015004e055c883434b8e7a02121a1c34b068633d21a5c34b06870d0c1aa83471c150d0e67b834319e50a6614c84a909860a3444844c3895237f41518c6c89530a94153828f18d104b67f4812d22351296010801301c909be1c6826f0807100c66d44a185b636da202c84f00ed04b6023812c872310141c8401b8036003c0ae44879c1236541508e2e87230e446c3448580aa121c2428d4e893319ec27990f6890f015469e44858512348a14ac8850529120602390bd1fda1b4223fc28d19e633ec1a48cf488e70a9c6f0445f88be33b46fa83511bd5117e22f8cf1068e37ba22fc35d069233aa22dc349089f37a463782a71c091116222828d053633e2222cc2d051e30ca21bd11b067110c62978f2e8673223c445429586720a5415691fc852b314414a8c62880b4384202440d98ba0a346c144059af60a3c6d04403871a0a3c67143ef8542415489089f887db0a8463f8345190d0fae2fb862887b30f641f58cf5069a38221f5c359068a33ca1eccd8720ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c3ba85631b9e34ac13cc2fb023a02c40e08edc80df01bc132861d0c46189430a828708ee01cc05885a50bea09e42e545f59b12369c6d68d9b195e044c01a803700b61ddc386807d02fa338468e804b0252037a2e5c2870b9a172c2f3c10d0252329c2f38d468bd7044c2f345cd8066393471b8e1d1982174422a85cc8b97172c14080728bcf07e43a587750bae00cc01b8eab0bc7115471e45cb80e602c42e5845d083e3be411845cd82263aaa2e5c1ed0b4f13d48f191cc8b4b01cc17b8f191dd9154e03085528b47019413085a282631eb4098415b893e3a62001c15b0006395a065c0350b92032c80290888b47010c093908c8b3b0474810455d826e45bc1f44037822600da176c03b054e12e41768e8d01a1154e09080988a8b178c7be453595b22a8410d8a4a8a3326e447580f113b5145628a8a9d01da03cc491451591ee284407889fc88070e6c47780f311cd0e6e07680ef13790e364e18939077a26da144c403071a0a241cd450d853e34721d4c0431f010d9e14f83a8841f40cc1b3820e89bb16bc91544d5868a31c2258c03f0186032449044a98972392a247d1b1188111b6708829f1b3511ae10180b888af154426e444181da03bc36044339822043c65c441788da398220ac63100ba17cc17484138eb208821fdc37d015a3f7c13243e98be624ba11cc239126107461a381d0874b0adc1d242ed89720bb21bec1190bd50ae615c841686e30dc488e42cd83622772163c6650cbe19a401485c2858b10cc4a8428387d20a0a112c0b714d9084616d91f283a3090c65040f5857a0842055c0ab01e906be2c58650817f2fd443e811314d502f63a390ee807f1bcc01f408d888219b201fcf19007d022e330828103a100fe1fd86f5011602f4046803f15a22b8c4998a1f082a06643a28f5106362aba05ec08d0dea022c01f8ad115c624cc1d58f51155e104c18d843b1c25023637a82cd01162b8c8ce8a1f1cca1d0c7a887c1155e13b4585808d09e22c12046c0f321de13cc57f403f8dea0b3401f81510116023446a88d3143e396c1fd81990b162b8c732873f02121cdc3d081af017e3d445578f5314be02f4547840b03fe0df405c82c507ca45da05ec58b11a623540a8855b0ca203244998b05044a163428c86e7058e1a64793403f811600fc05e408d8dea0b34045803f161a2354469855b02a210ec8ce89331ea216648bb8aaf011a195433486a1161614647aa8b04859b1bd41664395a40609ac30e84a8859b3c64045898b15c60ed42ce8a1f1cca04243d0841507f6115c1ca85cb062e2a3c52f808b0b3a287c4c583fb1cca105439f87370332022c46988d50b16220c0d78ad1017e07fc20582cd0c9e1924234cf49226d0e560458f51155d0cb60ef8e628613398c091857c832f11a423585a2831f1ad41ca86950a89054e0cb85c281d71044798408b9e32054c8ff803f031e022a04fc6b51f1a1354184408b8dea0cb40cc808b07f646647c68f3101d619ac3348411091e12c404f87450e3a03b454b44b1923e24442d28904865b022c1fd86f51436219c8cc8f8d1e621044196408b8962143437a8515114e022a28ac1991cca1cfc39b85150117156435a8f8d1e0e022c26a45159066201444d450d89621bd42ac886510ce299a26ac3950b9912c61fd84d50765063e8ff844302a6076c01f84b1031e1bd446888cf102d12c61fd84b11dfe135649286f515be261c0b38e65076a1fb43a0855d0e623d1c2a944b187661bd434f886510ce1ad41ca916087671bd450d418f8ac21a7c0a889091216063c7cc83b2874718fc257857113ee14521cac5590d3646520bbc69f0745054e8ff81531e323bfc0bb83950dea06647c6866b23323cc4208866907f603ac2588a3f152e1e9456e44b1a3323e3433486551cca1d0c08487c10f4213c42588f5314b2295426a84f3149d12c633586550d822a9c26a84f31549123e0758ab5146a2a4c2588ac8872b05dc8cc8eff1e6210447c6858307f61bd4196c66b0ab2282c4fa886513fe03ac7a9821b0f421e341ca832d0c0e3d620bbcf8d0cca19a42c186b50ab213ec78386950d363c9c00e802702ee14fc790848e87473d3c1d14153a3fe00fc28686f507f6286c56681991f1a3cc4335866908222aac583888302a6261c08491990f42296c1df920e8a1b47fc01f8f1923221bd450d88d1119e2b7c5558e6507f604243d08f8d1ea6197c3328a5b07f33cb47bc43f5a38639a21d1c69f07450ece82686d4874724240a8890b1dde4134368439989f620942c687ca86cf39e440d41a988f2146a0b8c4551c69002e1ee800a81d70ecc51f83bf1569027e18f831b1459026e25f80e2807f3c6401f809b07461bd404f81710136110c01f8f6723c20c6c07583f50282140c353858715c60eac209869108ae1e8c39b87890c2205fc21d81a906ce0e6428690531bba030c062821b0a49027e78c803f0136027c1d1c527033203ac7c5821d15c5027e8ce809e807f027c72d803e82e3026c2d0403f8dea05c4205809b15c600fc50f8e6502121e842c3850307f63c147a88135155e3d4c52f81ff017243c2112c52f0a7a482a0b8c0770dea026c01f858715c6287c0cc8e650e7e1cdc8b383f9160a13c449940b98b5618748de408d91a6235455783170636297c49981cd011a05c201fc3fb013e026c22185031ed2) (q (ReplayFast.packedGroup 6 0x26404e856102d9008633d802100b63ddc02d8129023a05a4038834d0a4a0c2c4cd434d89e6016c2ef85fb045b3e34314407182d2097c185846302ae26e2010c05b009a454c01080e301be0a1c056830b02d2239c33d8525133618944dd822d061a0c8c08980710eee331c65886ff069914962928555981614de11e8c148a4b08fc272c2551b8d10f637986f514bd0c366068c2118160b4419187770ee61bfc74a8e90845b115460a8e3d1b8e10546f84227826e0b74753402180b6013418680e301be00640108025015a096411985fb216e08b421e822689af044c60144bd8de6168224ac92908df1bc449344279c9a33042338df884b3096460e82551c71096612c825718290c3602d804d22a6037c00c80ad02d211bc4cd867b061a42dc2138031049511be02d825f0cf510766068c1f08ce2fda125cc15197638ec1648df082d3135c16b82d5198d01be6fd8c1d1ca20b24661405b80b601bc6c4824b02d236f411b8e108497092c03784950b7105a61258065083a16e4021806f1762016c1198073016207b404a80990abe1394014802b02d23bdc8a090ab05ee0bd46a38e691fae076a20ec24b00de16e424a85b9083a092e0378d8900b630441278e1080df016c2dc806f049611bc6b884ad847a366a237c2490a6d092e2d1867a80df016c0378c0704aa366a037c05b0496092460a405b80b601bc608846f050e16e42b58072892b04946a3446f8b72016c0378c1100863884711862d1b1201cc058812701be10ae2e884b7098a19142158e1c883b010c30143258ac6373a037c05b0b7201bc25b84c5083a39546d683251842393c2e8807703f214943a984910ffa1f4c82e808d198e051c72986090d9638f2046c5b900e619ec273808c883b16e402d8073083a0a1c237856b180d11be14385b900e60a842b58c1e883b16e403784c7097e131425b80730c7e01bc02d82788003200c3fa87f90eaa1d340fc84bd1ba200041a6c2dd210109e625b85b9098a09e403b80730cf6139c27785a3011a0b8c20d841d0be6200c0e187f503f21d548438cc0811b00a406c80b103da01844208103020a18740464279983e306c215880280df016c03985b9016201bc6108043024e037a0a3c4770b46393c6eb81f905b61d2c3ba85e3064501be02d85b900de04a40938c0280df016c03985b90162125414380df005a012c021804f180e307c5fd8c1b10ae18b42e887490e9e1d4c3a587d10e521ff43e987751006158c60c806f18160f94609834d025e051c2379089183a0e4c13c8c02892b01dc88b80430927301c1508c1e85c70b741718cb088e317bc36584551da110766628e4d210e3b6c0fc441b9ba232c40fc82e30e961dd419184551b8d0e4e23b85a318362fdc0fc82e30e961dd419184551829070e31687490fa2195a037c5f305ba195a02dc0730b7201bc25f84c700b62ec487186ea827f174483581c280b701bc2dc84c7097e131425b805b027e01dc1c98325083636a46d380cb195d106e15085e71ca2032c726413f8b72131c25f84c5096e0a1c31e8e531b5a393c24b852480b701bc2dc84c7097e131425b85a500ee0c941c9805b1b5632bc316811305c604fc6b885f30eb204da09fccaf05c613c420d405b80ee16e426284b700660a842f38e4d00b6044c2eb841d1baa04dc84e87570eba0d043d5870f08ea01f42818179027e0564685441d8b7201dc150860d05c6044c20dc07700e6239c17a903b08ba1134475439380ee0c9403985b9016204741c98b731b5618543168d710c2e1554269827a872701dc19280730b7202c401982a117ba2f7c5ed8e4d0bae18546ea81370aaa1d5c26987ab08e2124c24a827b026e1d6c3ce82dd01d201dc17d8617207612b42268ecd0f7e107420d816707261bf230ac631034215e22d2c06f0b72131c25f84c5096e01cc143863d1caa36b472781c30e961dd430a8dd70b4a17ae2f58cc68c2b2f8430a90e31c9118f614380730c7a18fe5b98dab1b4e18b42e786450ffa1dec2b190e31b4918f614380730066215c3a9874b0ffa1dd42b1880317ba438c72340cb892e032a318c2f722ad01be33d806f0b71140623b80370a010c9672a82a11b5901be03783250a02182a30bc5f3059e1d6484c46118be6196484c45018c2201dc15085008aab01dc30b8e55026e0b743af879f0aa9185e1508dad0abb18b42ae432580ba11dc0398287006e3624711803310ae1d243aa9087210232e41778e1b04f2351a01bc2870c62185c01b8cc71b5a0b6c19280331d5e215a01bc1370eae1d543a58773038600dc65746319caa36ac09b80331db6215a30bc6171b5a18b42f9813705ba1d6230bc28700e600cc42b87490e961d543ba81370c2a392413c8d668c2b113416c83228897112c6b8414382fa050a037c06f0c2a140628080e28c2b01bc305807705421846071860d82523592305ca6f1a8d179e65c82a11989112e6de82a11ba901be143806f0bee112c2e6cdbd1ae237546eb8cb103863abc01b444b850e11dc03980b103da179c17a844b0be90c9608983248897182c2e685eb0c0e176c22e8e111c36112c438866c8c17330465c8cc7197e07e475785628bcf179c6c48dad195e0b8c4cd45e7850e179a303ce210dba38922f3c5fb045a11dc2e685e7001e180e81180728bef0a1c03991ed1b7a35c46ea8dd70386) (ReplayFast.packedGroup 6 0x1ca036c0210cd601b40ea85a700420b7c1cf847583d2160c33286690cbe1b4453084d7031e14ac14c839b1e610e7e0f485830cd21ad430c8f0d22ee13fc1cf831b07350e7e0f485830cca3c3432f829909ae43d410c439b89e2163c2a4431b8d2a3bf216fc1d50b060084036810d0b4e01cc2dc90451e623c64143880f0d260b7c094811d0ab90b7e33480bb1e620f9c0f686650cbe186478682df1e861a542c7406d804219ac2d38f1503aa169c010866509da00a432f862309e613c403681e907f23cc474c839b04663de40c785e92342163c2a48299025204740938157087a4374037849713ad01b635a80730b7202ec09481271e6209a41cf8b6521c601b42ac858e83ab075478a85a683ab0754010866b0736169418d831711c507562d381d5059b117423191990b7507560ea81e90b4e008432f86690cca00a41fc82cc873726e437a89c0859b46640ef8f7902ae1a1c0c789df127a271c2c982cc83ab169c311802100e6075417c826683ab00842d386b5233219a48ff847503aa329c1cd851906361bd447844a183d2131410184a08b4f44340b841498b1a05222d2c9b913420c6447545a18cee00820b8c17108271bcc209457584d6117423181c1227515766b18d2b207a329a2aacad9157e3c5c57b45539c96330481e8dd08a73322c0888cc08a4b145465344d783d23cb47d142df8cd200a4332865f1e920b7c8bb44bd8d9639f224ac4bd0929131678c87e4894319a4014865f058e3d2427f872e88eb3ca408342d585aa32d41688cb085ab0b54250443d97ee0b54606441f97ba0a3c00443e984ce17f48de43cd89ae329a1d4c3a904d90e3612d8245182236f4139c047219505b625c815b1c39050e2f9838c80433e34010405b804a160c06f4021828613c427784e700b619ec2ef80211c42388c3168e1102da118c22e82730c5217b42fd8dbd071a0a6444a8cb905e2108c216839b931a0e6c473438d896e18b486384c5050e0acc70e8de50b9e0ba432287f50ffa3a548e88ee7048632e44208c1084e708cc131825f182236f402e842d085e0b8c083838c82db0084708805b0cf63884711862d079a177c0f4823304c6097c6088dbd00ba0fa20a1c41f0042016c33d815b1c3a09cc7108e11028631d425c89a313ce0eec7ee89d08287107c23180211c22016c33d815b1c3a09cc2ef8e2303d2013410c8f77218e04a40b680df068237941438c11015a00d465c8ee70eca1c9c303837b06e233dc0a18e0a883f09cc0108e11079b05c421e83cd08271bd44f8427380b619ec2ef80211c42388c31682330c4a098c12f8e111d3230446de8e1d0be6173c139846307d631d425c89e70d8e0c7c71243eb82520282139c02100b619ec312825f1b7a098c60882331c460fac71040a1809a3ddc07180df1bca0a1c050827287d73a6470e83eb18ea12e44f389d90dee27921f5cf77082a37921f4c17123c645dc0ab82e300720e361788cb8863f00d423281e306e2382c1c590930eae1eac3e784750cfa140c351430f887a292c21e86f114990bb633d85df03c90b8e2f9841280433e3402d867b0bbe008427884ef09ce0b8c22e830f0c5217ec176430f84be0bb67e5842f020e09544e086f113850b8e01084f10a720b8c0b8831f08790b8e01084f10a72139c014805b0cf6177c0f4825f22ee05c40ab831b0072076c18791e08597244c37889108043008433d407f805e01fa04acc9105ba317a031c063012a061c231416d894e154c0cb8099013a118c0338063031a13d48e284e30aea05b479b83ea8043016c01082630bbe3e3425381e594f21b9a010d113004100c61408f36800f001c5944021806213cc0108f8d00b6177c31485fb02e2149421e40d19916393c60d8e4d19820a9c11f8ea48043189402d825f006204340108e9901a2079422e84630c46074c09186bf085a0e3412ac2e31bae0b6c66341e58c460084018810d00b6097c74c81e501a3034460a41e588aa05c2068cc83098638f48748dc7005e04dc8a880d082e307944f0403182e2127c018400d8aba2fcc60f8c210a8e306c605862d0b9e0fa4400800c82e3016c74c803180420a64165803108ba118c0b8825505ea107c86041718abe47b40b8425591c6155412a85a482e3157c44a82fb09a615742928bf3183e308460d8c0b09720b74515403185da188402d8e990596008414c81711d32157c8f680310b4105c60b88bf3183e305460d8455097224820b8c5e308aa05c487485a505ea240c18b890e85db0b2c02d802105da0a6229cc8f311d61bdc47842ed8bbe07a429c80290b4e124424f82ed0abe47b42d08115188222548bb42ed85da115447542ed990638ec1768e368bc72404490825521d1169e2ef8e990c5217ec2d080310b4a095422a89008b4b371c874823f120500c608a8c5f190608fc01845398bbe134c2748e990c5217ec2d0855d11c6095429c45a197e6307c6058c15183608f422a84b914890b2e31182ca8ac72fcc60f84b918350b2e88682ca8abb04546488c8f0aba317a2afc44d17e604445fb42cb8042016c14c862504be177c0f482ca8a73320c60a90e9022a23b2165c5a709ea478c8bb86e70a72471401c82fb02ae01e44dc429985960a622a3d20d17e51136089811518490d3608a8c2082e311340b840218cf60084093802100b6098c253854680e3))) (q (ReplayFast.packedGroup 6 0x1b6710806d0be2387a04bc08d04ae013433d81d50002038c06e8f9f09de006401280b1027e09e404b81130cc6199c11c83f9090109e6135800084af099c00041f9804200fc335857d0a4902360ea80010c3a188c046804d03f20acc11e80ad01be478c33b82458dce12bc7a4423d800201340fc82b30c46079211cc66b23c1086618591e083f7304460f8c0d05a20c8c3bb87730eea1bfc74a87d5083a42cc056800501be088425b905c83f3188c1fd80dd0162079609f914923c102360008625004200fc119807301620744021900301ba0a1c33b808d02be331471082111ca9057e000862323c6075414380730c4a1874119808d0dce3d24315827d23c20954215815e83a3099400041c38cee11dc6108c1b05ba17cc0e181f8832b01cc05886230c3a075407180dd002e12548bb84e7032a0bec13d4195831615dc0ed418b879a351a0a1c4931821044e8cc91e080e3243401f88e68003044c33d807100021ad41e9812708ea16e2089c677022504fe16a82e682273e34038410f9c4236f470f8e11197237942e2818a809f2ec4256400180023c54038401f85aa34d40278df68003007c0008655004200fc5258669148e043c48084f309e2290c1b18a44821f007c010803f000201c43348a471496195429091ff13e5036e69a80391bed02ae6a38cb90072386a050ce211822387c70e80358b8a125c01a84f680e3007c886830e809f407c3c5402d9d4e091a000c67b0cee3e3400f802d181600046de80a11b7a375400f8dc70dba37641b8837b1b8a339c1a3817d00e20dec67383711b8a04bc08981151962317c056882b009a374406f85cf096e13bc8ed85030b6d00066eb8dd51b7a16e42258d7108ee01dc2e68001096e17da016c6771f1a00b402786770143007c187846302460954055402d8cee0284027802d0bbe007c06d8299061e1174231810f112a13a40f2410f889a095421688fc81b7013c016801f009a431c159830f08ba118c06d80ad01be139c7e3878a81b70b541858a2e8143013c016801f004200fc60a867718420b742f980a10532151c842838f071630641f28c128143431c14382b30619013e0278c11005a19dc05040ab9f8e28ba050ce21003e008401f84f109da028463a816d14aa1bc452b40a19c4617cc08690c704320fac08e8f7721ce32e46f2830b225a02aa027cc11005a007c33b804e80e30dbc482404f9c2201747108e230c5a00cc70d830f08c6013c14c8c7500e2139c44a8cb905e20b8a038ce2102da240c0878cb9112a13a4176404f814213bc0a1404b8b7213c428040379c42174471184f1023a039465c828711ca421a019c62d05de0b8a016c5b9003e00b4265830e805b00b460f801f006616e403980b1061e117433b803701be013c06e402d803e16e41878463025200cc187846308ba008401f804b005a19dc01bc5b900e602c401b80e323e213bc87b402d805a301c24985d11cae1d2c3ba8323059e0b6c0ca8bf6809700cc18785b900e602c406f80dd009619dc027c287096e118c22e80730b7211dc25f84c709ce18f444a8dad0bd6393a025c5b900e602c406e828701be00cc33b8c0704f2308201bc5b9009e036c01b403380e616e46088e11061e11742318e211b12174401981290ba202c406f80dd096e0a1c09f859f047200c61c58030806700cc0258cf706b207ec3a481d100630f94705401f803e00c4038812b1a5501c60188dbd09ca302a018c243003e00c411e812b1aad019e0958462806304ac6a3401f846e007c0188c0b008e2e246de8dd51b8e095c6e980670c4201c4366824480cf08dc00f80311816371c6de825700ce374a122c6dd1bb1019e2ef80471712129c04e809914f234ac03381868063007c2728dbc803f08dc0ea8537048616ec00f8241047a38e402385e314e9007e14c824303aa09145d880470bbe42f4310809900e2007c01845bb8a6e08dc12181d50b76090411e8e39008e08642f1c621013a02642b0801f14e116ee1228bb1008e188435a80708a6f08dc1218537048208f471c80470bbe129c04e809914f2019c5e381871aad14de12182451762011c2ef84a7013a026453c8067095b061c6a34243848608fc29b42439822090c7084237846e36f46b882491b8d08de11b84ad1b1108de11b82351c2101fe02e807e8b4f317c641824317e5169625c88688b431bc457745499b6e37c41218c0c87a7343c1e9452d954200fc4e045199e3240d227fcf190455094e8f7830e83171b2c0c542518d2e0b1a127c24f1b52301c12d8d9a849f094c12782511839094e71c8253182908a611582290b56003c10944e39922317c1748c68871b3c8c29684e309e90e0e114822b00324322035d14f223e1bb4297806a86cb210427491c886871bc4455406d809a3ddc07180df1bca0a1c056862f1d9632e2010c5a71e2a008433585a106ca0e0c0368e1f0b4e0084332865f03aa19a401486b51c221b446878475031e3cb41bd8683071a0d0c4ce438386ca01b42d380210cca197c0ea8669005246641fc84d7070646647088f79031e1a0c0ac8343138a24ec1da89c686cb01b42d380210b42387c8ff8f1909ae46648588dbd20820d9226bc1d91a8d10ce2198c74848b387c1228e10873f19a4014865f1e923c4a16fc5b9024e09a2125c06f0d96092a0c3c18d030e14fa0eac1e903da) (q (ReplayFast.packedGroup 6 0x84000823300da118c22e82fd0062033c02f80c300ee080c1cf405f8596199421786e505b612740eb8b37030d00c614c82331c42384470f8cb90be21b2c2e2805f0c121fac3aa80311ee101b6006827880bb0bfc1354059801a007c000826b08ba118c21181d70126410a019c55f0865003600f802508ba118c14c8033112a139c0128299006602dc00f85b90002118c22e81c105f6040402c889509a6218c07486250822098c0108e9900f2003402e82dd0cee008401f80010466025472a8e4f097201b2006c677001901764878913122223d42c4854d00b901e631285b91d32098c0f182331c42304463a8e1d02da00bc23285cf0cee388c2f9862d00da030406180770c8a2a243fa87550df216a4849867d065e0e1c19f8e0a80db24b449588f90a9a160402ec34b0b2d00ce000801f004a16e422e85df04c60754019855f085a0b2c1cf8254806707542dc85df04c608cc7108c11197201741cf8e2305e218b4171402d8c46099a012c01f004a137c01280010066099c01682b30ad500b600f8001004a008401f80330cf6099c22e8233005a01b414380d501460c1c2ba406d898e010c03b837d1fbe043c057841f12bd00ce021801f004200fc000823304c601cc231845d0162089480180dd050e19dc23b803304aa108c19181d70eee06243a68d0910ae32bc1088dac806738846c48e230c5a10aa012c00104d600cc27881d1004a012605882b31fbd009600081d1009a00cc25b8021007e08cc012828703f611dc1438021007e000411986770092089c72a8e4f1bfe173c168862f06463ad432240499c4238746f28e230b9e18bc174909910ba1912012c00103aa3f7c01286770c3a0912019c021007e0004119803304d23ddc024810d09e6047474c813f01420ca403787770ee61bfc74a8247083901267bb804d01c6037c14380ad00d900ce00f8463025200ca01ac54b0d5900ce00081d1009a189406f80ad0cee13d480884b2805b038c7bb9025050e028a00fc021000208cc00f82990b7200b408684f300661b0c311867b09e23a6401a812b0242351c06780491ca233142998e4c80930a9c2ae4035821a00fc05080350092048c830828706561ddc3f78e8b0e1a01e403f8e730106392c2f885c50c11020e8cd8d6280f3307460d85f10b921822019c02d021a007c2dc8021007e0004119803304c613c4095812120ce021c067855d007e130c15380c901ae3942019c001006609aa024c035007e01242a9832b00761ddc3ba870d0e2a01e403f84971ca246a46614079983a020c5fb40498a8e0a9c0648e51198a393416d8048806b32346478bf3006a322a019c02d09e2007c000861d005a0a640ea86770b0600cc091807923c20bec8bb40ab854e034c72a875505ba3db204ac0951d8202aa019c001003e00b427985b91d3219dc019810d004200fc11980d104aa0ca43bb86ff015621a42b184b90189034e0558547054e031609b8e5481572fcc09b8c908067008401f8e2118ea169470e402d803e16e414c81d500420004119802d0cf618ec01982ff01563de434385e9018a139c0148f370dae3e542ac81df1a8e033c0698111194d034e01f892711ba249409e857a818b16e411980ab1ef217a433d829905fe18ec010803f03aa419c06980cf01ca3cdc41180c511690396790904281a7008401f8e2118ea387425c88b51e6e351c7ca81de815719ec14c82ff0caa008401f80ab09de139c0698495019e04446618cbb0d962bec57485d515e9033e6468c8f184a1f842e280ce81a738847088e1f19721714365805f1252311c0788af4815716e4010803f20ce021c055853901a604440628cc31976035e3658aee81a7323461287e10a6502ae490892921d21b2c72884a91919021e7108e111c3e31d425e8e1c806709e4016c01f0b720754000861d0c46098c01686770066139c014849522ee1b9c2088f490a464784043809505ba0d32043c0871c4500ce00f80010c4618942dc82630cee08cc74c84f509a600cc0068494806738846088e2300ba18b43088033010f0bc4055402d8002007c2dc82630c4a188c30e81d5004208cc03b8677005a139c01484950dce030c7a48c7517e632443158095006f0174171402d896213d463a8c8f17e6324426980950c5a184200fc021007e0004119801f021a13cc043828701b200dc1598e9901a61674093813f014201bc016903d17ed034e000801f010e00dc15986230cee023608e804b827e086201bc01f00020b7c00f80870002035c0698287024e08cc33b80370096307c0e18c06806f362401b8c10810f007c043812704f1021e043801f011a025e2788f76811b021c026801f011a13c4072408d8002188c05681e4810f007c00082df003e01cc2c180b103aa000427884a5011a021c03b82330286012c305408d8cd6411200fc021007e07540008233011a095c0268097050e0acc00f80a3203e02b40309025029a040e014802b0206131c25f819d0af1028e09f810f06461ddc3b986ff1d2a028c3fb8cc5198642cc2f880050441028e6fd80a31969007e0268021007e07ec03680ad1056037c25b811302620b3c16c82d1003d04c602e83230eee1dd437f87d5048e088482e8e50822738846f28e1f1c3a1714317813080db01340fd813f005a388465c8de51c3e01b42e287f70c5e3a22016c02d00dd) (ReplayFast.packedGroup 6 0x1f4050807704660434278867909e609b474c85e50e02016c01e8079012a025c365845509a217243078609092e17bc6104095812a322a050c0010c92193c03e8583006e07ac8e540979c7a320c8328df0812b393c8328df881234444048406d80da212a049c119239102364bf83bd15b1020e57d803f13e100de01b807d8cea000203ccdfb051a3232036c03f117500de8898037000201b42f2805e80db00dc000806d016e017c327804a80db01b4000803703da18dc0cb82670bb2472a02fc05f1f1a478a02fc63703da472a025cf51030900de7c69113000201e42f281e9010608cc02580930b06023409084f1010e025403e80770ca6017c146862b1b6e37fc01b8c0c812b324462f8c69082a2fca046c08d012501f603e8dbc8127012c00080790bca07a404991e3092a45dc04a807702e200e454340958bca07a40434093809a0b040568f108107000403c85e523c607a404180878c92472a041c07900020c3c25a85e500ee084c023808680bf017c271828d0105021e12185490b4e0a346de40839b6e0b746ff407980f2099c03fc679000101f66f28e23082a304203cd11300d901ce2f091f480df30f4620406d846e019e7c6830e80bf36f46f282e91c4500c608d803080070b5c19187770ee61d3474a800280bb1a0488440598a32444a020c48f1a8d00f60b4859a8077189c1d4403180d20704898402f8bfe458a010c2591c3e384412d8c108003443400081eb005e01643348029007613cc2788021098a02ec01884a1040614ac8bb83e521c645e4287839a8063010401d80590b72049c1364021808200ec27884f3021a00bc33480290cbe016411980010bfa008401f81eb00e60a6412e804d1d32211c02d806f049600f41fc8f791fda0a1c018832b0eee1dcc3f78e950c1e125c213403d847200f486e405b80b6304201ec06f049600f421e405b9972384470e8e1f0d9611ea01dc03b005d0166000802f0bfa19ac27f40418cee00ba01dc001003e15f433481db03f100be000867b005e0a642dc825f0bbe00ea017c0010cf617ec0f584770b4600bc05880410b0613cc278811d1eee40dc02c82330c3a45dc8a582f5136613f4143805b0b9617d202dc5a31822301c1c98c2080b3010433d8001005e00ec2ed81290585010601780010cf6168c024804100b20bdc78c913e80b3000433d8041005e01242d181950c3a07ac0cb86e705023d22020c02f000219ec2d191ed206e12540c581db1ece3d8c860403ba3da065c0f5917722960bd4860402f800219ec2fd807304be177c01784f3045900c6608843d18220c9c20e402f8cf60004039825f009a177c017802909ce016a017c1eb048a452c28b90b6803f3c640d9400d808e0194139816f013100160078f3a800300041198021007e00346ea8dbd000a1b0c017801f1ba609ac133803b0532317c11282a7196200c4852403b9ba61714133826b08ba118c6e38dbd04660102017c0050d8600346ea8dbd004200fc0008233005e0a642dc8c5f054e007c6e98031214a0cac6588115181634ac17f8039064a375a018c5c5006100be0178043003e00346ea8b89004200fc0ea80010466049c12b804900b2407c056806102064092017c279003f00143118000800b00346ea8dbd004200fc0008233003e00ec14c85b918be0a9c0028dd30b8a00bc6e382250d9632c485280318eee1dd43f787d50c1e1824248803120b900be0068001007609ac002cdd51b7a317c15385b9170e2e2c010803f0466098c6058dc7022a0cac3bb87750e1a1c5400284b90062127c6e84005805e0334002819b0152162c36d807d0ada05f439d81ac808304940248db700b20a3c0568575059e0c1c2388dd68077007c0068dd5004200fc00082330076010433d812704ce012422e8059203e0c1c8e440599b7a36dc1478cb1027e1d842334041801a36f4000823304c601cc6b8844b044a32c423b86770836051a01dc00104d60034605801f000209942318129000201340068dd51b7a008401f8233009236dc14782c9196202b406f84b708ee19dc6e88dd70b9e42b416b8eb6803f00346de8dd5004200fc000801f00760a642dc8c5f04c6374c33d8dc705fe1b2c6588111125213cc278803115dd00ee00f800d1baa36f4010803f000201046e9812704ae00ec6e38db70d960a3c03b81ff1a562b040ef918719ce0d741a38dd906e23712020c01f008600346ea8dbd004200fc000823304c618743128d710896174403b8059021a036475584830082374202cc00d0002007c131844b00ee01cc05880431baa037c33b815e803f000400f826a80773ddc2788048803f00346058dd51b7a008401f8001003e16e462f81150c4a00c443484f1092900c625b84b91d32374200fc0010c3a003460581d504ca013400f80ad0cee047402480df004b139c0148244803f00346ea8dbd000208cc658823d0592025c6db400d803e0034231812b00024394006801f00ce0004135801f004a16e40008463001a008401f823302460434278867702b600c404a825501a202ac19487750e2a00ec5fb8227198d00ee01d8211234e12e472a40318bbe078c7108c111c2231d465c8e1d1c4605b42e784650be6421c3168757063e1eac3e78e250d121fca006c01f00020b3400680250532000433d805d001a01642738025053219ec2dc801f03aa)))) (q (q (ReplayFast.packedGroup 6 0x2754189804113d1014e20589b080971a7430f4041876a3c2200ec6f50005005e001800d807e104a001c407000601040068afb117622f440b400d8006005c1e0800c802f000c006856123321ad478f81771e420de400e80170796160c40b88a310b6464444688450096082200bc015002e205a00ec6b51e4246642b0816b119606440c98817039a007400a80988097150c84d404783de07b42b34003880e3c64025800d00a6011c50a8ad912fe292c1dc83f313be000c77f8af680a700340298973127a3bfc4be854323fe251c7a8820912c9014e00686b5009615fc77f8f2100a6273c4d0807b13ad014e8ff857f0d6a0fcc02f86e90822014c56b87111411014e02983b902ca3ce202fc9f314921ef4374405380f62b92015ce75005603dc0ef819e8097101c025404f88b21212025c00d0d6a188c7bc86970d3a1fc416386e6808f47fc00640418d86101c01c86c3080e00360068052807300fc0b8400d801a101c0b8400d850e101c01f858b001a00e457d8041142e4674494817f018603a47a8859915461954334831515ea045c32d871f0a3e3b82020c03f080e003472d803915b606641f98f51154645ec39f873722b606bc57784f1125100e63788407008200348ce8e5b007e249c0618ad9117a068421d920302fe0a1c7a891770dd646ec55081730caa19a42b3831515e609ec1b6836b06d23d5457680390c9a2bdc19b82930d160e3c63040418de2101c0068e5b007e2b6450a8047001a101c01f8f511542066472d8ad907e60102023c03f142a066449381af0e6a042440f8f51154100f60a88038801b101c01f803d118226040238f190096285c21d81a102ea05cc2038287034210ec01f8e631e5215f42cc91bb0d76047c08d865f0ace0e541b4830f001a214a025c03f007a101c78c8adb007e2bec4c0854f1ea208245514047807e2bec4c0892903be3c6456d8165008e398c50b4047807e06640d787350e6e04243ec8fb5028a2bd42748ae8807b1bc42038287007e22ec01e8047142a0b140468a15050e3eb42be91bb0236159c1b48852808f00fc1f981991e323d4456c8aa1008345ec39f873722b613c4576403d807e25fc0ef89271f5a00fc0cc81af0e6a1ce408487311e7e1ee4892841108822bcc274911f15ce060c56c403b8aae06a201cc58d0a3900de39180030e0e1c447fe8419075e2a52019c0211e2e24d2018c4890aa216540b386b10ad218e2017c43710a500861d98a12803f283401f89928033399c4bb400d82f20f441dc8ada800f30042e98c3e8007058c0cc8587027a3c0c5124001806e00640008003004200bc003800d02420d9400f8074801b3ac485784d9229e048400640079d6242bc0348463023e3e1c01e85ff0c0212d40238273091a442c031818d009e001c245402f806e00640018301229a00bc7e44021806e006400184d900d200c401990a70042093c0334021806e006400184d900d200cc85390af0062000425a807900d63d8c2088021061e3d9401c84d701b6010462090651acd00ce00c8037060200c400180370032136412980010cf20082018c0370032000c26c80330d7e42ba001c0370032000401d800304ba00f400f80750126139c8124003809600ec01b801900d2000403e805f00fe007c03a9131202619a427484e710fe151411885ab0b6a1bac3298031050e08cc0b8803f1a3a34d46a38d671ac2175c001407f80fa00ec03f801880bf01f401d8019006e000403f801f023a01d200fca730c9e007c02f407f9fba44fa03ec0010bca012c01d8037003201a404391e30cea01f403f4087800200dc00c803b00d23f7411885ff226d01f62da914b046101e615a8a72807b11741128463006201d201dc019006e07ac00082f7060a0c0401d803d04ba01d422e8043015a47bc26491e301c2193c336403d803200dc1808033007a0004850803703d600042f28059a3c645da01ec03700320c1418091ee806700dc0198018807700dc00c82f7007603fc014830103d6000433685e5225d00ee08c825d00e900ce180845c803300cc7a8803700323c64854401980663d4401b807d003244348f0803d1e32000431b819704ba02e403f4019806600dc12e82610032016403a86b500750166000803700fa065c03981eb0c6e3cdc3734033809601f403c8f510002016401982bb096a19e401e824f145d016600c8f5100fa012c03c8037092a0b2c02c803c80f33d4400c80370002021c15d807d007a02448f086bf0cf2132413682c100f2435438440919ea20004043807d003200dc31184c904da0b0403c90d50b6a18d41c68230810f0064019807d0096444c24a407f83d611a203cc5e50582194a01dcf950075016e33a8f8c809701f47c640198002016c00c84b500fa3d4415d803d00fe049c094824f0121006603e805b006e006403c804b00ea3c641c1404ba29608a200cc07d032e016c01b81eb0002453403c801922ee0bd403a8213001e08bc27885b50ca500662d585e5045e01d400c804a80f301f401b80010c9e065c0f5808680b701e409380a1000201fc13684f10bca1c04000807d014201e403f826d09e213cc0948233021a1794834805b02ae00f419487730fa2194c31580951ace329c6b180cb18050256727907d1c9501e60508077006e000403c825d1fe618dc27886531ea23c6405c40798002) (q (ReplayFast.packedGroup 6 0xe2463940a380ae01dc0018099019e04bc06480a3190e0a7c70b40a38712028a064c0d11929028e001805700ee110c1988ab51566271439980c90f2231e4378824907a902661db8509068e026462d8db10712028a04cc0990173190c55940af80ae444c7e5865f050901e602b8077130a000c03c80ae815b04ac230407987ba000c00a898500ae01dc77a8f31222604647e5865f017202b4142820b00f20722057c2951e6a0a22014c029015d048e0148f4c80ff00a403f41218052054a04fc029013d047e014818e823b00a48bc411b8052171a08cc02922ed045e0148f58822b00a48c0411380520a0a088c0292399043e01490f8821b00a40d1410b8052205a082c0291e59040e0148f0c820300a47a440ff8052170a07ec3dd07b609ba07cc3dd08c103de85b867a815b02b415d9045093103c602b840481c70eb41e38ada81b7015c329404781b6042c02340db999e33441a28cc8805f158436a402788be00bc072402390a6008c013835d06b6396407180db19b503be0778c89069e31f2077c34506b63202017c35d06a200ba072c47f0389038e72c833f19da33c4009835b22363362070cefd1e3e056206ec0dd1bea0d146f740dd86b60d3c6f540db851a30a206cc33901ae0a3c14d832081af11cc6324087805200542128f312252021a06ac0d50671034e06980d71c5e0d4472240d781a60d741a38e3281ab03541a48e2b19320a3470240d59c1a31fc1468dec81a7344467f83491a09034614f8e26819f1424706829f18fd028e4e280c9156502661c48d8b054e0e12036c3df00d9023e1448db506ba0e4203cd00910b101b603683a500f2023c15684d518e5023e70683451c2d01e614f83ec80db0fbc1ec4041863a142c243836719120d3c62a402f9eae3822016c05700ee1f0c79a80278a0a141a011c0411ff2364a00ac02f00da008c016882f0a9e22640f48027002a07bc4228155005604ec42d81d91992333c1a2868c805b008c036802f011e01b4011885b004601b403c88bf22fa059c0f481eb005a21bc1798621116201b40118079117e21146be8f8d23223cc40cc88b70caa223420881ce811f00ac42240798de200ba036c6f5005f01b4011c02311361bc478a889e8047033c051807900ae07a40138015004607ac0f78267005e037404781550c460262017c1e903d6099c02b80770b7e07b400a85b303de141c017834507160d2431186a51ae9033e051805700ee1094067842510e61bc47988876814710940f481eb0742229c051802d0685028e02b807703da07a40f5886d03e6028c443866b057d033e0f481eb03de07cc1d68d9d085235ba03cc079019b015c03b83ff000101e602b80791079032e4da803f1521031655f803f1395030e135918f04c900a601485bd0b8216c48f182c7222500a66be80288183114c000404b9ef23e3402582508177126c251853e816f2bb401f89e4815f07b47d940ad856e3f52055c0ab053a0aac6a740ab9a2e0a9469140a99876310414e8c3681470c446c58d7705ca35b2037cc3d206201ba050cdcd1c3208d411f82411b46305c53a8e42813307a48a287c2812f163429d4095956a281420c8a92811b099c377826c81131164798403181de00c2043cf490dd100d620c803480c313842c8405788124432023cd19068e346a01bc1b1008e050401b85430b021a4420084f900021f34204873b011a01da023c02b0eda00f401b86f11e2a444c32a86690a422b2a01dc655235900de78a8037036200ec0cc821d0eda00dc78a821e807700ac01d4037810e1db4015803d1e323f2c78a803703a60e04111841905a500de78a8fcb1e3200ac3b6803d036244341f98037049900f63788f15140d00ee37888fa80571bc40308057007e47fc0158f191ea2068421d817321da011c8bb8f290d7600ec04c810d0b3219a41fa833f0606019c2b382b1007a21a40bf81050caa03a48f0855b15ea1c841b1831915d20c3c23c861b011100f62ad814904ce0bcc187403b8b3219a402b91ff00c243b4023843b22ee0264086802b02a200f4350803b09e90186015816b00ae0264086843b02fe3c647a88f290b3214bc35d866907ea02541b0833f0ace04140308192812b1bc402b91ff0b3219a421d803f0006473c8dd8f191ea206840b98099021a05fc082806121fe0c3c0fe854323c200042c08af5012e1b7c04a4099a3fe015c015919d092902360a0808c812f03c418c865a812b069c2bd4057a1e600ae02b832d00ae00ac2c840938a5e1aec77440918c5e39fc13a408d87fa15ba043c1b102821a442bd407f8ab201ac302839880af00fc270807f1ec6021c2a791ff0afa166407480fd0caa015c04681810e5a1eec80084f110d1023601f81f6810f138401f91ff040d01fe270802b007e47fc03ec6f11581015e01f86f115e900ae463832d00fa47fc463807f0792160c001843b0606473c794857d1cc609fc023833b0a7a03e408d811f22ee00ac0a5820d08fa015a03fc4f10a06163c199407d800601e203dd0b1218219ea03cc277000100661e7801880eb000c1aa402183620082035c6b3063501a6001837e80cf000c2074063899a151202fc0030a25014e2d683a280833fc4206401d95b200fc4ea4017942a00fc4cb4003802e0074001803f00a60fcc425884d102e47fc7a88f8d1e3225044cb89c10cd2) (ReplayFast.packedGroup 6 0x18c0b790170196008c009910d08b21db400a85e50231018e009876d019602240664045804e07141a38c8080473c6401140338c6e00b402b806300d200d415c83df017217942ec8073063a1b1401986ab008a3152034c63700ae1f8c02b863701ce117402b802d000202bc294835701960f9403440638c6e018c06d40af815e11b415482a31b0d02be6398c83053a3152031c5e10bca44344c28003006a0f7c3e1820b015d004e00980f9002618dc02b80b90bca00b4054401388c6004c01680f08027000c02b813f00260bac09684ed08c21084869401380ae000c09f801302de108c0d08f1b18cd00b602b802d0292118a016c0031fd2016c01a9229130a04bc01683df05721f0a016c00300b648a44c2815502de3fa401a8063005a3c6419f406380b605bc9148003130a04bc7f480350bc213cc03190d90ae604141f88459008d041602d83db0292118207bc6370fc5032e07b81050196280c4e3802b157d032e08280f7138e042408280f7157e46446be8f8d1e62032c55d8655082203cc7f580848213041407b81f4820b00d488640199e320062049c6bb1cb2024a065c0cb15263c5416940f7807e1bd44e540ef8876046206fc451000103262df80de806f156401b40938d6a024a045c0c9011501d603a801481d3041436840df820a0cf2054c0df01520a8c28640df8152351c1548d16817727840158afa810f017c00185e9010d00be35c802e81232b644e78a0903561ce43e48fcd15ad0046008922880cb249c01588ea808b03bc08b4033853e03ba010c0451e32008402b89cf00662b52022c05700422aa40fb402180ae0e1c378804513c200ac019802115ea06640b3907b0fae04240dc917b082219c48ef404580ae1bc42a58ae9070e278401984e915e900ce02b803303ee00d402291df005600840cc821d07e610640b386f122f6184c57c8135008616840e38bf115d1010e08487d70e861f040214045806a00ac0108199043a000c1f981f702ce1bc40db8af90e7e1d0c0848f5f0e6e1f043eb86bb1f3a201409a8981202a2bbc021d17f0a3e3a7a019c0570056008407991df06ee03a421c91e680431bc450b400b801603dc2f480d10102015c8cc862302fa1a1c02d8035000600cc440855902b2010c01a803f007a005c49a8593004100ce00580f70bd2034404080572332188c0be805b0006005401a811f02b200cc021c1e10086332a019c035007e00f4019898e8087335466b8c270b8a029c40c809119a612dc75c400ba332188c0be8035000609b40058045008e416435c80428017188c1ba800a8087015c136826700ca08cc02d8003002a00d4022804720b20f7c1ed8fbb073a0d4c414810f0246010c1d480df09d2055c01a8181092202ec05981270a06163a0c0cb6306b22cfa0abcc9d08921452093c83519a60d646ac400b8c4646640098f8102ae099c136805b0dae19ec09385310bfa002a0abc26704da016c35c86b70cf646f417c81388017016c1a98157001646f20bec0572332076202dc003002a019c02d811882f738b46f482e91b8105e66dc82dd1c0d016e1ed805a822f314c1a48c5c818b041c05f409f80ae0c3a02dc05b013e000c80b8681226d02b628a803d0dea005a04fc003002a019c0648101023a1b9a04ac1010dcd01f637a803f11e101de4ed803d1329018601e89de809f2864579803d8dea00f42218f19003900f600686f5007e00f44f68443006a0fcc8c88f170a5a25046be919913d2269c18b87b4807b000c79880150ab2013a01ac003006a031403b803d0006018203bcf15006a000c56881b5006a000c02b8f1922263c4c7e589cb156a195433486af012a2a4c0cc8167159203cc0df873f08ae1cdc56181af09e62462027c3db006f047c08b4035809e000c37a8037006a2af42a186f1158200ac01e80370dea000c8c88f19152208245584035806e1bd4001807d009e00ac01e80370dea000c78c8ab102ce00548c8809f152200d455c404f80061bd44e3803780063c540bd8f1502f200f400191130caa19a401b821f0a421bc456540379e26444c33284251ea200dc78a8ef50cea14bc278898500ae000c027814700ee017428d80ad04e208c40614179800600ac78a817a807b00f40018a050dea280a01ec003007a28120bbc55512fd05d62278e2b053631ea0b9cffb23c1050e0a191ce80230a1c0084023850e008a0b7c28709b9030e14380c280ef0a1c1074029805201da0b6c46b00ed048e091807680af015c03b416b850e4122002c287000905a614384c481370a1c04d4165850e45b20b1c2872319057e14387c68117022c03b4157a2aa01da0aac287094904b6143812c82a70a1c1d34151850e3f7a0a6c2870349052e14383d6827304e403b4149850e29ba073c28701cd051e1438e78828b0a1c7de4143850e46ea09fc287223504f61439132821f043c03b4137850e4182098c2871fb504be1438f34824b0a1c75e40f7840201da06ec287042d034615e80768193192403b40b9850e194a033c64f00ed017e143806680231f1c02f80110b1a02ca055cc3b054a3122051d0b901ed01e606e8d791b060d246bd406d8156359468e82a11a8d013e036805700ee013c02b807700da026414a406d87ba01e477a806d013304a4230406d87be0f74001805700ee026403680a3055a0a8405c838518e2))) (q (q (ReplayFast.packedGroup 6 0xbc06380110bbe03440208003008e1b6410a8233000e00960018011008e1b642ef801502320f6c01240478022177c01480570082000c00a805907b60474373806902b610c2017c0110bbe00a402b843b00b100a602f8011010e010401a8003005204942d7802f00a23c6472c402f802200a4001814701ea04a41e240298022021c0208035005e00a477a8003002205142d7918907c20cfc21f8154808b015c0b8803f0171009e039817a803701040018f290b32159c21d8f51008d004e05c86f1002e00740278ae70d62106407d4011802601ec01380110036011402d805700d501ee02280130022016c02b803506be3cc400d806b861e3fec78c807b05e5011e825866907e9009e00186b501c1004e01380110026006c02d8041027209b402b80031c7e0c3c7fd8f1904560bca013c027008b0044009801b0022016c7fd867b1e320fa2013c0110026006c01380031ec6016c02b804102fe3fec2cc85670cd20112013c0110026006c04f805b00ae000c0ed823b1c7e3fec27f40138006004402b8f31086a005401a83db08760764023803702b1004600880130082017c4c280268023004c21a8041000600540358011202e1a9c0f39015029e163402f8985000a04340208003084a3c4c78c809307e10046009804100be2614008807f00bd01ae02f85af00d5004e0098081000604bc76c84f10295004e02f808101121324009408980be0204020803500060e4407e828908c20d1c67e8f130252052c825401980060062040c05f0082079c009807f8c9a01aa038c03f006a220c4bf406b800600542128118809715f40d985988083010402b80808083017c0208013000600541ee864d00e1010602080870096023421a8003002a00d41ef83dd07c602240ac84fb00d614442ac869b0c0a0482025c3dd011a01fc23081290006023421a83e308c2023c2ed91a10095023e094867b2452075c09b809b098e05840e5408d806a000c1ef80410d4e44a404384fb011a02242888fcb0299023602080030d4e0f8c1ee8461025213ec025c43f2451010602583df006a010402583df006a1f0c058815f07ba0262025c0030102015c1ef83dd006a1184046804b02a6059433d8137011e02540b49186812b1f6c73481d6811f015c4c2812b041604c4061408d8252012203fc08100fe023402b83df006a1b440a9804a811b015c001808f0da101fe21a808100ae0f8c1ef8003002a00d43e1804102b201fc1d24081811a017c040408d9e32017c04640598006005402c408d812a006c1bb83dd011a015c1bb83dd061e2044179409587ba3cc2048c6770dcd01e681b8a6080cb019403c82a3052e34ba03ccac51a8d01963d78c3a80c7018c6b28d4f05463122031c063055e02aa031cd47054e3102014c02901a500be043803500960f7c017406180c2005a029cc2719ae2064669405181aa036419c805106920a9c0ba402980ca0a3c22f401b8006005400d85db0129006e7a880a70006033c53d8f1900b6015c00a8f0f012e006c031861d0c4a047401480ff0dce14bc0294063806a478418780632182161429a821b03ed00961ee8003002a047403480251d1e14ea00dcf5100ae00d40538003019e478404b8a7b1e3204d402d8015003608c47fb80a107ba10ec03c8091023a01cc18e409180063fdc01a85dd0c3a0c3c0318dcd1c8a390410d8819012102860018015006a046430e830f00c60282067c00302660f6c82586e8819b025c10240a780ae000c00a8035014e03341af80970dd2046429785dd0a360812066c035014e015c066868f006a000c00a817106be3c640a081191a0e187403140cd806a029c02b817106be3c6404b8f51072e2b6c05d91e10832285a053c5db0006005404ad1290cee0252047c04d0bbe0372039c17905ae0b446ef4011806a000c047801103cd00a601483df1e1d001e0ec8d451aba30fc69980071a5218bc0538072818f00fc01e89990dee005a05cc02115f501ce16890628097034c02582a700cb01cc19a402f810e00d419c802f00c9022604483d88097012c0e240b58de6149a057caef007e279a04bc03f007a05c48ff80c68113022489183b70a120a9c1a3885881130a7c1508c87068a033a039c07306ba0d1c707407399f60d24679406582ea0d742228ce880a30ce406a8321051e116c06b404b809632041a38c8880970d741a88c7c805f021c01a802f00a21114147804b19310146043802f006a113c615804b86ba0ce2017c035051a0a9c1a08e05009633bc0b185af02a6380c19c90fd069237b472c813302a601440a387db02ba00bc04b86ab130a017a025c35d1be501168e19058806700b448a882100ca076c47b846f1252012c7c691911afa42c402281070066327a016c91d11d60194200892703b61bc44948089027601cc0164089924e019447b88eb01d617e2039cf69123a46446be91991f1a3cc44868515020e240434991e480e31bac3748633020101a62b880b50129018e03183bf07860eac520406381c629341d88a38808b2474480821b00e100ce28a803f080500b601688dd1e2a238437888de805b00fc46b4027802648a40f34009805a012401380091fd2000c5b2828b16bd00b602f8b5b16ca0a745af4027809201545b34023804e117c0728023051a383c1a38e188047009c0228c8880271db4019802d00ae) (ReplayFast.packedGroup 5 0x8c274800b1ea22a8c05d8a1701da006c4f0801f0a42009427780150e42010c1708084804b002c7a88aa313c202ec50b801b0047001c010c54b04123c6456d401f801627ac01f8af48037002c0414015801602ba003c0211ea2002c54d8015000e007c78c8ad308321bc4574800b000e007c00a89d71162006c1b9897880431bd400ac00b002a2b9a00dc10b002d0066005830e800f002c003401780f2006400b80ca803315842ac85410d6a032c78c91ff232235f40008019001605da00cc00b00322bc454f9193142500660058401127a1a442c9401787ee000200ac03f13c5000e00180de8023000c060400f80064342005c003221900264048ca4800f2b9c01589d6800b004c0ed800f245205ac0048005099e130432680b3023205441f3800a800b000c00780050296004c0ed80110872044c02680068023000c9148005007e44c42738515194e32ac02a82ab00923272007c0030026076c031801303b6004400791368023000c032400f8d761af400181db0022003c031811b01ed004e00181428023000c0f481ed00dd003e00181db0151002e0ed80030521001e00181db00d9000600080038022001c2f28003002a046402d8087027a3fa4020803507b6008a003c0070016006c0958e62801700a402b800b002e018400784351e621044038400f8052015c0058017007a01840cc80030022001c53a867b0caa05cc78c8669003a013c0b3841901e606fc0e7874315ce13bc3e0900110d1002e0148057001610d4007400b8052015c005800f818e0082005c02900ae07640018007006a46446be800f09e213bc04e810709b602b404b800b135a078464d400f8052015c79881d90006004400380d10082005401a906707b6025c01b81e102b2014c66540078052015c007803f000e1bd40304007a3fe001a007c0071e6210ec003802900ae3cc42088d7d23221ad421a800f002601c400b40138052015c00880d1000e10d435a91911afa3cc42088f8d0caa003c0ec80130032041c05f88f6803300a402b80071afa10d48c88f3108223e3432a86b5001e004c50884f309e2007c1b18a0e8027160402b803507e60664406896512f603cc7f581ba801f277c4c889b900ee24f4079854f0ac9001e00383090035001e003802900ae3c640b980970cf619a47fd801101a2003c27984f1002621a2007c03503b6031401640078022000c003825f236e003c051914d214d001e0088003000e017404840078052015c0038027004a0062013c0110bbe000c00a81190052015c02080971fee0f6c08a811d004e4782003c0110052015c0f8803507e6001c0b880cd1c620112003c02900ae)) (q (ReplayFast.packedGroup 4 0x1ac400880268007005c00680171e3200747a8802d00163efc39f87b701da000c0b380010dc61b840da8021000a041c0138031000e18940048029006e006c2558f3d082e12ea002c01700563c647a88003000a05b404581108023005c7a8802d01e613cc0038551006613c400d4003802e00647a8802d1e32007420c8011001603b47df80030e861abc3b7803b0dcd0076052801e80073efc3a0878f233e3a04001802080233c6400b801d002213b4013c035004d004600b8f51005a03cc00c8f19043606f43a0878f233e00840088003196e42bc6dd40379e32007c2738027006213bc0034025802e0092017c017001900960178024806b1bcc5854033891202f200ac017002900be3788022802f10d400b8eff00ea3e3433286b5002e197c064810301d1002e03e8f190015005637880148017002c019401d80160072016c00b23c100ae00588ba8053002c0ee402780162bca012c00b142d008e0058a148043002c57d401f80162b6200dc00b002a02dc37b8868800b002c0028170802b002c01c800b002a02ec50b40158016008400f8f51154603cc011892913c213cc278801b000e00542c0854b0fba43ba010c00b004624a401084eb000d00860058025142e3d4455189e10042006a012c00b0175008e0058f51154602ec50b89e10036) (ReplayFast.packedGroup 2 0xa80170006000405a80228003004c0d0800f087604640338f190096001c00b800500320004370801d1bb6372c22383bb0041001e00b800500323d440168f1904360072002c017001a000c78c8f5100560094009816d01dd000e00b8f51005a3c6400e841902ce000c017802109da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25186 : (runProg 6 (evenMask 217) (s25186,get4 s25186 0) p25186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5235,Z921,Z921⟩,⟨(R u62 Z1538 62),(R (R Z6769 u16 16) u92 92),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2617 113),Z7608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z165,(R Z4352 u112 112),Z165,Z165⟩,⟨(R u93 Z1077 93),(R Z5476 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1779,Z6990,Z1779,Z1779⟩,(R u113 Z2921 113)⟩,⟨⟨Z347,Z4789,Z347,Z347⟩,⟨Z1191,(R Z5823 u112 112),Z1191,Z1191⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7246,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3324⟩,⟨⟨(R Z588 u16 16),Z5018,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1356 u92 92),(R Z6354 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2333 45),Z7419,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,Z5317,Z959,Z959⟩,⟨(R u93 Z1600 93),Z6853,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u120 Z2671 120),(R Z7656 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z194,Z4460,Z194,Z194⟩,⟨Z1108,(R Z5546 u112 112),Z1108,Z1108⟩,⟨(R u104 Z1876 104),(R Z7055 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2992⟩,⟨⟨(R u104 Z386 104),Z4860,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1222,Z5998,Z1222,Z1222⟩,⟨(R u43 Z2214 43),(R Z7302 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5078 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1407 u92 92),Z6418,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2496 49),(R Z7449 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z5360,Z996,Z996⟩,⟨(R u127 Z1618 127),(R Z6923 u16 16),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2734,(R Z7752 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z249,Z4580,Z249,Z249⟩,⟨Z1140,Z5614,Z1140,Z1140⟩,⟨Z1979,Z7138,Z1979,Z1979⟩,(R u107 Z3045 107)⟩,⟨⟨Z478,(R (R Z4916 u78 78) u112 112),Z478,Z478⟩,⟨Z1307,Z6174,Z1307,Z1307⟩,⟨Z2242,(R Z7330 u16 16),Z2242,Z2242⟩,Z3463⟩,⟨⟨Z758,(R (R Z5110 u78 78) u112 112),Z758,Z758⟩,⟨Z1425,Z6518,Z1425,Z1425⟩,⟨(R u113 Z2520 113),(R Z7510 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4224,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5421,Z1025,Z1025⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6957,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u120 Z2816 120)⟩,⟨⟨Z296,Z4748,Z296,Z296⟩,⟨Z1157,Z5695,Z1157,Z1157⟩,⟨Z2038,Z7193,Z2038,Z2038⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z512,Z4963,Z512,Z512⟩,⟨Z1325,(R Z6250 u16 16),Z1325,Z1325⟩,⟨(R u107 Z2278 107),(R Z7363 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5154 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),Z6590,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R Z7567 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z925,Z5248,Z925,Z925⟩,⟨(R u93 Z1547 93),(R Z6796 u92 92),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2650 u56 56),(R (R Z7633 u88 88) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z177,Z4375,Z177,Z177⟩,⟨Z1096,Z5491,Z1096,Z1096⟩,⟨(R u43 Z1789 43),(R Z6999 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u62 Z2952 62)⟩,⟨⟨Z351,(R Z4808 u112 112),Z351,Z351⟩,⟨(R Z1196 u88 88),Z5840,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,Z7258,Z2177,Z2177⟩,Z3339⟩,⟨⟨Z602,Z5044,Z602,Z602⟩,⟨Z1361,Z6366,Z1361,Z1361⟩,⟨(R u45 Z2338 45),(R Z7425 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z5330,Z983,Z983⟩,⟨Z1604,Z6902,Z1604,Z1604⟩,⟨Z2678,(R Z7680 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z201 1),(R Z4496 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,(R Z5567 u112 112),Z1112,Z1112⟩,⟨Z1887,(R Z7063 u16 16),Z1887,Z1887⟩,Z2996⟩,⟨⟨(R u104 Z394 104),Z4865,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1226 u56 56),Z6066,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2225 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3417⟩,⟨⟨(R Z692 u16 16),(R Z5088 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1411 u92 92),Z6438,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),Z7456,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5376,Z1000,Z1000⟩,⟨Z1630,(R Z6928 u16 16),Z1630,Z1630⟩,⟨(R u120 Z2764 120),Z7773,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z267,Z4640,Z267,Z267⟩,⟨(R Z1144 u88 88),(R Z5633 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1985 104),(R Z7173 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z3067⟩,⟨⟨Z485,(R Z4932 u112 112),Z485,Z485⟩,⟨Z1311,Z6190,Z1311,Z1311⟩,⟨(R u43 Z2246 43),(R (R Z7335 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3488⟩,⟨⟨(R Z775 u111 111),(R Z5120 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1429,(R Z6538 u92 92),Z1429,Z1429⟩,⟨(R u49 Z2525 49),(R Z7526 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4244,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),Z5435,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6962,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u127 (R u120 Z2821 120) 127)⟩,⟨⟨Z300,(R Z4755 u78 78),Z300,Z300⟩,⟨Z1161,Z5758,Z1161,Z1161⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z7215 u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4981,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1338,(R Z6282 u16 16),Z1338,Z1338⟩,⟨(R u45 Z2308 45),(R Z7368 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5173 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1514 93) u125 125),Z6682,(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u113 Z2557 113),(R Z7576 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z5270,Z931,Z931⟩,⟨Z1572,(R Z6820 u88 88),Z1572,Z1572⟩,⟨(R Z2654 u56 56),(R (R Z7643 u88 88) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z186,Z4388,Z186,Z186⟩,⟨Z1100,Z5511,Z1100,Z1100⟩,⟨Z1837,Z7006,Z1837,Z1837⟩,(R u62 Z2965 62)⟩,⟨⟨Z356,(R Z4821 u112 112),Z356,Z356⟩,⟨Z1202,Z5962,Z1202,Z1202⟩,⟨Z2200,Z7288,Z2200,Z2200⟩,Z3359⟩,⟨⟨(R Z614 u92 92),(R Z5063 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1371,Z6382,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7431 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z5345,Z988,Z988⟩,⟨(R u93 Z1609 93),(R Z6907 u92 92),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2694 49),(R Z7695 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4554,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,Z5588,Z1126,Z1126⟩,⟨(R u109 Z1930 109),Z7086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z437 65),Z4891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1275 u29 29),Z6118,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2230 107),(R Z7321 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨Z696,(R (R Z5097 u78 78) u112 112),Z696,Z696⟩,⟨Z1417,(R Z6458 u88 88),Z1417,Z1417⟩,⟨(R u113 Z2509 113),Z7464,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4190,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5387,Z1004,Z1004⟩,⟨(R u64 Z1638 64),(R Z6934 u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u120 Z2776 120),Z7787,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z273,(R Z4676 u112 112),Z273,Z273⟩,⟨Z1149,(R Z5644 u112 112),Z1149,Z1149⟩,⟨Z1994,(R (R Z7178 u16 16) u92 92),Z1994,Z1994⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z501,Z4943,Z501,Z501⟩,⟨Z1317,Z6206,Z1317,Z1317⟩,⟨(R u43 Z2250 43),(R (R Z7340 u16 16) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3495⟩,⟨⟨Z811,(R Z5130 u78 78),Z811,Z811⟩,⟨Z1433,(R Z6558 u92 92),Z1433,Z1433⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3724⟩⟩,⟨⟨⟨Z148,Z4276,Z148,Z148⟩,⟨(R Z1063 u29 29),Z5444,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1754,(R Z6971 u88 88),Z1754,Z1754⟩,(R u127 Z2833 127)⟩,⟨⟨Z310,(R (R Z4763 u78 78) u112 112),Z310,Z310⟩,⟨Z1167,Z5768,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2091 104) 120),Z7225,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u107 Z551 107),Z4988,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,(R Z6310 u92 92),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z7402,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3542⟩,⟨⟨Z883,(R (R Z5184 u78 78) u112 112),Z883,Z883⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z6715 u16 16),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u49 Z2579 49),(R Z7588 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z5293 u112 112),Z936,Z936⟩,⟨Z1589,Z6848,Z1589,Z1589⟩,⟨(R u120 Z2665 120),(R (R Z7650 u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z190,Z4430,Z190,Z190⟩,⟨Z1104,Z5529,Z1104,Z1104⟩,⟨(R Z1862 u40 40),Z7032,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2982⟩,⟨⟨Z380,(R Z4833 u112 112),Z380,Z380⟩,⟨Z1207,(R Z5982 u88 88),Z1207,Z1207⟩,⟨Z2204,(R Z7296 u16 16),Z2204,Z2204⟩,Z3378⟩,⟨⟨(R u45 Z622 45),(R Z5070 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1385,(R Z6402 u88 88),Z1385,Z1385⟩,⟨(R u49 Z2490 49),Z7442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5353,Z992,Z992⟩,⟨(R u127 (R u93 Z1613 93) 127),(R Z6919 u16 16),(R u127 (R u93 Z1613 93) 127),(R u127 (R u93 Z1613 93) 127)⟩,⟨(R u113 Z2719 113),(R Z7736 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,Z5608,Z1130,Z1130⟩,⟨Z1962,(R Z7109 u88 88),Z1962,Z1962⟩,(R u107 Z3035 107)⟩,⟨⟨Z466,(R Z4907 u78 78),Z466,Z466⟩,⟨(R u93 Z1281 93),Z6138,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2238 107),(R Z7325 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3454⟩,⟨⟨(R Z747 u16 16),(R Z5105 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1421,Z6498,Z1421,Z1421⟩,⟨(R u113 Z2513 113),Z7499,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨Z1008,(R Z5398 u112 112),Z1008,Z1008⟩,⟨Z1654,Z6938,Z1654,Z1654⟩,(R Z2810 u56 56)⟩,⟨⟨Z289,Z4735,Z289,Z289⟩,⟨Z1153,(R Z5667 u112 112),Z1153,Z1153⟩,⟨(R Z2020 u40 40),Z7189,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z508 u78 78),Z4953,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1321,Z6226,Z1321,Z1321⟩,⟨(R u107 Z2271 107),(R (R Z7355 u16 16) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3501⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z5149 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1439,Z6582,Z1439,Z1439⟩,⟨(R u113 Z2549 113),Z7537,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩⟩,⟨⟨⟨Z159,Z4304,Z159,Z159⟩,⟨(R u93 Z1070 93),Z5466,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1771,(R Z6978 u88 88),Z1771,Z1771⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨Z331,Z4776,Z331,Z331⟩,⟨Z1187,Z5776,Z1187,Z1187⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7234 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317⟩,⟨⟨Z565,Z5012,Z565,Z565⟩,⟨Z1352,Z6334,Z1352,Z1352⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7412,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3548⟩,⟨⟨Z906,(R Z5217 u112 112),Z906,Z906⟩,⟨Z1533,(R Z6748 u16 16),Z1533,Z1533⟩,⟨(R u113 Z2604 113),Z7598,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z5237,Z922,Z922⟩,⟨(R u62 Z1539 62),(R Z6770 u16 16),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨Z2626,Z7623,Z2626,Z2626⟩⟩,⟨⟨Z166,Z4358,Z166,Z166⟩,⟨(R u93 Z1082 93),Z5482,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1780,(R Z6992 u92 92),Z1780,Z1780⟩,(R u113 Z2928 113)⟩,⟨⟨Z348,Z4791,Z348,Z348⟩,⟨Z1192,Z5825,Z1192,Z1192⟩,⟨Z2155,(R Z7248 u92 92),Z2155,Z2155⟩,Z3325⟩,⟨⟨(R Z590 u16 16),(R Z5024 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1357 u92 92),Z6358,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2334 45),Z7421,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R Z5322 u112 112),Z960,Z960⟩,⟨(R u93 Z1601 93),(R Z6885 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u120 Z2672 120),(R Z7657 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4474,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1109,Z5548,Z1109,Z1109⟩,⟨Z1878,(R (R Z7056 u16 16) u88 88),Z1878,Z1878⟩,(R Z2993 u126 126)⟩,⟨⟨(R u104 Z388 104),Z4861,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1223 u56 56),Z6014,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2222 43),(R Z7303 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3399⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5080 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1408 u92 92),Z6422,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2499 49),(R Z7451 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5373,Z997,Z997⟩,⟨Z1625,(R Z6924 u16 16),Z1625,Z1625⟩,⟨(R u62 Z2754 62),(R Z7761 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z261,Z4592,Z261,Z261⟩,⟨Z1141,(R Z5620 u112 112),Z1141,Z1141⟩,⟨(R u104 Z1981 104),Z7140,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z3052⟩,⟨⟨Z480,Z4924,Z480,Z480⟩,⟨Z1308,Z6178,Z1308,Z1308⟩,⟨(R u43 Z2243 43),(R (R Z7332 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3464⟩,⟨⟨(R Z772 u111 111),(R Z5112 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1426,Z6522,Z1426,Z1426⟩,⟨(R u113 Z2521 113),(R Z7512 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z5426 u112 112),Z1031,Z1031⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6959 u88 88),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R u120 Z2817 120)⟩,⟨⟨(R Z297 u78 78),(R Z4752 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1158,(R Z5699 u112 112),Z1158,Z1158⟩,⟨(R Z2048 u111 111),Z7198,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R u43 Z519 43),Z4966,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1326,(R (R Z6254 u16 16) u92 92),Z1326,Z1326⟩,⟨(R u45 Z2299 45),(R Z7365 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5160 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1500 93),Z6594,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2554 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3842,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z5253 u112 112),Z926,Z926⟩,⟨(R u93 Z1550 93),Z6797,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2651 u56 56),(R Z7634 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z179,Z4376,Z179,Z179⟩,⟨Z1097,(R Z5494 u112 112),Z1097,Z1097⟩,⟨(R u107 Z1818 107),Z7002,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u62 Z2958 62)⟩,⟨⟨Z352,Z4810,Z352,Z352⟩,⟨(R Z1197 u88 88),(R Z5844 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,Z7261,Z2178,Z2178⟩,Z3351⟩,⟨⟨Z606,(R Z5048 u112 112),Z606,Z606⟩,⟨Z1362,Z6367,Z1362,Z1362⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7426 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,Z5332,Z984,Z984⟩,⟨(R u127 Z1605 127),Z6904,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2681,(R Z7683 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z206 1),Z4502,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1113,(R Z5572 u112 112),Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z7064 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u104 Z397 104),(R Z4878 u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1227 u56 56),Z6102,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2226 107),(R Z7311 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3420⟩,⟨⟨(R Z693 u16 16),(R Z5089 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,Z6442,Z1414,Z1414⟩,⟨(R u113 Z2506 113),Z7457,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4170 u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R Z5377 u112 112),Z1001,Z1001⟩,⟨(R u64 Z1632 64),(R Z6929 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2770,Z7777,Z2770,Z2770⟩⟩,⟨⟨Z268,(R Z4656 u112 112),Z268,Z268⟩,⟨(R Z1145 u88 88),Z5635,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R Z7175 u16 16),Z1987,Z1987⟩,(R u64 Z3070 64)⟩,⟨⟨Z495,Z4939,Z495,Z495⟩,⟨Z1313,(R Z6194 u92 92),Z1313,Z1313⟩,⟨(R u43 Z2247 43),(R (R Z7336 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3489⟩,⟨⟨(R Z776 u111 111),(R (R Z5122 u78 78) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1430,(R Z6542 u92 92),Z1430,Z1430⟩,⟨(R u49 Z2526 49),(R Z7527 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4263,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5437,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6963,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z307,(R Z4758 u78 78),Z307,Z307⟩,⟨Z1164,Z5762,Z1164,Z1164⟩,⟨(R u104 Z2082 104),Z7216,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4982,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1339,Z6294,Z1339,Z1339⟩,⟨(R u45 Z2310 45),(R Z7373 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u93 Z1515 93) u125 125),Z6690,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u113 Z2558 113),(R Z7578 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5271,Z932,Z932⟩,⟨Z1577,Z6830,Z1577,Z1577⟩,⟨(R u120 Z2659 120),(R (R Z7644 u88 88) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z187,Z4392,Z187,Z187⟩,⟨Z1101,(R Z5516 u112 112),Z1101,Z1101⟩,⟨Z1841,Z7007,Z1841,Z1841⟩,Z2970⟩,⟨⟨Z359,Z4823,Z359,Z359⟩,⟨Z1203,(R Z5966 u16 16),Z1203,Z1203⟩,⟨Z2201,(R Z7293 u16 16),Z2201,Z2201⟩,Z3372⟩,⟨⟨(R Z615 u92 92),(R Z5064 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1378,Z6386,Z1378,Z1378⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7432 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4102 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5346,Z989,Z989⟩,⟨(R u93 Z1610 93),Z6913,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2708 113),Z7728,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5590,Z1127,Z1127⟩,⟨(R u109 Z1931 109),Z7087,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z440 65),(R Z4895 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1276 u29 29),Z6126,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2232 107),(R (R Z7322 u16 16) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3439⟩,⟨⟨(R Z697 u16 16),(R Z5099 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1418,(R Z6478 u88 88),Z1418,Z1418⟩,⟨(R u113 Z2510 113),Z7481,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4192,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5391,Z1005,Z1005⟩,⟨(R u64 Z1640 64),Z6935,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2785 u126 126),Z7788,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z276,(R Z4698 u112 112),Z276,Z276⟩,⟨Z1150,Z5663,Z1150,Z1150⟩,⟨Z1996,(R Z7181 u16 16),Z1996,Z1996⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z505,Z4944,Z505,Z505⟩,⟨Z1318,Z6214,Z1318,Z1318⟩,⟨(R u43 Z2251 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3496⟩,⟨⟨Z820,(R Z5132 u78 78),Z820,Z820⟩,⟨Z1434,(R Z6562 u92 92),Z1434,Z1434⟩,⟨(R u49 Z2530 49),Z7534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3741⟩⟩,⟨⟨⟨Z149,(R Z4294 u112 112),Z149,Z149⟩,⟨Z1065,(R Z5449 u112 112),Z1065,Z1065⟩,⟨Z1755,(R (R Z6972 u88 88) u92 92),Z1755,Z1755⟩,(R u120 Z2867 120)⟩,⟨⟨Z320,(R Z4765 u78 78),Z320,Z320⟩,⟨Z1173,(R Z5769 u112 112),Z1173,Z1173⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z7227 u88 88),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u107 Z556 107),Z4992,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1343,Z6314,Z1343,Z1343⟩,⟨(R u109 Z2317 109),Z7406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3545⟩,⟨⟨Z894,Z5198,Z894,Z894⟩,⟨Z1519,Z6722,Z1519,Z1519⟩,⟨(R u49 Z2588 49),(R Z7593 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z5298 u112 112),Z941,Z941⟩,⟨(R (R Z1594 u29 29) u63 63),Z6849,(R (R Z1594 u29 29) u63 63),(R (R Z1594 u29 29) u63 63)⟩,⟨(R u120 Z2666 120),(R Z7652 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z191,(R Z4450 u112 112),Z191,Z191⟩,⟨Z1105,Z5542,Z1105,Z1105⟩,⟨Z1867,(R Z7037 u16 16),Z1867,Z1867⟩,Z2986⟩,⟨⟨Z381,Z4835,Z381,Z381⟩,⟨Z1209,Z5986,Z1209,Z1209⟩,⟨Z2205,(R (R Z7297 u16 16) u92 92),Z2205,Z2205⟩,Z3380⟩,⟨⟨(R u45 Z627 45),(R Z5074 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1397,Z6406,Z1397,Z1397⟩,⟨(R u49 Z2491 49),(R Z7444 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4136 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5355,Z993,Z993⟩,⟨(R u127 (R u93 Z1614 93) 127),(R (R Z6920 u16 16) u88 88),(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,⟨(R u113 Z2720 113),(R Z7737 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4570 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z5610,Z1131,Z1131⟩,⟨(R Z1964 u40 40),(R Z7128 u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z471,(R Z4908 u78 78),Z471,Z471⟩,⟨(R u93 Z1286 93),Z6154,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2239 107),(R Z7327 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3458⟩,⟨⟨(R Z748 u16 16),(R Z5106 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1422,Z6502,Z1422,Z1422⟩,⟨(R u113 Z2515 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4214,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,(R Z5403 u112 112),Z1009,Z1009⟩,⟨(R (R Z1672 u88 88) u92 92),Z6942,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R (R Z2811 u56 56) u63 63)⟩,⟨⟨Z292,Z4736,Z292,Z292⟩,⟨Z1154,Z5669,Z1154,Z1154⟩,⟨(R Z2021 u40 40),(R Z7190 u88 88),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u64 (R u62 Z3160 62) 64)⟩,⟨⟨Z509,Z4954,Z509,Z509⟩,⟨Z1322,(R Z6234 u16 16),Z1322,Z1322⟩,⟨(R u107 Z2272 107),(R (R Z7357 u16 16) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3503⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z5150 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u93 Z1493 93),Z6585,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z7542,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩⟩,⟨⟨⟨Z161,Z4330,Z161,Z161⟩,⟨Z1071,Z5467,Z1071,Z1071⟩,⟨Z1774,(R Z6980 u88 88),Z1774,Z1774⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z334,Z4781,Z334,Z334⟩,⟨Z1188,(R Z5780 u112 112),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3318⟩,⟨⟨Z573,Z5014,Z573,Z573⟩,⟨Z1353,Z6338,Z1353,Z1353⟩,⟨(R u45 Z2330 45),(R Z7413 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3551⟩,⟨⟨Z907,Z5219,Z907,Z907⟩,⟨(R u62 Z1535 62),Z6755,(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u113 Z2605 113),Z7600,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,(R Z5242 u112 112),Z923,Z923⟩,⟨(R Z1540 u29 29),(R Z6783 u92 92),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨Z2628,Z7628,Z2628,Z2628⟩⟩,⟨⟨Z167,Z4360,Z167,Z167⟩,⟨Z1091,Z5485,Z1091,Z1091⟩,⟨Z1781,(R Z6996 u92 92),Z1781,Z1781⟩,(R Z2942 u125 125)⟩,⟨⟨Z349,(R Z4794 u112 112),Z349,Z349⟩,⟨Z1193,(R Z5829 u112 112),Z1193,Z1193⟩,⟨Z2172,(R Z7253 u92 92),Z2172,Z2172⟩,Z3328⟩,⟨⟨(R Z591 u16 16),Z5030,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1359 u92 92),(R Z6362 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7423 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5324,Z967,Z967⟩,⟨(R u127 (R u93 Z1602 93) 127),Z6892,(R u127 (R u93 Z1602 93) 127),(R u127 (R u93 Z1602 93) 127)⟩,⟨(R u120 Z2673 120),(R Z7658 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z199 1),Z4476,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1110,(R Z5554 u112 112),Z1110,Z1110⟩,⟨Z1879,(R (R Z7058 u16 16) u92 92),Z1879,Z1879⟩,(R Z2994 u126 126)⟩,⟨⟨Z390,Z4862,Z390,Z390⟩,⟨(R Z1224 u56 56),Z6018,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2223 43),(R Z7307 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3412⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5082 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1409 u92 92),Z6430,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2500 49),Z7453,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5374,Z998,Z998⟩,⟨Z1627,(R Z6925 u16 16),Z1627,Z1627⟩,⟨(R Z2757 u56 56),(R Z7764 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z262,(R Z4604 u112 112),Z262,Z262⟩,⟨(R Z1142 u88 88),Z5626,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1982 104),Z7141,(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u64 Z3063 64)⟩,⟨⟨Z483,Z4925,Z483,Z483⟩,⟨Z1309,Z6182,Z1309,Z1309⟩,⟨(R u43 Z2244 43),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3465⟩,⟨⟨(R Z773 u111 111),(R Z5115 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1427,Z6526,Z1427,Z1427⟩,⟨(R u49 Z2523 49),Z7513,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4234 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5428,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6960,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨(R Z298 u78 78),(R Z4753 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1159,Z5755,Z1159,Z1159⟩,⟨(R u104 Z2076 104),Z7200,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u43 Z522 43),Z4969,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,(R Z6258 u16 16),Z1327,Z1327⟩,⟨(R u45 Z2301 45),(R Z7366 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5167 u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1503 93),Z6614,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2555 113),(R Z7569 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,Z5268,Z927,Z927⟩,⟨Z1556,Z6809,Z1556,Z1556⟩,⟨Z2652,(R Z7639 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z181,Z4382,Z181,Z181⟩,⟨Z1098,Z5496,Z1098,Z1098⟩,⟨(R u107 Z1819 107),Z7004,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u62 Z2959 62)⟩,⟨⟨Z353,Z4816,Z353,Z353⟩,⟨(R Z1198 u88 88),(R Z5854 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,Z7263,Z2180,Z2180⟩,Z3353⟩,⟨⟨Z609,(R Z5059 u78 78),Z609,Z609⟩,⟨Z1364,Z6370,Z1364,Z1364⟩,⟨(R u109 Z2360 109),(R Z7429 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨Z985,(R Z5335 u112 112),Z985,Z985⟩,⟨(R u127 Z1607 127),(R Z6905 u88 88),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u49 Z2682 49),(R Z7685 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4503,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z5574,Z1114,Z1114⟩,⟨(R u45 Z1904 45),(R Z7070 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z400 u88 88),Z4880,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1254,Z6110,Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R Z7315 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨(R Z694 u16 16),(R Z5092 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R Z6450 u88 88),Z1415,Z1415⟩,⟨(R u113 Z2507 113),Z7458,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4172 u78 78) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5379,Z1002,Z1002⟩,⟨(R u64 Z1634 64),(R Z6930 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2772 120),Z7778,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z270,Z4664,Z270,Z270⟩,⟨(R Z1147 u88 88),(R Z5638 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(R (R Z7176 u16 16) u88 88),Z1988,Z1988⟩,Z3080⟩,⟨⟨Z499,Z4940,Z499,Z499⟩,⟨Z1315,Z6198,Z1315,Z1315⟩,⟨(R u43 Z2248 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3491⟩,⟨⟨Z808,(R Z5124 u78 78),Z808,Z808⟩,⟨Z1431,(R Z6550 u92 92),Z1431,Z1431⟩,⟨(R u49 Z2527 49),(R Z7529 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4266,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5438 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1731,Z6967,Z1731,Z1731⟩,(R u127 Z2828 127)⟩,⟨⟨Z308,(R Z4760 u78 78),Z308,Z308⟩,⟨Z1165,(R Z5763 u112 112),Z1165,Z1165⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z7217 u92 92),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4985,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1340,Z6298,Z1340,Z1340⟩,⟨(R u45 Z2312 45),(R Z7399 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5178 u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1516 93) u125 125),Z6694,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨Z2575,Z7584,Z2575,Z2575⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z5272 u112 112),Z933,Z933⟩,⟨Z1578,(R Z6839 u92 92),Z1578,Z1578⟩,⟨(R u120 Z2661 120),(R (R Z7647 u88 88) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z188,(R Z4404 u112 112),Z188,Z188⟩,⟨Z1102,Z5518,Z1102,Z1102⟩,⟨Z1852,Z7012,Z1852,Z1852⟩,Z2975⟩,⟨⟨Z365,Z4828,Z365,Z365⟩,⟨Z1204,Z5974,Z1204,Z1204⟩,⟨Z2202,(R Z7294 u16 16),Z2202,Z2202⟩,Z3373⟩,⟨⟨(R Z616 u92 92),(R Z5066 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1381,Z6390,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7434 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4104 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R Z5347 u112 112),Z990,Z990⟩,⟨(R u127 (R u93 Z1611 93) 127),Z6915,(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,⟨(R u113 Z2713 113),(R Z7733 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4560,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R Z5593 u112 112),Z1128,Z1128⟩,⟨Z1939,Z7098,Z1939,Z1939⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z459,(R Z4904 u78 78),Z459,Z459⟩,⟨Z1278,(R Z6130 u92 92),Z1278,Z1278⟩,⟨(R u107 Z2233 107),(R Z7323 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3451⟩,⟨⟨Z724,(R Z5102 u78 78),Z724,Z724⟩,⟨Z1419,(R Z6482 u88 88),Z1419,Z1419⟩,⟨(R u113 Z2511 113),Z7484,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,(R Z5392 u112 112),Z1006,Z1006⟩,⟨(R u64 Z1643 64),(R Z6936 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2787,Z7791,Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4700 u112 112),Z283,Z283⟩,⟨Z1151,Z5665,Z1151,Z1151⟩,⟨(R Z2017 u40 40),(R Z7183 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z506 u78 78),Z4946,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1319,Z6218,Z1319,Z1319⟩,⟨(R u43 Z2252 43),(R (R Z7343 u16 16) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3498⟩,⟨⟨(R Z824 u78 78),(R (R Z5133 u78 78) u112 112),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1435,Z6570,Z1435,Z1435⟩,⟨(R u49 Z2531 49),Z7535,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩⟩,⟨⟨⟨Z151,(R Z4296 u112 112),Z151,Z151⟩,⟨(R Z1067 u29 29),Z5451,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1756,(R Z6973 u88 88),Z1756,Z1756⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨Z321,Z4770,Z321,Z321⟩,⟨Z1185,Z5771,Z1185,Z1185⟩,⟨(R (R u104 Z2097 104) u112 112),(R (R Z7228 u88 88) u92 92),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u107 Z557 107),Z4996,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1350,Z6318,Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z7409,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩,⟨⟨Z904,(R Z5203 u112 112),Z904,Z904⟩,⟨Z1531,(R Z6732 u16 16),Z1531,Z1531⟩,⟨(R u113 Z2602 113),(R Z7595 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z5300,Z957,Z957⟩,⟨(R (R Z1596 u29 29) u63 63),Z6851,(R (R Z1596 u29 29) u63 63),(R (R Z1596 u29 29) u63 63)⟩,⟨(R u120 Z2667 120),(R Z7653 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z192,(R Z4452 u112 112),Z192,Z192⟩,⟨Z1106,Z5544,Z1106,Z1106⟩,⟨(R u104 Z1870 104),(R Z7053 u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2987⟩,⟨⟨(R u104 Z383 104),Z4839,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1215,(R Z5990 u92 92),Z1215,Z1215⟩,⟨Z2206,(R Z7298 u16 16),Z2206,Z2206⟩,Z3388⟩,⟨⟨(R u109 Z657 109),(R Z5075 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1400,(R Z6410 u92 92),Z1400,Z1400⟩,⟨(R u49 Z2492 49),(R Z7445 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,Z5357,Z994,Z994⟩,⟨(R u127 Z1616 127),(R Z6921 u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2726 113),(R Z7738 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,(R Z4572 u112 112),Z244,Z244⟩,⟨Z1138,Z5611,Z1138,Z1138⟩,⟨(R Z1967 u40 40),(R Z7129 u92 92),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z472,(R Z4911 u78 78),Z472,Z472⟩,⟨(R u93 Z1287 93),Z6158,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2240 107),(R Z7328 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3460⟩,⟨⟨(R Z749 u16 16),(R Z5108 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1423,Z6506,Z1423,Z1423⟩,⟨(R u113 Z2518 113),(R Z7503 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,Z5405,Z1018,Z1018⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6944,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨(R Z294 u78 78),Z4741,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1155,(R Z5688 u112 112),Z1155,Z1155⟩,⟨Z2022,Z7191,Z2022,Z2022⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨(R Z510 u78 78),Z4960,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1323,(R Z6242 u16 16),Z1323,Z1323⟩,⟨(R u107 Z2276 107),(R (R Z7358 u16 16) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3505⟩,⟨⟨(R Z828 u112 112),(R Z5151 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u93 Z1494 93),Z6586,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),Z7544,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩⟩,⟨⟨⟨Z162,Z4332,Z162,Z162⟩,⟨Z1072,(R Z5468 u112 112),Z1072,Z1072⟩,⟨Z1777,(R Z6982 u92 92),Z1777,Z1777⟩,Z2893⟩,⟨⟨Z335,Z4785,Z335,Z335⟩,⟨Z1189,(R Z5802 u112 112),Z1189,Z1189⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3321⟩,⟨⟨Z579,Z5015,Z579,Z579⟩,⟨(R Z1354 u92 92),Z6342,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),Z7414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3553⟩,⟨⟨Z908,Z5225,Z908,Z908⟩,⟨Z1536,(R Z6766 u16 16),Z1536,Z1536⟩,⟨(R u113 Z2614 113),Z7601,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5244,Z924,Z924⟩,⟨(R u93 Z1546 93),Z6784,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2649 u56 56),Z7630,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z173,Z4374,Z173,Z173⟩,⟨Z1095,(R Z5489 u112 112),Z1095,Z1095⟩,⟨Z1782,(R Z6997 u92 92),Z1782,Z1782⟩,Z2946⟩,⟨⟨Z350,Z4796,Z350,Z350⟩,⟨Z1194,(R Z5838 u112 112),Z1194,Z1194⟩,⟨Z2175,(R Z7255 u92 92),Z2175,Z2175⟩,Z3337⟩,⟨⟨Z596,(R Z5042 u112 112),Z596,Z596⟩,⟨Z1360,Z6365,Z1360,Z1360⟩,⟨(R u45 Z2336 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z5328,Z979,Z979⟩,⟨Z1603,(R Z6901 u16 16),Z1603,Z1603⟩,⟨Z2674,(R Z7663 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z200 1),(R Z4494 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R Z5561 u112 112),Z1111,Z1111⟩,⟨(R u104 Z1882 104),(R Z7059 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u104 Z392 104),(R Z4863 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1225 u56 56),Z6050,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2224 43),(R (R Z7308 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3415⟩,⟨⟨Z688,(R (R Z5083 u78 78) u112 112),Z688,Z688⟩,⟨(R Z1410 u92 92),Z6434,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2502 49),Z7454,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5375,Z999,Z999⟩,⟨(R u64 Z1629 64),(R Z6927 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2763 120),Z7772,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z263,Z4612,Z263,Z263⟩,⟨(R Z1143 u88 88),Z5629,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1984 104),Z7142,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u64 Z3065 64)⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1310,(R Z6186 u88 88),Z1310,Z1310⟩,⟨(R u43 Z2245 43),(R (R Z7334 u16 16) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3467⟩,⟨⟨(R Z774 u111 111),(R Z5117 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1428,(R Z6534 u92 92),Z1428,Z1428⟩,⟨(R u49 Z2524 49),(R Z7522 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4236 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5433,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6961 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2820 120)⟩,⟨⟨(R Z299 u78 78),(R Z4754 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(R Z5756 u112 112),Z1160,Z1160⟩,⟨(R u120 (R u104 Z2078 104) 120),Z7206,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u43 Z531 43),Z4979,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1333,(R Z6278 u16 16),Z1333,Z1333⟩,⟨(R u45 Z2306 45),(R Z7367 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5169 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1506 93),Z6678,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2556 113),(R Z7574 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z5269,Z930,Z930⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z6819 u88 88) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R Z2653 u56 56),(R Z7641 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z184,Z4384,Z184,Z184⟩,⟨Z1099,(R Z5500 u112 112),Z1099,Z1099⟩,⟨Z1833,Z7005,Z1833,Z1833⟩,Z2962⟩,⟨⟨Z354,Z4818,Z354,Z354⟩,⟨(R Z1199 u88 88),Z5903,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2193,Z7270,Z2193,Z2193⟩,Z3357⟩,⟨⟨(R Z612 u92 92),(R Z5061 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1365,Z6374,Z1365,Z1365⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7430 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z5337,Z986,Z986⟩,⟨(R u127 Z1608 127),Z6906,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2688 49),(R Z7693 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4504,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1115,(R Z5578 u112 112),Z1115,Z1115⟩,⟨(R u109 Z1924 109),Z7073,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2999⟩,⟨⟨(R u1 Z414 1),(R Z4889 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1270,Z6114,Z1270,Z1270⟩,⟨(R u107 Z2229 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩,⟨⟨(R Z695 u16 16),(R Z5096 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,(R (R Z6454 u88 88) u92 92),Z1416,Z1416⟩,⟨(R u113 Z2508 113),Z7459,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5385 u112 112),Z1003,Z1003⟩,⟨Z1636,Z6933,Z1636,Z1636⟩,⟨(R u120 Z2773 120),Z7779,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z272,(R Z4674 u112 112),Z272,Z272⟩,⟨Z1148,Z5640,Z1148,Z1148⟩,⟨Z1989,(R Z7177 u16 16),Z1989,Z1989⟩,(R Z3099 u128 128)⟩,⟨⟨Z500,Z4942,Z500,Z500⟩,⟨Z1316,Z6202,Z1316,Z1316⟩,⟨(R u43 Z2249 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3493⟩,⟨⟨Z809,(R Z5128 u78 78),Z809,Z809⟩,⟨Z1432,(R Z6554 u92 92),Z1432,Z1432⟩,⟨(R u49 Z2528 49),Z7531,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨Z1042,Z5440,Z1042,Z1042⟩,⟨Z1742,Z6969,Z1742,Z1742⟩,(R u127 Z2831 127)⟩,⟨⟨Z309,(R Z4761 u78 78),Z309,Z309⟩,⟨Z1166,Z5765,Z1166,Z1166⟩,⟨(R u120 (R u104 Z2087 104) 120),Z7223,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u107 Z548 107),(R Z4986 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1341,Z6306,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z7401 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1517 93) u125 125),Z6702,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u49 Z2576 49),Z7586,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5274,Z934,Z934⟩,⟨Z1580,(R Z6846 u92 92),Z1580,Z1580⟩,⟨Z2663,(R (R Z7648 u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z189,Z4412,Z189,Z189⟩,⟨Z1103,(R Z5527 u112 112),Z1103,Z1103⟩,⟨Z1853,Z7029,Z1853,Z1853⟩,Z2976⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4830,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1206,Z5978,Z1206,Z1206⟩,⟨Z2203,(R (R Z7295 u16 16) u88 88),Z2203,Z2203⟩,Z3375⟩,⟨⟨(R Z617 u92 92),(R (R Z5068 u78 78) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1382,Z6394,Z1382,Z1382⟩,⟨(R (R Z2457 u16 16) u40 40),Z7440,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z5349,Z991,Z991⟩,⟨(R u93 Z1612 93),(R Z6917 u16 16),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2714 113),(R Z7734 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4562,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5595,Z1129,Z1129⟩,⟨Z1943,(R (R Z7108 u88 88) u92 92),Z1943,Z1943⟩,(R u107 Z3033 107)⟩,⟨⟨Z463,(R Z4905 u78 78),Z463,Z463⟩,⟨(R Z1279 u29 29),Z6134,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2234 107),(R Z7324 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3452⟩,⟨⟨(R Z746 u16 16),(R Z5103 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1420,(R Z6494 u92 92),Z1420,Z1420⟩,⟨(R u113 Z2512 113),Z7492,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩⟩,⟨⟨⟨Z87,Z4206,Z87,Z87⟩,⟨Z1007,Z5394,Z1007,Z1007⟩,⟨(R Z1646 u16 16),Z6937,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z285,(R Z4733 u78 78),Z285,Z285⟩,⟨Z1152,Z5666,Z1152,Z1152⟩,⟨(R Z2018 u40 40),(R Z7184 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z507 u78 78),Z4949,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1320,Z6222,Z1320,Z1320⟩,⟨(R u107 Z2270 107),(R (R Z7353 u16 16) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3500⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z5148 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1437,Z6574,Z1437,Z1437⟩,⟨(R u49 Z2532 49),Z7536,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩⟩,⟨⟨⟨Z158,Z4302,Z158,Z158⟩,⟨(R Z1068 u29 29),Z5464,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1768,(R Z6974 u88 88),Z1768,Z1768⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨Z328,Z4774,Z328,Z328⟩,⟨Z1186,(R Z5774 u112 112),Z1186,Z1186⟩,⟨Z2102,(R Z7229 u88 88),Z2102,Z2102⟩,(R u64 Z3283 64)⟩,⟨⟨Z559,Z4999,Z559,Z559⟩,⟨Z1351,Z6330,Z1351,Z1351⟩,⟨(R u109 Z2324 109),(R Z7411 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3547⟩,⟨⟨Z905,Z5212,Z905,Z905⟩,⟨(R u62 Z1532 62),Z6739,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u113 Z2603 113),Z7597,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5304 u112 112),Z958,Z958⟩,⟨(R u93 Z1599 93),Z6852,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2669,(R Z7655 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z193,Z4458,Z193,Z193⟩,⟨Z1107,Z5545,Z1107,Z1107⟩,⟨(R u104 Z1875 104),(R Z7054 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2988⟩,⟨⟨Z384,(R Z4844 u112 112),Z384,Z384⟩,⟨Z1218,Z5994,Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R Z7299 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3392⟩,⟨⟨(R u109 Z659 109),(R Z5076 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1403,Z6414,Z1403,Z1403⟩,⟨(R u49 Z2495 49),(R Z7448 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4139 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R Z5358 u112 112),Z995,Z995⟩,⟨(R u127 Z1617 127),(R (R Z6922 u16 16) u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2731 u125 125),(R Z7739 u92 92),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨Z1139,(R Z5612 u112 112),Z1139,Z1139⟩,⟨(R u104 Z1973 104),Z7137,(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z475,(R Z4915 u78 78),Z475,Z475⟩,⟨Z1304,(R Z6170 u16 16),Z1304,Z1304⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7329 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3462⟩,⟨⟨Z750,(R Z5109 u78 78),Z750,Z750⟩,⟨Z1424,Z6514,Z1424,Z1424⟩,⟨(R u113 Z2519 113),(R Z7507 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R Z5409 u112 112),Z1019,Z1019⟩,⟨(R (R Z1674 u92 92) u128 128),Z6950,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R Z295 u78 78),(R Z4746 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1156,(R Z5693 u112 112),Z1156,Z1156⟩,⟨(R u104 Z2032 104),(R Z7192 u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R Z511 u78 78),(R Z4961 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1324,(R (R Z6246 u16 16) u88 88),Z1324,Z1324⟩,⟨(R u107 Z2277 107),(R Z7362 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3506⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z5152 u78 78) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u93 Z1497 93),Z6587,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),Z7564,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4350 u112 112),Z164,Z164⟩,⟨(R u93 Z1076 93),Z5470,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1778,Z6988,Z1778,Z1778⟩,(R u49 Z2902 49)⟩,⟨⟨Z336,Z4786,Z336,Z336⟩,⟨Z1190,(R Z5808 u112 112),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7244,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3322⟩,⟨⟨(R Z586 u16 16),(R Z5016 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1355 u92 92),Z6350,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7415,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3555⟩,⟨⟨Z920,(R Z5230 u112 112),Z920,Z920⟩,⟨(R u62 Z1537 62),(R (R Z6767 u16 16) u88 88),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2616 113),Z7602,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25186 ok25186)
