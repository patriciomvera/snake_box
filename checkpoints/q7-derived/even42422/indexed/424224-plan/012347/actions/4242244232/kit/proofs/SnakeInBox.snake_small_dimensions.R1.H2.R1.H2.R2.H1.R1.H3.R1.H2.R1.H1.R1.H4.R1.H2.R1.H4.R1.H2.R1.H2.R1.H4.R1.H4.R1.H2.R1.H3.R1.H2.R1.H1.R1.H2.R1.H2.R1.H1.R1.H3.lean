import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32450 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 211277) (lf 21512085518) (lf 5637)) (node (lf 15418974878864) (lf 8737563386861584) (lf 15418974878864) (lf 15418974878864)) (node (lf 11122667424864284) (lf 13215362741278) (lf 11122667424864284) (lf 11122667424864284)) (node (lf 15491736383648) (lf 29967278092) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 22720877189) (lf 15419373043728) (lf 22858981418) (lf 22720877189)) (node (lf 14107828777) (lf 6133920906631192) (lf 14107828777) (lf 14107828777)) (node (lf 28641168005) (lf 7471067179277356) (lf 28641168005) (lf 28641168005)) (node (lf 61196969) (lf 29974097958) (lf 61196969) (lf 61196969))) (node (node (lf 27824823943) (lf 13424502269996) (lf 13078997000230) (lf 27824823943)) (node (lf 14910508559) (lf 14589757504540) (lf 14910508559) (lf 14910508559)) (node (lf 16247378252940) (lf 7473129032030254) (lf 16247378252940) (lf 16247378252940)) (node (lf 33484557013) (lf 9639001331720) (lf 33484557013) (lf 33484557013))) (node (node (lf 41758355) (lf 14595423774792) (lf 41758355) (lf 41758355)) (node (lf 32796664980) (lf 34124362780) (lf 32796664980) (lf 32796664980)) (node (lf 126675) (lf 17484844941370) (lf 126675) (lf 126675)) (node (lf 201607) (lf 16373517950984) (lf 201607) (lf 201607)))) (node (node (node (lf 99979) (lf 221527) (lf 13075775778830) (lf 99979)) (node (lf 23264053893) (lf 15412515337232) (lf 23264053893) (lf 23264053893)) (node (lf 17062196783) (lf 8740314044999710) (lf 17062196783) (lf 17062196783)) (node (lf 124647) (lf 29967802382) (lf 124647) (lf 124647))) (node (node (lf 11286027) (lf 26213891100) (lf 13080633310258) (lf 11286027)) (node (lf 5372023466279846922) (lf 7189589516114968) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112034373) (lf 8738254339730476) (lf 14112034373) (lf 14112034373)) (node (lf 65918635) (lf 32807670826) (lf 65918635) (lf 65918635))) (node (node (lf 6581131785) (lf 26218099758) (lf 13079533871146) (lf 6581131785)) (node (lf 16380782793894) (lf 11980286482460) (lf 16380782793894) (lf 16380782793894)) (node (lf 8389164117101710) (lf 17066620908596) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65400551) (lf 12253577372680) (lf 65400551) (lf 65400551))) (node (node (lf 21649238665) (lf 10464703033360) (lf 21649238665) (lf 21649238665)) (node (lf 25683644055) (lf 15420568410140) (lf 25683644055) (lf 25683644055)) (node (lf 31765065) (lf 8951012525644864) (lf 31765065) (lf 31765065)) (node (lf 214297) (lf 11291505739788) (lf 214297) (lf 214297)))) (node (node (node (lf 39131781) (lf 205711) (lf 6274108103346196) (lf 39131781)) (node (lf 5299825134215644166) (lf 11840162641944) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 13219822918814) (lf 13766462829608) (lf 13219822918814) (lf 13219822918814)) (node (lf 61196965) (lf 15350788818964) (lf 61196965) (lf 61196965))) (node (node (lf 4829408839209325572) (lf 27700010012) (lf 31985818704) (lf 4829408839209325572)) (node (lf 11818509) (lf 13764315345944) (lf 11818509) (lf 11818509)) (node (lf 15971962424516) (lf 8739766168229932) (lf 15971962424516) (lf 15971962424516)) (node (lf 62772943) (lf 15972895871026) (lf 62772943) (lf 62772943))) (node (node (lf 21512920200) (lf 13426115510326) (lf 21000240) (lf 21512920200)) (node (lf 91699) (lf 13767268129820) (lf 91699) (lf 91699)) (node (lf 109141) (lf 17479207777334) (lf 109141) (lf 109141)) (node (lf 33484559065) (lf 11425701448712) (lf 33484559065) (lf 33484559065))) (node (node (lf 7612941) (lf 13763241588752) (lf 7612941) (lf 7612941)) (node (lf 16255315497) (lf 7189178004557854) (lf 16255315497) (lf 16255315497)) (node (lf 23789576950810) (lf 8951426453121100) (lf 23789576950810) (lf 23789576950810)) (node (lf 207141) (lf 16789600749580) (lf 207141) (lf 207141)))) (node (node (node (lf 43855495) (lf 217471) (lf 13488902670356) (lf 43855495)) (node (lf 7661178405) (lf 6766277536267288) (lf 7661178405) (lf 7661178405)) (node (lf 50691232) (lf 7262021992618024) (lf 50691232) (lf 50691232)) (node (lf 62770887) (lf 61980320) (lf 62770887) (lf 62770887))) (node (node (lf 73231) (lf 13770109259806) (lf 22032703524) (lf 73231)) (node (lf 8468586027) (lf 7473126079240216) (lf 8468586027) (lf 8468586027)) (node (lf 10354461197) (lf 7471617203530798) (lf 10354461197) (lf 10354461197)) (node (lf 62511336) (lf 32807681086) (lf 62511336) (lf 62511336))) (node (node (lf 28628560517) (lf 28505319482) (lf 16793100385330) (lf 28628560517)) (node (lf 14969395) (lf 17478939338780) (lf 14969395) (lf 14969395)) (node (lf 48729) (lf 17068231524410) (lf 48729) (lf 48729)) (node (lf 34290392767) (lf 32784801800) (lf 34290392767) (lf 34290392767))) (node (node (lf 7824008820896910) (lf 11564214669328) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 16545323) (lf 6345165384997918) (lf 16545323) (lf 16545323)) (node (lf 59095765) (lf 15348369744904) (lf 59095765) (lf 59095765)) (node (lf 204081) (lf 13075507339276) (lf 204081) (lf 204081))))) (node (node (node (node (lf 9739) (lf 213327) (lf 11426504657934) (lf 9739)) (node (lf 20003) (lf 7048850952969232) (lf 20003) (lf 20003)) (node (lf 8740697631) (lf 15414394385438) (lf 8740697631) (lf 8740697631)) (node (lf 52837) (lf 15349981412364) (lf 52837) (lf 52837))) (node (node (lf 27022140041) (lf 11841667356696) (lf 22858997802) (lf 27022140041)) (node (lf 31317118629) (lf 7048714587756568) (lf 31317118629) (lf 31317118629)) (node (lf 8036082504795268) (lf 6415948325611564) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393321) (lf 15972892725286) (lf 65393321) (lf 65393321))) (node (node (lf 7258857692533894) (lf 13767023562796) (lf 16377544466470) (lf 7258857692533894)) (node (lf 5444222897720151054) (lf 11842310131740) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 14919441995) (lf 8951010109725742) (lf 14919441995) (lf 14919441995)) (node (lf 17075377129684) (lf 9776431897608) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 48049799) (lf 14595960645708) (lf 48049799) (lf 48049799)) (node (lf 8470687283) (lf 14594320924700) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 7472856570040384) (lf 126663) (lf 126663)) (node (lf 206089) (lf 11014211902476) (lf 206089) (lf 206089)))) (node (node (node (lf 68101) (lf 207763) (lf 13075780500494) (lf 68101)) (node (lf 24338844293) (lf 7190825392963600) (lf 24338844293) (lf 24338844293)) (node (lf 17062194719) (lf 6767379195386920) (lf 17062194719) (lf 17062194719)) (node (lf 120515) (lf 15350787246094) (lf 120515) (lf 120515))) (node (node (lf 44898955) (lf 26217568284) (lf 16379168218162) (lf 44898955)) (node (lf 31587130027) (lf 12389922138136) (lf 31587130027) (lf 31587130027)) (node (lf 10890807817) (lf 14179318133804) (lf 10890807817) (lf 10890807817)) (node (lf 62248621) (lf 29980392496) (lf 62248621) (lf 62248621))) (node (node (lf 9573450028423176) (lf 17068648362030) (lf 31719972906) (lf 9573450028423176)) (node (lf 6589012497) (lf 13217241782300) (lf 6589012497) (lf 6589012497)) (node (lf 13040393801) (lf 7472305203609652) (lf 13040393801) (lf 13040393801)) (node (lf 66973415) (lf 21510529032) (lf 66973415) (lf 66973415))) (node (node (lf 14864921996436) (lf 7258445358575632) (lf 14864921996436) (lf 14864921996436)) (node (lf 16930540709014) (lf 15420836846620) (lf 16930540709014) (lf 16930540709014)) (node (lf 56994505) (lf 8741143242129472) (lf 56994505) (lf 56994505)) (node (lf 212253) (lf 12253578421260) (lf 212253) (lf 212253)))) (node (node (node (lf 51718789) (lf 211321) (lf 16789602846740) (lf 51718789)) (node (lf 31050257063) (lf 20416313368) (lf 31050257063) (lf 31050257063)) (node (lf 8950050333482142) (lf 17065010295848) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 64342725) (lf 28363538470) (lf 64342725) (lf 64342725))) (node (node (lf 23257750155) (lf 30115938332) (lf 32810025064) (lf 23257750155)) (node (lf 11815437) (lf 15413589079064) (lf 11815437) (lf 11815437)) (node (lf 15971962424456) (lf 8740315924047916) (lf 15971962424456) (lf 15971962424456)) (node (lf 62770863) (lf 29981968440) (lf 62770863) (lf 62770863))) (node (node (lf 40708755) (lf 15417633194038) (lf 15968447265840) (lf 40708755)) (node (lf 5516420680164066322) (lf 15416541862940) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32940337861) (lf 7894517940256822) (lf 32940337861) (lf 32940337861)) (node (lf 17144231350488) (lf 11700577260552) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10069198377858070) (lf 15412515321872) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16257413685) (lf 8948396622106654) (lf 16257413685) (lf 16257413685)) (node (lf 128733) (lf 8951426721556558) (lf 128733) (lf 128733)) (node (lf 202023) (lf 11701114131468) (lf 202023) (lf 202023)))) (node (node (node (lf 5509489161) (lf 26210220048) (lf 11704364717092) (lf 5509489161)) (node (lf 6587436553) (lf 8736602387921944) (lf 6587436553) (lf 6587436553)) (node (lf 98976) (lf 7895478133890088) (lf 98976) (lf 98976)) (node (lf 8671741968485542) (lf 15347303339044) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10615537167) (lf 15419376713758) (lf 12254093272100) (lf 10615537167)) (node (lf 6589009423) (lf 8952244107526168) (lf 6589009423) (lf 6589009423)) (node (lf 22825623917580) (lf 14591905002542) (lf 22825623917580) (lf 22825623917580)) (node (lf 121064) (lf 31736315496) (lf 121064) (lf 121064))) (node (node (lf 14588969297028) (lf 33337176122) (lf 32800540728) (lf 14588969297028)) (node (lf 13919765) (lf 14043220831260) (lf 13919765) (lf 13919765)) (node (lf 42567) (lf 17069305270330) (lf 42567) (lf 42567)) (node (lf 17556546632894) (lf 13487288905736) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 25946308249) (lf 7470651104317456) (lf 25946308249) (lf 25946308249)) (node (lf 33339) (lf 7893277768440862) (lf 33339) (lf 33339)) (node (lf 49759) (lf 29966245896) (lf 49759) (lf 49759)) (node (lf 210231) (lf 31712108556) (lf 210231) (lf 210231))))) (node (node (node (node (lf 83589) (lf 211285) (lf 11701384664078) (lf 83589)) (node (lf 85667) (lf 6767788291024912) (lf 85667) (lf 85667)) (node (lf 17062723127) (lf 7190827272011806) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 15972885909516) (lf 58983) (lf 58983))) (node (node (lf 7048438653193348) (lf 13424765463576) (lf 41971760) (lf 7048438653193348)) (node (lf 31182900388) (lf 7893139524179992) (lf 31182900388) (lf 31182900388)) (node (lf 20746823) (lf 7893691964352556) (lf 20746823) (lf 20746823)) (node (lf 120427) (lf 29975142442) (lf 120427) (lf 120427))) (node (node (lf 7259959083209862) (lf 15416291016748) (lf 22301143078) (lf 7259959083209862)) (node (lf 25681548943) (lf 22563803164) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485732878) (lf 6767930561817652) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16868812368052) (lf 6905913366551560) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 9855475836790792) (lf 17072537792608) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5586648824694721558) (lf 14045636759580) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111193) (lf 7262025213843520) (lf 111193) (lf 111193)) (node (lf 197903) (lf 9776977157132) (lf 197903) (lf 197903)))) (node (node (node (lf 9705989) (lf 217441) (lf 11291507836948) (lf 9705989)) (node (lf 8034429471640226) (lf 7191375148781584) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 34276212407) (lf 8738116363905064) (lf 34276212407) (lf 34276212407)) (node (lf 100003) (lf 15972886433806) (lf 100003) (lf 100003))) (node (node (lf 44906123) (lf 24470383644) (lf 61947960) (lf 44906123)) (node (lf 16103487915146) (lf 8738114216421400) (lf 16103487915146) (lf 16103487915146)) (node (lf 5911824443228325896) (lf 17477865600044) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62233261) (lf 31197024304) (lf 62233261) (lf 62233261))) (node (node (lf 9575653213214728) (lf 13218341486644) (lf 16378081341482) (lf 9575653213214728)) (node (lf 6588486161) (lf 14591636559900) (lf 6588486161) (lf 6588486161)) (node (lf 10891858449) (lf 8739492364062772) (lf 10891858449) (lf 10891858449)) (node (lf 127609) (lf 5851894024521736) (lf 127609) (lf 127609))) (node (node (lf 8141339) (lf 10877012555792) (lf 8141339) (lf 8141339)) (node (lf 8739122741) (lf 17070915889180) (lf 8739122741) (lf 8739122741)) (node (lf 65389273) (lf 7895482428857416) (lf 65389273) (lf 65389273)) (node (lf 213279) (lf 15964430192652) (lf 213279) (lf 213279)))) (node (node (node (lf 10228231) (lf 221561) (lf 12251945788436) (lf 10228231)) (node (lf 31052353159) (lf 14588952197144) (lf 31052353159) (lf 31052353159)) (node (lf 17071665) (lf 7261197358891048) (lf 17071665) (lf 17071665)) (node (lf 29151847) (lf 58540080) (lf 29151847) (lf 29151847))) (node (node (lf 27560059533) (lf 34142485532) (lf 6696460157996068) (lf 27560059533)) (node (lf 31855037069) (lf 7190826466705432) (lf 31855037069) (lf 31855037069)) (node (lf 54368971) (lf 6415948594047022) (lf 54368971) (lf 54368971)) (node (lf 34288293583) (lf 32002333752) (lf 34288293583) (lf 34288293583))) (node (node (lf 7121154581) (lf 25812566074) (lf 15969252575280) (lf 7121154581)) (node (lf 32662447763) (lf 24174422044) (lf 32662447763) (lf 32662447763)) (node (lf 29718055573) (lf 8951423500331062) (lf 29718055573) (lf 29718055573)) (node (lf 66975467) (lf 11700585649160) (lf 66975467) (lf 66975467))) (node (node (lf 21650814615) (lf 6062589015505936) (lf 21650814615) (lf 21650814615)) (node (lf 8739115545) (lf 11840971626526) (lf 8739115545) (lf 8739115545)) (node (lf 114331) (lf 15343269451784) (lf 114331) (lf 114331)) (node (lf 199979) (lf 6907838048785420) (lf 199979) (lf 199979)))) (node (node (node (lf 4757210232804084740) (lf 13423689620496) (lf 22053691428) (lf 4757210232804084740)) (node (lf 14103629321) (lf 11565288411160) (lf 14103629321) (lf 14103629321)) (node (lf 104131) (lf 8952246255009832) (lf 104131) (lf 104131)) (node (lf 12673603213496360) (lf 15350793013284) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 23526186631) (lf 22591337512) (lf 13078728568868) (lf 23526186631)) (node (lf 14911036943) (lf 11978407427100) (lf 14911036943) (lf 14911036943)) (node (lf 31863445133) (lf 7050091930091566) (lf 31863445133) (lf 31863445133)) (node (lf 64349875) (lf 64084191) (lf 64349875) (lf 64349875))) (node (node (lf 77335) (lf 14044996081728) (lf 13494539814974) (lf 77335)) (node (lf 7664323093) (lf 17479207775260) (lf 7664323093) (lf 7664323093)) (node (lf 60951) (lf 17069842143290) (lf 60951) (lf 60951)) (node (lf 65089) (lf 16373517938696) (lf 65089) (lf 65089))) (node (node (lf 30249665183) (lf 6345026066995216) (lf 30249665183) (lf 30249665183)) (node (lf 30253) (lf 12390727444510) (lf 30253) (lf 30253)) (node (lf 115423) (lf 32807653384) (lf 115423) (lf 115423)) (node (lf 205113) (lf 18811482124) (lf 205113) (lf 205113))))) (node (node (node (node (lf 83591) (lf 221525) (lf 13075775774734) (lf 83591)) (node (lf 5263726381306497570) (lf 13213483693072) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471211567) (lf 8738939655454750) (lf 8471211567) (lf 8471211567)) (node (lf 124645) (lf 29972569102) (lf 124645) (lf 124645))) (node (node (lf 71179) (lf 14044985595928) (lf 61947952) (lf 71179)) (node (lf 87595) (lf 6415533324393496) (lf 87595) (lf 87595)) (node (lf 60661447) (lf 7190141956287532) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 29975158826) (lf 62248619) (lf 62248619))) (node (node (lf 10876100109) (lf 12392902453294) (lf 15965226049574) (lf 10876100109)) (node (lf 32128196263) (lf 14591099686940) (lf 32128196263) (lf 32128196263)) (node (lf 16385086166214) (lf 14042952397876) (lf 16385086166214) (lf 16385086166214)) (node (lf 31780407) (lf 11291504691208) (lf 31780407) (lf 31780407))) (node (node (lf 9857679021583368) (lf 10464695169040) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25683650215) (lf 17069305270300) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 8950875086690368) (lf 23374361) (lf 23374361)) (node (lf 216337) (lf 5991532539160588) (lf 216337) (lf 216337)))) (node (node (node (lf 37032581) (lf 202089) (lf 13490531108884) (lf 37032581)) (node (lf 85543) (lf 8739899849088016) (lf 85543) (lf 85543)) (node (lf 25683648159) (lf 7260510164118568) (lf 25683648159) (lf 25683648159)) (node (lf 26511909) (lf 15346762271764) (lf 26511909) (lf 26511909))) (node (node (lf 6047408653) (lf 25812566044) (lf 15968461967422) (lf 6047408653)) (node (lf 12868139) (lf 7049401782529048) (lf 12868139) (lf 12868139)) (node (lf 31325523593) (lf 7895066353897516) (lf 31325523593) (lf 31325523593)) (node (lf 17074789935) (lf 64077360) (lf 17074789935) (lf 17074789935))) (node (node (lf 21647137417) (lf 17068649934900) (lf 15965762920490) (lf 21647137417)) (node (lf 10699422554935312) (lf 12392873352220) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 109267) (lf 13218583966774) (lf 109267) (lf 109267)) (node (lf 31773241) (lf 11288268785672) (lf 31773241) (lf 31773241))) (node (node (lf 41760395) (lf 12388846811152) (lf 41760395) (lf 41760395)) (node (lf 8739122729) (lf 17488066179100) (lf 8739122729) (lf 8739122729)) (node (lf 65385113) (lf 7473270497516620) (lf 65385113) (lf 65385113)) (node (lf 220447) (lf 11288797267980) (lf 220447) (lf 220447)))) (node (node (node (lf 43848327) (lf 210303) (lf 19885223956) (lf 43848327)) (node (lf 8104935117636742) (lf 5921852599843864) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17068593) (lf 7191378370007080) (lf 17068593) (lf 17068593)) (node (lf 64869095) (lf 58540088) (lf 64869095) (lf 64869095))) (node (node (lf 7189451020506244) (lf 13424767036446) (lf 11704337454116) (lf 7189451020506244)) (node (lf 31720821900) (lf 8738938850148376) (lf 31720821900) (lf 31720821900)) (node (lf 54367883) (lf 7893692232788014) (lf 54367883) (lf 54367883)) (node (lf 34288279215) (lf 29980401726) (lf 34288279215) (lf 34288279215))) (node (node (lf 24333593235) (lf 27431573562) (lf 64084016) (lf 24333593235)) (node (lf 8527149196461202) (lf 14180391872540) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 7755433910044820) (lf 14044563013690) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33349183) (lf 13487288901640) (lf 33349183) (lf 33349183))) (node (node (lf 25677872783) (lf 8736601314180112) (lf 25677872783) (lf 25677872783)) (node (lf 5622748059043647512) (lf 7470927861274654) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 128715) (lf 15346490689544) (lf 128715) (lf 128715)) (node (lf 216367) (lf 8385581687526412) (lf 216367) (lf 216367)))) (node (node (node (lf 27015844487) (lf 26210235408) (lf 22322110502) (lf 27015844487)) (node (lf 7661177353) (lf 7259545943953432) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336398889988) (lf 11980289629228) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 33481412297) (lf 16385209064484) (lf 33481412297) (lf 33481412297))) (node (node (lf 23529856651) (lf 15419379335208) (lf 16793096715300) (lf 23529856651)) (node (lf 8468059663) (lf 13215362726940) (lf 8468059663) (lf 8468059663)) (node (lf 31867640461) (lf 7894516866514990) (lf 31867640461) (lf 31867640461)) (node (lf 8813030826419378) (lf 9638992943112) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185491) (lf 17068653080640) (lf 32798974014) (lf 40185491)) (node (lf 32930883221) (lf 27669328924) (lf 32930883221) (lf 32930883221)) (node (lf 111303) (lf 15421642156090) (lf 111303) (lf 111303)) (node (lf 62017) (lf 8175849306094600) (lf 62017) (lf 62017))) (node (node (lf 30249665169) (lf 7048713514014736) (lf 30249665169) (lf 30249665169)) (node (lf 33309) (lf 6767927609027614) (lf 33309) (lf 33309)) (node (lf 115297) (lf 29972568076) (lf 115297) (lf 115297)) (node (lf 206149) (lf 16244139919372) (lf 206149) (lf 206149)))))) (node (node (node (node (node (lf 9733) (lf 212301) (lf 12253578945550) (lf 9733)) (node (lf 7894515137982608) (lf 8948669620967440) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 97855) (lf 13765120652318) (lf 97855) (lf 97855)) (node (lf 15491736383648) (lf 15348370793484) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 22722974341) (lf 26212317208) (lf 12254925841450) (lf 22722974341)) (node (lf 14105727497) (lf 6345027140737048) (lf 14105727497) (lf 14105727497)) (node (lf 30791801541) (lf 7893279647489068) (lf 30791801541) (lf 30791801541)) (node (lf 33481411273) (lf 15349988228134) (lf 33481411273) (lf 33481411273))) (node (node (lf 27829018247) (lf 12530072972332) (lf 22301138982) (lf 27829018247)) (node (lf 14914706959) (lf 15414394371100) (lf 14914706959) (lf 14914706959)) (node (lf 8318657665534092) (lf 8739766436665390) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 33484556981) (lf 11014210853896) (lf 33484556981) (lf 33484556981))) (node (node (lf 48049811) (lf 15420057501768) (lf 48049811) (lf 48049811)) (node (lf 16791892478100) (lf 13769684058140) (lf 16791892478100) (lf 16791892478100)) (node (lf 114375) (lf 17488066179130) (lf 114375) (lf 114375)) (node (lf 203659) (lf 32784818184) (lf 203659) (lf 203659)))) (node (node (node (lf 83603) (lf 210267) (lf 19079917582) (lf 83603)) (node (lf 30781297317) (lf 17061789070352) (lf 30781297317) (lf 30781297317)) (node (lf 17062196767) (lf 8951420279105566) (lf 17062196767) (lf 17062196767)) (node (lf 118467) (lf 28357193742) (lf 118467) (lf 118467))) (node (node (lf 19682827) (lf 22591328284) (lf 23932739634) (lf 19682827)) (node (lf 5372024290913567754) (lf 8737701899557912) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 9816541705) (lf 8949360573836332) (lf 9816541705) (lf 9816541705)) (node (lf 61707947) (lf 29977240624) (lf 61707947) (lf 61707947))) (node (node (lf 10876099081) (lf 13426113413166) (lf 13491852304426) (lf 10876099081)) (node (lf 16378768215182) (lf 12392604915740) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384841) (lf 17478939341876) (lf 10892384841) (lf 10892384841)) (node (lf 65400503) (lf 21510516744) (lf 65400503) (lf 65400503))) (node (node (lf 29167530633) (lf 6765864145661968) (lf 29167530633) (lf 29167530633)) (node (lf 33201942183) (lf 17069842143260) (lf 33201942183) (lf 33201942183)) (node (lf 23368217) (lf 7895893671979072) (lf 23368217) (lf 23368217)) (node (lf 217369) (lf 11428944694284) (lf 217369) (lf 217369)))) (node (node (node (lf 43326085) (lf 209263) (lf 11289873106964) (lf 43326085)) (node (lf 5299825683971458054) (lf 11977602119704) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17480567057582) (lf 14178781262888) (lf 17480567057582) (lf 17480567057582)) (node (lf 64346853) (lf 15972888006676) (lf 64346853) (lf 64346853))) (node (node (lf 4830535838627795972) (lf 28496930844) (lf 64045136) (lf 4830535838627795972)) (node (lf 12868133) (lf 14039194301464) (lf 12868133) (lf 12868133)) (node (lf 14870436743304) (lf 7895478670761004) (lf 14870436743304) (lf 14870436743304)) (node (lf 62772911) (lf 31733933106) (lf 62772911) (lf 62772911))) (node (node (lf 21512919176) (lf 13770115551286) (lf 31165804592) (lf 21512919176)) (node (lf 7933291059) (lf 14042147085340) (lf 7933291059) (lf 7933291059)) (node (lf 23376455574596) (lf 7190830493237302) (lf 23376455574596) (lf 23376455574596)) (node (lf 17144231350488) (lf 6696456399899656) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 19520230533132) (lf 14038120544272) (lf 19520230533132) (lf 19520230533132)) (node (lf 16255315481) (lf 7259546749259806) (lf 16255315481) (lf 16255315481)) (node (lf 114397) (lf 8952251086848076) (lf 114397) (lf 114397)) (node (lf 208165) (lf 5992769489751052) (lf 208165) (lf 208165)))) (node (node (node (lf 52252295) (lf 219519) (lf 16375128563732) (lf 52252295)) (node (lf 5513169417) (lf 7047752515075096) (lf 5513169417) (lf 5513169417)) (node (lf 99006) (lf 7473128226723880) (lf 99006) (lf 99006)) (node (lf 62770855) (lf 32002359406) (lf 62770855) (lf 62770855))) (node (node (lf 6316368399) (lf 14044987168798) (lf 15964957597732) (lf 6316368399)) (node (lf 6589011471) (lf 8739900922829848) (lf 6589011471) (lf 6589011471)) (node (lf 10891856397) (lf 7893829671742510) (lf 10891856397) (lf 10891856397)) (node (lf 62511336) (lf 31733942340) (lf 62511336) (lf 62511336))) (node (node (lf 28635902613) (lf 30107549754) (lf 13494536666168) (lf 28635902613)) (node (lf 7664330277) (lf 24442858524) (lf 7664330277) (lf 7664330277)) (node (lf 45639) (lf 17480549957690) (lf 45639) (lf 45639)) (node (lf 17557085609182) (lf 12250335175688) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7824008820894862) (lf 6766963657297936) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 15492651) (lf 6415534129699870) (lf 15492651) (lf 15492651)) (node (lf 59095757) (lf 29966233608) (lf 59095757) (lf 59095757)) (node (lf 207153) (lf 13487825772556) (lf 207153) (lf 207153))))) (node (node (node (node (lf 69253) (lf 215375) (lf 11426506755086) (lf 69253)) (node (lf 22051) (lf 8737700825816080) (lf 22051) (lf 22051)) (node (lf 17062723131) (lf 17063668118558) (lf 17062723131) (lf 17062723131)) (node (lf 54885) (lf 15350786721804) (lf 54885) (lf 54885))) (node (node (lf 27022144137) (lf 13423423281176) (lf 15965777612842) (lf 27022144137)) (node (lf 31317118601) (lf 7189452077160472) (lf 31317118601) (lf 31317118601)) (node (lf 8036632260609156) (lf 12392606492716) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61182633) (lf 31733926950) (lf 61182633) (lf 61182633))) (node (node (lf 7259957204161670) (lf 13770112929836) (lf 32792666150) (lf 7259957204161670)) (node (lf 25681548967) (lf 11979749609500) (lf 25681548967) (lf 25681548967)) (node (lf 14919441935) (lf 8740316192483374) (lf 14919441935) (lf 14919441935)) (node (lf 17075377129652) (lf 6272594664233992) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 6414433838244998) (lf 17069861826636) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664854567) (lf 15418957791260) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 7895069038252096) (lf 102039) (lf 102039)) (node (lf 198925) (lf 5780013988191244) (lf 198925) (lf 198925)))) (node (node (node (lf 3412485) (lf 211297) (lf 13488097363982) (lf 3412485)) (node (lf 30783396517) (lf 7894512839983120) (lf 30783396517) (lf 30783396517)) (node (lf 17062190623) (lf 7048854174194728) (lf 17062190623) (lf 17062190623)) (node (lf 120483) (lf 19080716302) (lf 120483) (lf 120483))) (node (node (lf 53287563) (lf 26218093596) (lf 25543343160) (lf 53287563)) (node (lf 11980319310986) (lf 6767789364766744) (lf 11980319310986) (lf 11980319310986)) (node (lf 14112033289) (lf 14591636567084) (lf 14112033289) (lf 14112033289)) (node (lf 31871310509) (lf 28371355696) (lf 31871310509) (lf 31871310509))) (node (node (lf 9575649051678728) (lf 17480965225518) (lf 32793714730) (lf 9575649051678728)) (node (lf 8737021481) (lf 13766999693340) (lf 8737021481) (lf 8737021481)) (node (lf 10892382737) (lf 8738942608244788) (lf 10892382737) (lf 10892382737)) (node (lf 66973367) (lf 15964429144072) (lf 66973367) (lf 66973367))) (node (node (lf 14863981684872) (lf 7469551592681488) (lf 14863981684872) (lf 14863981684872)) (node (lf 16929599868054) (lf 17070110579740) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385173) (lf 8952249476235328) (lf 65385173) (lf 65385173)) (node (lf 215325) (lf 21511565324) (lf 215325) (lf 215325)))) (node (node (node (lf 51726981) (lf 213369) (lf 11427309964308) (lf 51726981)) (node (lf 31052354215) (lf 13214557419544) (lf 31052354215) (lf 31052354215)) (node (lf 17480430476446) (lf 17477328729128) (lf 17480430476446) (lf 17480430476446)) (node (lf 64342693) (lf 29974151206) (lf 64342693) (lf 64342693))) (node (node (lf 27552717451) (lf 33328787484) (lf 5992772710976548) (lf 27552717451)) (node (lf 23264578189) (lf 17062862812184) (lf 23264578189) (lf 23264578189)) (node (lf 15971962423432) (lf 8741140557774892) (lf 15971962423432) (lf 15971962423432)) (node (lf 66969295) (lf 58499128) (lf 66969295) (lf 66969295))) (node (node (lf 47000211) (lf 15419383005238) (lf 31725222960) (lf 47000211)) (node (lf 5516420955041973266) (lf 17065815596060) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 29181184661) (lf 8738942876680246) (lf 29181184661) (lf 29181184661)) (node (lf 33484820696) (lf 11700579357704) (lf 33484820696) (lf 33484820696))) (node (node (lf 10069198377858062) (lf 17061789054992) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 7664325145) (lf 6133921711937566) (lf 7664325145) (lf 7664325145)) (node (lf 113307) (lf 8952252160589908) (lf 113307) (lf 113307)) (node (lf 204071) (lf 6274519346467852) (lf 204071) (lf 204071)))) (node (node (node (lf 9804456457) (lf 13421542128656) (lf 22053675044) (lf 9804456457)) (node (lf 14105727527) (lf 6133646028722200) (lf 14105727527) (lf 14105727527)) (node (lf 35395) (lf 8951009304419368) (lf 35395) (lf 35395)) (node (lf 119401) (lf 29973569572) (lf 119401) (lf 119401))) (node (node (lf 4866635141830415366) (lf 17064349200414) (lf 6697284791723044) (lf 4866635141830415366)) (node (lf 14911036967) (lf 8953893374980120) (lf 14911036967) (lf 14911036967)) (node (lf 22825623914508) (lf 15416541869102) (lf 22825623914508) (lf 22825623914508)) (node (lf 124531) (lf 16386432490600) (lf 124531) (lf 124531))) (node (node (lf 14592728181394) (lf 34134096954) (lf 31165816888) (lf 14592728181394)) (node (lf 7126927893) (lf 14592978742300) (lf 7126927893) (lf 7126927893)) (node (lf 61011) (lf 17481623703610) (lf 61011) (lf 61011)) (node (lf 8989227831901374) (lf 18274611208) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 30241275545) (lf 7892863572529168) (lf 30241275545) (lf 30241275545)) (node (lf 15493661) (lf 8737702704864286) (lf 15493661) (lf 15493661)) (node (lf 48719) (lf 15972884860936) (lf 48719) (lf 48719)) (node (lf 214327) (lf 16374054805516) (lf 214327) (lf 214327))))) (node (node (node (node (lf 99973) (lf 212309) (lf 11701390955534) (lf 99973)) (node (lf 87715) (lf 8738113142679568) (lf 87715) (lf 87715)) (node (lf 8740691487) (lf 7261196016713758) (lf 8740691487) (lf 8740691487)) (node (lf 58987) (lf 31733913612) (lf 58987) (lf 58987))) (node (node (lf 7048439726935172) (lf 26212332568) (lf 25543343152) (lf 7048439726935172)) (node (lf 15965644998792) (lf 8737564460603416) (lf 15965644998792) (lf 15965644998792)) (node (lf 54366919) (lf 8949223134881836) (lf 54366919) (lf 54366919)) (node (lf 29152811) (lf 29975146538) (lf 29152811) (lf 29152811))) (node (node (lf 74257) (lf 15419380383788) (lf 15965226037286) (lf 74257)) (node (lf 32128196267) (lf 13216704909340) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485730830) (lf 8738255413472308) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17075373451444) (lf 9776440286216) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 9857674860046344) (lf 17072546181216) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5588619561984091174) (lf 14183076237340) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 25473621) (lf 7473131447949376) (lf 25473621) (lf 25473621)) (node (lf 206095) (lf 8172551308057612) (lf 206095) (lf 206095)))) (node (node (node (lf 18094597) (lf 220075) (lf 21513658388) (lf 18094597)) (node (lf 8033879178167428) (lf 7472850127589392) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25954180767) (lf 12529508576296) (lf 25954180767) (lf 25954180767)) (node (lf 8530729332999330) (lf 31733914638) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 53302923) (lf 26220194844) (lf 31985818680) (lf 53302923)) (node (lf 16103756350602) (lf 8949220450527256) (lf 16103756350602) (lf 16103756350602)) (node (lf 5912387943877872648) (lf 7191378906877996) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31869737645) (lf 61974064) (lf 31869737645) (lf 31869737645))) (node (node (lf 19499129481) (lf 14594748753972) (lf 16243342474282) (lf 19499129481)) (node (lf 8737018385) (lf 15416273426460) (lf 8737018385) (lf 8737018385)) (node (lf 13040392721) (lf 7473129837336628) (lf 13040392721) (lf 13040392721)) (node (lf 31780457) (lf 5992631513925640) (lf 31780457) (lf 31780457))) (node (node (lf 15481371) (lf 11564209944592) (lf 15481371) (lf 15481371)) (node (lf 7664855593) (lf 17483234322460) (lf 7664855593) (lf 7664855593)) (node (lf 59093657) (lf 8740319682144328) (lf 59093657) (lf 59093657)) (node (lf 215327) (lf 31717398540) (lf 215327) (lf 215327)))) (node (node (node (lf 10231303) (lf 199555) (lf 6697282644239380) (lf 10231303)) (node (lf 6415535501558918) (lf 15413589063704) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33343) (lf 7894516061208616) (lf 33343) (lf 33343)) (node (lf 27577895) (lf 29977296946) (lf 27577895) (lf 27577895))) (node (node (lf 27560057477) (lf 11841668929566) (lf 11429465836580) (lf 27560057477)) (node (lf 23264315532) (lf 7261195211407384) (lf 23264315532) (lf 23264315532)) (node (lf 61709003) (lf 12392874928174) (lf 61709003) (lf 61709003)) (node (lf 34288293551) (lf 64077368) (lf 34288293551) (lf 34288293551))) (node (node (lf 11416121877) (lf 26222821434) (lf 31726798896) (lf 11416121877)) (node (lf 32662972051) (lf 13218315528220) (lf 32662972051) (lf 32662972051)) (node (lf 32941386389) (lf 8952248134058038) (lf 32941386389) (lf 32941386389)) (node (lf 34157225194) (lf 8174474916549640) (lf 34157225194) (lf 34157225194))) (node (node (lf 21650814607) (lf 10877019896848) (lf 21650814607) (lf 21650814607)) (node (lf 16257413673) (lf 7048715393062942) (lf 16257413673) (lf 16257413673)) (node (lf 108235) (lf 15343537888264) (lf 108235) (lf 108235)) (node (lf 203051) (lf 11701122520076) (lf 203051) (lf 203051)))) (node (node (node (lf 4758337232222555140) (lf 12391421077520) (lf 15964972306468) (lf 4758337232222555140)) (node (lf 7663276581) (lf 6766964731039768) (lf 7663276581) (lf 7663276581)) (node (lf 100933) (lf 8953895522463784) (lf 100933) (lf 100933)) (node (lf 65393383) (lf 29973585956) (lf 65393383) (lf 65393383))) (node (node (lf 23529857679) (lf 26216526888) (lf 22032707620) (lf 23529857679)) (node (lf 8468059687) (lf 12390725860380) (lf 8468059687) (lf 8468059687)) (node (lf 31867640517) (lf 7190829419495470) (lf 31867640517) (lf 31867640517)) (node (lf 65924851) (lf 5005819820644360) (lf 65924851) (lf 65924851))) (node (node (lf 8139287) (lf 14594751899712) (lf 8176268870715454) (lf 8139287)) (node (lf 13912597) (lf 25786610716) (lf 13912597) (lf 13912597)) (node (lf 6165082517612825622) (lf 14596199980090) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33354337) (lf 32784805896) (lf 33354337) (lf 33354337))) (node (node (lf 25946305169) (lf 6415394811697168) (lf 25946305169) (lf 25946305169)) (node (lf 30237) (lf 8738115021727774) (lf 30237) (lf 30237)) (node (lf 114383) (lf 15343538936844) (lf 114383) (lf 114383)) (node (lf 198973) (lf 13075512065036) (lf 198973) (lf 198973))))) (node (node (node (node (lf 99975) (lf 210263) (lf 19079913486) (lf 99975)) (node (lf 5263725831013024772) (lf 13763241604112) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8471211551) (lf 8950045889560606) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 15346492262414) (lf 117443) (lf 117443))) (node (node (lf 3938827) (lf 14594741413912) (lf 31985818672) (lf 3938827)) (node (lf 14376787499) (lf 11977605274648) (lf 14376787499) (lf 14376787499)) (node (lf 54365831) (lf 7260510700989484) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 15972893773866) (lf 65920747) (lf 65920747))) (node (node (lf 6581132809) (lf 13424502794286) (lf 32811076646) (lf 6581132809)) (node (lf 32123997839) (lf 15415736553500) (lf 32123997839) (lf 32123997839)) (node (lf 15283559959694) (lf 14180391875636) (lf 15283559959694) (lf 15283559959694)) (node (lf 33353271) (lf 11428943645704) (lf 33353271) (lf 33353271))) (node (node (lf 9857679021582344) (lf 5921439209238544) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25683650199) (lf 17481623703580) (lf 25683650199) (lf 25683650199)) (node (lf 25473609) (lf 7473268886903872) (lf 25473609) (lf 25473609)) (node (lf 220433) (lf 10189285632012) (lf 220433) (lf 220433)))) (node (node (node (lf 39129733) (lf 209257) (lf 21513674772) (lf 39129733)) (node (lf 7394316839) (lf 8953892301238288) (lf 7394316839) (lf 7394316839)) (node (lf 34275684015) (lf 8738253802859560) (lf 34275684015) (lf 34275684015)) (node (lf 62247653) (lf 15347299144724) (lf 62247653) (lf 62247653))) (node (node (lf 10342375949) (lf 26222821404) (lf 26348658756) (lf 10342375949)) (node (lf 6588487181) (lf 7190139271932952) (lf 6588487181) (lf 6588487181)) (node (lf 29178038921) (lf 8739491290320940) (lf 29178038921) (lf 29178038921)) (node (lf 12886153764588590) (lf 29977243698) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 11014615144584) (lf 17480966798388) (lf 32811078698) (lf 11014615144584)) (node (lf 10700453750265872) (lf 12530312829980) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 108227) (lf 14592978744374) (lf 108227) (lf 108227)) (node (lf 31765049) (lf 8174062599686152) (lf 31765049) (lf 31765049))) (node (node (lf 21247108234) (lf 12526286288912) (lf 21247108234) (lf 21247108234)) (node (lf 8739122713) (lf 6415121812836382) (lf 8739122713) (lf 8739122713)) (node (lf 42571) (lf 7895482965728332) (lf 42571) (lf 42571)) (node (lf 198949) (lf 11288799365132) (lf 198949) (lf 198949)))) (node (node (node (lf 52236935) (lf 211867) (lf 32787951636) (lf 52236935)) (node (lf 8104935922943110) (lf 6062590089247768) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33337) (lf 7261747114709032) (lf 33337) (lf 33337)) (node (lf 61198023) (lf 28369829950) (lf 61198023) (lf 61198023))) (node (node (lf 14041896524426) (lf 21918938142) (lf 16240656536612) (lf 14041896524426)) (node (lf 31720818828) (lf 8950045084254232) (lf 31720818828) (lf 31720818828)) (node (lf 8247326714725514) (lf 8738117169211438) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8953285932850350) (lf 15972899016766) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 28628560531) (lf 27691621434) (lf 13080607617074) (lf 28628560531)) (node (lf 16654319568018) (lf 14592710305820) (lf 16654319568018) (lf 16654319568018)) (node (lf 8600134121530516) (lf 14182002491450) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173378055230) (lf 18274607112) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 25677344399) (lf 8947707548285968) (lf 25677344399) (lf 25677344399)) (node (lf 5624718865320142888) (lf 7893140329486366) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 104091) (lf 15346759126024) (lf 104091) (lf 104091)) (node (lf 198961) (lf 16790406059020) (lf 198961) (lf 198961)))) (node (node (node (lf 27017941639) (lf 13426105548816) (lf 22322114598) (lf 27017941639)) (node (lf 14107824677) (lf 7470652178059288) (lf 14107824677) (lf 14107824677)) (node (lf 28642218693) (lf 7048854711065644) (lf 28642218693) (lf 28642218693)) (node (lf 33481412265) (lf 15347303863334) (lf 33481412265) (lf 33481412265))) (node (node (lf 27824823947) (lf 11980317154348) (lf 11704603792422) (lf 27824823947)) (node (lf 14914706987) (lf 13765120637980) (lf 14914706987) (lf 14914706987)) (node (lf 16247378252996) (lf 8738941802938414) (lf 16247378252996) (lf 16247378252996)) (node (lf 33484564181) (lf 9638995040264) (lf 33484564181) (lf 33484564181))) (node (node (lf 41759383) (lf 17480559688768) (lf 16798740697150) (lf 41759383)) (node (lf 32930876053) (lf 28476208156) (lf 32930876053) (lf 32930876053)) (node (lf 126681) (lf 17070915889210) (lf 126681) (lf 126681)) (node (lf 49729) (lf 13487292057608) (lf 49729) (lf 49729))) (node (node (lf 13215790084240) (lf 7189451003418640) (lf 13215790084240) (lf 13215790084240)) (node (lf 27181) (lf 7893827524258846) (lf 27181) (lf 27181)) (node (lf 24202299617360) (lf 15346491738124) (lf 24202299617360) (lf 24202299617360)) (node (lf 213321) (lf 31712124940) (lf 213321) (lf 213321)))))) (node (node (node (node (node (lf 5639) (lf 216397) (lf 21512089614) (lf 5639)) (node (lf 15418974875792) (lf 6345163505949712) (lf 15418974875792) (lf 15418974875792)) (node (lf 8740697655) (lf 14039999607838) (lf 8740697655) (lf 8740697655)) (node (lf 30257297568) (lf 29967282188) (lf 30257297568) (lf 30257297568))) (node (node (lf 22722978441) (lf 13421544225816) (lf 22858985514) (lf 22722978441)) (node (lf 14107824649) (lf 6415395885439000) (lf 14107824649) (lf 14107824649)) (node (lf 8036632798268098) (lf 8737704583912492) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33481411241) (lf 15350793537574) (lf 33481411241) (lf 33481411241))) (node (node (lf 27829026447) (lf 23128208428) (lf 15965226033190) (lf 27829026447)) (node (lf 5442533085787212814) (lf 17063668104220) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 16247378249868) (lf 8950872670771246) (lf 16247378249868) (lf 16247378249868)) (node (lf 33484548789) (lf 5850382196022280) (lf 33484548789) (lf 33484548789))) (node (node (lf 41758343) (lf 17481641819208) (lf 41758343) (lf 41758343)) (node (lf 32796657812) (lf 14044563013660) (lf 32796657812) (lf 32796657812)) (node (lf 126687) (lf 7191381591232576) (lf 126687) (lf 126687)) (node (lf 222127) (lf 32811061256) (lf 222127) (lf 222127)))) (node (node (node (lf 99987) (lf 212315) (lf 15962004811790) (lf 99987)) (node (lf 24337795717) (lf 17474107503632) (lf 24337795717) (lf 24337795717)) (node (lf 8470158879) (lf 11842313803816) (lf 8470158879) (lf 8470158879)) (node (lf 118435) (lf 29967806478) (lf 118435) (lf 118435))) (node (node (lf 37558923) (lf 26216517660) (lf 15966851354674) (lf 37558923)) (node (lf 5372024291182003210) (lf 8948808133663768) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112034313) (lf 13217241789484) (lf 14112034313) (lf 14112034313)) (node (lf 8812479994762410) (lf 55341104) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10884489741) (lf 14594747181102) (lf 22838009898) (lf 10884489741)) (node (lf 16380782793870) (lf 12530044393500) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393805) (lf 7050092735397940) (lf 13040393805) (lf 13040393805)) (node (lf 66973427) (lf 13078211099656) (lf 66973427) (lf 66973427))) (node (node (lf 11015690987656) (lf 7047339124469776) (lf 11015690987656) (lf 11015690987656)) (node (lf 13081309170838) (lf 17482160576540) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765017) (lf 8740318608402496) (lf 31765017) (lf 31765017)) (node (lf 220441) (lf 11703822603276) (lf 220441) (lf 220441)))) (node (node (node (lf 51714693) (lf 218023) (lf 6696320571557908) (lf 51714693)) (node (lf 24607806119) (lf 12389920552984) (lf 24607806119) (lf 24607806119)) (node (lf 17480567057566) (lf 14591099696168) (lf 17480567057566) (lf 17480567057566)) (node (lf 62245573) (lf 31733917716) (lf 62245573) (lf 62245573))) (node (node (lf 4830535840239196682) (lf 28505319452) (lf 31736283240) (lf 4830535840239196682)) (node (lf 6588484109) (lf 14176633779224) (lf 6588484109) (lf 6588484109)) (node (lf 15969948371080) (lf 8739903607184428) (lf 15969948371080) (lf 15969948371080)) (node (lf 66969319) (lf 16385212734514) (lf 66969319) (lf 66969319))) (node (node (lf 13380115) (lf 14044993460278) (lf 31972683824) (lf 13380115)) (node (lf 5514450355327091730) (lf 14179586563100) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 11968745254193172) (lf 7261199237939254) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 33484826856) (lf 11425707740168) (lf 33484826856) (lf 33484826856))) (node (node (lf 81439) (lf 14175560022032) (lf 81439) (lf 81439)) (node (lf 8739121705) (lf 7892865451577374) (lf 8739121705) (lf 8739121705)) (node (lf 113363) (lf 8953900354302028) (lf 113363) (lf 113363)) (node (lf 197927) (lf 11426236222476) (lf 197927) (lf 197927)))) (node (node (node (lf 6977933276680327) (lf 221567) (lf 32811067412) (lf 6977933276680327)) (node (lf 14103629349) (lf 7188490004479000) (lf 14103629349) (lf 14103629349)) (node (lf 50691232) (lf 7895340694935592) (lf 50691232) (lf 50691232)) (node (lf 64868007) (lf 64077472) (lf 64868007) (lf 64868007))) (node (node (lf 10611335695) (lf 14594742986782) (lf 31718400036) (lf 10611335695)) (node (lf 14911036971) (lf 8740313239693336) (lf 14911036971) (lf 14911036971)) (node (lf 22825623917636) (lf 8949360842271790) (lf 22825623917636) (lf 22825623917636)) (node (lf 122092) (lf 32807684164) (lf 122092) (lf 122092))) (node (node (lf 28635900549) (lf 30115938362) (lf 25522371640) (lf 28635900549)) (node (lf 7664330261) (lf 13218583964700) (lf 7664330261) (lf 7664330261)) (node (lf 61017) (lf 14595394670650) (lf 61017) (lf 61017)) (node (lf 17557085600958) (lf 12250341467144) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7824008685366414) (lf 7189176125509648) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17069621) (lf 11978410581022) (lf 17069621) (lf 17069621)) (node (lf 58043085) (lf 15349980363784) (lf 58043085) (lf 58043085)) (node (lf 197939) (lf 18811478028) (lf 197939) (lf 197939))))) (node (node (node (node (lf 71301) (lf 216399) (lf 6696457205206030) (lf 71301)) (node (lf 26147) (lf 8948807059921936) (lf 26147) (lf 26147)) (node (lf 8740695599) (lf 17475986551838) (lf 8740695599) (lf 8740695599)) (node (lf 58981) (lf 28356681740) (lf 58981) (lf 58981))) (node (node (lf 5921439234722948) (lf 13423691717656) (lf 31720030250) (lf 5921439234722948)) (node (lf 31317117577) (lf 7259820821862424) (lf 31317117577) (lf 31317117577)) (node (lf 8036632797480068) (lf 7049267027929132) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33481396905) (lf 16385209588774) (lf 33481396905) (lf 33481396905))) (node (node (lf 7259959083474570) (lf 14182429793324) (lf 12254361707558) (lf 7259959083474570)) (node (lf 23533014671) (lf 12392068042780) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 8952247060316206) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075377121460) (lf 9776433994760) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 78361) (lf 17482178690124) (lf 78361) (lf 78361)) (node (lf 8470687271) (lf 17068231524380) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 8739493974675520) (lf 126615) (lf 126615)) (node (lf 199949) (lf 9776968768524) (lf 199949) (lf 199949)))) (node (node (node (lf 9703941) (lf 213345) (lf 15962004824078) (lf 9703941)) (node (lf 30783392389) (lf 8738937776406544) (lf 30783392389) (lf 30783392389)) (node (lf 25954184879) (lf 12392069621800) (lf 25954184879) (lf 25954184879)) (node (lf 124611) (lf 29967818766) (lf 124611) (lf 124611))) (node (node (lf 40705675) (lf 24201947164) (lf 41984056) (lf 40705675)) (node (lf 16103756617378) (lf 7049264343574552) (lf 16103756617378) (lf 16103756617378)) (node (lf 14114132489) (lf 15416273433644) (lf 14114132489) (lf 14114132489)) (node (lf 62245581) (lf 29981968432) (lf 62245581) (lf 62245581))) (node (node (lf 4902734445166467080) (lf 24201950260) (lf 22838013994) (lf 4902734445166467080)) (node (lf 6589010449) (lf 14041878648860) (lf 6589010449) (lf 6589010449)) (node (lf 13040393745) (lf 8950048842350644) (lf 13040393745) (lf 13040393745)) (node (lf 64868023) (lf 31717396488) (lf 64868023) (lf 64868023))) (node (node (lf 14864921996424) (lf 8736188997316624) (lf 14864921996424) (lf 14864921996424)) (node (lf 16930540702870) (lf 17482429013020) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994457) (lf 8953898743689280) (lf 56994457) (lf 56994457)) (node (lf 220445) (lf 13490529011724) (lf 220445) (lf 220445)))) (node (node (node (lf 69127) (lf 214393) (lf 11702187873300) (lf 69127)) (node (lf 24607805063) (lf 13764315330584) (lf 24607805063) (lf 24607805063)) (node (lf 98881) (lf 7050091124785192) (lf 98881) (lf 98881)) (node (lf 60132005) (lf 29975199786) (lf 60132005) (lf 60132005))) (node (node (lf 27560057483) (lf 33337176092) (lf 11429457447972) (lf 27560057483)) (node (lf 31855040165) (lf 17475181245464) (lf 31855040165) (lf 31855040165)) (node (lf 104011) (lf 8952246791880748) (lf 104011) (lf 104011)) (node (lf 66969263) (lf 31197024312) (lf 66969263) (lf 66969263))) (node (node (lf 7400970914441363) (lf 17066900647990) (lf 32798964784) (lf 7400970914441363)) (node (lf 24609384083) (lf 17478134029340) (lf 24609384083) (lf 24609384083)) (node (lf 32940337813) (lf 8950049110786102) (lf 32940337813) (lf 32940337813)) (node (lf 33484296408) (lf 6696731277808648) (lf 33484296408) (lf 33484296408))) (node (node (lf 10069198377856014) (lf 17474107488272) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16255314473) (lf 6345027946043422) (lf 16255314473) (lf 16255314473)) (node (lf 114379) (lf 8953901428043860) (lf 114379) (lf 114379)) (node (lf 208167) (lf 11701116228620) (lf 208167) (lf 208167)))) (node (node (node (lf 9808650761) (lf 11841665259536) (lf 12254120535076) (lf 9808650761)) (node (lf 7661178377) (lf 6344752262828056) (lf 7661178377) (lf 7661178377)) (node (lf 101059) (lf 8951421621282856) (lf 101059) (lf 101059)) (node (lf 16267907625) (lf 29973573668) (lf 16267907625) (lf 16267907625))) (node (node (lf 23526186635) (lf 13423695911976) (lf 12254099563556) (lf 23526186635)) (node (lf 8468585999) (lf 11566088993820) (lf 8468585999) (lf 8468585999)) (node (lf 31863445189) (lf 17065815602222) (lf 31863445189) (lf 31863445189)) (node (lf 64875251) (lf 32810057320) (lf 64875251) (lf 64875251))) (node (node (lf 14592727393412) (lf 34142485562) (lf 32809996344) (lf 14592727393412)) (node (lf 14969381) (lf 15417615608860) (lf 14969381) (lf 14969381)) (node (lf 42519) (lf 14595931543610) (lf 42519) (lf 42519)) (node (lf 65145) (lf 15961199505416) (lf 65145) (lf 65145))) (node (node (lf 25946308241) (lf 8948394743058448) (lf 25946308241) (lf 25946308241)) (node (lf 30261) (lf 8948808938970142) (lf 30261) (lf 30261)) (node (lf 65119) (lf 31733911560) (lf 65119) (lf 65119)) (node (lf 219447) (lf 32785850380) (lf 219447) (lf 219447))))) (node (node (node (node (lf 71303) (lf 214357) (lf 8174475721856014) (lf 71303)) (node (lf 91811) (lf 8949219376785424) (lf 91811) (lf 91811)) (node (lf 17062723119) (lf 7472302250819614) (lf 17062723119) (lf 17062723119)) (node (lf 118501) (lf 16385202773004) (lf 118501) (lf 118501))) (node (node (lf 7048439728771718) (lf 13426107645976) (lf 41984048) (lf 7048439728771718)) (node (lf 31182900360) (lf 8948670694709272) (lf 31182900360) (lf 31182900360)) (node (lf 60658375) (lf 12530045447212) (lf 60658375) (lf 60658375)) (node (lf 62773995) (lf 15349989276714) (lf 62773995) (lf 62773995))) (node (node (lf 2285640201) (lf 17065558470700) (lf 31718928422) (lf 2285640201)) (node (lf 32123999887) (lf 13766462820380) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853350202382) (lf 13218315531316) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 126583) (lf 10188750858248) (lf 126583) (lf 126583))) (node (node (lf 9857679021583380) (lf 17484863044704) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 5588619561984091158) (lf 14595394670620) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374409) (lf 7895343916161088) (lf 23374409) (lf 23374409)) (node (lf 211217) (lf 16236892134412) (lf 211217) (lf 211217)))) (node (node (node (lf 9710085) (lf 221537) (lf 12253580518420) (lf 9710085)) (node (lf 8034428933981316) (lf 7895337473710096) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34276212399) (lf 6767928951204904) (lf 34276212399) (lf 34276212399)) (node (lf 117349) (lf 16385203297294) (lf 117349) (lf 117349))) (node (node (lf 7118946179815563) (lf 42759196) (lf 64045112) (lf 7118946179815563)) (node (lf 88621) (lf 12527361092632) (lf 88621) (lf 88621)) (node (lf 5912387943877871624) (lf 7261747651579948) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16317982808236) (lf 61980208) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21647138445) (lf 15417364758580) (lf 13491855460394) (lf 21647138445)) (node (lf 5478632320136138768) (lf 17065547159580) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 13040390673) (lf 8739904680926260) (lf 13040390673) (lf 13040390673)) (node (lf 31780409) (lf 11288260397064) (lf 31780409) (lf 31780409))) (node (node (lf 15482395) (lf 11839088900112) (lf 15482395) (lf 15482395)) (node (lf 7664855577) (lf 17072526508060) (lf 7664855577) (lf 7664855577)) (node (lf 65385161) (lf 8951425916250184) (lf 65385161) (lf 65385161)) (node (lf 217375) (lf 32791140364) (lf 217375) (lf 217375)))) (node (node (node (lf 37556871) (lf 201607) (lf 12251952079892) (lf 37556871)) (node (lf 8104935923207842) (lf 17062862796824) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740696625) (lf 8738940997632040) (lf 8740696625) (lf 8740696625)) (node (lf 29150759) (lf 41985592) (lf 29150759) (lf 29150759))) (node (node (lf 11839114384516) (lf 13423424854046) (lf 8174203796737060) (lf 11839114384516)) (node (lf 31720821924) (lf 7472301445513240) (lf 31720821924) (lf 31720821924)) (node (lf 53843595) (lf 6767792317556782) (lf 53843595) (lf 53843595)) (node (lf 34288291535) (lf 15350799829054) (lf 34288291535) (lf 34288291535))) (node (node (lf 11422413333) (lf 26886311994) (lf 31165816880) (lf 11422413333)) (node (lf 12531150963858) (lf 13768073439260) (lf 12531150963858) (lf 12531150963858)) (node (lf 32939281045) (lf 8953897401511990) (lf 32939281045) (lf 32939281045)) (node (lf 130687) (lf 18268315656) (lf 130687) (lf 130687))) (node (node (lf 25677872795) (lf 6766276462525456) (lf 25677872795) (lf 25677872795)) (node (lf 16257413657) (lf 7189452882466846) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 15344343197704) (lf 128723) (lf 128723)) (node (lf 207147) (lf 8174475453420556) (lf 207147) (lf 207147)))) (node (node (node (lf 20573393543) (lf 13424763366416) (lf 31718457380) (lf 20573393543)) (node (lf 6587435529) (lf 7048439709847576) (lf 6587435529) (lf 6587435529)) (node (lf 11428729413) (lf 6345167264046124) (lf 11428729413) (lf 11428729413)) (node (lf 61198025) (lf 15972892200996) (lf 61198025) (lf 61198025))) (node (node (lf 27824824975) (lf 13426111840296) (lf 15964957601828) (lf 27824824975)) (node (lf 6319525391) (lf 12528165338140) (lf 6319525391) (lf 6319525391)) (node (lf 29715958413) (lf 7261198164197422) (lf 29715958413) (lf 29715958413)) (node (lf 64874163) (lf 11013942417416) (lf 64874163) (lf 64874163))) (node (node (lf 14430743) (lf 15418975371328) (lf 16793908840510) (lf 14430743)) (node (lf 24340417173) (lf 26862449692) (lf 24340417173) (lf 24340417173)) (node (lf 111315) (lf 15420836846650) (lf 111315) (lf 111315)) (node (lf 33342017) (lf 6909211901459464) (lf 33342017) (lf 33342017))) (node (node (lf 30241272465) (lf 11839092578320) (lf 30241272465) (lf 30241272465)) (node (lf 33333) (lf 8949221255833630) (lf 33333) (lf 33333)) (node (lf 130783) (lf 15344344246284) (lf 130783) (lf 130783)) (node (lf 209815) (lf 16793090423820) (lf 209815) (lf 209815))))) (node (node (node (node (lf 75403) (lf 214359) (lf 15962004807694) (lf 75403)) (node (lf 5263726381305709572) (lf 14038120559632) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17062196791) (lf 7473126884546590) (lf 17062196791) (lf 17062196791)) (node (lf 117411) (lf 15346760698894) (lf 117411) (lf 117411))) (node (node (lf 11278859) (lf 15419375140888) (lf 64045104) (lf 11278859)) (node (lf 5370334616419582986) (lf 6767377047903256) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8106588688450694) (lf 7471616935095340) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 31733929002) (lf 62772939) (lf 62772939))) (node (node (lf 10876100105) (lf 13424771230766) (lf 12254897004586) (lf 10876100105)) (node (lf 32128196239) (lf 17065010286620) (lf 32128196239) (lf 32128196239)) (node (lf 16385086166158) (lf 14592710308916) (lf 16385086166158) (lf 16385086166158)) (node (lf 65400563) (lf 11703821554696) (lf 65400563) (lf 65400563))) (node (node (lf 21649239701) (lf 6062176698642448) (lf 21649239701) (lf 21649239701)) (node (lf 33201942195) (lf 14183613110300) (lf 33201942195) (lf 33201942195)) (node (lf 31769177) (lf 7895481355115584) (lf 31769177) (lf 31769177)) (node (lf 211225) (lf 6906326220285964) (lf 211225) (lf 211225)))) (node (node (node (lf 43324037) (lf 197999) (lf 15964432289812) (lf 43324037)) (node (lf 5298136284355380230) (lf 10878086297624) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34275683999) (lf 8949360036965416) (lf 34275683999) (lf 34275683999)) (node (lf 64344805) (lf 29969375252) (lf 64344805) (lf 64344805))) (node (node (lf 10346570253) (lf 26894700572) (lf 31180509264) (lf 10346570253)) (node (lf 11818533) (lf 8738251655375896) (lf 11818533) (lf 11818533)) (node (lf 31325522569) (lf 7473128763594796) (lf 31325522569) (lf 31325522569)) (node (lf 12885122300288046) (lf 15349991373874) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 19498866824) (lf 24470385718) (lf 25517649968) (lf 19498866824)) (node (lf 10700453750263824) (lf 23369112604) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 124627) (lf 15417615610934) (lf 124627) (lf 124627)) (node (lf 13237654827085880) (lf 5992768952880136) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 3899402765) (lf 19342571536) (lf 3899402765) (lf 3899402765)) (node (lf 16257413687) (lf 11566093717534) (lf 16257413687) (lf 16257413687)) (node (lf 42523) (lf 7895895282591820) (lf 42523) (lf 42523)) (node (lf 199973) (lf 11288805656588) (lf 199973) (lf 199973)))) (node (node (node (lf 43851399) (lf 213375) (lf 13076585806868) (lf 43851399)) (node (lf 86569) (lf 6132958833949720) (lf 86569) (lf 86569)) (node (lf 33329) (lf 7472853348814888) (lf 33329) (lf 33329)) (node (lf 61197991) (lf 29980442686) (lf 61197991) (lf 61197991))) (node (node (lf 14041895736452) (lf 26213905438) (lf 22026412068) (lf 14041895736452)) (node (lf 89647) (lf 7472851201331224) (lf 89647) (lf 89647)) (node (lf 105037) (lf 12530313882670) (lf 105037) (lf 105037)) (node (lf 62773993) (lf 31733939262) (lf 62773993) (lf 62773993))) (node (node (lf 28635900563) (lf 27700010042) (lf 23911755826) (lf 28635900563)) (node (lf 16654588003474) (lf 15417347172380) (lf 16654588003474) (lf 16654588003474)) (node (lf 8599858840176788) (lf 14594320924730) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34291445439) (lf 15961199501320) (lf 34291445439) (lf 34291445439))) (node (node (lf 7821947101064334) (lf 6133644954980368) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5624718865319612440) (lf 8737565265909790) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 128667) (lf 15347295998984) (lf 128667) (lf 128667)) (node (lf 201009) (lf 12250870472716) (lf 201009) (lf 201009)))) (node (node (node (lf 27022135943) (lf 13770105589776) (lf 22322126886) (lf 27022135943)) (node (lf 14103628297) (lf 8737289582694424) (lf 14103628297) (lf 14103628297)) (node (lf 27567426181) (lf 7189592200469548) (lf 27567426181) (lf 27567426181)) (node (lf 65393381) (lf 29974093862) (lf 65393381) (lf 65393381))) (node (node (lf 27829018251) (lf 13423696960556) (lf 11704605889574) (lf 27829018251)) (node (lf 14910510607) (lf 14039999593500) (lf 14910510607) (lf 14910510607)) (node (lf 15145852569740) (lf 8950048037044270) (lf 15145852569740) (lf 15145852569740)) (node (lf 33484564149) (lf 6694669693491208) (lf 33484564149) (lf 33484564149))) (node (node (lf 40185479) (lf 17480969944128) (lf 32800546884) (lf 40185479)) (node (lf 24340154516) (lf 30089966620) (lf 24340154516) (lf 24340154516)) (node (lf 111255) (lf 17483234322490) (lf 111255) (lf 111255)) (node (lf 31769153) (lf 15961199517704) (lf 31769153) (lf 31769153))) (node (node (lf 15414813339792) (lf 7259819748120592) (lf 15414813339792) (lf 15414813339792)) (node (lf 27165) (lf 8738252460682270) (lf 27165) (lf 27165)) (node (lf 30257033889) (lf 15346760174604) (lf 30257033889) (lf 30257033889)) (node (lf 214345) (lf 32785866764) (lf 214345) (lf 214345)))))) (node (node (node (node (node (lf 9735) (lf 210255) (lf 21512101902) (lf 9735)) (node (lf 18979) (lf 6767375974161424) (lf 18979) (lf 18979)) (node (lf 8740697647) (lf 14589757518878) (lf 8740697647) (lf 8740697647)) (node (lf 30257295520) (lf 14525347691532) (lf 30257295520) (lf 30257295520))) (node (node (lf 27017945737) (lf 13422886408216) (lf 13079559568426) (lf 27017945737)) (node (lf 22726658697) (lf 11840166320152) (lf 22726658697) (lf 22726658697)) (node (lf 7473132551373956) (lf 8948810818018348) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65393353) (lf 29974110246) (lf 65393353) (lf 65393353))) (node (node (lf 6132957785691270) (lf 26217575468) (lf 31718924326) (lf 6132957785691270)) (node (lf 5444222897855679502) (lf 17475986537500) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 106063) (lf 8739903875619886) (lf 106063) (lf 106063)) (node (lf 32943483573) (lf 5991119685426184) (lf 32943483573) (lf 32943483573))) (node (node (lf 48053911) (lf 14595952257100) (lf 48053911) (lf 48053911)) (node (lf 93751) (lf 14182002491420) (lf 93751) (lf 93751)) (node (lf 114327) (lf 7261750335934528) (lf 114327) (lf 114327)) (node (lf 201993) (lf 5217064030575628) (lf 201993) (lf 201993)))) (node (node (node (lf 6836920372497540) (lf 215387) (lf 32786378766) (lf 6836920372497540)) (node (lf 30783394469) (lf 7050087903559696) (lf 30783394469) (lf 30783394469)) (node (lf 17062194735) (lf 11979752758312) (lf 17062194735) (lf 17062194735)) (node (lf 124651) (lf 15349981936654) (lf 124651) (lf 124651))) (node (node (lf 40704651) (lf 23128201244) (lf 31722127410) (lf 40704651)) (node (lf 23533541003) (lf 6415945641256984) (lf 23533541003) (lf 23533541003)) (node (lf 14114132549) (lf 13766999700524) (lf 14114132549) (lf 14114132549)) (node (lf 62248653) (lf 58486832) (lf 62248653) (lf 62248653))) (node (node (lf 10884489737) (lf 15419380908078) (lf 15965762904106) (lf 10884489737)) (node (lf 16380782791822) (lf 23100676124) (lf 16380782791822) (lf 16380782791822)) (node (lf 10892384785) (lf 7190830224801844) (lf 10892384785) (lf 10892384785)) (node (lf 64874167) (lf 13490527963144) (lf 64874167) (lf 64874167))) (node (node (lf 7610840062175368) (lf 7188076613873680) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16930540709030) (lf 14596199980060) (lf 16930540709030) (lf 16930540709030)) (node (lf 59093717) (lf 8951424842508352) (lf 59093717) (lf 59093717)) (node (lf 211229) (lf 21511561228) (lf 211229) (lf 211229)))) (node (node (node (lf 43330181) (lf 203659) (lf 11289879398420) (lf 43330181)) (node (lf 23532490375) (lf 12527360030744) (lf 23532490375) (lf 23532490375)) (node (lf 17480567053470) (lf 15415736562728) (lf 17480567053470) (lf 17480567053470)) (node (lf 62245541) (lf 29973626916) (lf 62245541) (lf 62245541))) (node (node (lf 4830535840239196676) (lf 30107549724) (lf 16386415975528) (lf 4830535840239196676)) (node (lf 12868109) (lf 14588952212504) (lf 12868109) (lf 12868109)) (node (lf 8177644761352328) (lf 7895890987624492) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62770895) (lf 29980392504) (lf 62770895) (lf 62770895))) (node (node (lf 39660179) (lf 14594749278262) (lf 63991856) (lf 39660179)) (node (lf 5516420955310679586) (lf 14591904996380) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 23376455574548) (lf 7472305472045110) (lf 23376455574548) (lf 23376455574548)) (node (lf 33484826840) (lf 8174200038640648) (lf 33484826840) (lf 33484826840))) (node (node (lf 10069194215795726) (lf 14587878455312) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739121689) (lf 8737290388000798) (lf 8739121689) (lf 8739121689)) (node (lf 113355) (lf 8740320487450702) (lf 113355) (lf 113355)) (node (lf 200999) (lf 11426238319628) (lf 200999) (lf 200999)))) (node (node (node (lf 70153) (lf 13420736819216) (lf 11429486808100) (lf 70153)) (node (lf 7663276583) (lf 7469964983286808) (lf 7663276583) (lf 7663276583)) (node (lf 50691232) (lf 8950871865464872) (lf 50691232) (lf 50691232)) (node (lf 60657319) (lf 15346766466084) (lf 60657319) (lf 60657319))) (node (node (lf 10615529999) (lf 15415081746462) (lf 32792141860) (lf 10615529999)) (node (lf 8468586023) (lf 8951419473799192) (lf 8468586023) (lf 8468586023)) (node (lf 11686719445829644) (lf 13217510224942) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 122088) (lf 32002333776) (lf 122088) (lf 122088))) (node (node (lf 12389946041476) (lf 33328787514) (lf 32798964792) (lf 12389946041476)) (node (lf 13919781) (lf 13768341875740) (lf 13919781) (lf 13919781)) (node (lf 45591) (lf 15420031537210) (lf 45591) (lf 45591)) (node (lf 17557083503806) (lf 13074970472456) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 21650813585) (lf 7259544870211600) (lf 21650813585) (lf 21650813585)) (node (lf 17069597) (lf 6767377853209630) (lf 17069597) (lf 17069597)) (node (lf 114271) (lf 28355633160) (lf 114271) (lf 114271)) (node (lf 202035) (lf 15961736372236) (lf 202035) (lf 202035))))) (node (node (node (node (lf 75397) (lf 221519) (lf 8174200843947022) (lf 75397)) (node (lf 84643) (lf 12388848396304) (lf 84643) (lf 84643)) (node (lf 8740695583) (lf 7050089782607902) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 29967294476) (lf 54887) (lf 54887))) (node (node (lf 7047339141565572) (lf 13424497027096) (lf 23932724272) (lf 7047339141565572)) (node (lf 22726396040) (lf 7470927055968280) (lf 22726396040) (lf 22726396040)) (node (lf 101959) (lf 7260373262034988) (lf 101959) (lf 101959)) (node (lf 8741766846058664) (lf 32807668774) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7259959083474566) (lf 14594746656812) (lf 13078997004326) (lf 7259959083474566)) (node (lf 32123999911) (lf 12529507520540) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 12531119189044) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8742593090398388) (lf 6694807132445704) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 7656974857) (lf 17483252431956) (lf 7656974857) (lf 7656974857)) (node (lf 8470160935) (lf 17480549957660) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 8950600208781376) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 206093) (lf 6694807669316620) (lf 206093) (lf 206093)))) (node (node (node (lf 5511685) (lf 215393) (lf 16248972300302) (lf 5511685)) (node (lf 6345029317903492) (lf 8950044010512400) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 25954184863) (lf 6767791512250408) (lf 25954184863) (lf 25954184863)) (node (lf 124579) (lf 15971275821070) (lf 124579) (lf 124579))) (node (node (lf 44899979) (lf 26219669532) (lf 31180509240) (lf 44899979)) (node (lf 8245123388097674) (lf 7893689279997976) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872708) (lf 17065547166764) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245549) (lf 58499120) (lf 62245549) (lf 62245549))) (node (node (lf 9575653213215752) (lf 26219672628) (lf 15965762908202) (lf 9575653213215752)) (node (lf 8737021457) (lf 14179318126620) (lf 8737021457) (lf 8737021457)) (node (lf 13040392777) (lf 7261748725321780) (lf 13040392777) (lf 13040392777)) (node (lf 8953906156129462) (lf 32791138312) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14864921995400) (lf 8947295231422480) (lf 14864921995400) (lf 14864921995400)) (node (lf 8668436843023510) (lf 15421642156060) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093705) (lf 7473132521691208) (lf 59093705) (lf 59093705)) (node (lf 210207) (lf 21511577612) (lf 210207) (lf 210207)))) (node (node (node (lf 3936775) (lf 215971) (lf 19878928404) (lf 3936775)) (node (lf 31052357287) (lf 14039194286104) (lf 31052357287) (lf 31052357287)) (node (lf 17071673) (lf 7190828614189096) (lf 17071673) (lf 17071673)) (node (lf 118375) (lf 55394352) (lf 118375) (lf 118375))) (node (node (lf 23257750149) (lf 34134096924) (lf 11429459545124) (lf 23257750149)) (node (lf 31855040141) (lf 7050088977301528) (lf 31855040141) (lf 31855040141)) (node (lf 20748875) (lf 8953896059334700) (lf 20748875) (lf 20748875)) (node (lf 62758575) (lf 61980216) (lf 62758575) (lf 62758575))) (node (node (lf 76309) (lf 17480967322678) (lf 26327681072) (lf 76309)) (node (lf 32662973107) (lf 12531118139420) (lf 32662973107) (lf 32662973107)) (node (lf 32941386437) (lf 7473130105772086) (lf 32941386437) (lf 32941386437)) (node (lf 66975475) (lf 6907837511914504) (lf 66975475) (lf 66975475))) (node (node (lf 5155429569463331854) (lf 5921851526102032) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255314457) (lf 6415396690745374) (lf 16255314457) (lf 16255314457)) (node (lf 128735) (lf 8953903038656608) (lf 128735) (lf 128735)) (node (lf 197931) (lf 6696731814679564) (lf 197931) (lf 197931)))) (node (node (node (lf 9808654857) (lf 13423421184016) (lf 22053679140) (lf 9808654857)) (node (lf 14107824679) (lf 6415121007530008) (lf 14107824679) (lf 14107824679)) (node (lf 102083) (lf 8741140020903976) (lf 102083) (lf 102083)) (node (lf 12674634408839208) (lf 15349987703844) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27821153931) (lf 13424769657896) (lf 16791486096420) (lf 27821153931)) (node (lf 14914708015) (lf 11840967949340) (lf 14914708015) (lf 14914708015)) (node (lf 27567950477) (lf 17478134035502) (lf 27567950477) (lf 27567950477)) (node (lf 65923827) (lf 32005799534) (lf 65923827) (lf 65923827))) (node (node (lf 14592728181380) (lf 13770118172736) (lf 64084024) (lf 14592728181380)) (node (lf 14969365) (lf 17066889341980) (lf 14969365) (lf 14969365)) (node (lf 36375) (lf 15420568410170) (lf 36375) (lf 36375)) (node (lf 65121) (lf 31711064072) (lf 65121) (lf 65121))) (node (node (lf 30241275537) (lf 6133919832889360) (lf 30241275537) (lf 30241275537)) (node (lf 15489565) (lf 6415946446563358) (lf 15489565) (lf 15489565)) (node (lf 48671) (lf 16385201724424) (lf 48671) (lf 48671)) (node (lf 198969) (lf 13075507343372) (lf 198969) (lf 198969))))) (node (node (node (node (lf 75399) (lf 217429) (lf 19073622030) (lf 75399)) (node (lf 5262036981152760836) (lf 6767925729979408) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17062723103) (lf 7894514719031326) (lf 17062723103) (lf 17062723103)) (node (lf 120549) (lf 32807655436) (lf 120549) (lf 120549))) (node (node (lf 7048439728771716) (lf 13770107686936) (lf 31180509232) (lf 7048439728771716)) (node (lf 31182899336) (lf 6345164579691544) (lf 31182899336) (lf 31182899336)) (node (lf 52792967) (lf 7049404466883628) (lf 52792967) (lf 52792967)) (node (lf 65919723) (lf 15350794586154) (lf 65919723) (lf 65919723))) (node (node (lf 6581132813) (lf 17068647837740) (lf 32792670246) (lf 6581132813)) (node (lf 25681546895) (lf 14041341775900) (lf 25681546895) (lf 25681546895)) (node (lf 32132402831) (lf 13768073442356) (lf 32132402831) (lf 32132402831)) (node (lf 33354359) (lf 10188757149704) (lf 33354359) (lf 33354359))) (node (node (lf 5047131659050690568) (lf 17488084270200) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984085014) (lf 15420031537180) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765077) (lf 8739768852584512) (lf 31765077) (lf 31765077)) (node (lf 215313) (lf 11015017211916) (lf 215313) (lf 215313)))) (node (node (node (lf 18106885) (lf 201065) (lf 21513662484) (lf 18106885)) (node (lf 8034429470852228) (lf 8739762410133520) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34276212383) (lf 7049403930012712) (lf 34276212383) (lf 34276212383)) (node (lf 27576869) (lf 29972572180) (lf 27576869) (lf 27576869))) (node (node (lf 72205) (lf 51147804) (lf 25543352382) (lf 72205)) (node (lf 6588487205) (lf 6767926803721240) (lf 6588487205) (lf 6588487205)) (node (lf 27030030985) (lf 7472853885685804) (lf 27030030985) (lf 27030030985)) (node (lf 122479) (lf 32002333744) (lf 122479) (lf 122479))) (node (node (lf 21647138441) (lf 17066632212532) (lf 8176266186360874) (lf 21647138441)) (node (lf 10700453750265896) (lf 17477865592860) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 43603) (lf 8953897133076532) (lf 43603) (lf 43603)) (node (lf 16271594041) (lf 11288262494216) (lf 16271594041) (lf 16271594041))) (node (node (lf 41760403) (lf 11976528377872) (lf 41760403) (lf 41760403)) (node (lf 16255315509) (lf 17484844941340) (lf 16255315509) (lf 16255315509)) (node (lf 56988313) (lf 8952250549977160) (lf 56988313) (lf 56988313)) (node (lf 218399) (lf 5992632050796556) (lf 218399) (lf 218399)))) (node (node (node (lf 39654023) (lf 213919) (lf 13076581085204) (lf 39654023)) (node (lf 8104385361822854) (lf 17475181230104) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17071665) (lf 8950047231737896) (lf 17071665) (lf 17071665)) (node (lf 62771943) (lf 55394360) (lf 62771943) (lf 62771943))) (node (node (lf 14038137640068) (lf 12528863702046) (lf 11704335356964) (lf 14038137640068)) (node (lf 16241060825228) (lf 7894513913724952) (lf 16241060825228) (lf 16241060825228)) (node (lf 61710027) (lf 7049267296364590) (lf 61710027) (lf 61710027)) (node (lf 34288291503) (lf 25523167294) (lf 34288291503) (lf 34288291503))) (node (node (lf 11422415381) (lf 26894700602) (lf 61906992) (lf 11422415381)) (node (lf 16654588274338) (lf 14042952394780) (lf 16654588274338) (lf 16654588274338)) (node (lf 8600134121530564) (lf 13769684058170) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353327) (lf 13074970468360) (lf 33353327) (lf 33353327))) (node (node (lf 21650812559) (lf 7188488930737168) (lf 21650812559) (lf 21650812559)) (node (lf 16255308313) (lf 7259821627168798) (lf 16255308313) (lf 16255308313)) (node (lf 108187) (lf 29972566024) (lf 108187) (lf 108187)) (node (lf 208171) (lf 16240650245132) (lf 208171) (lf 208171)))) (node (node (node (lf 22720877191) (lf 21915268112) (lf 32792199204) (lf 22720877191)) (node (lf 14105727525) (lf 7189177199251480) (lf 14105727525) (lf 14105727525)) (node (lf 5840188786643076100) (lf 6415536008748076) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197993) (lf 31733925924) (lf 61197993) (lf 61197993))) (node (node (lf 27829019279) (lf 13770111881256) (lf 32792145956) (lf 27829019279)) (node (lf 14910510631) (lf 21221620764) (lf 14910510631) (lf 14910510631)) (node (lf 31863442061) (lf 7472304398303278) (lf 31863442061) (lf 31863442061)) (node (lf 65922739) (lf 5990982246471688) (lf 65922739) (lf 65922739))) (node (node (lf 14433815) (lf 15419385626688) (lf 15968447275070) (lf 14433815)) (node (lf 32930883237) (lf 27400369180) (lf 32930883237) (lf 32930883237)) (node (lf 114393) (lf 17070110579770) (lf 114393) (lf 114393)) (node (lf 62049) (lf 13074975194120) (lf 62049) (lf 62049))) (node (node (lf 30249665177) (lf 6767238535206928) (lf 30249665177) (lf 30249665177)) (node (lf 33325) (lf 12528166399006) (lf 33325) (lf 33325)) (node (lf 114335) (lf 28361955340) (lf 114335) (lf 114335)) (node (lf 222127) (lf 13487828928524) (lf 222127) (lf 222127))))) (node (node (node (node (lf 83595) (lf 217431) (lf 31712632846) (lf 83595)) (node (lf 24338846373) (lf 14587878470672) (lf 24338846373) (lf 24338846373)) (node (lf 8471207455) (lf 8739901728136222) (lf 8471207455) (lf 8471207455)) (node (lf 120551) (lf 15347297571854) (lf 120551) (lf 120551))) (node (node (lf 11279883) (lf 17480959458328) (lf 23932727346) (lf 11279883)) (node (lf 5372024291182269986) (lf 7048852026711064) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102985) (lf 7893829403307052) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 16385210637354) (lf 62772907) (lf 62772907))) (node (node (lf 10884489743) (lf 23396643886) (lf 22831718442) (lf 10884489743)) (node (lf 13080233331854) (lf 17477328719900) (lf 13080233331854) (lf 13080233331854)) (node (lf 16385086164110) (lf 15417347175476) (lf 16385086164110) (lf 16385086164110)) (node (lf 66974455) (lf 21510512648) (lf 66974455) (lf 66974455))) (node (node (lf 21649239689) (lf 6132545443344400) (lf 21649239689) (lf 21649239689)) (node (lf 24608853655) (lf 14595931543580) (lf 24608853655) (lf 24608853655)) (node (lf 25473561) (lf 8739906291539008) (lf 25473561) (lf 25473561)) (node (lf 213273) (lf 10189294020620) (lf 213273) (lf 213273)))) (node (node (node (lf 51712645) (lf 201071) (lf 11289871009812) (lf 51712645)) (node (lf 5299825684777029154) (lf 11565283686424) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34275679903) (lf 13216704918568) (lf 34275679903) (lf 34275679903)) (node (lf 61196997) (lf 29969379348) (lf 61196997) (lf 61196997))) (node (node (lf 10346576397) (lf 27431573532) (lf 61947984) (lf 10346576397)) (node (lf 6051088909) (lf 13214557434904) (lf 6051088909) (lf 6051088909)) (node (lf 31329718921) (lf 7895341231806508) (lf 31329718921) (lf 31329718921)) (node (lf 66969323) (lf 15350796683314) (lf 66969323) (lf 66969323))) (node (node (lf 21512920204) (lf 26220196918) (lf 26324529200) (lf 21512920204)) (node (lf 10700453749739536) (lf 13217510218780) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 108179) (lf 17066889344054) (lf 108179) (lf 108179)) (node (lf 33485089513) (lf 11425699351560) (lf 33485089513) (lf 33485089513))) (node (node (lf 7616021) (lf 13213483677712) (lf 7616021) (lf 7616021)) (node (lf 7664849433) (lf 7048440515153950) (lf 7664849433) (lf 7664849433)) (node (lf 38427) (lf 8740320219015244) (lf 38427) (lf 38427)) (node (lf 202021) (lf 16239844935692) (lf 202021) (lf 202021)))) (node (node (node (lf 52240007) (lf 215423) (lf 16793092520980) (lf 52240007)) (node (lf 6587436581) (lf 10878093638680) (lf 6587436581) (lf 6587436581)) (node (lf 17068593) (lf 7895065817026600) (lf 17068593) (lf 17068593)) (node (lf 64872167) (lf 31197053032) (lf 64872167) (lf 64872167))) (node (node (lf 14041896524420) (lf 13426109218846) (lf 13078728564772) (lf 14041896524420)) (node (lf 6589011495) (lf 8739488605966360) (lf 6589011495) (lf 6589011495)) (node (lf 10891859469) (lf 6767929756511278) (lf 10891859469) (lf 10891859469)) (node (lf 62511336) (lf 16385215880254) (lf 62511336) (lf 62511336))) (node (node (lf 24333593221) (lf 28496930874) (lf 32795815986) (lf 24333593221)) (node (lf 92725) (lf 17066620905500) (lf 92725) (lf 92725)) (node (lf 8600133718083732) (lf 15418957791290) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34291441343) (lf 31711059976) (lf 34291441343) (lf 34291441343))) (node (node (lf 7824008820896918) (lf 6415119933788176) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 16545331) (lf 8948671500015646) (lf 16545331) (lf 16545331)) (node (lf 8811378329097370) (lf 29966229512) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 203057) (lf 18805186572) (lf 203057) (lf 203057)))) (node (node (node (lf 20573393541) (lf 14044983498768) (lf 15965240741926) (lf 20573393541)) (node (lf 7663276553) (lf 8948395816800280) (lf 7663276553) (lf 7663276553)) (node (lf 30791799493) (lf 7259960945171500) (lf 30791799493) (lf 30791799493)) (node (lf 61197001) (lf 15348377609254) (lf 61197001) (lf 61197001))) (node (node (lf 23529856647) (lf 12392634017836) (lf 22294847526) (lf 23529856647)) (node (lf 14914706983) (lf 14177439071260) (lf 14914706983) (lf 14914706983)) (node (lf 16245364197516) (lf 8739491558756398) (lf 16245364197516) (lf 16245364197516)) (node (lf 32947153589) (lf 6905775927597064) (lf 32947153589) (lf 32947153589))) (node (node (lf 48050839) (lf 14045667956808) (lf 48050839) (lf 48050839)) (node (lf 32796664996) (lf 33317483548) (lf 32796664996) (lf 32796664996)) (node (lf 108231) (lf 17072526508090) (lf 108231) (lf 108231)) (node (lf 199555) (lf 31711076360) (lf 199555) (lf 199555))) (node (node (lf 15418974878872) (lf 7893138450438160) (lf 15418974878872) (lf 15418974878872)) (node (lf 23069) (lf 8949358694788126) (lf 23069) (lf 23069)) (node (lf 30257297624) (lf 15347297047564) (lf 30257297624) (lf 30257297624)) (node (lf 216393) (lf 32811063308) (lf 216393) (lf 216393)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fd63837bfa482901843e8e0813200e93ee8df9e8a7a8841612e841e1689e02913a4064fb9ea2105a47612e9eb63e28f8e3bf8f023ed8fa28fd85421f08d267bb9f0218e9ed678988b291e648304c93ee8df9ea2105a47690184ba7ad8c1e1508f9e3bf9ed6905cfb68fb63837b5a4068e0843e4fba37e7a8a3fa9059eca1f199a5905e4068e0843e00e93ee8df9e8a7a8841612e841e90586aa1c3847e8ebe3ae3e2644f11f870e1aa641704c93ee8df9ea2105a47630785423e7a3af3bf8fb68eb63db12e866e7ad63af91da41690163834fba37e4fb9ea291da3fa63a9eb68e0a48d4fbdeb67b588b2913a4767ad841e8f69eee4fb9e8a185a3ae054815e780827a789822e4f785e27c08d3e15663af8f69eee4fb9e8a185a406144a44e107a4814fbe3ae7b593ee90ac71692353ef8f69eee913a4767ada42a054815e780827a789822e17493de4fb885a4f9642b104a3da7bb9ed691da40612e9eb690a85ba1889e26903a47190ae44e10785558f6e3da3bf8f8a9139ed691da40612e9eb692181520579e0209e9e2608b85da4f7a46e7a2851290a64878f68efe3e2a486913841e158648f7b2a48b1bb9f05921ded690184ba7ad8d3234f9f0237185de1449e8a104871a32a847d8f6e44e91da40612e9eb61078fb6921866e16e85de8f6648791da40612e9eb6054815e7809e26176a47b08b86698ebe44e107a3ae9218c8211b80864f8862291e9eed4f8de0291da3fa7ad9e2609e822e4f8647b901a4861449e8a8eb85ba7b5a47612e9eb622aa479921e3ae901852a90ac61e37363af913a406107a3ae7a2851290aa4831578d3291fcd3e371642b913a42991ec66e902a46d91cc5ba91b80a67bba472120642b006a4298ebe4768fe9eb6107a3ae63a471f10485ba11f84821c780a67bb8622789647715a9eb6107858e15ca3c77809ea27bf81528f1647332a86267c0646f16e84121c6847e11e8caa0299f0218a9e2591ac08627b81b9919cd422ef467b9028679918c8da246c9ee246645f27989da2ef4f4b4298fc93c2cf0a3d2645b2ec8a01915cfce4238fa5901e4067c16453236891990fc0c62c7640790fa406913c59a7bf644b02e84ad911d0aa3ee64437c09e26057a325901e43e325841e901846590fcc968fe9eb61079ea2105a43e910846211986f61bb808678b9ed67b29e0222c87c68f564437bf9ea2325841e91087c67b286ee8ef801e11a64431689e0290f9ea2105a3fa7ada4421bd9e2e7b588b28f5643f7a89eb68df85c690f80ba78964431689e027a88416325a3fa7ad841e11a80160239e2e90f88ba8f5643f7a89eb610785ba8df85ca12b8cc67c0643b8ec9f0590dc51237464334298f8990bc41e0258c9a11a4f933c18f9190ac41e11b8c8e7bf63fb8fea4277b286c27b54a9b2a68aaa2c7898a330c8de02f8a2e3308939908cf9e907cefe906cfb619b641712ea3ee7ad63f78fd9eb5904dea27ada37e17087327bb63e78f99eed8fee3fa78b82961af841e8ef9f05903c66e902cf8a4298fb5901c01a107a3c67bf64033788e158ffc8ba19b63fb1b79ed58fde3ea8fcde021689efd8fbc8be19b63eb04e857614e63b3107a3b18f9c8aa19b63e33e3a3df42a8fa18f6c55e34f9f018f5c38204e8582200853a1a48fe58f4c6923c563cf236809632689118f2c8da0258c9a24563c734c85611a4d0a63e7400f0038691282cafa1d649ff2828b8e27f63c326a8a013c7d0523c763bf37886b58eec7167b563b74238f7d8eccc9637886b6007846d8ebc5d21759e267c0815e34f855d8eacbc22d38c018e9c41602985ea12063a33ca821f42d8f5d086c21a00a821d387cde21bb8e1d8e7c7a61de87aa53763931e087ae55b62d38e4895639ca2d17a6c0a2329848179ee39e79e9e921739e998e7e39e7a185c279f639f17985be7ab639b0598bbd8e5cde231e8e118e4ce727b95e0f8e49e0e7a685c67875e0f17685c278363937ab9e1217c9e918e3c15e34c85658e2ccc634a8db58e1cbe23b18bb228c638315c87c663c4fff4228ffd8dfde8a7ad85be7a8637b2f88a722d38b1d8ddcbe22d88c058dccbe22688a358cecbe68ce5d577569d562c75c0f7039c122c7636f1ae8c4e159636b37a842a1ce86b98d9e3160f283730dc804d265c92a24b84b5262c9962bc89898d8c8da2aa8c92246635f34e8d362ef635b2db83598d5d05a8d4d0ae409634f2a28f570e1902a4278f558d2c99e2734ebb2fa8b1e3ae8bbd8d1c3ee57c63432d78be28cd8b8e2ff633f0b183558cec92628f63372498be228d63332f88bc62ff632f37b86b58cade7e7aa84de7ae632734f85658c8c3328c7cf5e42d8f390d7cf6e41990c50d2c35e2be83498c6cca23498d798c5c3020db83c98c4c63612d5a271a1872955ec116263527349c926e3194ac329b8ac22a347631d89a266a5876a695476356c957a1d89561689c78e1dd9a258c3c2ee0e4630b05381562ef630710585f61f0853d8c0c40e10d62ff02081ad) (ReplayFast.packedGroup 6 0x1cc8efe8f693ee06fa41e1599e267a8813e3e385427be9f018f6e41a7bb8fde9018f764298f9e0039e72103861618c862e8f69ea1907c0ba7c1852e1294fdf3f79eb5906ded67ad88aa10aa41e16ea41a7a8861a789a42a90ede0290d9efd90aded60039e727ad84e690a643734c81521678561906e41e16e9ed67ad88aa0039e72139856e906641f7b59eb622a800e79c84e69049ea215b85c290664137b59eb622a800e79c84e6904a422789a41e0549e0290ac58a08ba4069058669907ded60039e727ad84e610aa41d908ded60039e727ad84e610a815e907c55615aa41b41ca405905e4463de64137ad842a17785da9105f0732e9f05901ded60039e727ad84e61b689197becc163079efe7b5800e79c9eb61398dba7bea3fb39c8cdd3f9c1622ef41bf10a8fe506dc1b600681bd8fdcb720d55f0702e84b578bded60039e721b89e2e7c1a3f310aa3f541fcd2641f63db7c09e263e3cd2617e813e150491b0039e721038919304c0a617a840e3e384823048c1e10ca3da8fc4f8f1038f8a3e390a642a8f763e88432305a3f1246c42e7c1891a7bf63872bc8af68e163f70a586f28ef63f304f85ea150507f17b8caa41f63e72f08ab58dbc42a1cc86ba8db8c4200a84b58f6c6923dd63c7005820d3fcd0523fc49f390c8f75278c9e227c8bbd8ebd85e61687ce586636327a8bbd8c4ccb23196307103856e04f853a3e9908e3df84393c1c5c604f8f056f3ceaa22153ef10a8c3e31384b600b86b94f8cd268c150733dea44619b4eff10a85ba3bf8fe700a803a12d8c421ae4eff16e842a3f984b600b80ba1ae9e2631385c63bf4fe716e8c3e33185667c085ca7a84fdf10a800e79c856a162856e8f1491b321800e79c805201b806a0189ef678b9e022368aaa2464fcb04d822e0604f07103856e14e4eff1599ea13a6cb522c74dd77ad84e67b54a9b3548c65200c6c67b547b703184b114dc0928d8400f7ada40612ea4764fb9ea21059ed614d87b622c800e7bb87c2908a3f5003c5368fc9eb69019ed622c87b64fb9ea291d84ba04ea4221eda40614d843e00393ee7a8841691d841e91385427b28d261cc86aa1ab9f0200b8c4218c84b51edd3ee7a8a3129049eca1f18e9a4fba3129049eca0039ea27ad85c27bb87461d0870e1719e261729f02901853610f84461449ed6105a47612ea3fa6f39bd23758c261a39efe3f285a23bf9e023f78fe61ed880239883827c19e2e2a68e25375ce9a4fba3129049eca1c3a40614d843e1119ed67a8841691d84ba8fe90721689e0204e85463e78fa63bf8f063f78fce1ed868e3988dd63859f0541ce40690d800d3a6deb622f9ed514dc00e4fb9ea291da3fa107a3ae3499efe7c08c8e3a6846e02193e218d98ea14d99153a6e3ae4fb9ea27ad8e9a14da3d93a6deb67b588b2003a3ae3078c1690185127be9ed691d84ba7ad866e3ef8f0639c90723374e8b3a28af63a663af8eba48a8f9631300393ee7a89eb6107a3118f9e3ae7ad93ee7a89eca1f1a3e68f6c5c28f69eed8f9e4067ad9ed622c93ee7a8841691d84ba908853d8f6e40600385124fb9ea27ad841e16e85ca1719f027898cc602e84b61d18dd291d920e0038cc6901844e1449efa7b5841e34a8c6639c995e37e8e898ebd3ee7a8a4768fea43a7b287c6645631317285c67c09e2633180ba8c4638328382113c0c4161f088a28f5400f90184ba7b59e8a3c09eee1c69eb622a93ee7a884168df800e11f8f8a3bfa476906507f1058f8a3e784823c6c00a1504f030039ed64fba37e7a29ea2105a47690184ba3c69f02349a3ae11f84828e9870e0029e261508f9e3e88efe3c08fb641fa3822269e520ec888a3aa8d753c6e40614a8dba7bf4c2342a8f19003ded67a2800e308870e1c59eca901843e10786ae3789f058e0e4064fba37e91da3d9308e4067a29ed64fba37e7a8841691d84ba7ad8c22002847a3e28efe9054c23901800e10f9e8a32a9f023079ed64fba37e7a8841691d84ba7ad85423e78fa23bf8f023ed8f8e11e809a0299e268f98c224fba37e91da40612ea3fa7ad863a66888be19a99aa089885e083400f7a28caa7c08c1e9019ed64fba37e7a8841691d84ba8fe9eb600380861129e024f898ea04e863a1509eee3e788aa907400f8e0a4067a28c1e7b593ee8df9ea2105a47612e9eb622c800e150800a9038479003e382107a40614a8c8211b9e8a4fba37e7a8841612e8fa23c08f8e11e800a003a48d8e0ded6107a40614a8c8211ba42a7a24c23006841e8e0a40614a8c8211b8c2292363bb7c0863a7894c2304c93ee8df9ea2105a4763088f8e3c08fa21f18539308c13200393ee8dfa3b9003d3ee8df9e8a7a8841691da40612ea3fa3078c221508fa23e98f023c19ed63e38fce00363834fba37e7a29ea2105a40612ea3fa8e09eca9138fa23e98f023c18f8e3f3a4823089ed6003c7160038479920d3ee8dfa3827b2a44e3e88f023e3a3bb7a29ea2105a40612ea3ba11f644f4fb9ea210587c6)) (q (ReplayFast.packedGroup 6 0x159455b1098559158c426158455f109855d28ecbe628e4a332f98a3128fcbe628f4a432f98a413b5cbea3b54ec72fa8ec53b3cbea3b35e730039e7122fc8be7b246b710a86b51aec42a1ae46b310a86b11aac42a1aa46af10a86ad0f1cbee0f143bb2fb83b90efcbee0ef43c32fb83c13b2cbea3b24ed32fa8ed1930cb5e93064ab392a4a9974cb5e8cc63172fba315973c2f20d365cb3a88e9e3629e2e9228e89971c30e21c83cb2fb83c9970c80695e65bf0e38b7e28765bb0ba8fa32cf8bd20cca4be3e865b72688a0192cc2e692c65b33438e8596bc07204665ab0ba872d7bece527be65a72f0a4e9968ce3e3a38e96967cdf678b659b38f812d965c30e1d465931df82ea8df64c32f8a4c1303cbe22da8c0d963ce3e3a563ab248a34a258a3aa401658b0bf8355961ce3e3a38e9637e9e2d960cb4a2a3594b1f9994995fc9a22f189f5941c2c6941657b2f782e60e44ffb294a5553fbd09e3fe4f5b3fb8f5995dc0de4fc657335b8cd6373656f291997d95ac87e94b4fcf4238fcd959ce463a54c0b2f883de30265632fa8d963b18ece2c48e5622081ee28f655f23a89693dfcbee21e8f7d956cbee36581ea3b18b1228f4a8b29b8a892ffcbe22ff65572488965954d00e3ca654f2dc8e8d952c41e1bf654738f8e8d950cf663f5872d94fc4be848653b043828194dc0d20cc630f2f788528c364b72f7884a8c36437249a4b53cdcfee3cd500f42d900d0cdc42690d43230cd8ace0c86533213a51579ec0de79e4c072f883d6301652f2faa52d2b2cace2b2872d2abca722ab4f9f29c8f9d94bcd9a3b3652b2be8b1a3a365273908ce63a1621387da01217ea211948cbea38f8ec9947ce461d6651b7aba202131a1bd937cb32937632b882850a8ca651711d872d944d0c23ecd08a3ec4ab729c8ab52a3ca6e0a98a8d943c2ba1c08dfe3838c650aec2ca0ae804d1d3c1760e1474b1d28b1a1d3650b0a982e68df65070bf8b5a0d4650329b8a8d93fcbe2301641f2e58b8690764fb043a35993dcbe230240ff03f80ea01364f329b88ea2a14fd342d8fd1301cb663014da7369872993bc14a013503742d90362b9472b3928e5231946831a0872993acbe22d78bfd939d0c2406d08a40664e30358331937c2a60ca64db2f88c0d689ce321db9a25935c786934c2a68df4ab70b18ab5933ce463a364cb0358325931cb3629a8bf58f9ca728f94f733fb8f71930cbc63004fd74278fd592fd05e3d0d09e3d064bb3908e3a31964b73658a3191bcbea21b83be2ee8ec9913cbd20da8bf641590b60b9883e9134f5f91b8f5d92ccb3e2f4836a924839192bcea23a78c6592aca7a3a78df1929cbd22978bf5928ca722f28ab5927ca722ad4aaf23d8aad926ca722ab64970a586a9924e31e0ca412f2fa887e3668ed104ac12a005812d78bccfa78b648f3698dae319648b37e8e0631964873a58c7a388648335fa4773628c6591ccb720d4646f42d9055913cf5e0e464472fb885e907c30e0ef5bcf2dc9bcd612cbc2907561358487e661264132f8a4118dfcb3229ba37d910ce4690ecb6a3438e9590dcd3215750b342d90b190acd0e374642708a8385908c3321b78325907cbe22d58bfd906cd0e37364132d58bc2301640724989918f6c1760359de98eec96a409d0268ead0ae3fd502b42790298dfca8e0ca9f0340990ae3cf5efb32b8ec578bce3e2fa8ce63198ea235f8ec56f3c2fe0d4506729c8e028d78c653dbd0663db4f5342b8f5141fcf5e42d8f4d41ecbe28ea507338f906f3828fdf2d58e8d3e8cb3e2fd443701b84353e7cbca23d8ab13e2ccce3328b1d3dfce563b247b71088cce1ed471f0039e727ad871e15b858a7a89efe780891b109a43522ac552319471f3c69eb61c79eee16e800e79c9ed613988aa41c89193c6c8be9094eff05481a9375cfa242a8fba19d471f1c788030038dd679c471f22f9eca0039e72103871e7a2861618c862e7ad9ea27c09e2615b8f8e3e9908e3df8efd1c7c8be7b2800e79c8f1a200871e7a8800e79c891a3048f7678990a618e907e7c04f1b1c79ea20039e7215b9eb51c7c8be7b2800e79c84261899eb67c08caa1c78f8a4298f763c6858a90e4f1b22f9eca0039e723bfc80224648bf0039e721039ed67ad84e63f7a4063dd90a63e28efe7a288be3c69eee3e79ea2188a4727894f9f3c69eee22f8efe7a29e2e3f7a4063dd90a67b5800e79c9eb6139907e304a3b93c6c8be16e8efe7a28fde9018f764298f9e3e29ed60039e727ad84e6103871a91b847e11e9ea23078f1922fcefe3f7a4067b5800e79c9eb613988be8df8f7a42a8fba8fb48bf22f9e263bf9e8a3f7a4063dd90a641e8f8a7b5800e79c9eb6139842a103a4120579eee159a3263489f021758caa908847e35d889a1c39bcd22fcefe7a29e2e3f7a4063dd90a63e29ed60039e727ad84e610a840e1748c120299ea21208caa7c0a3260549e0222fa4293bfcfde9018f7a42a906e3dd90a63e79eb610a800e79c840e9069eee) (ReplayFast.packedGroup 6 0x597599ba089999a09cc96384599b6668eda66568233bb8ede667681f074838da06d522a05ceee54949432508e79a04c806231680f036825d9f6c8569f6680b38fa439a01cd9628c6803087905642067ff2bc8a31342cd0a3a26487395a7ee921a5459fee70a54367f795e839a0da81c663c67f39f7a70a63c995221a8db23b467ef391a5462188e963b28ed2381a7eb32ba4ad9f9c49a01367e33b28ed29518e963a88e9e32b8c7a31967df212a7db07183999f5e4ae3b167d30daa7cf20f83959f2c48a14867c711385219f0cc8634a8c659c1c1ca9c18a219efcd1a3a567bb07282559edc1ca0e367b3218a4ae3b266ef0daa6ed9ebd36a0f695dd9eae7aa5478b3e66367ab2cc8b2654867a741696468d4a6d99e8c0d28f5679f2ca88ea298a78136acdaa3688c659e6cc8a244679723a82ae42667932d9a3319dccec63b28d6e201a772289678f0d8a30d2b6cf722b6838d9e2c3620e4678724e8b1d9e0ca86275e64a275677f8d2a64a2a1677b05d88ea7d6677741190019dcd01e3dc83959c3e70e0e3676f23a9fed9dacc42385676732489099d8cd16264675f05281a99d6c92628c67573658ec59d4c99e411674f022890d9d2cb729cfa7472c683519d0cbb628065f7248a5f59cfcb729cecd123a567372458c8a28041ff07c81fe01366cb248a6c99cccf5e2fd672f04283499cace3e3b1672704283599c8caf22c583559c7cd16262852e0248c9b326a4519c6c6fa8e587099c5d01a41867132a2a3524168bf59c3cade287670b20d836a97667072df838d9c0c0b214866ff3d4838592fe4be97566fb0ba878693766f721e83bd9bcc8e627363bb23aa3ba2a266ef211a5799bacf429a166e72c683bd9b8cd123a266df24881ca9b7a685981e60694066df3fb89659b6c2aa94066d7239829e2ac66d32b78331125c4963968cd19b3c0aa04766cb0729e999b1c11e00b82cd9b0ce0a3a366bf3b28ec62018d6e0e68a229aed01a3da66b701f807227f66b327d808a24566af7c083219aac87298066a7393869e37c4ae72b98ffe25966a30ba87868df669f319a69b26b8d8228c669701d811d9a4c03a0b3668f3108e119a2c96a409d0262a1429b0c182999a1cf664059e999a0c72a3b1667f2498a3599ec2ea1e1833199dc922287667301f890d99bcc863a4666b2c58a35999c14a06e63470c4a345995e65640866632d88bfd997caf22ff4f570a98f56960665b0b983620e36657087838d41fc3620e1907e0e366539398a19993c8ea2a289ca992d00a40b66470c0804d990cb5e936663f033832598ec296851429b1a6829998dcc9224465639588bf598cc9a228c4e272488a25386ce2630c8e1998bcb62936662b8c0a41619f66272df8a1d988c3020a6661f4098961986d036408661733184b596fc2a693788ea96f66133958ec9983cd16262660b2d282a6960a6077c08325980c48a1d665ff05481b997ecbc22d38bfd97dc99e28665f31ba85121d565ef335852d97ae49a92782ca24465e7977a499978cb123a565df024891196fdf022a265bb1228749958d05a956e35294065332c48e91931cb628cc646b31f8909913c44e112a4518fac92626063d71dfa5b98e4c07601f8ab18dac3128d9c0b62c7594b241a499594d94a594634f3218c8a3a18b1226063470c1804d8c1c9ca286900e400506737d90657a6cbd696f50b72dca58542be55a95850ab171a305429c5a291a4417105a3d5427cbee8d9509b29ba34d423ce3694c508b2cfa44d3c0c5c23c0508700ea369420cbd2931443731c843541dc7a68e450531389e9923bc4168fa468f2d6a33d11ec3d68d143972f78395104c41211e441b106868d1a5c41a1a5468b1068689120c412120447f104847d150c416150453b1058539151c416151453f105853d152c41615248d723588ed23cc8d623c4433103843110ec40e10e4a1f2f58a1d2a1ca6e2a1439f2f7839d0e3cbde0e3439b2f783993adcbda3ad4a2b2f58a29289cbd62894a1b2f58a19288cbd6288442f103842d3c3d08e3c34f7b42a8f79402d08a4024f334228f3140ed09e40e504f427909940fd0ae40f500742b9005411d0b64114feb3fa9085412cfea41d4f274148f253c4d0523c44fe34208fe13c8d0a63c84b834138b81411d0462e0503f4128b812b9d03e2b950434108ae540ed03a2b944871048485976c2ee0e4cbde0e465d72cf8bf72f48bf52abcb522f28aad7becbea7be65672dca565925c3f293d644b10aa4957c1c4227c14f8f1058f8d8efc422912638f109a38d387cc9638763b310aa3bd8cbc6ee8ec499710889958c9c42a8cb5ecb109a32511bc41e11b446b1078469242c8da2424917236891537cca7a37c429b29f8299118c41e11844671078465117c41e11744b310884b112dc42212d45571098555300cbe230044af10884ad12ac42212a44a710884a52afca722af4ab329c8ab12aeca722ae49b723889b5243c8da2434913236891128dcbe628d493b2378939159c426))) (q (q (ReplayFast.packedGroup 6 0xa37cf6205da6fda36cde23218e15a34cb4e2f0a49aa34a49da32c29ea3268d7927a49a0a5a8d302482cda33c49233468cb3668ed23b38af63948b922aca49e324a4ada31c01606b68c33e284b5a2fc1762988255a2ec9b201368b728f8a3a2c58bb60f24f9f2d48f9da2cc0820228ab1994cd72248899e9948eb50dccd92191430b0c083c60f0830a0dc41031ca8ed103bc10203b804da2bcdd23738d5e92068ab0528215a29cd962688dce28c8cee3408b129f54da73b28da63b3494729a8945a28cd96373689f338a89b4128f85a25cd16373660f84787c6840606b044a60d818e06a1b4a06181ae06a1b9a0d90c0c36e0c083bda24ceda5db66230dba621689c8360bb9a260da8fda3db839da23cb263d8821e3d4a35241583862a289c62fd688b054a88701c81ad288c99e288684b689a84a9c268830aaa37d9d8cb5e9d866470c2a645a1fc2a62cc8362924687b2cb8b4256e68773b694ada1cc2ea0b995e9a1bc86607983c5a19e8663008af62bea46da1ac5b68e385a5a19cb962e4886e9b9a86321b8ec9a17cd9a370685b2f1a4f52b9cbd62488ae5a15c36295e5a270bb9a25520c2aa520684b3db8fd9a10c1d2a0fe84a0e7678323aa781818c6ce8185a2720d9a25924c2ee924a5d9895ceda3bb9b0186bc83a21498157dcd9d63b999dd7dbdf6e161857a1649f917dbdf6e7dc858286b5f6f15c858e7db50977f68582895494b0238c9611b4943212883221398190cbca6e250902240ca35240d8f0a425832e2528e79a05da7a3b99a81428c2e6924a5792b0c09291449470358fa1250ca6e2b08a8a251832e3ce8f0a40d90a22504947251895640d909239e67fb0bb82ea5344cb332d8cb22c767f340189d19dfc9d2992a5019a8cbee2fa88956a8c8ea2a259c321488566704e2f38b8e326a8665723aa77d95dc13e1718539909c59e0cd63df5668eda5654e278f78fb92f4df127818242800476b389876a2f45957343a43a3a28b12381899264ae7ae260552b3668ed10cac2a20ca4bd31f999551dace261da8bd14faceda54a50db365a6312f4c7e6543476b5948bd20f883f238996521da90da4fa992a3b697b964ad652598cb3299553eb2cc82a62d88e468cca43a3a58cd634496124fa93a25ea97a60348a628ee53eb2cc82a60b98f5a95da605436cbda2cc82a629b90da2d8a50240893ea5e793a20ba8e36964a60640d961203380d6247a7625e953eb0a98b3294090220878f5a9e393e5436c2a6436a6a25ee50db0a982e63d696628df476b1da93ea9fc90da5ef91a646aa425436cf5a43653eba0f8f564fa476b9fea7f22d8876a64a97be46991aa961592b3d693e91dac2a61da979e52097991dac2a60b9992a1da67fb0a9a7fa9a8e6a25e767fb9358f564f964d70b9a4d50b7c7ae03483210b5c2de00782d5541c7865e74bd338995062f467ab2da8d0e26055073b795dd520c2eaa104bd39ea8e265949482548952aa0591164448a6e38f950e0d987fa541a58690e8af2544a5ca21b94b62f488629fe95092f4cbd23d8821e40f90562668bf6294a80654665cb38f8eca9728ed1a11c86223154835948e269eaa8460fe9482a14c86e231684f32e84b51dac76a8df68470f6a656a0fc7e65e866570d882a69409022087a5c397088c5921e31e9c2642739588623b28e9e2d8a485437cb629334f5b0b983622cc82a6981a50240890320878f5a909838d436d4020b983622cc82a62d88e463a38e9631ea606940902240c821e3d6a57a0e394820e1880608a8eca3b490da437a7e9993cb2a993592b2cc82a638f992a94053eb1f993e93d5c2e60d88f56960a60a08aa6559fcc7e6657592b408821e1f997a264a93ea0d882e60e381ca9fc67f702181a9651c7866655927057804d598d3e61e194011dad9261da9945577c7e665654831f99961389d65238983f20f894825779661593cd9e37355df577936aa0f966aa11964a5938eda59b88623958eca3b48b9235b8d9a365a4ea590965e595883e0718a56248a7f6a12e6ba28968472cc95de4da964e38c87860b988369c28f664138f423f58e7a99ea5361cb8cd6033961211c8529a0fcb322d8a332596a83e5928e4690e8e965958cd603588ea298a689a0fcb3229b82e6a0f96460aaa8431daa37da0fcb628cc965a0b98bde454914e961966e38d8852593a6ee0da8f623d98f6e40f903a431899a267891e3ad965e35b8a31a0eca32a0dcb8e2ff683321688c50cac76a0ca65371eba535a0bcfd23ce682b3678a39a08e4823b167f70b9a7f59ebc07e91467a72388bbd389e7aa59494825998e269eba7a63bb96699e9c8623958ed2365965e454914e3b28e9e9209662a029e2e5958e8a2948e069e98bf5389d66659894829ea8eee59a8e269ebcede59b4e275928e3ea08a7ae577812e21b96423b48d6e365965e29681ce2fda43a41596564038e25a08d64e38f8bd229b9152453836a9c28f62087a35240f90569b6899a2fd964690ea5865958af2294a806) (ReplayFast.packedGroup 6 0x22b8fc235b8be62fb864a190814a02e98e60844fc322b9cd273598b218b9c3604f856a2f88bee3f0a1d962cc56a22b9cd616e8bea2f88bee7338caa222870e11fa4323ed86723f0c22670348af73598b27348bea2f88bee2239cde17088ae3f08ede67c58b32269cd215a8be62fb9cd616a8dba73c8d2617298b208698b770d813e389823e73958b31728d2615a8be62fb82260648e2619a800a04f8fbe70d8f9208880ba73398a332a84813f0cbe62fa8be23f081a26869a126339a093f0cbe62fb821a70d85c62f98bea2fb97da68481ca50647bb2ce9cea6ff9cd26fd856a1af8be62fb8fc2628831a62c889a73698b60869c3673585c61ee58b72c38aee06883e693e835a0d49cd604282660b19c36739a74e1719ce2253985562cdcea7348b062f88bee2bb9c8e100827209a9cd66ec852e739899270d85c62569855628dc8e2f88bee62c83fa09c852d3f0cb3a6fd9cee6288be22fb8fc29f2852214b8422124807272382720fe83421c286fa3218de21ae803a01281ae355cd563194fc32269cd616e9cea15a86be73698b20c687bb39c8fc21ee58b373a8be62c18be22fb8aee72383fa068827273989926ec895a62f98b629298b1628cb3a6fd9cd673688b2628852e7099c0574ec14a0845c270428be22fb9c0f1009c8d628cbe62f88bee62998a2723840206898ce6274fc319b8fe23f05c072f88bee0ff9c8d6ffcb3a6fd859e73b58df2f98bea63758e709a9c8d637cd3e3318db5635cbe62fa8d3e32b8db5633ca4a7394b3b2ce859a1659c25630c15e7b2578b32aa0a12cecb3a5e29bfea5f843e15a8be62c18b0a2fa8be22c38bee2bb98ce22698c20fe822609b9c0216c9be604f85c6389866a3078d263ef8fb670a8f921a4a3a614e9bfa1f0a38a18c9c0d630c43ea5f8b3a5e298ce0f998c270758d36398ede63758c32f985b24f38d626328a5a29998c1632cbe62f898d229398c94f3cd624f358cf2f98be22fb83fe100810e7029c1e70088b262998a229498995e2cb3a10f9c2e6e89bfe2c38aee1bb86f60d59c0a7019bea0c787c653853db0d583fd2cec5a22ce9d694f5d056a644b3ba5f9d862ce93d610f8ede2f98bea63593da068826a6338a4a71653d72ce9d86168a97e10f8be24f5826a7194b3b7619d3a10f978aa638b3a3b7a945636d8da3a569472f8a33f1f99635636ce8e339a4892cec36a2f98bea2f898e26358a5a8cf987a2ce905608787c20e54b3b2fa8be2638a9926368bf62ce8b3e63994fe382a9458cfcbea2f898e22f998d62968b0e2bba70a3da821e3cc905609580cea6498daa658b3e8cf94fda65cbea2f898e22f998d62968bf5a64cb262fd698f10f8bea625843e2f88ede62369833618d495e2c43e5e25d8774ea97e10fa98209c9d86a63978b2fb8be25e28bea3b79791a63cbe62fa8be207298d63b798d1761c5a22fa8be24f693d67618eea4f1698374e813e17185a215a8be62faa98e226a9820898e2619a8d223078d263ef8fb67778f921a4a3a614e9d161f08cc676e863236d698374ea98e168843e76182366f65d87226813e171856a389866a3078d263ef93c23e487c21f1a3a676ea982761698f168843ea6388b2767698f589a98b1f9987da61c0aa08453cf2f98be24f593ce29293c974ec5a274e69837779d1618c87329a84e273898669761dc061689d85a5fdbf21689cc1a5eccc68ef6977018842da5ccbe62fb815e02e8221a5ae96a7669d4e13b9cd9a5bcb723a5696ba5a9d6213d9cd5a5ac4e61409ce917ddd5274885f675b472721088565e847231c98ae21c8696713b84fa7aa69632da8b72049695f03180ba28d68f33288c6ea27a40b018a301876cd261728672389ce2615061d318a855d828c5d219ca08790284811b4c6d282886e687446d31b486ce82160b32c68ec63b28cc618c874212d608f823a0b287986d68ae43b70ed83ae23360ab01c8266a3c608f823a0aa1b8a1d9823c6c61b2a08da56cd8e24c8a31a55c97a31f807e24569472dc82c6928a9462ae67bb293a7b99e0cb2a9e0666f31da66d056c292056804da54cac62b78bf63d78391a53ce323368e79a52c55a159815216d694739182fe3a48356a50c07e31f897a244693f165808606e64931e1a491a4ee93a87aa1aa1369e75a4ee93a13084f27a3693b7b684c68896903008803e06a5e63a4084ee13585067986903a4084fa1329e7da40e90279a5fdb87385927f66937054a3c78f181ada4cc01e06b692f1c2a92b0a586b9a49e926160859286d69277eb857a7df6923006803a0b4691f005802e0b4691b010802606e69173238465958cb2695869132c9a731098c1760984463325846150ee91205f817250e69134de817a5bb690f021845da42c83620c97c1a41cd3e1566903138a199a3fcc8e11868fb3b38ed2394a4ada3dcd169014b772dd9039080c20207d804da3cc14a06b68ef05481ada3ac08e0258ab1a39e7f241668e33da901a3d98bde072892240e8b7628766ff9bf8f61)) (q (ReplayFast.packedGroup 6 0x3dea4321a4904a3ee805212185b670a8d3236e9c2231b809a16e8db6327814670744872ce87ba3f0800604c86be15a805a10b8f7690c86923de8fba0148be62fb859e8ff85ba121822608d821a719448715a8fc204c86be1ee805a10b8f7a3ee88ba19f44130288485051c95a3384053103856a16a85a6051869622b805236e841219c8236718905270e441315a86722f98bee089824e086863a19b88a276c40532fa8bee74680a210484821c38c1e14f87c20149dbd22bcbe62fb88ae05280ba0848222089863618b866a2289dbd22bc67208d824e71646972f98bea74f8dba74d905273da38a18c863674a9c3e228823619a41472f98bee16e88ae052822208680ba09a9c9616f9c9904cc0063f087ba2ce86be2f98bee1a585aa169813216e88ae05281460889bba02e85be6ed48af16e8be62fa88ae8e288d670f85be70e48d717185d273d48af74f85c671a413315a813274f9bde235856a0519c6a3049d1a2fa8bee22b9dd631b84323dd8f7a1a48fba3c187c61f09d8a76f8732014c05222248af1459dce08f93cd051cbe62fb814504ccbe62fb8dba04c9d366f588ae0519c6122bcdba2f98bea3049d128e2863222b9db63ed87c21a48f0504ccbe62fa8c6e10c8f763de86923ee81326ee88f26e98c123c19bb61f0a38a18c9bc923ccbe62fb866e19c88a20899bca18e821904ccbe62fb8132051c14a051413331b84323de8fba19b8c6e10c8f7a3ee813122bcbe62faa38a18d866e04cc13219c46970018fc21ee856a1af86961679c2a6e88dba7088c6e10c8f7690c88ae026c09a6fe861e637409b2f98bee329848202680a66f9815e18a822122bcbe62fa8bee16ea38a6fe85d26f9815e23c46970018fc21ee8b3a15a86be16d81521a58f7a3ee88ae16e8bce6f78ac271a8c161749d1a2f98bee19f81c607397861458dc1305c8b27684bcf05485ba7b24ac32f98bee23cc0aa08848d709c9cc522bc56a19b88a222b8bee2268bea22c888e76348af228889a15a86be2fa8bee1a588b23dd88ae763a432188888a1899c6a1c398cd22bdd8e1859d011a5c40e10d842e10c806a31b8e2504cc8b2765823e71240071ee8fc222b800616786be684856a2f98bee04c85ba17585e21a59c66086822619f46971a588b271246972f98bee086826aa5c9c9504cc6be15a9a128ff4053226866d001c6be1ee8fc222b9a122ce856a16a80063dd8f8290c86923fc805204c8c162f98bee19c822608d824e716814a084809a02e98a27434143349854104cc56a1a5806e31c9a12050856a23c88d615a88f23058be62f8867208981322958a6a3589b7504ccbe62fb813123ccc162f98bee19c822623c813374c9bd23498f8e1509c5a04ca98523ccbe62f88a662938a626d84147099a985050c69624f88f22358a6e26e8c162b08d2615081460508bce2c18aee19c8c6a306898131ae7762744c1b2998d166324ac319b88b274946971a58d2674b405300186be02289ee322891224f8c1a01440071af842e0018431014cc16322808a27b89120148d263dd8692150813206b822619c40532b08051306cc6e328a89e10c4c172f98bee16e85ca17585e273d9c3e02e814a0884ac374c824e19c497b08981ad1a5cbe62fb9d2e1728f8e15093e271481320029daa6289d0a02e862e08840536ee897a74d400731b8c723068c1631a86be0148002001805a01a8ac217285423e98fce6ea9c8277286f275f87c61a55bab27b89126ea8536776a9426f85bab6ea897a7215a13103856a3ef8fb68ed869210d842e10c8002016806a31a8c1631b8e261678ac217285412b0dd2e71d9d4227b8aaa2b04e273899dd122bcfc21ee856a1af9bfe22b842e3de8fba22e866e16e9a1122bdc2e31b9c2231c9c16016806a6e888ae6fa5a132f98bee19b9a1219f5bff1af8be62fb84323de8fba22e866e19f85ba684c5e2089821a6f95a0b029860262858bf73d8f8e70e58b32fa8bee2234fc362c87ba2ce856a1af8be62fb9c0275498be16a9d223f08f763e1a4321a4904a6829a1275b8f8e710814a08880ba0269cfa17b98a1684cbe62fa8bee36e8d2a8e28db67589cfa3278c6e3389d5e304895a7109bbe0998219682da0a75b863218e9cfa3049c41682c5ba3498f8e1509c42002862e6289cf9639d8de14858cf029841162cd8b262fdc021679d6962dc5ba11f841232a80a675b862a71058b31ee8b3a15a86be2f98bea2f89c0216a9d221f08fc23dd8f8690c869241293e275b8dba34a9d6231b98b28e28db673e8c9e33785e67dc58b316e853e14e8c1e002813e1209c4218d9cf93f0c40e2c18b0a2c38aee10d842e755806a75c89ee14d9c79389dbda7229de277188af2aaa9551eecb3a6fd9bfe1ee88ae73c8dba73b48af22b85ba734856a3498fc22269cd662c9cde62d889a34985ba2f98bee052862e7338caa3898226084809a9038481389ce2619a800a82158b335b85ba2f98bee20193e219286421a4814a02e8fb6084822619a4fc3) (ReplayFast.packedGroup 6 0x3985e674840e700188f217f80e675b4fc73f184be1349bb13f1dbb613a9ccd170c0e262c85c1306c65619685df5178ede51545c37109c4e22885c22f385ce17798de70e45c37139c3e1708bcd1a5c82e21499bd17ccbea2fb85f2677882e5f245f32fa8bee20488165f640e30388c1a17c869622788c62f3469703880061a59dc13e9ca168c6469719c8b0a2c386ee1d4869517cc5f217685c674a45f375485f27484f8714085066f1469712e9d5276384ce13f85021a59d053c8cbe22fb83fd3c4cef63b89a193c3cbea2f88ce367c8ede67e40e303898b1306c8f23064c9f01d8121306c6720014b3b32e8c1919ce96a19c8ce22ce9d4d19ce96a12e867273540e300184ba0388c9ea5a8ce219cdcda13384fe73386726ec4ce312e84be13984ea74086726f14c9f0389d4e73580062cec4c213c84baa5a9cfa19c9bbd235c0b212b469712a84a632e80b26f5414702c84a5038c8f2038889a1af8696168814675c9d2275b9c021bb86f617e9d4671e85e31f18415051c8f21af88d67689c0a0519d2676985e210586ee1f19d75235c8f22e881c22e6816a114800612e856a13384fe1408c162ce9d1a6fe98be235822e3754b3b02c8b39305dba26f79bba08b85e23758f8d2cec41e2e884a612b8c4632e804e77686f60a646970018b0a2c39de21bba6a21a5875523cc006166866a745869775a9d9e12e84fe1409bda02c84ae32e9dd119cc0b232e84ad19add6a1339d9d038c89a03840e719a85aa63598de039466b2f98bea36ea38a039c0e619a9cce13b9d1119ac4d612f9ce9039dcd675884ca73e40e3001866a36ea96a001866a16880e27009d5e08c80e5038c00619a85a2038822e039466b12e9d6a76784fe14084ce6f69dd274580b232b84ad038c0e204ddc0a1339bf9039c00615a8b0a2c3816e04d80e2039805e0e081823c78fc69a887561bb9d7219d85d274740e705180e671e81871bd9d71051dc7e1bd9da5039c5021339d1271c8dba1bd9de1038cbe62fa98de8e285b1001c0062ce80061f988f1001c696051889a001816e15a86be10f85b6169867206180e6a5d8f863de904a3ee80e271a9c4a7108c9e7188ce219a85d6305851670e4ce30929c59327cc6e328a3f9305dc422269ba6090867d038c0e6a5d8f7a3ee889a038822e19f40e3039a9763e08f123dda432018816e2f88bee75b9a0a73e8c166ef822a02780e20c69ca209e83f9039dcd673c9c3617880e5061c7ba0578ac214740e773c9cd6226813691e822e3ef8fb63ee8f923c38f223089a0a7338c166ec805602780e606181d62919ce5305c51637345f70d78eb5179c5e617da38a73e4697001869605b85a610f88f21f98b3b2fa8be227cd63e3b7963523ccbea2f8988e3b798951a5c6961538146001856a1af88f22ce9cd6754a97618886161898f767109cfa27c9d6d2cec5ba22686be2ce8be62fb9cdea5d8f7a3eea47a19a9c4e089824208480aa6f24b3b16e889a18886161898c162ce866e7338fbe8eda975305dcf271aa976905a4792cec66e3efa3b63e4a9766829c3527ce43268248f3051800615a859a2318622185862675a9c667779d1608b80a65e24697a048147051889e23c81462ce800605b856a1af85a6327861618986223058ce222c9cd61a589f2a5d4ce37369c4a740a97627c9a09327cfa605148f362c81463e9889f228889e753414705188f23278b3a001816e2f98be22fb85b6169978660b8ce20ff93e219c810a00d8042012851e088a36e177582f7288bea2fb888e8e39cba1769c315e1c00605b8b3a16985b605188f23278bea2fb92464f88bce2239cb94f8cd3210a8be22fb8ce20ff810a147852e31d8cba319869e06f8565177c5de4f8467336e98e5177c67217785fd19cc67275453e371a9dbe1769d6d051c8f23278b3a001816e15a86be2f88bee16e85a6153814633893e20ff448710a848a1238486a4a53e310a8b0e2bb810a0d5851e0a582be122848e1ae8487316804d051cbe62fb9c8e728a9763de8fba19a82260908146a618485414d8363fccede60b4c9f3278be23fc87e641493cf3b79abd414cbea6b14ff32fa8be23c1d71e3b79715327cf063278fa63f0cbee3f08fcf20b882220597ed3f0cbea2fb8fc26a088125ff4fc32fa8bee202881e6064fa722e9d513c1cb3a001816e2c28b0e1d4875662c86161694e2722d88ba7534ce32f88bee1004c9f2fa8bee2224c1f72888b272c4c1b12b80363194c173059d6d03fc26e03f854e05a4c13214883a6004bcf2fa8bee67397ce21199f92cec43e23c8b3a2fa8be23b898e12cecef623ccbea2f888af62b8ede62947bb186a971028c0a262846972fa8bee223888a185870e62d9cf9181c8366b145ff16e860617f9c42a5c9cf919cc5ba17885d6713a97274144872f88bee08984026eb41472f88bee089822e1009c3104cccc612b409b1c6847d016cbea2fb805320a88262039819001c7ba2ce856a1af8be62fa8fc20018132016842e3dd8f86)))) (q (q (q (ReplayFast.packedGroup 6 0x7539bbe1369cf90a6cede566418703f805a00184ba06140e303f805a00184ba0388187a5a8f8632e80e602c8137a0c84b1039c0e604d9cd613c9bbd04dc4fe1399bb1039dd4e73684ea6f140e303f889a01685ba00184ba15a86be114829a038859a168818604d9d26702813a10598b603980b212c8cc617c8d2615086923ed8676089822e0469c4a72c834218b9c7e3c098a5105dd2604e889a16e8dba7688d2615086923ed86760929d9504dc18603885a216680060a680fe226805a12e856a14084fe1338712230a8122f381363c888c504dc71206180e2168800617f81360018186016829a038850212e859a13f84ce23086be03fa81222685ba10587c61ee8c1d3c8cdba18b93ce305cc166e94bcf62d9c2276d9c8618b86320e0805e71885f23f2a3d23e348c36ee9cf62b09d351c4c00606184ce13f8502038859a0a680fe1ba87121e0a812016800612e8bea2f88f2230787c6a0547131ba800606184ce13f8502038859a0a6805a12e8bea2fb871269f97fa6aa88463c887c630747131ba800606184ce13f8502038859a0a680fe2fa8bee1df8bce201871286b88c26f083425754bcf001805a12e8f2230787c62f34c1f75e9bc27608c1e73f4f2374a9bba73d9d36307c62e4f34bcf2fa8be26c18ede6bf418706180e21689c021669d2201680fe22685ba1af9c7a10587c66399d450a2d76a3b79771038dd6a778805a0af8bce30785b20a280e232e8cc637140e323686f6001829a115845210784ba2f88b0e2fb8aee12c8c6602c8dfe0d5a45206883fa0384c1f0af80fe01686162314bcf00184560a69de21bd82be2bb8b862ac84ba2f380b29a384b12f3c00676784fe6f642bf0af80052e8cee64e4453f14f84ce1349bc514fdd0213f9bb50afdd9e1339d15038dcb203884fe02c9bad0a6c05aa0c80fd0a2cb9e2e6a98103fc05a0018bea2fb82be03f8c1e14f9d52222870e0a69d722f38ba21bb86f618586320a24bcf2fb8bea2228be23e186161cc9d2275187c68959ac10a6cbee2fa82be14f9d5222280fe307805a0018be20a68f86185873274898d6751453f42a80060af8bce03f805a1af853e3e1861618b873216a86fa1bf8d6214d93e23c89c8d14fd0aa00182be2f3870e03f805a2e8861618c87320a286f6732428b01685ba15a86be71b9ca67269cc60a287c634998be14f50ab0af80fe72e4bcf2fa8bee2228bce629429b03f8c1e0af8ba20a69cb92e8c0fe03880050a6c05a2c28aee127849a185862e18c8e8e114841e2e88b9e2e686f60a6982e922804e35285a205a4f231398c7201b9d267129d761f190a93c3cede6d440ff3c88e2603f4bcf12e8bea2fb888a2f39d5103fc6be15a800601682be63284ba2fa8bee63780fe2228bcf76384ce13f8bcd03fc00603f8f0e76384e673786ee77040ff0168b0a2fa8be22c38aee1d5842212697da0d582b203f57db0168b0e2c2875612684222e88bea2f883420a680ff5f680fd3c3c0061cc8f0e1eec6ee1ee58df001805a0af8bea2fb9d5222298de1cc8f86639c6ee75c58df2fb8bea754888a2c28be22c38756751861674898d71f19abe633cede6b158cb2fa8bee6339d527539d6222284de142870e73e9bbe18b861618c87320d09c427489d6e75198ca71e58cf2fa8bee0398342629888a1c398b618b861618c873217c98ce1409d8274d9c866329c61633dc7e7129d2675d98cb0a28f8e1f198bf915868962dd8b674084d676658b7133850274458a7763850276d58a31dfa87d038c0e2728582f2fa8be25f6d2fa5e2cede4bb53cf36e889e1918cba12c489f02c80aa19142bf22782bd3fcc54e9f942bf2f88bee5e28ff25e28be221193cd03fc05a2e88b9a2f88b0e2fb8aee0ff840203f83560af804e15381da064816903fcba22e680fd5e2cbea5e1d71e1f99ac503fc27203f545760a88ea60753e32c18b0a2c38aee7389d561399d91412c1ca70c4fc32fa8bee3f0904a30486071819835412cfc22fa8bee5fc9a9a3f1c84669c4f873c39d4e73584c273e4f0f3c39cce1399d013c3c4ce12f9cd92f3dd066f28ac332e88f302c84b117fdc7e1339c7117cddd61409da1170ccc612a40e372584ce72c405b038800617085fe0169c3a1339c49016cbee2f9821a01685f217f8006038805a1708fc600180e21708b0a2fa8b0e2fb88c61ee86ee1d588951eedda61339d1d17fc006038805a1709cfa17f9bbe1369d4d17fcbee2f980e2710821a17cc26e23445c312e8be62fb85c2710821a8ef8cba7589d4e1429bbe09b9ca1170c4ba17085f27188cba12b80b271284fe6e945f31409c49170c4ba2f98bee086a3be32e80e609b9cbe1409cb1039c5fe3e19bd5016c00612e85c262c80e617c87ba016a3be229ccba3318dcd1eec7ba74a88ba16f8f0d1eec8a21738bcd17fc50613f9d99016dcf60169d0517cc0e617080061ee815e2b088f23f1405b1f085fe01685f117fcbea2fb8bce60085e72159ac5039d8b27548be62fa9d6a2298f0e) (ReplayFast.packedGroup 6 0x6f85c8736781ee28e4e9b2f989263a65c833228c7e37049af10da8a22ec89ae33fa68171cdc7214b5c7f20f853d71ece4e3178c429ec5c7711485b5282caf62825c739c0811d3fcc64e3fc864971bc43e9f25c6b36e97f9719cc963855c6310786f9716e3920d357ff20788126a04fcf3f397fe6065c53005801a0835c4f2d7a405712c99e072838e9ae8a1d710e1561f0a10970fccee340a4ad70ecd9a21d864d70de1ca15ea25170cc43e1475c2f2378a762c757277088a4a5c95c2b064819e01342b72d682b69735c27913852d708ca462979751707e28280b8a168a25c172bda745704c42a1088755637c2fe6378359635c10e63597d95ffc8125ff5c0f31fa451702ca6e40f5c07461918a013516345991620135c032d088ea409d0262575bff0da90456fec87639582fe98051b31c286fa37886b946bd1ae46c804d6fdc81620296e16fccaf23005beb3008af22be8a362ed83b95ffc80a20597fd2cec4222ce5be71e0a94d0cac2ea0ca5be32d2a5356f7cb2a8ee5bdb31da34d39ecb4a39e4c132088c111a5c8561a55bd713da9656f4c2ee9f75bcb2d2a679666cbea666467332486716f1c0c282c5bc3054a93d6efcb4aa1e5bbb0f6a86d6edcb629515bb30c3a6f56ebcb329b644372faa435103c40e10d5bab2c9a7111c9cb4e1c95ba70f8a865252c6f62525ba328f8a3a24da8b96ddc3ee41e5b633948e4a92ba4823b34e9b29c8e996aaca522488a191a3c2fe045868d686c0b625b8939684c99e8c159f31c286fa3788e1139ece321e18e79666ca762378b7238f8b1d639c83620f9239637caf61d558d73118c364f38d1d632cb4e2f0a49962fce3ea5b58b78b5a2aa133a231629c8da3168c362d68ab292682c6385582f3a98bbd5fede62a4e57db23688de2db898d5efcd1214a557ba5285a9501c2aa82d53ff2db88da2378d1655e53e305d9f394f7cbea29d88de3f0ce563f053cf23688de0438b6e261536b23888dea01530b23688de9ea50ab2dc8a762378e463f0c2fe2c74f87a4483913c8c43e14b4e272daa7bd307cb729514c174b888ea4b94b0f4c6930a23a931d077c1de26c8a351c9cbc22ac46732aa891519ac66a63f81c64fe466b07481ca4f745e30578d3e87440e72fb866a08981862348be20fe800603985e219c961119ace2600185e21c9866a23481851c9c00603985e258481862f887264ff83e6305472700185e20618bea2c38aee1c9835a0f98ede501472700180e617896122f98bea2fb80ce045810a30793f250193fa4e889222cd936a0d88bf6415905e0878fee8c389664f98cd69f287264f781d20e54c1f2f98be23078f226618a5665c4f232968a6a65a4c1f2f98be24ff93fa29493f119ccb0a9cf867119acb0a2bb876a9b08671178c5e219a891a30785721619cd1307dcd615e9d21039c0e63e146732fa8be266640e7039818619ca96aa0c805919adcee1619d6917fc08a322a461061c006389965206185e217f9cd615e9d222469d6917fc006389965206185e217f8572734891a73b45ff0018e2616196510afcd923618c65061cf2242a85fe0af818517fcf221ba85fe0018e265948b0a2c3866a4f387523f08c1e74a53cf2c28bea2c38bee222888e122875519ac00638996522c28bea2c38bee19a93ce4f6c75622245ff1bd86ea3c8844e1078006389965217f856234c9de117fcb0a2e78df22fa8b0e2fb80420549de234c855a31984921d5888a3f085fe70450ab0018e265949ca242a8572726891a73053cf0018e265948bea2fb866a62c848a222466b2c28b0e1d48fc219a9d513c8c00638996523c88466021808e01e818642adca21639bf13c8cc8e3259de1307c58270447270018bea2fb87265e5990e21198f11c9c0062fa8bee30787265ef4c1f0018bea215883e6584c172c38aee9c94bcf054a4252e1c48e0324ac300881b9230c086a45466b15c86691eec15215547133208086119466b76e891a74a45ff1639d5117cccba12a45e31789c021619bf5178c5921639cd514fc36a95e42bf2f88bee100810a0ff40ff32080fd061cbe22c38bee2bb93d903fc51a038c07a119405b1458ac1015ccc612c40072c28aee0388e96061841e03f8b0a2bb80e2016800612e8b9e2e6853e21682be32e861618c84b200d80561688d4a9228e8d015c0560af800612e805a03f853e2168cba12c80b218b86321858186038889a16e856a1af8b0a2bb85f23a386ee1bd85e213f8c15178dd7674985e271f45f370284fe6e840570af800612e805a03f853e2168cba12c80b218b86321858186038856a2c28aee6ef9d2275b9c4204f8f8e3ea8f1e75a85a2700822a01581820e09c7a105c6f63a342bf0af9cfa7538006105805a03f853e21681860388b0a2bb8e8e38286ee1bda956751871617c818600185a219a45f37579d5a71e8b9a2e19c0227e838227196d10afc006105805a03f853e216818611480e212e8b0a0af859a36e93ce22788d209ba43a048453f23180fd105c53e)) (q (ReplayFast.packedGroup 6 0x8af69ab1b086ce87b69a71d984761a1a219a68c78ea2048cb21788c99f8c8623958b569f8460f11d860da67ca3228e8936083405f0178382060699b13ba409029c0a61748481a65e1ba87a84d6867698f835a0de140a0e5a61c5861649fd17dfe1ca1639f7da60e98213b84e6857698384b84f684867873e2a785553c89a5538761a5fcd4215669770af8dc1a5cc2f60f4a3599d4cbd69d4696b221a911a59ca669cc9bd1a53ce321e0a349a51ce563b55beb07a9bea0f78b8e2e58a36a4fcb160ee693b2688d96a29a95a3738dcaa4bcc76347692b2de839da45d056a1969130bd83d60f168f735b9d5da38ce3e9cf68bb3b89651351cd4615768a30a990a198de6361c0689f0bf8e46704687f3b79a99764e4ae7644d073418cf292b687b3bd8ede6d3686f3b78ef66c768670e68acf2b38bf594dd00e087a535989cf6a9cc901a2b18a25945c1ca087900e98988063b48d6e945671f3bda71d652c03200f820d5ffce022d599493f3d7fe3f35beb0f79be96f9cb426f95bdb2da9bd994bc86a94b5cfb2c9a5016a8cb2a6a853ef3519cf906fc73218581be4fb85650cbcb460cb59572da9955121c2961216827295a8e1994ca4699466cb295a6c99a2cb2a9a265bf2cca5bd9e5cb2a9e567b3395a7b1981cb3298163ab291a3a9a05ce3e53d6813361a489346c9a6352498f346898d9f9c6ee9f7cde238867cf0349881978caf29785a0f07281c668353d7296a7aa4f567cb33e8e919eaca5a98967a70aaa5619dacd5a3745e9b29681ca2cd908224890569cc900e7a66763366a7299d1c11e14a58bb3908e954f4d3d203598b99cdcd1214b5f237c8824280d671f3b79b59423c77e423670f034a70d928cb569286713037a3d59c3c77e0cc670700d8042237820e28d670333e8e89989d00e08781ca0e683962b7a625768c2e60e6476f76895561db956d9bdc27226266f32c587599b6ccbe397502b02190299b0c83e69c6683196825d773c43e0459dcd99eca769e9663f3588a0198de8261be5b0f2969b0d718c42a71866031468dd197dcd1626065f32688a39973c9a2a0a6543124852194dc1ca945e7062b78a25913c36a9134967036896592ac9a29d66487033a58991ece562188ed1918c99e915c1ca9c3644f071a7cd10dc9a210d643724c8a3d909e3929556417212a4070d8a5d90d7c35e0e763fb92aa4818f9c7c6845630b00880460b35b638c281b9270c9c27024abf9278abe2d4a3cd66edb623b2585f322a4511e6d85e539879a555585f1e787ae61742db0a5808e0b6467302486711eac77a1ea948d207c81e66e63d32bc8a358eec52a97c851d8edca525d2975a2689c853e6cfea3e663a70bf88891e4c7921e987aa53657ff20b97fd028c4d20284dab36a8ed58e8c1ee3678a3d8e4cffe418638735885b58dbc92229189618d3c0ba12c634b0bb884a945631b3228c86926630f0bb884a92d8476950630702082d1220ceca3b18d9a2205d633459d6167ec83e67e62d7267a6f14aad2aa29492b58a2c10a0a162630b9a3220e35c270448d16709a06988cc17623a9099876c36242661d39cd89f986be3a209740eb03a9c2a09f615730d804d66ec82666e443b31c843926de30a26d60b35ca8a465d360a302e820d757c8ea7579f05821e8b206b5f737618d962e38b9228c9f3b2c48ec57c1ca4697d5d939239d91798c48a39588761d65de306882856fccbc66fca631777c9066325ddb0b9a881774d616199936d553c77a1e487aa5534fc72148fc5757dd5e7745dd723a9dd176ec99e76e5dd32cb8a85773cd1614b5dcb045a8f540ac59640a5dc73228909770c1d29dc5dbf293a34976eca4e2874adb404901e2b6903d76dcb023b15db32d3a3e576acb5e2498985769c45616a5da31e787866885d9f3ca825d766c91e9d85d972d3a8b273f592b2498b5e64a9c4d764ce5621d8ed5763ce5621d9529762c29e98f5d87365a3862ff5c3b1229c3975fcbde75f5d833958ec575fc99e0728a4e712838e2b49d7b40f8f6175dcd9a1915d732679c0975bc48a70c5d6b1c28c8667c5d630448991757d01a40b5d5b3658a39755c0de0cc5d530219c99753cc2a9da46e71b9a1ed751c4b624c8cc6290582f3168c52238982d750c51e7c1852d74fc14a74b5d370bf875974cc6161485d2f02a820d53dc86a54a53570438285326d4f60369355025c0963265d2b34c8565749c65a7845d230238469747c5728985d1b188a38d745e92e1bf5d13052820d743c2961ad5d0b71c80fa14b5d0730a8e5d740c4a612a80c23e25cff2d3a3e698d872573ec1661595cf734c856173cc41e10985a573bc43e1695ceb10f85b5739cb2e9405ce33238469737c0aa0465cdb218a611735cc2e3138e11734c74a1d683061ad5ccf0b9a7b5732c73a1cd8b1d731ce563b45cc31f895916ffcbde6ff5cbf35c81ce2885cb334c8559729c1129c7502b05481b12e0d02a2e05c9b3258469725cc8638449af36589ad723cf663d09be1722e486) (ReplayFast.packedGroup 6 0x65192224898d9aaaea8cba9ea8c9aaece3e9aba96d36bce3e36b594776399463bda8cb50f9651651d52264faabe5edaaba651a8c9aafcd9a21f95baa9e88c659468cb656952264f9226488836a20daaba665aa7a2d2965221aaa3a1daa8ca4286abb656a8161f496518eac8ea8ea6a332fa85c2a8c9d01aadc6321706ab30faa62d0e6e8260e6526b0aa9269aabe64293aaaab2f08769a28c3622cca8a18c8e3229bb670f2cf83299b9c2ea9c35f3b21ba52e04b8bba9b95d5b07081d26618d967568a3e2ec9f39aa9d61292b8d1e3b189ae38a998a8d281d2aa8cfda3dba9ad48ad2223bb922948bd2263bb922d0f0c3c60f08b1a2eea86199ec042012837699e6a9f31e8e12aa6cc423476a976508eee64f6a9365d998210d9989aa3c0d2aa2c36a8985bb30f69bb1aa1cb3e034865a29681ce0978f324188bf5a9ccef2a9c995daa0cee23bc999d2b9cbd629580d62b96a7f35caa2da9ecef63bc9995a9ddd86365a56f2e4a729659d966294a56d659d9722929965a9cc7ce59a454ba678219075ca3636d413f04f85fa28581d61526a6f047a19300a81a97d2c9c609194617d0df4205e817e4cc5f434d38172527457715d817205e974551be16a39ca19115dd46e05f939515bc5767d2856e7d0457716285768346a6b15c9f49a99c56a3238d69a98cc4e35a6a5f15a81b5a96c93e0476a5707f909da94c2c676c6a4f2d7a8369d667bf2da8e469ef44c783ca0d61319e3da8bea2e6a86a4b6ec8bba3df6a470358a560956a439918b1da8fce561d66a3b21a88cda8dc9222958a25a8ccbaa9ca4a8b0a98a89a8bd0224039f058ddc3f28dd65eb2f08b4e38298caa7ca5e9a8acbba0f067bb05d91d63caa7b9a89ce0a9286a2301c811ea87c02a06b6a1b2f189f90e1c2a60e16a172d883e29366a1305d9dbda83c2ba9276a0b0fa9cb9a81c93e23a8a627d7a74e85d66572d0a655a80c1c6a7f4ab73828ab5a7fc8560e569fb2e28b1d3d3d1d63d34a679138a669cc4daf21a8b7236b69f723aa29da7ccc7e3a169ef2c48985a7ac842970cd723ad626b0d8a5c1816cb6a2646057878a21e12fa279056c2f60565d233259d211d2c42a1088749002ccaa34985ee0025e278169e26255a0557a8e26a2559ea1a79cbca23d89f5a78e6ae36f69df297a9912ddcede4e64a2b3da901a3d98bde24881d22dd8a299f7ce462dca5663a38c7a9f7635b045a359183c65a18344a702e861a12969db66692f9a75ce320bba48720d8b42072836aa09839d5f1df4e08a9e3d207c81e92197ee20397c5921c80a20697c936ae4ae36a4fc32fa8fc166fc2fa8d9481f204881d26dc9b62ef457f835a10215f9f4d641c422109864563fd9ce5f3883666f56430a7a485540d90663f964254058f7365a729590d8f60fb96521fc9641a74ce469cf58ff641964263f990f1fc9651640ce4641b58ff0c698f622698fb97e876963de85aa74907a64098fa99098f63b6990e7759022403a4f62e4a4da2bd8ec635b8d967c198fda74e62e64260b70348b328c8853d1b9c6e682d668b29888ea9a269cf2488a56072a83da72e96e31e8c1da71c3d672e50431758d7939bcb422958fee3d0a55639b98dd2b9c9222d28ae64108e723c298dd50fc86a231538f50f87e64e36843248a84136bced29518eca3a58dae31ea4ada70dcda2e492999c5e7162fd4ad33d88f6a40f901a2b48a29a4acbde405901e40e8f72a4a415b0f58b66056a911a60c7d250f69732e48bfd9abde2e3a7a729056c15a0ef653b18e8dcd93ecd5a31964e331d8e8956ece3e3b4546716e85be17285c683da166a5ea0094f4c61a32ea3bd326cc9a4f480de0349465326cc9a56e646331f891572ecb669365cb772e9cb62c7610f1ef87c6843644b32e9de1818cd6227f5de31ed84b20308b1d729db162959b3970ac02a00681213c9c59a03f448308c9f4d075c1d63c98fa9002c4820028541689cbba0f258df2d1a4e1635ca6697553cf8d4829e73e53573678dc94c8e06e912a13d4a6c3ee93f526b9ab9aa1475d00e087836291851cf00b803a085507f0a483750d2c3e623342b741f83e60439de20ad9ca60d2507f41f83e663591ce0bc82fa70a9355473c3e693e507f0ad83e60439de230e8022914810e2dba35a2c589850adc3e604382b610a84224d5a53a05b81c2473834aa5c98de0b18eee3178c561078c4a30e842a4a6927247591960bb907e0a7a061473c3e694e81c204382b641e9322108842a0d2a97263782c6473929249a9a264b142b74f382b5459d16e459883645042b70f9810e0ada98270a82fa93e69bf6bb87da69a698f0578565a60c3e64d563e314b852202c84b514ee982a63447f14ea3e211f646f0f482f638fa46d056c35a0d480aa01d8159855c41e8558469a6ec07aa6dcc8211a5c5b70587510b0cb5a0b09c59a6ccde21ab69af0da82ee20d839d748c6f6748698702a811e00682157dfe9867df69ab0f7a6412adcb5a2ad409b1338099877e9aa87786da))) (q (q (ReplayFast.packedGroup 6 0x2678a4e475817640089d1543e00aa8e8219542d9120e753e70e799123aa84624f994020e79ba65ee8e76226aaae54999760b998de3ce821e403a6ca6629507365998d4f9c39e6e98eaa11897ba39d83f2a16a642936907a660997659a8b6666495260b9a5bd39dc39e22697b639d99620e79ba63aa84625ee995e0da8bde91e99422fc907aa169986a8e9992660998a5408a6e26781d265f4e770e7889a2fc8e76540886a65888cd39dd7b60e7991239d8e6a91e839e6e9889a3aa8462aab95062f7998e4f999720bb87860749512543a9ae2488f66a09903a4ce8a6e0fc907a54753e70e7889aaab8e7639c950a64b99364f983f2a16907a64c902664e598f0e79d86aaa99877618b929368af63b1597364d8786546594f2678bd607482ee65c996e6538a6e0da997f75ea9ad65cc922a4a9f05658c3ee63e59472f192995edc39e5ed99130fb9cb95edd94622697b62a099115edc39e5eda5fa54757b70e78eaa11897b6656e5fa66457b70e7889aaab9ba63658eaa1188e7239d87864f99cda2e497b54f9d50664b99364f982e60358a569b759470e7990f0fc88d15edc39e97e876a93d566f2d180d69b755075ee950652d5153889a04a17aa25d453c4221078521118d90e59b839e6ed8b6238f8e9631e8be2454914e8cc8d0ea9d8d1278ba586596965659796121188a7a29197b559bd90e59b593f0ec8219645c9828168c929eb590f47e990d642cb1238ea69d63bcb623438e8a8fa8c9264a57b74f38e3e92b922e6f197a390fa785409cb2a23a8a46248902547ec39e226a5fa47e979b0fba62d47ec39e1daa62d0e7c39e47e57970bfa3f21d556672349651577c2fe0d688d621688cd548c1caa00a7aaa4553cf3908ce63a5522f48aa28288884be879522b48aa1c2133a1a548ac4c2139a205488c0fe003521b3908e3a485cdd29f08dcd0e7c39e3b799621f9966d423c2ea42352137aa9e8212f9e6d480c86623351fb577966547dc85e23151ab1ad8751469c3da2334a6701da6c51cbc14a8bf44730d8a73292d43b70f9a7250e7c3b6299839e5edaa7a469439f6518a6654083b6a9e9652480a81a75682e6656883e0da839e3d9904e3d08fd6a11995a20fa81a0b9999664f8e321e1a94e1cb961211c9bca033852a3358e79299c3b63bb995e0edaa7a3bb9946480922e48aa81a46997ba642908a29999762948a5e662a93a6604a6748083b6a9e922e48a8eee2999402651990aa0691a65ee908a46a961259489ae6628a4a66091fa47faa9647d877e3738ceaaa951ff2189cc6362a7b147eccfe9da51f7584990a20fa81aaa585c21df847692ca0f60a7921a1da51ab46a9976345811281aa8963748d7e3228d6a23d89ee1da828546aca52297998aa299981299d2020eda81a3bb9946a9e91a65ee990a2cf81c6657a7d2422821e4158a65469e8525945113218a5c90edd2223bd965238f920264592223bd965238f920265195223a091124f391fe0ed91aa00c8422008842647d91a690e8d1221b92120499e7a58451ab31e8e829fa886e5e597a25e78d129619e2e584979a37898ed0edce3e2fa8036010802647e91aa70b855690e8d1221b83b6485812658480de78353cf31e8e825948e3e218874a3b2a7ea2338b920128026236876a482cab2481ce0a0b351ff6519202548838a3a08e3e2fa93ce3828df61ab8d12584996678b91f6482920663b91fd659c036012831670b53cf48092223bd91176449651444cc7a3a08ef65948e3e445911278ba7ea9aba43a344a58637d8de271e880621b8d6e1708d9658484624f394b5646ca52a1055234888ef6594920238f8fde64452236468e8a3449221489c8621d65223584991a9518b6a3a28e3e3f7920254899465409226488a6ae3658cfa3398dba661996619596529ec993e170877e11da229659d52265c9612037998e7b080fea55a07e65f9966a7d607f584998e548a6b604980b2a4796660a9a07e82784c282562bb2d58e95289c0d624881ce295825e9548a25341ce3e2da8d063a5621b2d5a08f78b8e95646d91a33999233628dcd646d226488991a65687da648591f88984ee87f591b3818dfa92ba4829ca59173a58b56644c76a23458f32caa50163bc70e11d87661a1aa328865203480995a48087e659958eb0f988d1299ca662969082aa4521f0e390562b3521b2948a4a65d8f9e66052033bb9946480995e3bb87e659a520348098ea48287e645352033bd965238fa46e9538b724f7999a46a920e63982e290e836a4859202382921e3e18a524da9219480d20e1f6920163ace3e9538ef6594a9ca91b8b7262fa7ea2188806a3890b6aaea43a78b9612a8c846235b8d9637d8de24f3979e5e897ae5e697a6294a2b94f3d8ea64498ee64d992e64e81d22488a52289a08e4f3901163ad8ea63c9952645994e11d8766294a22163ad8ea1f6991e294991963ac36a0bba2ba63a991ea1099198aec6861d9a2b99face3e56ea7ea3b259476518ef6594a816a325947) (ReplayFast.packedGroup 6 0xd835a48097960bf8e46910a4ce1d481221ad86f20d55797311803647784b25e5520301080360f482f648082160f1579743a90ba4a59182009804a010803608491ae5e58846639a8164a757970728a5a810a01a9ea84da1339d9d0d6d94242e9182009804a010803620197964a590ea296835a2c682f690e91ae54892850d6d9425e590ea42e9296201918200980360d6930a048435b2968b72009804a01080360d683d246b95224a18d0e5f657972dc802631180360bf8e46910a4ce216812212b97960d540e7316804a31180360bf90aa3919bce21684ae1d586b61ba80e565be7329e2596b3b791a1658c7e646859431f498ea65455df2dc8e466f395de5e5a4cd0edcb729cf8b1a0ed593b0da836645050bb1f490ba654592f0f5992d42ed9121f4993a654920642eaa1647250bb460993a1f4995265090ba26e8026481804a0b4804298b83e20fc914206b90d60a98a4e05d9f3d42ec99e4818b622f59136441910a0d99ba60f897ba44f91227028e3642ea9ea4809119654c7e645d593b1f49182650995264e87e6441593b6579206267836a4c2994e43e938e2919939657c3f298b595b2d88be238f9cda65959532f5836a267912a6548f629bba57a71f92fa201924638f9529654dc0a48192e5653c2e675f594393187e645f593b29b88ea6ff900227259373b891a164bcbc693f528f0bd99994a2d28e43a909a4a25917009804a01080364589c06434917e45e82ea1dd8b3263780d623a8f463ffcffe8db520b23680260128b562f2920a92658fb93190fd2fdca4a2fd52072368026012872648198c9615cb563828ab9500ce0a2d694011a1c6868af52bb146a9b9460d2ba1f99181232c3da23257bb3918bee0c39c2d5edc362a37a7893fecb363fe57af5eba71e6e757b380a8e7280857af3bc8eee6d557aba3aa9b559bc2e659b57a73bb93292a6cd5e2a656573fa8fad594cc969f94c6b2f5899e31a541b219886e59583e250699de9368b62594579f71a85a959ae2fe169566708b9de9597c14aa31a8a9596de3a1f19e41592cdda7418e11506d656a719419552d00a273541b59583e2549886621b954a5068eda98b9415552d6560f8907aa16a642219886e596954a592969667f9a06685909b0d98b4623a81760a99099592c7e6592554b5528eda551565ba859655535d65a53580d6615565b03480da54f5657219965a219886e597886621b87e6595565f3b799dd596d9d61f99691595cede5a656533b699d9592ceda5a655270f688d1547cd62372551b01e8125545c51ea13852d544cd12374447f329847d543c20a973550b130a285541ce4639d446f006846d540c8623958d063b254b70258525500c2c62ae53fb0b1aa2539dcb629ce466b3829db1118ca4e9ee439f1188e6219a839e4fe8e760c6aa8263e4e774fe8462398866a0e7aa8239d83ee59453fb1188e6219aaa8259953eb0358b420b9a6de39c99313fdc99e0a9a64d39dc46219a93e922dc2a62d088b69558e720c89f022a348b79568ff5118c66a0e788b61188e760f8aa8259453f72d1a61e2a253f3780a6727fb4e7722d839ea7188b6118866aaa0965222d8462549839e41e999219a999e2fcaaaea16920265d99825408e765009bea59a998a0a9aa7d39dc39e22d846241e9992657966a22d84620d98e754f9c3de98b44630e784623b8aa16594526b38d884e99451fb0c38e469aa48b747e88b52dee82640e8b7a9ed4f4f1e392691d3c3623d3874d4e8cb6293a8d0e90e8bc23a28b1264551fb47ea8ba118533b391a73922dc39e5ee88b665651172d1a4c922dc66aaa0966a59488b6500839e0d88e76644952539dca820e7831a2cc82a6aab876a65da85a88c998122dca8219a999e0e7aa0a59a9526445882e22da8a1399c87a731466b19a96523aa8462a9c466b0e7866a3998d9654183ee661466b19a889a0e78e760fc83eeaab93f139dce760e79ba641ea64265b97a693696569428b665444e674fe866a4f9839e6e98e664e883f2a16a496936907a5ea8b922bd97b2a3d8ec5399c39e64493fa0e7889a63e8bde24893e62d0866a0e7907aa1694b64ce938e4fd82e629b90267758e6698654b70e7a85a41e93e62d0893e39d8bf2925a4da233aa3a2e48af620188625408ec60748d6e54294b6592965a38c994d542d516757951d52dc36224882e6a28a83e29199794fec66a0e7990e4fe466b4f98e760e79ba62fc822654295065ed8b4252d8d9a540821a5e7866a543951a035a2620d8965d543c226542950652d8d9a0e79ba639d97b62fc9502086950e5e7d7ae29581ce81154b754295065ed93e60e79ba6226a47a64b97ae5e794b62f5892238c82ea63e8b420e7907aa1697b25ea8a6e40dd0364089dd564be47a54295065ed8e7664b950f072950a541822639d839e6e9889a54359330728a5624882e69ba98dd64bd51a64d99520b9a70a8c798dd541c89a54157b70e79ba6226950aaab97a60898e7665a81ca543d8fa54349d3)) (q (ReplayFast.packedGroup 6 0x4c292ae2cd92b22fd905608780e6449a26a45b40e70ed83e60d280e6201927e901916d0f0cb367c1900e46b42cf44790b20ce918244882ce3b791ba29692b24b68e3e9459056635908244992ae343a96d0b3d0b20b3833a44b42cf4609122296833a45b83c20f491262cfa5d6416a3522a392c20b391310f0c33a0f091333b792d9448c33a43c511f42c911e0ce91824c292ae45b90f2448912f3bd92a5448ca5a2369122449912e0a7a5624b094021fe925d44bd0824178fee415821e2cd8a5a44ba556335a56662fa96e49f92da705a78e0f491b944bcb7203380da0d591e62c6a73d448ca5a0c6920a4b082a6958511f0ce88da480920e1ff916d442c1d2a7f50ff3bd8ede4be50e30a8915649d50d70b98362a0750b30ce92d122dc36229681ca989a536487433b0ce88b61f99199426c3f241e4b830fca85929dc8da2388bca27e48b722d8eee42c43c3010803621b9f3a08583c122dd22664492260ce91823168c3629d88b60fca642a16a49641e8b969368e122be909a2e091c66e98e2f3b693192e0c3f22e091ca4c09ba66eea4460ef931e4928e2e201a6512e0c99e2f58a6e413917a96083662e0504f236904d426c8da44c912e44d904f29188ea8be48b729d92264608bd647c8f8622d9106442913244b90ce0d983e2267907a44d8a6e23a90e122dd1f20098f8601081ae29d922646088b639e83e245090d6470909a4c191c939ec02600d811e236804a010907a0b48e7a45e9c0643488ea0359e4d39ece7a4e3a3da4c04e7b23682a681c9f2e23a817643e48b745f91c64bf90fe0f880d6295907a22d931129dd2260ce91824a788c620183f247c838a3e193066ef802601282d201083760da8be23168a76237803639ea84660b8bfa732a636447a57a3d8a352413917a45f9dd6701504f2a387d64994e7b3168c36384802601282d200d811e23686ba448a6363d9904e4478e7a8b490fa4c08f5a45e511f44187d64474e7b009804a010803639e91624a292854c1c04201283762f888e229d88de00d8b4e2f0982e23188620c58eb94a7c8d248952830b9a0b5448e70a448910243a524f3b697a547cc8da00988de00d8b5e42e91f148ec30e7985227654833a1f38ef24665203068a06147eca762378b5a3f051f3046898547bceda4be51eb358a9e5477cb4a1ebaa8d476c3de41e511b3d99caa40e510f1c9894a63250e39ddaa1142ec8da2378b5e97d4f87236802623880422f1a3329748b4e87489f635881a9263c87a3df830e689433b4608026314804200d87d20ce8f8608990e238f90ba296910e44a911a4769246159821642291be26391de9ef887a0479e0d477cc4600d84b6477498f035898e2da92dd477cd12089802600da43a9d151db1f4833a3e190e242e910e446912a4608a5a975905608791da4a0a70a96691bd263c8da23780ce035898e4b751db79891fa0b891be0daa7b5446d12a4608a5a975906a3cd91ea034a3d64a0911a7639245446c1ce9a0510f4608f8643882260ce8026010803647c811e476912e477910e036a816085911a0739d25477cf86089833a009803647c811e4388c46477a81643851db438a8160ce8f8643890ba47c9202476822600980360478c46477e84612d97bd476ce3e089802600d811e460804247ba8160858c4600d84ae2968c5a01292261ae91da0739e1a7829e161c5aa8647751db476a7a248e52033e182260ce802600d91f204790e246090ba2968e3e2be92023a5924e4a78dba7bf91ef03580d247b529f4388e3e2bea739493d1822968d1244b822600980360478c46443a81603684ae003922d480c04a00da47a3b4886e0c551f3a0290e142ed0ba42c5167843a1413abe9ce3aba825440c36a7334f874408f866585157236829e0a998564c74f8747c833a42e9182009804a010803648082ce1f99106464924e462915645882ea469993a45091663e1515747c87e60ce90ba4419182480919249388ca450908aa0591550b3c026012929e41c82cd469c86e469529f38f8bea2368b562ac8b923b2a8622189965493ca524c29179480c7e643451f31f4995146bd0562fd510342e8ede42cc7e64644ae33b7924d1add0b22b88eb50cec6b61bc833a438d0ba1f9835b65a91910ced0ba650993a00d804208486b60d68b7246098be38f999a0b8943ea388d0e23188d2201833a43887e645050e30098036048a70a48090e244091f24c1924e07280da74950e346b90fa4388b36294847146bc8da29681ca7a68f86a54a77246b9301480d192434a80245e51af2e48ab1412cd0e04846b71f4918242e835a65090f61ad91be0bd978aa7646b74bb8a5a20d95224c292dd0d6d9422dc90ba1f4918201080360d690f64a090aa5ee91be0848402412435b65090ba0d686b6a74929643a91822968806009804a01080364ff928654891ae1bcc3d223446b70d6994242e9182009804a0108036a74929643a8a5aa3893fe480929e4a191ae21195210d6d9422dc8026316804a) (ReplayFast.packedGroup 5 0x455ca4e71251372fc972544cc1a28e1479b9c180e51e4c7921e6512f2f09d953f1c82e3f1512744b886a2189126668512f38fa9ca62f952a48d92329fa512791b98be21a99a65f088d20fb83e69c299b2502821e415908234399ad448e6a212d80c290f511f30a8c423908cf68ae8e2143ecf2a3cc821e418a865127c49e1d650f37df90eb16d839d42ec636a5e44c713190ea42ea0cd43ac4d2133921142ec4e683d44e313890ba8ca850213f9e8d42ec4e27a0a1fe141a225138d0ba13884d21359ed9138d0ba7aa84e28a150bb13384de1369eb942cd0ba42ca99613384de87150bb42e991e13984f688250bb867a19a140a1a942cc4be1329509426c42600680420578309413d6ba3b796c140dc62a6304f87042a3f52c3c43e9c649cf2cb8a6e2f5892240d433b2d983f5039c0e60ce90ba039833a2738eee4b249cf0398e620ce91823168c3627392ae2c383f2426a85a4b092b2384904d2c3cb0e0ce918243c916e3e189d24ac4b0f0ce80e62c390b24b290ea3b692d943adba642e50e30098036047804206b912a4b8917643da3da4b750bb3bc92a52ace49a1bd8ab142cceee0394f872f1a4963e14b0f0ce91b9273cb5e2368026237803699090ba26183f20fb8119039c33a0398b0e46e437b7c19012401899e2f588eaa8b9c0a0de89cd2c3cb0e42c91222d8833a46092a643892da2ff916e43a91260d88bc64ac994e64390f143ad16e0d88be22f590aa4a69b7649f8bc64b092b22679c0a3d8a78d438d12242c833a2c392a6039979a45b912665692062e492c28dd8f5a43c50cf2cc8f628d48a8d39ec3620e54b0f0ce87f245b45f73b892550b3c85238d85f69e340e7039911e44b82ce42c833a009804a2d897ba39e83d648182d24338ee24498b625ee833a46080260108036931930a06b99162c3a59a4b0913208592420a981ce7c34b0f236931a2c390e24f850cf48190eaa6090ce43498fa1dd82ea4c2a5be43e4e7b44b82ce42c8ee22d8833a00980423008bc606b92da4ac928e4c28e7a449513345b81764ac512f0b390b244888da009804200da4c64c281ae44b90f64b892de45d817644c83d644a920604780d63059dfd44cd0f64b88176236907a3059f5944bc33a45b83e29048026010a4c606b930a0ce88da4ac90f24aba77a4b05123039911f0ce92c90b3c0e642c833a4f992c9039c2ce0398ede0ce92da3bd91a64a940e70ce91ba460833a42c911e0b380e644b43b714084f679a40e7))))) (ReplayFast.packedGroup 1 0x460c26674f4a8f2cc8a8d351c6267b2479b2388799230c5a223041670598d4545fcbca5ff517b4da80e53fcd9063fc51630059d09))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,58550957),(2,5378642594998538279),(3,22181617672),(20,17475970563631),(21,16448426692230),(22,31320526473),(23,9432438199556618),(37,28507736741),(38,5299826304731077671),(40,10351839844781577),(41,10351221367918095),(56,15691170269833),(57,105667),(58,917737665011678831778953),(59,3500750621911618697),(63,31317904009),(64,4602061611485199522),(74,13766483845257),(75,34290097823),(76,16447352950406),(77,8105691971669638),(79,1025706676258529615366),(80,10492576929961482),(81,12530342776457),(86,7929840842391193),(89,27291900075),(97,58556597),(109,27425579149),(111,25682597543),(117,2347050187580591660174),(119,27835048587),(127,3500961729889246852),(128,3735817413582200452),(134,14179607584911),(135,211743),(152,4902736442195976712),(162,17488091869212),(166,17475173643288),(173,8739562842305169),(174,3843905110712587398),(175,8531072653024930),(176,7755220623109253),(179,8742151929373),(181,28501422229),(182,14592735267477),(183,9859944751048721),(192,25543392915),(194,3501489495608204420),(200,19248976242696),(202,9857678894709273),(203,572496398676731497819156),(205,16309915047562),(206,7931421658528912),(210,25953907345),(214,34150123036),(215,13479879285156878),(220,15897731878030),(222,1984580015852130845),(225,9998206727893516),(227,19657937923086),(228,19662099985430),(229,19662099985422),(230,558052327428067541131790),(231,88108),(237,5779596979229192),(238,11016497343630),(239,13078217176214),(240,7572182309449),(241,13078217174158),(242,13078081645710),(259,20075359784997),(260,10351222039006729),(261,8777842679958165),(262,10774259678341171),(267,10277415978813956),(268,10280715588489253),(269,34279889609),(270,10278585284708868),(279,12392635386500),(280,2784860963086856),(281,15691170269828),(282,15692244011652),(283,15692245060235),(284,1750498385116020253),(286,7927568107846684),(287,496384410678480391392778),(288,5639131145183759),(289,3230746234357879940),(293,8389854532038313),(295,8671255282409110),(297,12529940123279),(298,15829952975015),(299,15828877659782),(300,15829951401606),(301,15829952974470),(305,11429486858281),(312,31182098473),(333,32936921749),(334,31181586473),(335,19662107328025),(336,10492233332577802),(337,10492234943190538),(338,4294546066851831434),(341,23399061130),(342,31452649643),(343,16103756617354),(344,31452124810),(345,31452649098),(347,5992634760847917),(349,8739762410117645),(351,5992634760847405),(368,16448428265639),(375,8952249480937488),(376,32123213455),(377,4582417027366936095),(380,16036111405223),(381,17480965194286),(383,31865277069),(385,4582423495455047223),(387,2787442124183145030158),(410,17141404625556),(412,32935873173),(414,10383794401464336),(416,5590769657777778198),(417,8597226790088245),(418,10770410850248210),(419,7508108479124121),(420,199467),(421,6767929773030943),(426,24474904210),(427,32528492723),(428,16654588274322),(429,28398218411031),(430,32528492178),(436,12254117392437),(441,16789602857013),(444,50675353),(452,16034767653517),(455,23523794952),(456,10911423485731878),(457,30254925972),(458,8989020060222626),(459,14038809517709),(466,49901219),(467,1443936741721647121),(472,4474338760936452153),(474,7470928281763884),(475,3465180459479367737),(484,6767791535354425),(486,26218151056),(490,6414017338044956),(493,26757124263),(494,23399061133),(512,18274603528),(519,12530340102719),(544,8989227819822238),(551,16378768200327),(553,118439),(554,2236207379967984883362),(555,8952249487228968),(557,3876957330356753),(559,18274608136),(560,31853726349),(562,25952075409),(565,15828877659785),(571,10488935200871949),(572,15829951401609),(578,15696548434117),(579,14595962014340),(580,15695473642116),(581,15696547383940),(582,62215821),(590,15833181032070),(592,17475970035247),(593,3417908137176081),(594,32928516757),(601,3027142627265470812689),(606,14037734197265),(610,31191304328),(611,34273574542),(613,13839371951271),(619,17551302427810),(621,1182753896725525078029453),(624,7515317360938726413),(627,2183899827332747798),(628,5439181568529),(629,23444099205132),(632,4511953607518925965),(636,17484855922716),(639,31729223820),(642,29175148198),(646,11759150178276422),(647,11757088458443790),(648,11759150178277902),(649,1984368424414622225),(650,1356409523169436475604502),(652,31998186694),(653,27836124302),(654,31998186638),(655,31998184590),(656,16383071587470),(665,7049264363806857),(669,28642215564),(673,45657139780),(674,11968745250503193),(675,45656324633),(678,8530935482505890),(683,32805067465),(684,7755433906367141),(685,17140733536921),(686,16796599290004),(687,8600133716494996),(688,14041901505162),(690,10913279717174822),(691,47270109207),(692,5174009123404526606),(694,11793234220823566),(696,15419380923950),(697,1118156606040701152273),(707,4475783381916144276),(718,4367733624648847527),(733,17474099886096),(734,1018473647945519507741355025),(736,30252827281),(737,3573019803754500231),(744,7891212029933584),(755,31855302285),(756,5639276526051854),(765,24202298039885),(767,59095256),(768,30256771232),(769,30256742041),(770,30256742033),(771,33479299744),(772,13215379258935),(773,3826243522003241536),(774,4583551734236077609),(775,34290919577),(776,201485),(794,2890626692822028),(806,3826100923738925065),(807,7048439326118534),(812,8213862748890262),(816,32130567823),(824,8952249488801838),(833,8989296944317602),(834,33484294825),(838,8812479994763946),(849,32128194186),(853,2236333553466789681826),(873,4602483407068946082),(874,1206476770245366554131618),(875,4602445886096491673),(885,10524531889821712),(892,17212950832818),(902,33350330548),(903,17075369240229),(905,33484804777),(907,17482178687564),(921,34288004767),(923,1989234463802587969233416),(925,33484817065),(926,19662099986958),(930,65399016),(934,16933634019990),(939,694523974084571040630451217),(941,26267916753982),(942,1206236493492571726492822),(945,34291182830),(946,34291182782),(947,34291178686),(948,34290130110),(949,17557085609150),(959,11842739051140),(960,2220195442338317),(961,17484862226460),(962,221977),(963,8741143243976768),(964,17484857508398),(966,18274609672),(967,207629),(968,15967257449096),(969,16317833628297),(972,217873),(973,221969),(976,215833),(978,199475),(979,1533938095216669192),(980,213789),(981,4263154346635793),(982,5845323887121),(983,181023),(987,219935),(988,221983),(990,201509),(991,34291150495),(993,8772542816397457),(994,8142874722520726),(995,20493313791503),(996,203559),(998,188199),(999,28642218644),(1000,3418389173513224),(1001,6597182546201040399),(1004,217903),(1008,8986886527348377),(1009,13218600484383),(1010,4829585862192536068),(1011,17479216169535),(1012,211767),(1013,215863),(1015,33484826837),(1016,204601),(1017,4511425704497862283),(1018,208751),(1019,215881),(1020,1125715986284631447641220),(1021,1534044062265653785),(1022,11547633910583816),(1023,7659221030466258952),(1025,213837),(1026,217933),(1027,211791),(1030,217935),(1033,7158254836297),(1034,14041767813261),(1037,62740111),(1038,7588219999861902358),(1039,28668659799066),(1040,6597182617747481127),(1041,28393781892122),(1042,4493794751793138820),(1043,17484859074588),(1044,8952249484607518),(1049,603204246493442935081223322),(1051,33484810933),(1052,34290903733),(1053,6767926818665001),(1054,59091616),(1055,21247109770),(1056,47270105617),(1057,33201940107),(1058,3418389581938201),(1059,10915890115400217),(1061,16790406062125),(1062,13079693835915),(1063,1792762621681473227908),(1064,1587452352362197524),(1065,16313000204938),(1066,17140997254809),(1067,17557075361937),(1068,31182112809),(1069,8989152118129817),(1070,32122162831),(1075,38542785049),(1077,10068165572442649),(1078,34279889606),(1079,33484292791),(1080,1885177649388482273344),(1082,31718447148),(1084,61950092),(1086,9612010123181582),(1087,34142519393),(1088,10068167183053329),(1090,10071468406488602),(1091,15490522110117),(1092,4602445886098598562),(1093,9856644067895313),(1094,2649994236566204608534),(1095,17144093698217),(1096,2273100447004600392871),(1097,4602445815626360878),(1099,7931148401453197),(1100,27560069265),(1101,7261737586039324),(1107,60904099),(1108,4185333223974268975),(1109,1425851493430864913),(1112,8174409967804551),(1113,6697285622725691),(1118,130755),(1119,33480354509),(1120,11978432912009),(1129,34276195985),(1130,4440069732687752338),(1132,12531281242258),(1139,14179604701327),(1141,7442766773364734481),(1142,30254907025),(1143,2181820919266419214),(1146,14664816235181),(1147,17480969941568),(1149,50687647),(1150,17552106155673),(1151,8987709012274850),(1152,27566103185),(1153,17141404632728),(1154,17139791922840),(1156,5851894029242888),(1157,8636832474039458),(1158,8777915305133218),(1160,16034766823432),(1162,11429465846313),(1163,22323175465),(1166,17548074373791),(1171,34150123129),(1178,4473854447873583),(1180,2291763998558476365876),(1184,785105595571998831121),(1187,17556937981593),(1190,30256759449),(1194,7261746448605754),(1198,31320001161),(1218,65376963),(1224,6415946715522068),(1230,33476931241),(1237,61972143),(1251,28491950096),(1256,33479301321),(1267,65392344),(1268,16034633436815),(1269,3418735867608593),(1270,2347174807943241088150),(1271,17552508808857),(1273,33479278225),(1274,2182562408059122193),(1275,53304491),(1276,1959036855615046555656),(1277,785430348292074779144),(1278,17139791915673),(1280,17139789556377),(1281,8595168695446041),(1286,25954172462),(1294,14038115834381),(1295,66945711),(1301,1958964517782580133918),(1305,5921977156263467),(1307,32810025081),(1312,11422951961),(1325,4186813586341186696),(1333,3609013347925107209),(1341,34290107055),(1344,4602446367271775906),(1345,33479290537),(1347,27836898975),(1348,65394857),(1349,6415535634976902),(1350,7048441475699334),(1351,62495405),(1353,50675345),(1354,34290105519),(1362,14958866050091020),(1363,8738255421866553),(1374,16249249159844),(1390,34290916542),(1399,4493690921906421913),(1412,23129511976),(1424,14868008937993),(1426,8953906156906678),(1427,60923567),(1428,32939009701),(1429,188203),(1430,6274522053375496),(1431,7262022815260301),(1432,13274275658265),(1433,2887238926039522824),(1434,3681035896667578506),(1435,1876317633397928465),(1505,34141699136),(1506,15419385642560),(1510,33479295641),(1511,4311539844771811369),(1512,2272956331818542517910),(1514,4205110286611468453),(1515,17488091906174),(1516,8174475726312462),(1517,1389292250501490705),(1519,33464601736),(1521,5639138527158799),(1534,15965241806889),(1554,65389269),(1559,16315023723140),(1576,1533409089457764889),(1577,17072014067353),(1580,29980982958),(1581,15965226049577),(1582,33481150168),(1583,34290913433),(1586,32808217284),(1587,17480542355514),(1588,8953903049666600),(1589,24202295128593),(1590,4494256693794400930),(1591,9856648229432337),(1594,50672273),(1595,8776399040911561),(1596,45656347156),(1597,34291184335),(1599,3465180047952870958),(1600,33476144821),(1601,31989778062),(1602,4494291604902610082),(1603,59081361),(1604,59081369),(1606,520356405913444222252054),(1608,66965735),(1609,3500820990655270020),(1610,4187377981426866377),(1611,30252809881),(1612,2784589441151505),(1613,34142454300),(1615,7261129466519695),(1617,30252827289),(1618,11979107934351),(1619,2784860962304529),(1621,17139657446069),(1623,33479295633),(1625,4439367833563511960),(1626,34142470684),(1627,1750498386051349014),(1646,8989225404431522),(1647,4439367835569164935),(1648,3825468013987003935),(1660,8741420820416660),(1662,2346201392622937601567),(1666,20218434833935),(1667,4474830784305046031),(1668,3875789111331908),(1670,15833180768905),(1673,17274131786894),(1704,23376050819604),(1706,11759152459977801),(1731,1903624281370101055505),(1752,2309849960703174187652),(1768,4294723363639204996),(1769,34284602015),(1770,6677218756628),(1771,45656336921),(1772,8985302345266321),(1773,34290919649),(1776,27425327757),(1778,19257708261896),(1780,19661164658193),(1781,18281157157),(1782,33482459849),(1783,1876493624525727752),(1784,9859944751049745),(1785,25854782762537),(1786,30253334161),(1788,16385488820896),(1789,8949346196026908),(1790,17548074373785),(1792,2183407246257721926),(1794,28668660585498),(1795,16040145816196),(1796,33065617046),(1799,16374315118640),(1800,7895466451964444),(1801,7473132681384593),(1802,13766481745545),(1804,12461489343624),(1805,16240656539693),(1806,17548074373774),(1807,8989294794986146),(1808,13079559566904),(1811,15973171958408),(1812,11978433175173),(1814,3429186710475713684),(1816,47531668),(1817,17075377105061),(1819,8175374328224425),(1820,4186388964260782212),(1821,16242135341189),(1823,19661701529113),(1824,62507717),(1825,27836112529),(1826,1117092803933618056209),(1827,10106235355671569),(1829,17075377134292),(1830,16860475116164),(1833,2069753352429886537745),(1836,31855302827),(1837,4439155489703537726),(1838,59064473),(1839,6021283025603812881),(1840,15413589072408),(1841,34288008375),(1844,8672011196655782),(1845,33350342356),(1846,34291155639),(1847,5921439236297348),(1848,16310719302276),(1849,45665790484),(1850,16242135356044),(1851,12461489607308),(1852,45434508),(1853,31854777994),(1854,45659499028),(1855,7931148401453188),(1856,4006810749039628455),(1859,32527967893),(1860,6132957785692806),(1861,16800080816804),(1862,31859758735),(1863,8385577646842413),(1864,32927468181),(1866,31855302282),(1867,6132957785691273),(1868,8175923277681316),(1869,16930540702873),(1870,7258857692535430),(1872,6415535634980488),(1873,3736100264967216262),(1875,33350340276),(1876,16860475116173),(1877,5047132831447527958),(1879,4264879594445385),(1880,14870436729489),(1882,8742039295707284),(1883,6451201851085448),(1884,14678354221111834),(1885,17546999319694),(1886,19735127823386),(1888,34291178679),(1890,9861881797816854),(1891,66940591),(1892,2356327461936969899682),(1894,15488904400967),(1896,19662099984910),(1897,16248579906218),(1898,15489718126728),(1900,32808217236),(1901,34291178707),(1902,11757019469455886),(1903,11686650724753932),(1904,1206513730503194569358874),(1905,16315023724741),(1906,14871242822297),(1907,13836953670297),(1908,3140426219502459932),(1909,23380884757065),(1910,5848685624857),(1911,16798347274957),(1912,2273100658525699920039),(1929,4186246367569547790),(1931,8989158574228642),(1948,18274600968),(1960,3536812811076276778),(1970,32123737738),(1982,34291176167),(1984,174873),(1992,5005812305239049),(2000,7188076605747213),(2002,1885175847345810840073),(2011,22860077101),(2012,66962127),(2015,31718447149),(2038,16789600755757),(2069,6696460158005289),(2074,27029230225),(2081,3970782161124006538),(2083,4602449466096714914),(2088,6133578140294794),(2090,27417975433),(2092,3826314219851389468),(2115,13079559566899),(2133,3248514064563375236),(2148,11839114382980),(2155,10103418794548232),(2164,3970640873626081412),(2166,1588262417554745356),(2167,32795871285),(2180,4293419615016476198),(2182,4602449466095928482),(2188,813190677333598021649),(2197,34150085178),(2200,1587239527471389704),(2210,11635106587276),(2229,11694760028576268),(2239,14038809516682),(2240,10280714513697284),(2241,14588969297037),(2242,24201998485),(2243,2127673134846066202),(2244,4458087161577702562),(2245,25543124622),(2246,16317309628629),(2248,1172955595479802194952),(2249,33735927442),(2251,32930355365),(2252,59093197),(2253,15489718391438),(2254,31998186126),(2255,15415736563240),(2256,30253355662),(2257,6838365632402564),(2258,5588619149530911263),(2259,15829951401615),(2260,213845),(2261,181077),(2262,13835339641494),(2263,8425243860378778),(2264,2309849608515594040461),(2265,4439367835568378503),(2266,4439367835577029255),(2268,15489719176334),(2269,17141406466705),(2270,16935246204054),(2271,5848678280212),(2272,5569045624065103),(2274,8953286329195687),(2275,31855302287),(2276,181065),(2277,17075374762163),(2278,4511425704489727115),(2279,6415121025106489),(2280,27835063953),(2281,8950050327179927),(2282,1588263179654535176),(2283,13218342791208),(2284,32930621074),(2285,1201097793283030908965404),(2286,2272252536000769239688),(2287,15828877659791),(2288,16247378221195),(2289,3681070253720017546),(2290,28506688165),(2291,27432946341),(2292,29179614350),(2293,3418389043491336),(2295,17488072963096),(2296,8178604277584548),(2297,8174478137783859),(2298,15971963998916),(2299,10699972713928744),(2300,64317077),(2301,17131724417160),(2302,4602273061315110050),(2303,20897309677608),(2304,17075373435059),(2306,10280714513697293),(2307,10383794401466408),(2309,19661164658205),(2310,65395913),(2311,15212553781407),(2312,9857678618930184),(2313,6362747906616496648),(2314,65394889),(2315,26488164517),(2316,199463),(2317,32004480654),(2318,65400009),(2320,65376951),(2322,2273154701721228365991),(2323,19661701529105),(2324,15696548432516),(2325,3085761198471752987665),(2326,17280321821324),(2327,4511953607518947994),(2328,16040144767620),(2329,4241209726855632538),(2330,16040145817797),(2331,17556937457305),(2332,17132664728724),(2333,4602202693385159842),(2334,34288009911),(2335,31737106603),(2336,8988677133927586),(2337,572496128037579185204241),(2338,4494221511301360290),(2339,4602202692570930850),(2340,1117615468743070593556),(2341,30256759441),(2342,16797136956100),(2343,16797136956052),(2344,17143954774676),(2345,24202298038857),(2346,31998188233),(2347,8989294401258658),(2349,19661164658202),(2350,8777913827689634),(2351,37740650521),(2352,30252831392),(2353,65389261),(2355,33484288183),(2356,5848679330326),(2357,4263157568387609),(2358,59093152),(2359,9857472864203286),(2360,33484298981),(2361,196431),(2362,59095241),(2363,3500503231391665284),(2364,23376455572041),(2365,59095200),(2366,4367839246761165986),(2367,30256742553),(2368,45657139732),(2369,14661857919129),(2370,5848679856665),(2371,1107158976465086441919622),(2372,196399),(2374,3428587610832396329),(2375,17136699133078),(2376,34291184318),(2377,33484295896),(2378,65398935),(2379,34291155631),(2380,17143959761095),(2382,31188672143),(2383,11002643238437),(2384,15973968859812),(2385,34290919640),(2386,32796664995),(2387,33484826777),(2388,171793),(2389,5912387943879447048),(2391,3027142627610009571848),(2392,13041442836),(2393,33481125529),(2394,34291146399),(2395,34290916573),(2396,56937),(2397,10488935200347663),(2398,19662099985433),(2399,16248049867460),(2400,23380884732441),(2401,8989155074337442),(2402,14868009003144),(2403,34290913496),(2404,5848548258324),(2405,16930540709023),(2406,34290884255),(2407,4602449396168492194),(2408,8989155079324834),(2409,59091657),(2410,5588619561984085017),(2411,5921439235773062),(2412,17144231342281),(2413,16247378778764),(2414,13081309175465),(2416,13449173369912367),(2417,12599194104974),(2418,8989152120498850),(2420,59087561),(2421,47270109209),(2422,19662106279450),(2423,15695473642133),(2424,65392839),(2425,2254617815286635663509),(2426,4494256074919088309),(2427,22725857385),(2428,31998188174),(2430,115413),(2431,14041903602308),(2432,31719770761),(2433,5844516743176),(2434,4263154077150216),(2435,12254925846064),(2436,34291154103),(2437,16448428265094),(2440,23932512403),(2442,923491852253352173572),(2443,65389216),(2444,31998188230),(2445,8742382893098132),(2446,11015153295410),(2447,15145852557964),(2448,59085472),(2449,6836922120737924),(2450,174925),(2451,2996179539890708),(2453,2182738399456432652),(2454,19657938711054),(2455,59095239),(2456,65389276),(2457,14041896262276),(2458,27836100238),(2459,17144229513944),(2460,14595962014345),(2461,11757088458445326),(2462,17209723291294),(2463,27836125838),(2465,7568867561991580686),(2466,3665026206671368),(2467,17075374246100),(2468,12389946037892),(2469,7047339814490758),(2470,61710022),(2471,4367592540750840994),(2473,17212682104501),(2475,8989158037357730),(2476,2180830838715845283981),(2478,171807),(2479,1206513730503195102030862),(2480,3465172476057116191),(2483,7047339143139972),(2484,9857681042977288),(2485,15147331783189),(2486,8953906156134070),(2487,491939214894153164399112),(2488,65398953),(2489,9857678891561489),(2491,19670831480345),(2492,16931750506150),(2493,8176613288387213),(2494,9859950664497689),(2495,19726388963340),(2496,65399013),(2498,38401764895),(2499,9858297369999897),(2500,3418391463088665),(2501,44988411984),(2502,8741764417800340),(2504,26749511816),(2506,34291184366),(2507,11635106588817),(2509,33464600712),(2511,33484788377),(2512,16247378228876),(2514,17133874524820),(2515,14595962014349),(2516,28392170494490),(2517,34291182799),(2518,31998186697),(2519,11839114910340),(2520,34291184303),(2521,16864779538629),(2522,60934861),(2523,3535753771864068620),(2524,1206513730503194565161998),(2527,1588263248374278156),(2528,5851913163276),(2530,19662099986966),(2532,59087513),(2533,1533938093599765516),(2534,16313948932740),(2535,5851509432844),(2537,6677218748953),(2540,4601779719627959970),(2541,10068163423644689),(2545,15973701997222),(2546,17144231348952),(2547,3608795632000836105),(2549,4602343361617167522),(2550,10071464107322385),(2551,8775501788309145),(2552,4602447191905496738),(2555,2356453067808730606242),(2556,28666779440140),(2557,11841933744778),(2558,8736602387934743),(2559,32000810698),(2560,38545953297),(2561,34279888070),(2562,66974409),(2563,4902736167321215502),(2564,2301041589708156919458),(2565,34290893487),(2568,4602484650471949474),(2569,2649236575264828042257),(2570,27836112526),(2571,159513),(2572,50687663),(2573,59093195),(2574,16385491181254),(2576,520199608588817691063318),(2577,66945719),(2578,8322989976095),(2580,66945695),(2581,19662099986969),(2582,59087520),(2583,34287505583),(2584,17557085586079),(2586,11980451683980),(2587,17481641017928),(2588,12528158519831),(2589,17475179919384),(2590,17483251630676),(2591,8950049103183926),(2592,5848685621782),(2593,14038137640073),(2594,14041762306697),(2595,5173551107811849236),(2596,17484843630620),(2597,62493353),(2598,185125),(2599,33468270233),(2600,2994939759442457),(2601,8986267379913378),(2603,8988676185479842),(2604,15147331820165),(2605,16383068421774),(2607,4902630611648519176),(2608,2051487103508289498246),(2611,4439931887864602281),(2612,8600477307580562),(2613,4403268670215775896),(2614,17075375794355),(2616,34290881177),(2617,24268732929036),(2618,15147331832453),(2619,14041762306692),(2620,2003297547340237325),(2622,8988400770710690),(2623,16310720352421),(2624,23128252557),(2625,32123738283),(2626,3248724678598749748),(2627,12392635386509),(2628,15487425393294),(2630,27431622797),(2631,28494080647),(2632,28494080651),(2633,16240656586797),(2634,3091958432413905595406),(2635,8742042127143080),(2636,14038541081226),(2637,3681071148952526477),(2639,13696692466830),(2640,31326309001),(2641,17557083487415),(2642,16249249158820),(2643,10915477798539807),(2644,3418391196483098),(2645,31328406153),(2646,60661450),(2647,27836108423),(2648,8775843361131652),(2649,1750498178957590033),(2650,2346796504955527967374),(2651,33484820633),(2652,65913560),(2653,4367803924678794914),(2655,33734351019),(2657,3718014944998923913),(2658,13216704909341),(2659,31452649103),(2660,47270111824),(2662,5263905602373962253),(2663,4294723915008778378),(2664,5849893581334),(2665,3212407602299559465),(2666,30251761297),(2667,19661703626254),(2668,32931145907),(2669,16035841395332),(2671,17070126329934),(2672,17553716244121),(2673,59063961),(2674,17556951386777),(2677,2182526809497419281),(2679,24202297252425),(2680,8989158038144162),(2683,17002754574472),(2684,8777846450663621),(2686,8670640976530582),(2687,10071464107324430),(2688,10071464107324433),(2689,1959035444460190441996),(2690,59060881),(2691,1154290462286006700283014),(2694,15489449953420),(2695,14038137638532),(2696,7191376240384649),(2698,17274132053646),(2699,3876132708717076),(2701,11759150042456590),(2703,17549015993494),(2704,595841864647958121852769412),(2705,4902700979855825932),(2706,34273575071),(2707,32002907849),(2708,16797807241881),(2709,917894696594267584400516),(2710,5357938585176137),(2711,27418237485),(2712,16730702321836),(2713,16317976496685),(2714,5992357174729228),(2715,3608941878620525188),(2721,3418319250272785),(2722,1587346799245663240),(2726,8742454443479208),(2727,8742591878238376),(2728,21379690544654),(2731,7930319460139052),(2732,33479275153),(2733,16449638322343),(2734,8989158027117721)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32450,get4 s32450 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32450 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe9859584c38a1f991475889612662962258d8836451947e1f6853e3b7961a087963e41c905638fa816234963290e83fa58a9062a77962d584c7e25845147664914645290b63b7963d664c7da586598b66296363bd9625662d98a663c7e6623598b1f98ef661f52b362fa59e30751c32448ab9418cd6248081a244c85b28f293ee4ac435f28c8a3635b81c20d78eb52b3cf2a3cc821e4188ace0e3457f0b5857e1bf481f20791c266288322129801662e6c25fc598758787a65b759832da8e3e96c597f2c0a35e92e58ff9b8921a3a558c3632a5de76c586b2d18fee3d0a6d225846ef1bb9c9960bd82e08f824e781582f78f823a80057df84a9e520909f5d1ddc776539a39e53e47771dd986a1e198a91ddc7768e798755f4cb562c757af2ec8b929ff8c015c9ce0e92741033a78ea292381014a4e90a4a497dd46ace9e3959cd291e8cc612b802e0c491a9591c8325f455ab108842619055033a78ea260b529320d883e668525fa09a7b5496ceee55851df07191dd3d7cf5e420511fa279291440ceee5094e170ab82a256a479f006a6910aac2aa1f982aa63e879e1fe9a291a1cb561a1479f0aa87fa2e4879e6908e16554929a4404e171e79a423859a3a97e91033bb9a3d385c79e69082aa2e48eee68f9ba692591011e7d25e49682aa3a78e3e78ba96e5548e1668e911e1e79a3d447cb926e9a376440d7e23d6941d1e7ce3e4968e9e4979e2ea5b95520aa8e1668e82a644097e221b91a656e941e365879e68d510338f925a3a7925e78ba96e554a8166699502440985a9b8911e48555030d882a6497925a3a7a4823659a36435a88e9da9a31440d5ba91e88066289a1d385ce3e4968e9e497a2191a1cc7e3808e850aac2aa1a18e1652496fa45b916a3a78eee5eb96fd385ce9e38587da456915e5eb87da1a199725ae4e170aa8d071f694891a1c6860aa8b924a6948a1f694911a1d8fa1a1971a0aa94962e48d063bb8bfe5c54d075c68b661abceee5c5468763e82aa525917645c8e9e5eb42ab63e86860aa86ae63f971645d917238f831a3a78bb22e48d065c18e163a58e8a2d582d65c48e229e997263248a5e27d9709385d8fa1a182aa45d917263046871ab82aa1a187da63f96f91a1ce160aa86ae44096c652096f62d58685473ca529c4468745b916a1a15103385916e45a82aa1ab8e3e3a78bb2218a47a540a7e273496ea5bd8cc692ba7a66158a522bca8065bc4e171f686ad1e7ca5a95846af5a882aa3a7915e4569e2e1f8a8ae591468738f8e9e82342ab63e8e9e65d82aa5a8915a45796a65af96ba6e995e61ab8e5621886861eb9cd2586848a59c883e97e8e1a39c9c3e8bd468763e82aa5a999765ae8b921a146af0aa98fa5a999765ae96be2e4969e1e186876e995e693a9f7292596aa5ac99324dc42ab65d8e9e65f82aa6e9976a5be879e38591021ab86865b651036e9910216e91cd385ce9e3858c8631e8dd10aad9763a782aa6609d4e3858c7a464918e3a79215660d97e0aa99765be976a581a84a5b688621e79d8e5a4883e8b3510376396910aae5fa0aa96fe5bd95ee1e79dd90aae5fa386831a0b5997e0aa91025019601440c79e2e482e6925a8824e3a4ea7dc972a64c974d0aae5fa65f8b925d8960a0aa9bae40890320878f0a440a4964e551030b9910271f91165d596965cc8db2a93597f63e87da5b9597b0aa9711473e47a36588623958bba6ec830e96583ca473a32565dd96265cceee5af59633bb995b1f696fd654ca9a37454071e79405615d85693359438c68dc231fcc7e31ea4991b8c6e2875593b99a83c9647c01e0485917203881a68758ff2d8a97163ec7ea54258e73bc96bd630ce9e78b585731e8e9560be47604057ff1f496fd5f6e5fa0b557c33bb975d5eec2f60f583bd5ebcb7278ba58d5e9c5a65e5df6e0e757273238c861b9552311185a616a8d6606b550b1fc87d25a85463268a6b296d540b2dca4cd4ffcc3e8ef4feb119801a73d45cf166839d026c5ce026476b2a687693ebccc618c84b535dc50e2354ca334981423288fae3fa8d754f8cbaa76d53cb115839d4dac4520e7531f140866d4c6c716619414317281414c1c7fe0e7530310f839d029cca602952ff01f985d499c93e04a40a317580a13c3d2663c352b32f28a0135eccaa6828f9a35e52af25489c64f28d16518529f7f48582894528b15a894aa4952878f39d2292652434909b3149fc7a2618527700d804208352673988eda5eb52472caa4f13c3d2463c39b593d7cf5e9135257298a76d3b0cb123b08a31494cb8e28c524b2549f49491cee25eb52433bc9b8948dc15e08352332989ef5489ceda6d3521f3b89475483ceda6cc46e71b986de1b6a09147cc93e9e651cb393a31115fc2960b4456f15b857d2b8c90a9d9a9f117dd17a4958ae247285f649183f247c45f70399f7217d51f30f88799472c0e67dc925698b8eda49451c70d0aa1e9a551c320798fd46bc2fea8f4a8b2cc8a89466ce3ea72458b162a999) (ReplayFast.packedGroup 6 0x6b25b5f4fa974e1f99ae566ec9ba44499b36bc87e65d758471e0a30d610cdd227d99b2280550354099b94f7e97e9ca530f6118eda610519b5d783e258051131da91126d7930e76d9d9e466911b4f7911976dd19a767911a36bd6d6461918a36b8c1e62fa8e242d968ea6c85f258ca9a65ad5d9f461918a7678ede5d99b724665d9f5b59d9e4669da7461918a446886e38a5d9f528918646296023b787da9c28eee5d996b6087976296190562bc8b6a97590da5ca8a525d35d8b0c081fe0f15c770068565646cd62480a95637453df2dca89e4f79919577e5663448b724f395dd6e0c8962315b7f21988c56dec3fa2345b732188e296d7c7e64445b2721b83f9444d1125bd530f3bd9711466ceee5d85113444919a4b092be3b79afa366aaba6bd930e3be9ab94c3cede4c39af96b6c2aa9ca530fa058e6d466d1124c38e6e466980e91b8ede6be519b466930d646c8622dca7ee586519b0d899d24668e6e4b092be2dc8e4691093ce9cf98566b2a7b26be991a4e383e6577591ba00aa01466ce6e6749a7621282ee0d892c24af8b724f38ede6be98be4668e3eaae8d0e92ba75635b9aca6469ae5041c44a0414d4f353a4f96a7c1a671d4107041851d699e7de1d44a4329080e5680e3ca44c58c73198d66769521b343a43a4868e89446cede5d951134c3911a39b92c24af88ce3b791126be583b3588dc1446d11a1da573f08280e5446d30e3b788ce44692be6be92c239b95c321ba5c94c4e4ba90e530f3bd9ab9446ce6e3b788ce6be8e3ea059a764af96f6603958e4b099d290ea5862cf84726b28af229490da6b94e6f3bb9af5233d6f61fe9a391dac8ce6e0876a3b79b79233dada2339b7e39b95c24c4930e1f690b66994e6f39b87da6994e6f39b983a76d9b262339b7e38f876a6de93124c3a816961a43a6808af26d7908a2949b72365a7562ec8a3139bc76a6de8e6e3bb9b7d39bddb66c9886e4c4930e38ae5ca58648cf1da8eee6de476b1da983a76d9b266e983e26e08eda98b9b7d1dac76a5709d9e6449b251dac76a4e39d9e6c983f20b98bde233a6422019b5e2d18e2a6df8eda6e09f72218973e6dc9a9e9e289221e18e324464e2b7679b261da995e4e3476b0b993124c38e2a6dc9f726e08e6e6d780d63b69b7e2d8973e1da9a02071a7da3d98f6a3d08f3244598c663fcd1263f58c7631865a0e082511dace2a6dc9d9e7dc9b8239b9b5e3b69b7e9988b8ea56973e0d8a62e2d880d62d1831a4c4930e367a82a5938dca28c81c23448b1289898c61e58e8e6998dfa1ff876939bce2a6dc9f726e0aa4e5cf8d6e0b39a9e3b6a4426df4e2b76782e60c681ca38a9b5e5cfa65a3d98f421fe87fe699aaae6559b7e2d29be26318d1610f8dd23c89d8a75a4e2b07282e62f78b460358a56248a68638a9b7e39b8b7938ac2e62d18a56035a6de33581ca2d88e965cf8e2aa09a6594faca564fa5d9f3b89b82767973d76dc7f25cf5d9f1fe9a664c4930e3bc9b7e4a1cb629614abf18ba3bd1d1cab22af47431d087465e84ab38f38ab12afe8ea4a19c9a2af5d97765916a1fc92a1765c7d21f9917175fd50a75f5d87363a43565ec086a6d4e17385997a5255d7f68a87e65a95d733b8976d1e2c78a49f48af22b8ee23bd98e16d1d5b63b795ad1e3e87a6d146d782ba1e21b5a2b517ac78e80b85ea87f478f16f85c6805478b1e4878e1e294f9756c1ea28e8a3e2eda93d753c7921d8527f1e4956249f9a55397ce5e1619fd9397e1ce1639f8119ecdda39745d330caa99029c4d6174867a0295d3f005802a06e5d2715e9e91743df3677c831e7ef5bbb2389bb9742dfc6160a245741c2be1905cd3734857a161a101734e0d615ca0d1733c8de2388a320395ccb0e79c3770da1ca15ca1b570dc58670d529f4a7839d72ac8de2389c2e0395c7b3648cea3735c6b054856170bdc2e28c5c4b2bca53170bc5e2367816628d5c170af8dc9701c4260af9ec96ffdbfe88f858686c5bff15e857286e5bcf3728cae3745bc786585728665bbf161857a87d413f349813d6eec8de28d80e50afcd9e03982bd6ecc02201182d27184ac300f8ac16ebcbd675c5bab297996d425d0966e7c58e15c9fb56e2c27a6ddd036372529f4a785721639fad54bc03a00781b9449d12654b5a1707f8309682c1ea28e446f156855630b846d681ce4694a87591b8ccb234746cb00e801e06a46c71b186e282946c71b186ca8224ee73b996f967fc8ea2979ba966cc08a91859af09382367c859a330aa68d46bc86246b599f1eba8a1666c2e62cf996d665c0d65df59933e288d5662c03aa4c586785a86da83b585b0239d0e30c8469459d16684387c284151ab46aa611586ce3e0aa8ec9584d61213c84fe87156138a184ea87a51473b69895433d0ce5de87e657650cf43391466238eee6245147451a33d479cb923b151474338eee1f99639433d0ce58787e661950cf0e2998a4518362584988e47991e23b798965869072622a81642d984e53890ce92d561b)) (q (ReplayFast.packedGroup 6 0xb0c8720bda41e0b0912d396c1ce772449f396849d793c43e149594f111994d785cdba7335e0f111839d07ac0e607a9bb951ac17251a572710f85213a8cea22e491fa2d682c65c95e030069e0155dd57223a9575782c9a236d415b21c874a056573f2398a89056e9125cf815903ac0ea0a0525705d9255780c9aa8745d8b357845655e52c34b08c0544bc2f644b5d5b7808f6944bc87276247278b587251e7cb4e2f0a8b206b879e44b5ba303580da538474f293874d471c07247151570d89155410ccaa4105a0b7339ba1065c1968f0478b2268789615ce4661551d729391d5616c6ea616458b31b85895c4c3c25c4590b3628d7e36580e631950af3659a0a2ec9d5a0f690ad5f1ca82a814e4339099093e9dccea78437b291837917ec5fa3e9566f291a655599ca5659b4bd32f497c608d9665781cbc22d385b616a81528214a173968a15461c8724614d7b0358a561c74a172c48e4e9a74603285860235e5e034069dc9683e92a772583f39288815f5da0e5f581ce60f5ddf3839ddd200cd7220057275c98c65772c99e7725dff21f8d9a079980d36be4ae3b54da736b839d290c8de2388a41040c1023695ddb38f9dda3828df677f51c392891c177fce3e0aaa82177ac2aa9d84d4b3528d1a2e3a5e69275ddb2d58e029f25dcb291a675500ce0a5005dc345382be18ca7c5500e52a5005da7922a6e16e5cee26e55d9f082a836a0a5d532d58e0aa8357bb35c97b9500ce0a4fe82c6500a3f6a508e89240c9022ae5d4b297a7116e5e87a6e55ceb23f8ab9732c422109863d71bcd620e74c0b0798c0a0f78b969368afa0ee5baf4b08c01680d2029309a016e6ca622caa55d6e4cbc698f5b8f26689f56e1cb6e7725b7392e98d96dace4238e8a996d9e7669c089096d7e35249159cb6d79a8220399c96d7c81a20299dd51ac17e51a5afb3b88ef66e15af7480839d098ca6203682614e8e4c64e85aa73b88ef66a955d33bd95d16bcc4766b9dd4a740a1fd6b2e306020803a06b5a77185851d699c8721d4875a1a6849aa9554632f1946168ec20a97c5a2720a882254c59d339182fe69959bb26b9a6166ccd968ce4d672caa231355cd66355594f30a8d028f859131f99afd63be4de7c08a89622c87e193580f3b48ece2c69a251c1e91e1c157c301c9c2a06b57bb073860d5e6c5aa65e85b15d7c5aa75485b15d3c5aa73254b7758a06a044899652d572b36ea56e99856d71f995915adce8a3398cfa78ba4ae9a9563345ea5c9573c2a6964558f92ba729528c0ce54552c32e583b92b7c99e074a7722b7a6bd4afdbae3d8511b21f8c062e597b936bcd5e3408dd11f3cdae44687ce6bd51871229c6e96e8cee340869e3198552741511b3bc8daf0f088cf1f99ab9200c1cea8d43c336b83c22339602200a46e5d991863b7975d36bc3c25d891865f048cf0f088025bd88ce4468dae5d98ede5e6975d446c3c25bd88ce200911a57783ee5d748cf233938e0f088025d892be5b582ee38c8eee3b6975e5d983ee9909f725caa4865d352bf0f097622008eee3b6975ea709765462cd1210fa3e13abc43e73a8e6fa3b85a90f0c8021f983c26449af10f0d2c24af88023ab876a39b8ede6be8e3eaaea43a35b8d966b283c26b951876448801233d8ea200c80223391860f89ba65d9a62e462518720091865bd518b3b69761461c802580836a3ab876a52882e623395ce4e3994e5d39f725d98eda9bb97623d98f4263b88ce2d8938e20094a2461918a3ab876a5ca80d629898de63f963204a958e7ad55cf20096020da94a20b988ce3ab876a0fca496657a6429368b925d8972a2bd8eda5d99f7294b8eca3b1974e82c968e2018d6ea1055c3293a051563c4e679c4cff3578cfe374530f005aa1d200c8ce20083e26e987e66be8eda98b9af5200d30e2338eae1da95ce5ad8b62657938e1f992be4b0958e60382e6570a6622e3880269d8e3621482ce1fe87fe0d78d6e68e839e2c498da326cd523724803233995e4e38eae1daa4425419aca6228c9a04a8a622005957298871d5adceda1f99af5573c8ce3ab876a1f9930e563980e6be9f725709ae64e383f2925a6429368b926b28af694b89222919dc267455c34c3980e6539ae54c3c3620d9980d233ceae1da88ce5d796f652895ce3b79766a05968e76996021f6908a5ad8a5e6559729233d5ce4c387e65638b3e4b092be3ab876a3b79afaa059b7238f88ce6749a76570a43a6039aca2978471651e6e6a0b908d573d9b239b8eee7764eaf3ab994666e4eaf3aba85a66e530f1f99af1388ce8a38e8e21466cd1237351130728922295a7713abd9ba0fc83e2573a3322c8a4c64e3a5d2444919a3ab930d573e3322bca5d22f189a298c95cb8dc8d9e714a1d29d78d62610519b6da8eda6d94eaf4669b9a6bd95ca6e388469bb836a0b98ead466ceda57393ea6e4511366ea4c60fc938e0f8a5d226e91127dc9b5e60387e64665b5f7679db66d79af6776c7e65d85db752887e65635d9f5ca87e6) (ReplayFast.packedGroup 6 0x868cb724f38e8aa048dc11d4ce4e1d45c5b0bf82b21a69c59353cdca3738ce635348472948ffa8e4a5d5205c8162114d0b3818d097a1c02200990b5704e21e86884f27a1522f109992642751e348b91e15adce565ada52a70453dfa4193dd8c4ce8a37e8e068bed90a3735d63033a6055e8d03616b49972d481127588d162659e4d240ca722d682c624097a18bdcd523fa4ae70ba8e322b962d726b9aed8b4dfb637360ff14084ce83f58a794b95aa2e498a5240cb5224062bf3bb96f98aeceee5bf62b7267a8e573aceee56559433658ec156acd9a21a95aa54acd9a94b886a54a81022e49941684cb5273a59871f694454a1cb924444f477dc80e64a1477b23a9a111dcd9861dc877a58e4a230738a4e1e19bca3ce8f463f4900e3cc9b9228885d6097554b97e83c12dfd02e2df9549897e25e60380da526628791a9dc637462831df80de423a82e0cc626b2caa3a9898deee99ca2e1897c31a034980d894cee25d2623397e9b49555ca821fc82a655554070b58e1a5015a132489a1188ad3ea5cd622797ea1b5442c8029ae9109888c36a5b94b7b2488b422f782ee38c8b7a9a1621b3bc8eda60d620b56d8eda56c4fcf3b88ef257546073f38605881ceda5b061f70f8a859599d66658361eb3b6960d4fdc9220358a564fd5fc71fc9fc502bc0ae0475ccb02c812502bc0ae02da3790c9cb320a98325513dcca513804d879cbc22ad560360a87f258061e31fc95ed6a5d4321fc93791dbd6c252b82d650147631db876141dc31a41d877e6a54fc70d89801286c91e286484721188425f34c1378fa12e13ea0d5181cc121819a99304cfc63045a170c09a15304cc125fc5b9338ca5a91d4c69e1d4419b26a819a6e461d7861a13a0939e5d779c23e0929de5873c2467c661cb41d8775871c82e5784c033008b1649461b71f3971104fd73203794a9027c09e04f61b324f8d1d86ae02a6be619330aa191869cc8e1688d6906dc5a206d59432bd9941867c0b29598b724f384b14c4e0b24c4619b35781b580ae02a3c4619701e8279864cc3e35a5d731fc9d71557d5663b7955d85ae0b256361432bc8b1299b52eb4ba918d0ddc6ca0dd610f718a489737c12a7378b6a01f8981828c0b62604df72d58df63a152eb1fc92e93facc76828459b1668c763448fe983bd17a9ab60b7389811d595c07a595504b34490493b0ca323b089329f560a31caa0a182ccc869385d1309a9d11719cdda7195d1302e83b27445fef30a8c2e7fb84ad595e9623a545fb59585f982bc01686460a734485216eacb366ea60a370f8ec5346cec63468729827c0ae8d958e301e9c99634d8d23bb98e1825d0b60fe58e33b698e17d6c56a06a5cc73258e896e5cb9291655573859555535cb969d049df277a3614eecc823a24f133c49f594cfd4d64ee933d6dbc7921e2879656c478f6e5878d337caf6a7b4ca73298c6e337a89a9024f13a1b8ee26db4ce33c48ce15f4ca725f44ed34f88bea7318ed22bd9d0180ae02a23a9b951d1cb4e1d15fc73bc8ee25dc521f7f18ef248760935b88ede5b64eeb4688eea45d608f7269c765d7608b52b80d65cd60870d1833e2c7604b1079b71774cdf63f7465f8129dd219786564d95b27a389b2581fe5660fe60735a6a06b3b79691818ceda4e6605b58e8eda58f604b59f9626196937d7e0e85a0cea3311abc6ae3bc9f81156c56a15660432da93cd80adf5a23a878d806cede6d060172fbaa41802e6460f24cbf32f8db57fbc02a1575fdb1a787557f4ccae3208d1d7f1d45e3b69459075d03634f93ee0755fb71488cc68f85e7b79e852d7cfe3461d55afb6be9f3d7ebd5e27cb936d7e0cef65da4b7798c8af28cc418f2dd9391062ceee5a540030628002063487721d9cc5410c15e41052c30f592c17d6e86e6c55f4b5298ede52b4f073c19d733bd9d717cfdb323b79b290a2c28a3bba8911abc6ae5c65f3b97e809566fd3963bb93914a7d71a3b6971d3efc5b24a74f93048812a2dc99bd19bcb623a544070ec8405002c66e3ef8fb63e4869200240a302885d69035bf73b89399244c93e2445043186a0a13e6c0a23e69041665d38223a938d603d36651f80d658a559f21f8d9a60341b315a81b1208d59e6fd970220896c5567d6e65c7883a5b2481b073970d202d59e206967a2029675567d6e659f88325b254cf533880f567880e20a9701567d67a2059699206c80e20696c54b0c2f64b054e7350a98d531cb8e997543750d80de4f053474d1959e03694e5504d99653180da52c53bb50480de4ee599703499957cde87652a538b7cb938a074936d7cbc1c607296897c3c8ea5ba5f075d288ea5cd5eff34c93ee3f98565533d67e5b988425c754cb53294ce23a94c57b2c99e40f5d7b0da9d797b0d3ee9194ea73508ea5515d456608503f2f7903e3d890129155e9b1fc93aa05d98217a3c072a9b5e7b01c9c7179ccc32a985e6369388ea692544f153864a015863d4f1c1a209f512f21c93c6037944d21cc0d60349899))) (q (q (ReplayFast.packedGroup 6 0x44048ab43987da43b45af3b783161278ece1f59449127c3164c181960f981a2358920254793c68a2a42e5e8431710d81964fe98ea3bb87e651141970c581963bb849e6189425127cede0c5819610d829a00c87e6512403348282aa38f9cda9d58031065d30635884362f281a2480a362547819629d9b9696d8a0224188f635b8b9a26689a61278eee16b87fa69045af3bba9be22a8b36294a7166aa449f6f38b56544a42e16b8426701906692ea8d637c43170a68bf26de84364c187e6068800673c8c2e29d997e54a8df5011c49e76440336b68d8a38f917e2fa8bca3468032011a30a0c58f9e24e97d1346dada2d59ddaa35a3f922ac7da69845b36769ae2a599a7d115c5b616c845622a4b2700b991d10dc7fa10d4acf21a961910dc43655482ae0f08b263bb8ace0aa9cda94b8d1a3d79a4268799a662f84723438a6a68b4f5f0ab955210d8ace346829a0aaa52e45e9cda3bb83c24a493d63fc99b649ba9be3d799b93fcc2aa94b831a62f8e3e4498d0e9d58f5e6974d1b0a695992b3cd1a10dc43655445f31969af110dc2ae0f08b260a68ede3bb93061f98ff20d88ace4b5943e17c99da69f884aa5984724f59ae229a9aee10d9ad117cc2ae089829a2fc8b7262f93ce45e918a7a190b643385f200c841e109994a49e923e1968476412979e88452d70ab8ede4c187e60a68eee3fc83622b383c22c98df64b592da6a082ee2318806225996e8cf8a6a3439ad52b3e832a118df66778e4691081c69cf9ad66258a6a036865a2b3825d3fcd81a60591b646e90b5114ca9a11584520af8c663fc855274185b2126a4ed5eec7e65fb559b1f997e1554c2ae2fc829a0899b79507c07a01d870947ac7fa3bb9a410abd1ea0f087e60ab95521fe941d554c3c263a87fa598955147ac3c21f982ae47a959a3bb9445566d8ea3bb966256551eb47a83c21f982ae0a68bf245e959a43ba096234559b38fa43aa0583c263a930641896625618f12560525b1fe925947ac3c21f982ae47a98ea3b7966256642af0a693a63b7981a5ee97e20aa82ae7369cfa5fb90323c2a70e63a94bd5eec29a5ee98cf3bb98155eec29a3b7981a2fa91ba46d90b638f94be90e82a660199fe602991a4c14f13a77a356491429b0a687e639487f23bb9ac10a6c7e639497ba1fc9ac64a992a20a690b63c457bb3aa87e639487f263354035008f0d4fbd7ba9448aad098c65a098527310aa54939bce6e16d525b3b79a4547acede5124ecf3b79429394c6f20a64df72fca2566e44a5b01ea1550cacc426689d150a6d1ea0a68df621b961a0aa925a4fb9cdaa188ece3948e4a49c98622cf8eee36587d669f9aee0ca8a5a92f58633bb87d651152730aa9cda440a52e3658d7e3bb9a4266d9a6a49c87deaa1839e6539861577c08606b555f1fe8d19496c7fa0a6955e21b961a496555f2fc955d4fbd1ea4698df547ac29a3c4c7fa75f4df71fe829a346cede1f99a452abce36213a5c1177c7e6554429b0a6930637d85de77448733588aae47a8dfe3838bb24fb990a34645df177887241c88cd21cdd1276585de752995235888723818dfa6428fa521ccbf274487f2102a6e2660912e79645df2fc8f0e2fc87f210295de17788726be98d605d905a8d48a8ea1e8e0a9b89f6a22b930e96b80d279748732fc87f257785de1028d623c4a87a382a6e22ab88727964f133588bf20a9a36690a8f118d9ca6a9584df737d829a774ceee758c7f21f99ac137ddd624c1829a2fb8df638f917a765991a6549d4a41b88cf1fc88cd762c7f2a625d4b38f82a667fa43a6e2c7f21f99aad654c7f21f99ab1646cd62068920265f8dd216ca9566e24df775893060a68bee2fc87f243f92f6646a87a3828b56640a5269b888ae65f9afa37d8f12752a87d37dcd0e37d995165fcb5629ca362547917e2f2997e8d798d9646c7f24bd90fe2fc8a820a9991a6be99fe3c48b6a3438cfe3748d526dc52f73b792f5646cd62068991a6e285b1758c29a744c7f21f9957d577cbf26d14c2f48088f641843db30b9d890a6db7ea1483da0a68eee4c18ede47d87e66e4843e6a0a6e234495de0ba8e0a3c89d620f05b933b79b050f6e8522fb829a47d8eee3b787e623498966a099de6c183da0ba877e11d944a251865a6b58b6a6b9429b1f9829936bc4921878dad329c4ca32940a313480a10ddc14e0dd5b6f12e9b6d1deca461de554f1e19b91027c23a02750771e890751d8d54e1d847472f08745203c7f220351c709c91c5580c3c25804df738e8df56f1c62e74452af38e9dd1352cc2e352424709192ad3fcca423fc597f2c2997d46ac86246a57c726e97c55eec84e5ee5a0341e9a016efdbbe6f14ca31728ca11dcc7f21dc41ff08280e607f45a7114870a02085a5577c29e0a9870a38283c12b7ca4a2b74a2735c8a250d2c3e657788960d25d572d287ae755636335881a2535633fa5ba1a36daa1a14bbd1921fc92ed8b4cd128b45e5b04a9e598cac12a7aa632758387f260d631f3618dc9) (ReplayFast.packedGroup 6 0x12a860a1d195ea24e967652396d25b382e6071a7da0348b7b298a1ad1d1c4e23358b7a034877e7a0921211d87465a096869a283c12ded486526865a11d80da79f4acb4cc93624e693764e0a8721df80de2d183323ce821e9bb937926fcdaa1f696f90bec60e0c588d22318d3a20182faa0c91f6391a4420fe8b720d6818e81c865a26f9606241972e071800663680da3549d6680f9ebe7148f9126fc65a3b7960e5cd81c60368a6a43e825d0bec60e34e831623188d20be83fa2fb8866506818e1969f4a034835a26f976e5b699462b2877e2c89ae526fcede5b8877e486a3290becb7a0c5860e2dc93ce34e88c60d689be18588f212c82fa0d58c2e748a54e3049b6a8b784fe7c24c2f5e985aa358930d304e54e6daa2b126fcb724f38d3a0d689be30b8c122414c2f2dc93ce34e8daa304cdfa9228a9a8c74b7b0c5860e2dc93ce34e818e12aa072196a0922b28b7a82ca20d2dec35a87fa20e1d98d526dc904d2b2ccce11da06926fe54e6daa2de8ac84ce88d460fa11831638f860e2d88e966ed88d20f883ee50f8bea6598d3a22ade2e5caa58631383e5183c8d2183a8520fe460f50f831630798be34e917a78ba6ae42d8c4e36e83e782395790c5c8d20f9828a0fb83e223188067cd8316a0c860e4e596fe5dc969658280d22f6865a22a9c7e071836a3d88f6a97e8f320f0868e0949c0a26f9745183cb7a818a1ea30b917d0c5df360a2a87218393965bf96de582877e9c292820c5460f2dea06287a8c2e304460b2b296e10f9e8460f9943e23483e20fb914623188061829f7264f860e3a896de5a597d61df865a80b4ea3a1c9be23ce821e3f4853e57a8ea2578460f5bf967a57b87ae19681c680b460b52494aa523948641294790f9e846234943ea148d3a23191460fe860a5be83e65da460b201917a2fa8eee06296de5829bd219684760718f6a0878fb2415860e182908235b85325cc93e22db89ae740993e884483f20f981220f99d62129a7945fd69a583977247797012b2d4ae5a6960e333877e2129bd23d98f423f58aca9b951474de93624dd936e4e5836a43b51276759442071981136acede36a9701448dc2a74b510307092c1439d0e65b150ef38c9845439e44e59d5093137a0f1419d4e24f0988664c988137dd8163b698192aecdf62ae504ba5381c6aa84ff30a798f13f6d9622404fc31f696ad3e7da7a60498a2564483f3e797f620f99c53e7c83659143e758196da5a483e63f68fd23db9092a6b9be607081d25cb99b25d44f8b45198913d7d34a4d490264d34ee71d19e053b3d7023b996fd3a8c4765534e0f6918eda6904db30ba8e322734d3b00f8022107842673c81ae35885a9346d596a539535341cd1a3528d3a3414dab1f696c1352d4925b194825a84d1b346937934ed2821f695e5346c7da4dc4ccf5a684765b843170f08f662f0831530be6ee0b99c8d304d39a5b894ae0bb9c892f2d6fe2deceda5c04b3300c82892b7c7e62aedb023b69afd2adc7e65104ab31f99a7929dd3624e5937aa12937124ed3761969675241d6fa1f696b9240d6065b696fa5aea84a5da48f71fe87e668f449f304849e78c850683948b73b697e522ac2e6034865a071825e3ca8f2e0878f429f69be25dc48731fe95663b695611acd78e3b697911a3e5d23588bc66108dca6f38d3a78245b353e8eda53f45af0728b7913be2065af42df0a982dd13acb3294042570348255127cc1213b84ea79543e75b69606a5396910c5e4ea3d098de5cc42ab4d78eda4d641971aca1dd011c9f62f389f900cc7e60a6803206598cd00cc7e600c819647a40331f9804610d849e0b19c6206580320aa98ea16b98a645e8eee51185b22748b3622a40471f9843612782aa94183e60b18b5a96282fe29c8bea47e8e5621891ae8da87523e2804612b8d761a3870a3838315011c2fe1d482c67188b5a2fa8a723e28ea2a51a58a395a36a47e80466fe8db23839a122408121127c7e6127819600c887216b9cea10d8b3e0b98eee4b392d269f95aa676884a11c9baa29288ab8b59ad121ce84612745af3bb9ae1127c7e60aacdf6065c7e610d81962d580320a682aa46d91ba96842ab10d907258688060aa9cda9ca8e3e2b38b5629c836245ea756362912216b849e4aca8e290e841e4aa91e116bc7fa6669a322929a35127d5365618ade56241971f9925a10d8e0a49c81962d580320a6a6e24ab906e3a29d1633e8d0e2aca3ce2e48aba0b2846623188960af9cce6dc9b6a1548d49065d55e640843500cc49e00c87e647a40331f985ae127819610d829a21c82aa9ca8d6e22d8bca2fa82aa99e8e3e00ca7564ad92b121cc7e6127925916bc29a1f998ce0a687e646e91b612784363b7981a4ac8031127c1962fc829a10d822612793063b78eee1f992ce4b49b06605a84656a9a7e67688726f4a8026b4449f2f28ab66de43172fa9c622188e563f091ae962a36a3338daa24e4197127831606584362f2829a3bb85ae2fa82aa99e88aa4ac9986)) (q (ReplayFast.packedGroup 6 0x97c25e6df825e09485b210f82c61bc8d124628f22458a0429a5811e00791b1097db7a16c82c60fe825e00c82521f98d129cf8d3a4b2a1a10fedb8209485b209780320b18e3e2348d0a38983fa62f8c1e33d8e3e2ad87e64b192ca6049ace922a4ae56383624448da26ba444738e8d124539b6aa5d8dc2111863214842c709780322b7a85209780322b7a8460b19b790e4d81256483622d2a4910b1c25e00c991216c943e45e82520f688c62019dce34e825e00c843e2ad8ab21f98e3260491266b383620bb83922d08f623da925e8d48f326ba85b6a2982c66b791b2a2f802e52845b70f08ff267c45b324e825f094825e10f85b234488c62348f2214880b24668fae47da07d097c25e16d89be5ae45b70978da916cc28a097c2522faa84650f85b223488c610f8d3aa1483fa6c9917a66f9dce16d972e5b696065be976aa75825e5d48f62a298d968d497424f89dd60f082c62d691b200b801e0bca8c23aba2f65c945b73bb960a5cca80209745b3a14a84609485b2a389b7916cd97624042fb1c282961bf426329d9375097d0e66f4a70a59e4253098825223482fa0fb83e209785f20f0860a59887e6538425f0978262a1182521f98f890bec26209480326634263097a832097a846094963e4d988d258582620fb83e251f95da0b9a05a9f6a4c64e885f23d8962e58a9b5e0f04263094825ea1189f1097c25223482fa0fb83e2097826216c987a53797763b6966261d85f20f045b323482520be83ee0f8825e09888c620185b293193a216d82ea17c83c20a996624e797825df9aa27c0911517cd3a29318d3a3048ee516dd4b24cd94ee53a82ee05d97b629887fa0a7a782536866a0f045b31ac85b25989549098cd3a7dc943e45e826216d93be537977661c987659893ea0f0a5a661b45b734e943e45e826216d85f2182c7e65de45f37dc96620f0a5a61f998921e1906516ddf7253e94b2538933653ca9d627494ea97494ed097c2fa231880623483e20fb82524d9961e51f95da0ba85b658fa05a93193a22d8962e04a980e58a93ce298871e298961e38d961612aa7da0718f6a3dc8f32432825e3ad85d67a245b7576947e452936634e9f7250f9622086938a098963a2d28786aa2a02e093a0450bec2520be85b6394998d16dc25243342fb27ca852433426338f8b626ed88aa3a542530be85f2a0ca84697e868e0f088d20f8825216d96622b293a22a3902e3cc87e660293a65f2826260145b717c82fa2348252a1183ee2198b6293193a23918e9633585b60f0860a1f995865609ba29a245b72d88e463a593a29318d3a2f0990230497aa1e785b5183c2a62a3a6061ad902117cc8d20be83e209485f221b860d2b2c7e637d486f97e82f917cc2fa23188d20f885f222583ee09488664e8812a931860a1f995865609ba265548671f9a3dd17cc2fa23483e209485f297e860f0f0966257397b917cc8d20be83e20fb82527dc943e45e88c62018d3a2f8860e2d8a4c64e89bb6963812a776a76633583c217c8f5d183c60e1f994bd183c60e1f99569183c3629768f663f587e6346460b1f9934117cc60a17c94ba53294121969eb117cc36217c460b54c957255d865a0369eb117cd3ce12a812a1388cd69768f663fb85f254f95424cf9b9917cd3ce12a812a196847617c9e7e1d980da18395590bec8d20be83fa47d88d209482fa0fe8aca3948bee21b88c6219941a2ad8ab21f995926c0860a2c8994521bce5221b961a41c83c22ac87e657395912b2c25223482fa0fe8e52a148add182d59269e99d61df85f10bec25223483d20be870e00c860a4478b72502a4424f3893a0018dfaa0c90aa2a68ab61f999d64499ace19680da80f91227af460b094860a00c8add0bec25200c8ab223482520f480320be88d209483d218280322b78b726e08aca34e87e66c092ca0b3a33e35b8cfa3269b712b2c25224ec03223d47473a284e263890b1183c65a0718476883a0128858d5249da489182c8d20f48252a11803250f917a1828b7234ea58623d460b00c82fa00c883e0c5c3622ac87e697699d66bf8f663f5a94d0bec7e66044253234831618382fa0fb83e218293a204aa4c62d88e463a58cd6a0c874624e80d209495ee57d95fa9a287da0f0990257942530348b624e8a4c63918e9633590de615a8320b98aca2dea6ee3d98f6a3d08f3209496825a18b469a2a4220f0990259c42532d8865a0719e120949276714816e7afa86a354a04a7264b7b59e96ee5ba865a0718b7a9f64acb5c0969a5cd974a913865a0718b7924ed492521947a527949a913865a0718a62036a1ad1d1d3324d8939a4e193824de82e60378b469bb8f623d9a3523d0924690883c26409371182c8d20be83e20fb860e0c593a22b2812a2d893ce931860a1d1948e5b496ce03499551d1c8c64e88aca2018b624f38d3a9318746034877e7b99ede354893a30483c23419282450a489304cb624f392064ab8a9924ed6ee65596e91d1d49e5268a62036871d182c12a) (ReplayFast.packedGroup 6 0x1839e3b782c64c187e25c042c7001839e218874a00c87e28ae916e38a42b77df87ba70d425f8488506791418b1fd87e25a8413f7df8efe70d404b2cf8b36526400700183e61ad804a04f818a232825e63a99020f087e65649662604425f062a84604f80061ad8add062c13e00183e61ad804a06288c663a952609788960b190ce2ac96d60ba877e0ad425f01283e6062952663a813e00186b650f907209785de0f042b70f9a4d20f08e0a2d592ae49ca5263a2a2de7858a99062c13e00186b6062943e2b7418b012952600186b620f82b60c6813e0f98ab21f982ea6bf98129e28e321e183920c5818a3d942b700186b604f804a63a96d504fc0060f986b60129192463813e23296060ad88c663a921a640885a529972e41883c25be969271f8b465d08f6223aa3522a142b71ad813ea11828904fc04a54980061ad96da46391920f9804a58182ee04f88c663a921a529972e2d182b6a0582c65db96365be877e1ce42b71ad800601298ea529918e464921a5cb8b465b682ee09796361df80de0cc8f3a087a70a5be425f10f83e504fc6b61b480061ad82b65da96921ad800658196da5be88360da8e320bb83e601298ea529a70a1e1825d001c04a54983e6012813e3b78006a119902a0ca44210d83c241897363c49749001c0323b783e6012813e63a88c61ad8006225919e5b89f4a65a82c648689f21df86f1001c3e6012813e63a88c6001943e45e907238f83da0f09bb290ea5866468af211d853e57e8f1257d453f29b917a201853e3c496ee5a18446422899a294a8065ce453f20196825ba9722111908a44d899a65044775268f12527443f10fa2d1097cf66428a30e062cfd60a7825e433413f04fa8461ac413f1ac873601280320f986b650f917a23188060628eee8ae94aa58296de9fe8b3e422813e433843e1a09132183413f52a853e3da8fb23d98fd63d0919611d877e1c8a34a0cc87c62b5813e11189ae5d581d228486111acc6b62cc468310f91322659c250f9c3e61ad86820f986b61fe89050f9c0321ac86b641386b21cd948a456915e0f986b601291a650f95e65a896724228eee5af9ada544921a3658d625aa9c223f046b31ac803236a46b30f98746344914e45ea6e277683c200c8736a1186b11d1c0321ad828a01280321ad91a6a118fd90f9c6b60f986820f986b61f687fa5be473b037a3211a0c8f65ae43e71a083e600c8ace36a46f358397360b980de3e88a5e8ed44bf0baa2810f9c03236a804a1a086b646991aa433961a6b6aab61d18cd638fa43a36580321cd83e652296aa5ac80de21143e701286826b686b646991aa433961aaad874636e8d7e00c87361bc83e612f46f31e5876652346831bc86821ad88f51cdd8ea01246f300c86831ad86821b4d43e0a246b764380491a0c6825da86b6a11a8910add76a0128b4a2d094a60ad972d1adc682240804a469828912fe22e8a384be13484d687b9ee64aea2d91a0c28a46a804a4698fda65c460f5cc8a5e5d143878d48f520e189c22a2460b0d8a6fea1545df231880643387e63e745b31b486da1b786c282045ab7eb9f2e07395fd169d39e4d996624cd457f071857e39c9c5e807a03a7bf85be5ec457f71185ea7bf97b1159dec61b39e6d13ad1a210d93290cac0d648c42c79b88d1210f8dfa770914e1488dc218b84923548a42769425f10f825d098c0d6183425f1a086f9012c25e97e8049094dec2159404b012825e094826210f88d2a1188c654183eea0c82c673583da1a399f2a48856659a42c71c286fe15f873a1cd873201da3b9098c3c2012825e09488d2a1195060fb83e20b187fa21c826259888b50b1ce1a0b185b23b69959098da6e5fa8f5650a404b097a5fa094826210f825e23488c60fb83e26ec832a2d8860a012a91ea4884ea22585a616a93a29a545ab37e8b6210f8be23c8851e39f86166599cee16a8d568bf44eb50f8e3e5458e269a5404b2d8860a34288d20f883ee231843e1be91b21a8803a007804a31984ea225855273b85aa35581ad13ac01e00b943e38fa0b6545432b094825e231880609888d20f883ee0f0832a50f85de0a784ea21996622b244eb7cda8722f284ea8df9022087853e582878657a45a710f857e169807669d45df10f91b267c8b0e00e801e74c95210cac25210f832a23483ee8f88b0ea47951616dcd169a544ef5b187865bf44472f79d7a14f4263097825223488c60fb83e209885b648184ee225844639d44ef13b825116dc2620978b6209488d20f888c616d88963448e7617c8c3611145b7094826209784ef38f8e75098c25e97e825e23482620fb85b613b4263097a5fa097943e23188d20f883ee0f08e1a7dc993e1ad85de09895e6522969e5af9672071878681346b70f087fa1acc7da35245df1f985de59897e113bc4ee1f98e0d182ccf662e45f33888e9516dce1a0f087fa0b19f363b694825b745b30b18eda5af43fb8f289f6168a1d10b1c76e5dc425f09791f66de82c60978e469cf8251)))) (q (q (q (ReplayFast.packedGroup 6 0x3834e431fc87e66af4e2f13b949138ac0868654cd333484f5389cd3e36d4e23323846671b4e131ff8f05383c7ee37dc7e25b94daf0aca72d1bdc6f6594a62136ac2e69814da34d5855515ac56a71a44eb15a84e935fc56a79c43fb15aa90d04fc56a04f439f0fe839d34ecd3a0e74d6ba1a839d358da9e0e749af26b839d1a3c68e0e74d5f39b839d355dc320e74453114839d001c0060e74d5315aa1910f6c3da0e74d4f15a93dd352e3620e74d1b15a9e8d238c8e20e748df237839d066c19a0e74d0715aa90133fc56a82b40e315a80e10ddc56a0dd4cf75c9839d333de4e0e74c9b60e839d03ac0ea0e74c6773b839d205c8160e74c63680839d0cdc56a0cd4c5b5e6839d314d75e0e74c4733f839d30dc56a6d84c2f15aa665307c56a54b4ac315a8ac1305c56a74f4c1315a9c2d2fcc56a4434beb15aa7f511bc56a11b4be7418839d1b2c56a1b24bcb15a9cf52c3cb0e0e74b7b5e7839d1e4c7920e74b5b15a92212d2c56aa5f416715a81652cfd1320e74b3375b839d2b7c56a72c40ff15a80fd1c4c56a1c44ad715aa905178c56a1784acf15aa8fd252c56a2524acb15aa32d168c5a20e74443110839d165c5960e7459f167839d069c1a60e74553154839d153c54e0e7446715a8465117c56a117455715a85552adcd520e74ab315a8d6906ec56a06e456315a85612a6cd5e0e74193064839d067c19e0e74a77a7e8bfd068c1a20e74027009839d294c7ba3a44a172859fba15c9f95285c58e160a2390c7c31e270c9c2163857277b431f0c7858e1608a150c7dd0e15c9f9a0c79f31290d34253880da5604a1788f831e8264a137f3858289349c32709df115fc4e2001839e23483ee0fc85a60838a121f79616576857e58e4a13613989215f9779270c5827a449bf6bf87de5da49bb8ac858e7ff445734f84f5009c02611549af00998c5080c02608044530098451266c026699499700996b524ec02648b49070098dad240c02635348f70099a15238c02651348df0099185236c0263fa48cb009a16922dc0264c448ab0098ec1225c0268434873009a04921bc026a3e48670099f3d217c0268054847009a00920fc0266dc482f0099da50b0c0260b0482b0098a1503ac02603a48270099dd9205c0266da47f70099d511f5c02663f47cb0098e291eec02692e479f0099501040c026040479b00991c91e4c0262a640ef00980ed1e2c026390476f00992151d9c02647f475f009a6451d2c026a5d47470099c3d1cec0268d1430b00983091cdc02642d472b009a5851c8c02692242bb00982b91bcc02694346d30099e2d1adc0261ca46b3009a4ad184c02642744f70098c65013c02601344cb13d84ca7e345f715c9e6515bd6da1f79a79157c61612b44eb1859fed062c7fe06242b700182b60e744770018d69101d8221fc95f90f4c81667e98350e1e2ce1b6a1f10d6c7921e298a90d2c61a09d42af395842210a887a0c3875d039c2ae1fc80e611d87da45a42af03991721fe926106ac4261079cf25e540e703980061fd839d00fc0060e78c56109841e008803e30e9f6e70d81aa35a40e7001930645640430098426649403759c87f266a402703988e22378036009a806493403700d80e623888de009834a4c9402797e80260ab80e67dc86f1009c3860ab80e600980427dc835a00183d21ad81ab2e081a90f4c03638b93150e1c2ae316803630d8e1203988e231488de26e9f720d680060e78d6a70ba27615ca2b10d6c03647b92f10abc2ae00d80e623888de3bb834b3b7a8064cb42af00d932645e924d07ac806984881d00dc03645e9bba07a81c20abaab2931995e97e86f24b8912a4be91be45d92e62f68362996832b0e18f610abc03645e82260ca834a0c6835a5e280060e79caa0f4920a0ab87fe464435b0d2831a0ca917a4be800672a84ea48283d10d2c32a23780e600da3a245e81ea0d6913e0d292f90d6c8de03980368e885f645e81ea2f988e23b7913a47490aa215929618491920bb83620d742af0ab83590f4c0063148c36a468d6a3ef432b22686b100dc55e10192ee15b83d200980364c2811e1b4855e03988da7dca4c697e86f24b792e230583291bcc7f264d456f157856d101c55e43f8bf20f4930a15780e63168c622378c36436990a29095ba1018ef643846d315783d244a87f244146832539ef115bd0d21fc90f5157c0e61a0879a2318c520018042157802606a839e0f48c4630d803621784b66ee930a0ec811e5ef846615b43d30f480060e787fe0f480060e787e245b43d30f491761f992a50f4c3d298b86b33bd92ed0f4c6b24a383d60f492ee0a68ee91acc6b21e646b723688e2a8646b303986833679ccd184d29638d9329183c59e97f45e78b386de82f443f10f97ca677882e673443f10f8826179443f606882a60043c710283c510de3ae10f87f210d45df6ca87f25d0453f6b087f25bf447749887f2456443f58987ca58844371f5987d0f9e13215ca1190e4e0ea161a1310c5c58289042c7) (ReplayFast.packedGroup 6 0x50393aa4df945a2158362998a5662e3942e0d7e5e238d82ee0d746971e88a82152820e02f80520419f721a595f25f398327a6981e5158a6295988925fc884e2f246971e88a82152820e02f80520419f722c999f659f99e205d8a6223aa56622486962f2e2e29d39fe52c9ca821e8854a08380be01481067dc81c62158b265c6970629888ea9598892814a2e2714890d2c9c8560718e7a3d8a3524919b892b5c7223a24a5b298a052a4d9fe51e8c20e0149f723b69785178c0aa01045b772e854b08380520419f720fda62e41ea1b61529b5a51698326cb971a67d95b221581760a98609152c54a014820e0fda62e41e80be0419f7217887a216d833a93687ef2e3a3d116dc3f6178815e410a3c674b9c4e5f784e216d47a31e8815e4109d2e3338e1a87547a3195a88a120cee61209f12092a001120c23e120465760ba12a803823679445e33b6945d152c20e0fd810610dc166304823b2bca4d9083c0be04180060598c1224d923628e8d3ea978dd22ac813f3238c8639740bf04180be0018166304893648d8ad628e40bf04180be04f820e0579c523578dba152420f083865628d42335c787fa696420f2c580be04f820e357801a43aa8862bc808293683560fd420f36e841904fc43604f40bf02f8c8240a9f72109820e08c807a4ae823a178a3427f445e38ce8b266824233320902a0149f72003937e08c921e08ec4262d8841a34f883d08cc7fa508420f344851a487800f08e800e3e4823102fc10605780bd014c0520418bca05785e202fc20e02fa69aa63454b15286572e3833b2ff833a93d45e31e885e297e8106014aa0a296a38e9988b8a33e84261e28b6219580527dc8be243a8dca34f8a2e21c8b1e0b887f23b894ae5d9a9a25b047a71fca2511e8c106014815e0cd8da1178c106014815e1e885e20cd8dbd1e8c7a21738dd11e8c6560418d6a014465f1e987a252a4657014865619780520578bca04189a240da99d197c26a06885e26fc465701481062f2815e8f1826a7dca62e7f140531fb8bca0419f7201486567f1423308c9e11014c7f2014a1c65a646579988b8e309892697ea4c68a1a62e39889362c48bca22681067dc865e195950634495122249d461738bce22e8ca5195c7f23b8969a52b963e5d987a21959f0689f465f93187f222683ea9cf865e3b8a3265a6974a4e697360718a6280d4cf711090e9309ca362e3a6622964bcb6fa81067dc8a5a98b83d633d83b22f28d56203a5fa93187f23b8974a5d9a08a5cd9f063094d571fc9bf533dca5a9988b8ea56a5fa98b83d69318b626fa87f27dc842628ea33628d8d3e2c49bf62b887f23b894ae5d2976682297367c18f4e29896c27bd882e04a4c27298a2612f2e6622e3a5fa931a75a343892664a9c4e1788da67374a5b7dc9fc51eac7f21ea493308e871e08c8f5e7844107367810610648db1c786ab786823e7aa423b08e88d90d6c35a49f468b79b85867aa45b76268a62627410707b8bca041813e34c8d9e16d8c76593413f7df813ea97808a95f45b72dd8ab2372443734c820731d8ab1041cbca082861a18881ee0818d9e7dc84260018552041a62e2d8a41a0fda5fa372a0a62a6883e67480061819d7e10d8a5a125e51a70484ce81541071548bca1868d9e109868a0418c0233b8521041c20a125868a2f2861a18881ee0818d9e1aa8932041907a72e851e14885b69c6410700183f63558cf66e181060d09cfe9c6493330c800671b9bf292a94620fd8dfea9446ab24c8b7630c80067dc860612e815e3ba97ae41e8e1a37c86aa00781ae9148c253bac0067dc860612e83f66e1a5fa372a286386891a30949332bd8b12a0e44971a2855236784261258c023938622186a6f224c4c277faa29a87ca2ea3baa2f124cc6221868d9e28c8b8e2828bfd125c9321254c031e484f63408dc5125ccee125468b001820a186862207b8d9e109868a3728c260fd8a9a20a8a0a3008759309ca9a20a9d351a2c68a2f28d9e593a5faa9385d2aa79d151a2c0067dc820a181862207b8d9e5938dca0019c6e246aa4e2a6a5fa2428d1ea568b8e2ff8b66753812a1a24bcb0578d9e1518dc91a2dfde7b3a2ca492a2c5151cbca173441b28f94c628e40131a48f4a1a2841a0048c261514f9f05280ba0134f933d799ae0034f8b5c6829a6d44f6b1fc96853d7d9ae779445732b84553d5c94a03f9d0d327da920a696c90d6c6be6db8359296dc2a2c986be2968c9e1b9a3b216c46d77d7859283846c71b186d5329e2927f0a1be329a2013d4c93e0494f331ac8ed53c8c8163a54eff1399eb93bac24a0188c72271840e98a8f821fc8f1e0004e77a1f9a9108cc23e08c9df108ec23a39d48db7c8824e873443f36e88d90f4c3d210f44fb5848eea13ea1b93bac5065844ee784a9f5e08ba00d3b0cef61fc93913abe0ee3734ad32f58ad13a8c99e9934e93744949539fd6a21fc9a2939dd9ae7c8822a7f24e6f6af87f25be4e538a585728994e4339097161f496f9383c7fe)) (q (ReplayFast.packedGroup 6 0x669c6e2f18bb61a389f5066dc6e06688460e7c62637240af931804687d992e974822604a80b60e39c6e098859678394d615f80ad0cdc04687d9d7e931804664ba5d20898a66069812a71c85b20cd8d0290040b70e39c6e5d382260118d3a06681a69748262931a1f664b863e16d40af0e3930216a82260118d3a069819a1d79c6e974a4c600f992e047851a02d8a66370839e02b9c6676c463f1d7857e0ea861218f848e126869515fe5c61a593021d8857e98088d91a5c22608383fa04a88d91a3e5fa24541a7011a1f664b8e0e06942337499e69069dc6e35881a608c4653206967d170c7ce5bd4263974838e09885b78cc85ab00f8b4e1a3439f2f18be2518839e2e989a632f8b1d098e4c6011a1f664b82260e39c6e09881a69b383b28cc8b4e372863618a974e4c08e1a28287627b9857f63e8549069c1a633d454b3a480d613bdb8a5c14263931803e011992e098838e71b83a60898bc62f88d3a97e8bfe9748dca6f38dd21a38aea8d7862a17489ad083c22608387f289743fb1dd8772872907656c439b5c38a565c1438f011a1f6383438b9e4803e9318fce88243336c687f25cc4047974804608989a22f1a5fa2ff8b762bc95c9011c0460898bc60dd8339011c046089803e2f1a4c67f1a5fa2ffa5d20ce97122c88b6629ba8320e28332072838e5dc96de5cc8e360bb88520e6438f3b6a22a52b438b57f960a57d947a2b995e90ccc03e0cc836b5d687f20dd9b410cce4c63b697561fc83766cf4047089803e2f1a4c62ffa5d22d9836a01183320e2838e1ff97310e3d7d6089821a0e387fe5d5438f295a0261ff85725dc8a265a5438b57595c656f94aa53495460d891090ccc2260da8bc62ff8b6600f83323b687fe52b436b2f18bfe2d9a85a00183f50cce5d200f87fe0cc865257896824fa96890ccc22616a821a80b8eda39c975a599973500fc03e226a4c60cc87d214f43333bc803d04bd45a00187e2511403f00fa4c604b80065c6803e931812e0019d6104bc03e93187fe0fe403f00f87fe0cc836a931a33297e803e1f384362bd8bc693a9f720019c6e0ce812e1f9a5826739ab66ab90220738a564fd892240388e66e38a1d0ccc03e10d833200187e650c43771ff80050dae3322d9803e0cc800674443331ff803f8cc8b6600f80cb52580061f8949100fc03e0328436a16a3322d98af697e8bc693a9f72931833a4dfa1b65c1970e04b80d629b8a565b983320eca9867bb87be22f43332638ae65b240cb0019ba61f895ed00fc4368cc8b222bd8bc693a9f720e282e616d954a53d938a00f80ca2398a8640890320878f0a0e3836a5889d565ba40cb8cc8b662f1a4ea10d812a0989f722bd94f6086954a0018afa2bca5fa93180ca34186ca8c1837635687660cc437700189f626a8bea0ad433323091b1032e5fa2f18be278089fe27e8bb27368ec636e85c2032857d00fd54a0b9a3322d9a4c67dc84362f1a4ea0e28af653d938a00180462c88aea2f888c600f88062189da23d88f668d48f422a19ce6239829e0dd831e03383321f884ed0ddcd1a33f8376545854a2fa89aa27d45b70e284367e0454b35689e21e78746132cebe373443797e8bc693aa4960cf835e37da5fa2f1a4ea1ff833d0fec7e25bf435f3bca4c60d6c7f25ff433f6bda3ca2cf42630628233098a4c60018b3e08c43371b9a1de0b58296a34423397ea5d20b58e1a08c86e61fc98e5098e42e0989c6e27f997a374426390b83fa2b389fd08cc35a386812a7b9820f44b9345011cbc6059804608381520229f59083c1662f18a020cda3322d78b4e78040f702f820e97e80527dc80f698b8b62931a6620f58b8e2e582d608c8b162c489262b8833e385835e28e83ca35b880610d82621324437830843615288ea1fe9711152c7fa5c24263152826210dc7fa5c14263298970a6cc8262568435f24983b228b835e10d84c9152c76a2989b11132c7fa4df44371fe970a29897050d7e0ba8318eb21fe971d0cfc2d65a994226949a4e6929e625558a62830423302f80f698ba6622e38b8a2d88be21098c1228d83ae2c7878a2058cfa37440f702f820e0149f7203d420f04180060f8843503dc23203d8eda1fe971903dceda69540bf02f8bc60ce89a2001a3322bc8c1102fc0527dc820e0d780be97e922502fc35e083805203d80be6cb984a1da40f75c6984a5c440bf02f820e15285b60d780f601481067dca23297ea56667b982a6d3938e6c4889267081c605d8a5903dcb6601481067dc842671393a28fa833e0d080f66d29db248d88fe3a6a33a20a8dda9b6435f1528b6608380be01481062a087a20d79c4e64a9b864e8a3eaa2280f630a98aa12b945a60c9b2e5c699f6025923605d81c67c584ca7c9435f1e8854a08380be01481067dc86966cb98225c29b32679a6620d888569598b8e0d79a851a5c7a208380be0149f7210986968c9971e5179b5a6c7836205da6629e58b8e696a95a9788e8a9a687211a5c7a2152820e02f80520418696) (ReplayFast.packedGroup 6 0x78d4ea978fbd0c7e80a0398b620c78736963841e109972a5d3431f1588729039c02e38f8bc21a1a5ea63080e6209428b51687f24e5419b215819908cc1723b8818f4df817f1f99a9505cc00605f87fe05c417f05f800600b801ea9793a297e9b660dd93866659ff2163a2a505fc0063aa87fe06341734e58ba20279395023c01e37040830f09ab900cc5028fb401f0078082234803200197a632382323548d7e2ac8d2e05c98ea0fc837605fa72a7d28dce34480fe023831d05fc3762348032020801e08c80063548d7e5e98c8e2ac8d2e05c83f263a80060a2841291e87e238b41735e9800611d85769ca83b60f883ee4e89f428f38bf20f0855a05c817e59893ad156d7a68f3855a2fc9f4206a856e5c8938603589c242580fe1db456f05e9995156c58e74243b70ed87fe3b7974a05e818d11dc0060278eee0edd46a5d0817a4e443170ed8315104c58e160a23d08cc03202097a63238136001401f0018476007813734a8ab1007c01e12e8232020803200186ca04d8dce03f85121568caa1048a162b29095104c006270889a1b087161048f963f887b20c7894a425455b1649f8504dc57a7ec401f11d800608c8ab23488466006801635480e202088d200c86ca15685ba0079fb27e49dee13fa83212c86421919f865068f9a16990cd007c0320208232001847611980e2354855a1b2801e0058d7e04d8006190885a1ae856e16445a70fca38115bc9c228584da1f19319156c0061b2801612b856e15e855a164c5727e2455b00186ca15684da270457b15c9fd5156c00617b855915bdfb27e49dee7e184da175855b1ff9615152c3b67f04477323823302080325e94083020800623483ee34c8ab23218c8a6328c8e093a922152408334c847608c80810bec2fa164858e86e42fb7ef85867dd423334ca0b211d4157164a1c1020cc7632380062b788c621a861614890b2634404b09382fa0a5a1de1a340330018032a9782722344033001aa5e63a816e0209bc202188c230b81ba12e8156643a1a63488d2a28ea8963738d12144855a91e804a08c80321f896f108cc7fe5d4404b001804a73089be15b87867079d1e15ca1fa8968602808404b001803201282322fd8a4a8ad42331f896ed020c006a978ac2305990e3548d7e0209bfe17da0b29cd8ab208c8d2a232857a12c9bbe13687fe27c457b00182c6a0c857a12b85a517dc0062b08d5235f8082a97990e17da846156408334c860e13d8082321824d17dc006354aa5e30585f6643855917dc0066ff990e46988c621a823254584ae43385a71369bbd156c0060a287de2ae423308c8586156457b1f8988d156c5f679a43b716385727e7439f14283b5093c70a1b9868d091d09a1d74207844857a838408f323808e11941672f88a722f08165027c09e234412f34caa65027c3f200b8006a9783ee39888c6027886a216812e5e9855a03f954a081894a091824e1f7831e8f7424fa9786ca5e980fe093831e523424f1e187824cc949e51fa79e3459499091ea5e5e980fe0c79f41081c02ea97909504bc8c60278e620e780061898d3200b8206373409f398839e0018ade0fc802e001aa5e5e9855a03f8e620e78dba97e809655288c60f883ee270824602785727e69fa27e984fe0939b9e169894a345831e04b409f5e980fe270802e0258e627e49d0a7f59fca25490963878f5628587c60279f1a64f9daa560424716385827d0a246892a23e1eb8245156c55a16385822848e7288f455b15686cb7ef85727e6455b1b28e7215c9fcd0e7c02e0fc8006a978fbe231839e0fc802e001aa5e43c9f3a2fc8fbe1569cd626e455b15680051b2ce727ea41670598b4a3f98555152cd32152468f1a39d7d0cac3620caa8551a3c18a00140371a3800600d469700baa5d1a3d6721f799a50cdd8f62ec8d963e98a32850833510dc436294463f2d591c116bca5616b44bf2d184bd16de94a5d345ab09a872d10ec06e10e457f1088f9d115c42611545636ec80e5152c562001443749c80e510adc62039439b10a8de213d438f2f096010e2cc3221c435f2939ec90cdc8aa21b42ab7c396f5082d02249141a708281a5098d02e3ff902e402902240388ea76f822a77241a73678419066dd5a768412f4e3934e23a934902bd7d651c93b20749415011c792009403f30e841e3158ab270d402f0d7802e931843604b8eda0d7802e00f8bc6931804651da4966d640470d7804600b803e93180ae001971e5178c622cf83de8c982e61fe9a5a4c098ae1eba4d288940af0d7804600b803e02b945e4e6954a87d96624ed40af0d7803e2f1a4961ff971d011c38a00b803e2f1a4c62e0929a0aa402fa16a5d2011a1f664b838e00b85b654380ae152871e0e69b8a1f98a566ad40af1fc87d25ba96f235e949100bc0ae0e3833600b85b502dc7e66ad402f02b804664ba5d20698226047802e04a80b60e38d3a71b82622f188de0668bb627d857e30c9dde32486ba1c1457f098804697481a6089838e34e80b6))) (q (q (ReplayFast.packedGroup 6 0x24880e6007836200185ae4fa832e11891561d382ae03382e20a7834e76d432f023801e7dc802e00f83321d99a8693f8e564a142af05d91d623a900276f40e70398331063e4da7578af693d8d6e47940e7023802e5c2a5fa5c49f725c38a46248803e5c69c0295c9d5d001c0e61f9808e0019f7200b877a00f83325c6970a5c382ae5b2832e2f091da301818e52580d66f28f3a4039dca070959e194432f023971a38c971249189ce40882ea40394964409dc90abc08e1de80067dc970e00b970a00f971a0cc8e6697e8d6e757a1b5001c08e00187f213b8e621ab400702380ea0a686ae02380ea0a691720ab8c9e001823e0cc8736183877e0ba894606390ae473832d03ac08e3904007023820a0238e4214f808e0ab8e0e76587aa001887e03a93022cf8e420a6833218385de297a5d6416a3523bb878638f906e491971103ad30204283ce7508dae03a40070238e420a680051eac08e390829a1ea800702380061ab47ab0238e420a68e0e4c09d9621f86ae1cd8d1279e9c721ae9c765e9465f02387aa19747df14b83420934787023835a3e242af02382ae1fa8e420a686ad197cc9e1e1860d14fcefa13b432f023865e5c340e70238332039832e6a58e6e00f853e1f796e6203808e55f80d65b9803e00b9f726ac9ab605da26a889480f02383320f5802e7dc9ab26ad907a05d966e6ae47df02380e61f78e6d1ffc0da08f432f02380e60cc8e6e1ff808e6fa9ab62f596e600f853e0f791daa82aa4a86d957e69c82a60ba8e321e1832d1ffc08e1f7c03e3bc853d039c08e0a680e51decef213bc08e0d6803e3bd8e410ccc4ee1f7877a02384ee3bc83311fac77621e96311f7c7de13b87f25cd477b00f87791f7cee213b47db2f783291f5cbde212832913bc08e13b477b3bd808e1de9b151cdc7361dd47cb4088a8d16cc2a616c423f023823e76287d258947b30238e11065dd16065466f205866d1e8cc523168e8517cd2ba17c478b02388ad1aecab61ae478320586ba1ee45df023970a0a685dd1dec7f25cb477702382090f9c8c20f947738ab858e7fd465f1fc829a6ce430b0c0842215f83090d3cb660d343d320383d10ddc28a5c687ae525428b1fc865d08fd87e1fc962105cc73211d40a708f80a502bce9e60f409f7258dde3768881007c09e02b801e0a281724e6428b027837602bc0ae00f8289027cef2027818d1dbcd9a37247676c894526cb98226c293ea568411f01c811e345a5ad19cc93e19c47131c485951d8cc7a0e6474701e856e1438c2a119458700b812d055c156161858e7de42c72c082c51cbd3ba119472787782b513ec092918418b13e81891c5e45e61745fb17e8f8d1c2db463b895d11c1c2be1eea8ce13d46ff6a98e751b9c7221a786fd1b3c02e30746cb0e684751aee47e3ef468718781311a0dd72414456b18188221fc829a3279b5620e8e6d001c00676587c9001c6829488e9e00186861e786d273185691a1c68210785691a0e5223a795ba1a080067658d8a1e446832318e0d15ae52256e8d365d3856a43c45ef17b9eee8b889568bb45ef17b9eea256a2e517bc9521a0408f00187fe1f8808d160e24a1609fc9152c54a1638582840454ba9a9f4d0fbe1321639f650b6c6ea0b643170c585490cdc5ee68999c90b1cafe29e8cd10aacd6e286418b7b69bd679b40e73bd96e5023c08e5bf82aa007a2bd023c2c6039a6e234496fa001916a3b7818a5c08d0a37e990a240808d0b1c0e65be82c65b1800645a96223b7818a5c08e3e1cda43a52496ea47383365bc42ab3b380e700b86864e8990e1a1a5fa2d88006a97943a5bb937a45a96ea0aa8a6298b87d64fc83ee039468702796fd183d4960a695ad0d9c60e0d98fc5183e22257c46030bda3a517dd7621fc9b49156ca4e15645ef54e957e21095b5058c1628e645b305d8d666a888ea2df45a79928a89164c806a51881d15ee1f21b3a2c115dc41e109974d15bc50e23c41570559fc9156c1761d391d60a790021c945573749fd2372447716c846f1be868d104db425178a4e6cc43f3391866d0f8c07a04a811a2d7a0a1065c04a065868d0f0c6b63b143b72dc883d0adc6fe1a342330068465059dca629a9b0d02bc23251787f24e6401f007943e0ad802e50f80ae001990ea978e4a00f88d20fb88c63ef855611b816642183b5007c02e00740af643802e001aa5e6e99f7253d821a00f809e02b802e007800615d9f290ede92298d40e70398a410c7c5b634f8d2a5d340e750d9ba29f3403f00f831e1fe868d00fc03e2d880e66579d961ca820b63e83e1039d37a1f487e2001937d00fc02e7dc8226a0280e60ed889a1fc87d21fa950a00fa59a5bc96f65ba96ee59e8e5a40382090edc3b66e983c20f8c68e1f687fa5b943c30ed9ba67658f450edc22600b8e3e2d883b600f800653d801e9518d4ea97928a10a872900fc02e98b83f61cd842600f8d390eddf720ed9ada35b868ea02802e03987fa5c3970a5c4877a5c143b777a822600b8006) (ReplayFast.packedGroup 6 0x4dd0363ef412b03b8bfe2d9a4f600b80be02383f607d90365778fbd03bcdca02fc0be04a81dd02fc08e03b8dba10681a607b810604d80be0ec802e07597a616a81de2e381b628c41df02380ee36e841a04d81a607b80be0ec8339075c08e03b8dba10681a607b813602f83b20ce808e03b8dba10681a602f862e04d83b297e9f722e38a322c58b1207582da4f641d702380ee36e8b8e28c813610680be0ec81a607b81b79c883f5069c08e02f80ee36e813610683b27dc888d02fc08e08280ee0698d1202f8dba106a5fa31d802e67c8b0e04b844a30b81b5069c08e02f81a603b8dba2e38a322c4a95a04d8bfaa938c763478e8e2258e0e2ad40bf0698b8ea5680ee36eaa4e31d80be347877603b802e36e841a04d85aa2e38a322c48bfa07584165e941d703b8dba10681068e340bf03b802e36e841a04d85aa7dc80be6faaa0a07b97da8e3808e5e983d20c5930102fc08e00b80ee36e841a04d85aa075a9c602f81b608241d702380ee00b8dba106813616a81a62fea5fa0fd82d6767a38e06dc08e5e98e0e4c0412b03b8dba2e38a3224d8136a93841a97e826e04a81b60d0a69506dc51a06d824d04ac0ee36e841a00ba0aa04d826e2e38a3224daa4e048812a01ea9c602f97a506dcd12146a39611d41a703b8dba04daa4e1068c762ff8af22d9a69a06980aa09b812a9a58cee14686ca09341a70238bfe2bc81b6069a3a20ce41b702380ee36e8bfe2bc8a322eca69a2d98afa2bd8aea9988136a93841a31d9f722f89efe06d9bea09a83d25e983160829302174823e2ce875a0fea21e89e84d27b341b703b8bfe36e8b66998aa4e97e9f72023801e0cc802e06d9fc64a741b702387ce654813e7444137936a4f62bc925103bd64e03b8dce06d8b8e04d80f6a57852e04c413702381b62e480ee59381ba04d8dce3638d2a00ba5fa7dc8c8e86984f62ac888e221820a6faa6a64da86f6007820200341b7023964e04d9f7222381d693d813603b802e6fa83b200781b600341d703ba5fa3738bfe2bc964e2d981363639f7203d81d60239f7200b97a622388866fa9aca05c41bb108841e03d413702381363738d8e7658e0e1e44137023802e03b9c4e97e9dc60cc85ee373964e7dc81360f4808e2e58a7a97e83327dc802e2f8a9c66fa801e0778cc208e83be2fe8b1e39394ce0cd81ba654423b2be83ae93641df2e58b8e64e413700b80ee713a5fa771833217b964e2ff8b6604d808e6fa801e7dc802e533995274481bb233813f29885b104dc08e00b80ee713a5fa771833217b964e7dc83d103dd7fa149823d03bc0f604d826610785a223086961b380ee09c823a077413701c802e2a6869609ca4da06e8af207740f700b84ee04d8ab62a6a5fa4bf992a0cc83e2179812a02397a60148dce36381aa97e801e7dc802e03d882e0cba1b64a7925604f45e72d99cba2ff83422e3824e11da95a0e643e302381362a6802e97e992a4bf84ee7dc8be2107807a5938dce363879229e83e22d9a9c672e8bfe0d0866e02a8cc2048a0864c08e3a393867a1a3889220785e519bc08e2e3807a28d893617c81210f8c08e0f885f34c0820904fc08e483413704f802e04d8dcd13bc4ee3238c863978a9913bdf7219b8dce34a85f21fc84ee7f145f33738d8e6faaa0a10784f697e80ce7dc87ea2d8838a17c466f97e802e6faaa0a0339f721fb826e10681aa5e98d2a0148ab219b87eb023a1b61fa834d1fbc08e6faaa0a97e9f7298b834e5e9805286d87eb1f78eda5c795b60b9a6091f7c08e88642671f7826609ca4da1fba4f51f7e5fa00b992a1a58ab65938dce36387ea72e97c234e91c67ed87de13d84760fc869ea3647eb97e802e64aaa211f6cb56a47824d1eac57627b81a91e1c73a7f6477b1ce87511d9c08e38347570238ce11d3c08e6be46af3358d12259823d043c10e0cc44e3138823d183c6ee1d545f72628331177c08e5bc87f26ad453f2cda4a513bcee200f87d25c0446304583310f3c8ea4049006272432f023832d0d6c00693a8b923df434f023835a0cbdd625c642af3c48331063d0b208f40e70238f0d02de5fa0239f7200b80e600f80060cc818e02d801e0fd834e0cb808e2d9801e00b803e0ab85f61da85ae118874e5909a8d0abc08e007802e0ab99510d3c08e7dc802e00f834d02dc0e600f83321f3808e00b80b6654808ea82803e0b882a656c838259b42e32918ea102dc08e7dc80b5063c08e7dc802e039803e00183320b8aa0a93687ce2bda4f62e48ec63b28d6e20183ce0639b221f695a5063c08e0d8a4da2bda4f62e48eca2018ec63668d6e2c8aa0a00b803e0639b2e56899e60b9a57a9428e6a28a418f023a4da2bda4f62e48ec635baa0a00f818ea8b82a656c43cf02398326089d5e60942e30239f7200b80e600f80060cc82e20d3d8326089e9a609966e60a42e3023801e7dc802e039803e0cc82e20cbdb3e6c89b3605d8a6223a89d677542e3023801e039802e00f83320b89b4a0ab9b2d0b8c332)) (q (ReplayFast.packedGroup 6 0x18f81fe04781060398d121e2841e1dd846615483b61c28ce6166871200987ba153820e1c0869e1bf86061dfa2cd083c1b6185878507fc70a15380e6344878a34387761d7899a1bf87020ba877e1a881fe0838d46372420f1e3870a0f283c6352888622398ed047c0e61dd93ca116844e325872d041c41e039877604781060838dc23648ad5083c54608c85cd041cc4e041411f1dda6e29788dfa1c1810734c8749021c0865e9802e662811e5d3a5fa041a30675a84768ec824d041d7a65d3808697e85fe00b930e0148be2047834e08384b221c8b66a7181062ff9d3a0e78b8a2e4837236e864a191840a3378ec61c7dfc6236849f1f98eda069440ba4b874210f81b5041c10672e420f356a199047c7765e9808612c88725d3876671b8a9a4c383b61f780ea102811e083a54220b420f08fa5ae127411f007811e3448d0e0cc820e29a871d1f7d7a621c80861dd974e1d98a9a12c87db2d8883d12ccd0634e43732298371021c8725e9974e12c87da31d8dba0219d8e77f80ae21e84f632e9efa1918b9209aa4f623740875d397a612c87da36e834e05b9fc6039aa0a302802e97e87de86d80860cc8d16990823e09a864a20188da6678895021c34e2cb9fc602147db0d3816e3738d9a7f180e6a828c0a00ba5fa17fa1b62cb87da02183311f6e6f699044b321c97a65d3877612c83326f68d0e71ea41a2da8d9a1f6872229447db06e827298b87d912cc8fe21e84b11f6dd7222a88bd12cd74e36e8ce63448c761dd818621c872283b87ba0ed84f629e86e624084b21f69de1240c64619081e606d48ff5e9893e1dd88723738d920e78072063842220ba19e73248df0d38eee03a48735d38c4e30f8c5614bc7661e4439f14b823e062c18a0e796123bf9e75148d7ba57a418f148818d21ac98a0cc9e26256894e78845ef17b85f5183c61624144a31078e8a2b584a218348338a789568aa47ff14987f25b147ef5a287f21fb458716185cd08adeae7f0822a80c47a309f848200746f743c9d1a5e9427709d86f50d2c34a18686f72f4801d0f9c3e673446e33da82d519bccda0d345b70a98da903ec0fa0cc417f2498331007c01e05f45b32cc823d0ebc03e0d3417f3b0817e0eb45572d7833111ae4ea0cc445718a97a50cdd9160cd883216c41fb1bd87f257f41af3bb834d04dc07a35d999230a818611a412b52787f219b410797e834267c8e1a09340ef2a68da6311951a43c40bf2f88a75021ceda0ce85e621a88920a988ea8764053021810603b80be0148d8216d41273b6834d025c01e1ff8331021c05202f974d014c052007812602180be0039b763ef4053049808604a8bc202faa0a02595123ef827a014815e36893021a38e1a5f688728324097025808602f8fbe3748dca1558c821158d822d8838a1dd412704a8b8e04d8a3624d812504dc0aa049c07a02580be9808126a828121025c08604a8b8e02fa67e04da759021c02e04a8bc20258b8e021a67e82a9da9021c12a2e3802e02186e2a0a81fa07b81ad1b8c02e02187a21b88c2e09aa62e02f88de15546e31e8802e6f0812a2e38a3a28d8b162bc8d826faa95a2e280be7dc8be2374832e0f48e521dd841e32086e213d47a300b9bc2021aa5e06b814a1e846e30e293021b847a304a8b8e28d8b122c58af228e8d82a568b8a10780be3748c8213d88fe344838a1e848ff3208be21b888df4c0877504ac12a02f8dd1023c08e62c40af02380ad0f4c08e0f44377023837515ac08e15a46ff02386fd027c08e02748db023929d1a0c08e1a043670238365180c08e1804593023859105fc08e05f44130238411059c08e059420f023820d194c08e19448d3023a0190fec08e0fe48cf0239051101c08e10148cb0238c19231c08e39f41eb02381e922fc08e4ba43c702383c522bc08e50048ab02392f5226c08e65448970239d11224c08e8c946070238605223c08e86a488b023a029221c08e3c1480b0238809208c08e208488302394cd1e3c08e1e3487b0239d951c2c08e1c248730238e15207c08e207486b0239241218c08ea5a41870238185100c08e100485b02391710ffc08e0ff440b02384090fdc08e0fd48570239a99214c08e6cc48430239b2120ec08e6a14827023970d206c08e6cd480f0239b411fbc08e67a475b02395a51bdc08e60946cf0239a891a5c08e6d3467b0239a8d19bc08e56845f3023956d179c08e56d45d302396e516cc08e68a45270239a7113bc08e6ac444b023957d106c08e4a8441702397150f8c08e5b243bf02397090ebc08e4df433b023971d0cdc08e688432f023888d0c5c08e22142db02399cd0b5c08e6794267023985108ec08e54e420b023967d080c08e57c41f70239801077c08e53041d7023889106dc08e22241a70239ac504ae66200ba4ea04a81a626c81b600781d614695de00341d73208d1e7f48cb628f41b7023812a0698bb22e9802e93a8c829988be27618d1e1468e2a09e8c3617c41a79978a3504ac0be03ba4f604a826a) (ReplayFast.packedGroup 6 0x34583310decd0e0cc411304483310d8ccea0cc432b33c83310bdc9720cc42cf25f8331096c9760cc40f303c8331095cb520cc423724b833107ec92a0cc41eb2da8331075c4ee1fc96ed074c44a1fc9491073e1e207d41a721487f25d2419b06987f25c0412b10687f245a41173138389009c57600940b7108860d025c1fa001809602d834e1fc849d02dc1160d687f202d812a267811616e87f2073a4ea06683662e481ea760839635b8ad1073c1d2066c7f21f981f5025c0960458e4600f8b6204a87f2a8293e6998a5fa91083323a58cd6409838e1a59db60748199025c12a045801e0738176541823e196a4420078a4e0258332096a552772412b00b8899045c5ba1fc812a07e8a0e2f5800600baa0a00781ce07580b600fa5a60d3a9c6086823620e84061da82ee6f48e320d890ee29b8b2e3d9823e40e8116766423726781762939c56274960231a8b2e0dfa77d075c12a07e8006a82801e00b87f2075883a21582360e841d704a800607583d60bd81faa82801e00b87f209588522ab93ee430823e40688028d68331095c00600b812a2d981d60f585ba07e8a0ea82886259782f6007817641e825608dc236404425729381ce2f88e5a76e83322478c0e7068b1e5929ff908dca4e05d899e9fc42330e8a4e62ab41d716e812a07e8a0e001aa0a007802e086823216e812a07e8a0e001aa0a08681d6007802e1fc823621282562148d720b3425707395c108dc12a07e8006a82801e0d881ce00b87f220e88562678d722b4a9fd08cc5ba07581ce148840625095c107ec00601487e6177410b042801d077ea0a007412b1fc800608d805204a81de20386ce21383a60cc81fa97e881907ec0062f687f2014802e210813e0ca801e07e93e604941df04a800608d802e1fc81de20e885238d884e35c8eb643090c64068f6e43584063b682320d341df04a800608d805200b87f226781de215837a0cc8b5e97e86961f58892a6a801e104817607382560a687ca08f88e64038d16260891e76e437b1fc8a4697e8ff61a541df00187f235c81de0e983320dea5fa19e43a70018eda4e8834d077c00604a802e16e926a2ab833242f90c22d78fd6406a5fa42383a2049823e0078d0e52d412b0018236014802e1fc85f2179812a1d6926a0cc87f2014875a35c802e04a82ce2ab81de430a9aa406801e0e8ca4e72f42371fc82361f9844908dc00600f834e1fc80b696987ce96090323c282361f98525095c2563ca8f2e4038f422878ac69b942334f9801e4e8823108dc7f20d3a6fa86d422b08a83a208d82427c743a377e822e78742239888221003c00e09ec27a007438741e80050e0e5fa0014373160858e15c9fa50d5c052001433f7a8894e2569e9d0c8e27289b89527a942eb26283320ba832220c9eb50c8c94e2569eb10bac98a0ba83310a8c3a20a842eb8aa9eba254a2a10abc02e00142a30e983aa184429b05d85a676f42332008331087c3ea007420f00783ea00141ff1548871071ccee34086ca01241af393807a00e86a621941673d0986a9b58321047c6c614d838503ac5920f4400700180e9039cb6e0cc40db2489a0d001c1ae03680e638fa43a1dd907215880061caa3121dd8e821b4899602b40e7036887a1cd40db03a80e60368332059a42a9068d2a22d40db036893e0478a5e29a874e00787662f9411f047870a07188ae1a387fa22141c707186820a68885071c11e1c2878e07f878aa64906a3cd905608780e62dc893e0368756071888690586fe95982fe339a5623c4829e0e0874e0d483560cf827203388d62d6922a7f841c7036875600788ca071a80d07fc0e69cf8b1a958829e9d28f86221829a100411f2cd80da1d580e6047878a2219d720a6a5d6233905a11ca3521bf933a2d58a8e1e3411f75c80e69c486fe037a5d6417811e1a399021e38f42221829a0c982e6233411f3d080de1e583220a88885036c0e60368e8a1ec80da03a816603987763818dfa0af8c9a1d3811e1ee8e0a1e3a43a0ab41673bd88a9047cc4e2ad8749041d3ca2a6974d036c1061d380e6344878a343833233587762219d7221e80ea2978b3614f905e3fb811e23480da007a3a2721891e24d8b8e26c895e1fd8889036c0ea0398d0e0cc88860a6868214f905e3fb9d720d98b362978d121e28cd603686ae25aa952222990215a411f0cc8b3629789223fe895e037888a22b8895041c0e6344878a343833233587b271b93560418fbe068801e75c80da05980ea42088d22cda425041c7b271b935615d80e6344878a34383323398cfa1dd855204183b613d8b3e1c286e600786fe75c80ea059a711041c41e039877604781063448ce6166871207f8dfa1d9802507fc11e04180e63448712166877607f89ba4da41ff04781060398d121c4878a34383321668ce6335841e1dd846615480261ee83b61c280de07f829e1ba8df23f78b922ec878e13e8a061d39bde29780e907fc0e604781063448d0e107877611985520ed8ce6166871200987ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4f48cba23580571958281010c0120e48c7634c8ab2a16800500cc0821ef8041004c4ba14e80e601aa12e848850a78f807a00c80b207488c23239ce27d380e21af85ce840813a004814601585ba84d8d261508faa3c7805e81986ea01d4013840813a01e870e84e86ee748a11e983a0660048f16017406b039853a12e819a230806a22c850213f9f62795858e00c80b2173a11604e813604ca18e1728dd6050413712e819a14e806a14084fe795807a73886be2309f6216385ce84580e600c813681e86ea056413704e858e0178f023c5a1721a48632050a18d01ac4ba14e819a23080e68579f56097858e00c85ce842946604d806a22e867501ae10a04e84ba519858e3ed8fba1a48c2223b805e01a985a81b41372309f5616385ce842813a51980b28578132859814232886923ed8ee219d40e7039a0fe85784d683d40e784b9092848403314e84ba02c807a046812203981d600c81ce066866619685a23888482076813608282d605d9bed076c07a07580e6076862e03a86ee51b41db2ad841e077834e1bb9d221cd80ea180a471073c53a01e84ba02c811a04880e600ca10207681ce84941df32384360d341db12e807a02c811a04880e67278136840a12e075862e18ca00284d85fa84a403312e853a07585ce066a12e72780321858135075c0e232381d504dc1460bf813500cc07a02ca12600c82fe0bc814612988e100cc352020985a00c41d701e80b215d80e21d183ee0f9845e13a8152716804d074c19a84ba1221429e3e12e84de83c80b2370813218c861e849a102073c7c2020419b8588502862415b020806b03a862e1f1806901dc076020a60e066965a13f8159066c082016a3e60208502056c7c6842407703a8082983a10601d806903ad166020406b84f823e847a006139a0da01a88c2853407742e8abe18ba15232e85ca852a13e22c85020994043010861a4ffa98d010e006847804201adf5208b827d010c91a853403300c823e1ef8076847403320187661ef84ba010a0da31b80ea84fa11e01a86da10c8f7a3ee815a80185da00c415b35a80720c2918103ae5ee010c80645987661438442165806a09d80ba539804240d830203a406b1efa11e01a848a08f8077140a13d01ac7be8478806459861e186806a08f850679088f2332815901ac76601a850e165834901ae11e3358766201839e8368c6e01a8f7a3ee88a210880b284f86da06686fa01d81ce20783020918939073c5ba4c7419b0cd931d01ac4ba8c0843201a86be1b69321056c7e61f483e220888363b5aa2a080413f2d8800504ac32a07e40830208005049c2f62c7408397e8052177802e07581ce293899e04a819a05680823b885d204f829a15588e61f2900e074837a04941d337382aa0e841cf01485de00b81d6267812a0668bda0568ee2174a5fa0208a6e0a982e2155a4da0f781ce0d982e61fe9c0a9d488c63cf90220c9a58203381da0d3412b97e812902dc6b602d412b04a81d20f7815a00f85c20d3802e014835a07585de93687fe36c8555074c1d200f85c20d381ce0778ef217441df0568096942a4d616d82da1eb87fe033876616c41d3056831a00f85c20d39406231412b00f834e05681de02582da074812a170a58240c8f0a9be82de1ff923a08f412b2d38bc204a81de02582da074887e0408c7e8c6a85d074c1de00f815a0c681ce0a1907a0568f5a170415b0748006056819a0b68096077c40617441d3074800601485de056819a00f834e04a81de7638d9a44687fe02b81ce16b876e373836214b415b001802e075815a07480060778a4e078415b075815a3aa82c206d860676b800601485de3b881f50b0c1d20a7e9c600141e301485dd056c1d20018ee217480960b6802e01481d617781e20208a6e05681f707481de07383660d741e3074800617480960b6812a077855a07d83d60b041db0768005020d6f61fc8081076c03e06681da3b885d1076c12a10287f202080960b6866a076829e1d9803e07781d241e827a0f7816e06481ce18282ba2018606126831294741db07681e20ae440b10285d207781d20a98a6e001803e0668bda00b805298b81d617783de26782e20d990460de90225cf85f5102c40a00141df077800505ac54e05a42db59e87f20b6440b00f8ee206641fb07e83a105fc17e28f42371d7804e08d8b85101c03e3bc834d089c226a9641230898121046c22604641b308981b1084c22608442170898215100c22649943f708984010a1c2260fd421b0898219007c286007427f09f801d0a0c2820074113044801d03cc0f2007410f043801d068c1a2007426b09a801d07bc1ee00741e7079801d0f7c3de00741e3078801d064c192007419f067801d09cc27200741db076801d09bc26e00742632ca826104dc50e04d43eb31786e50f9c3e615243d3335886904bc12e17343cb3bc8851048c93e04843c724f89090eac93e24543a724f890d0ccc9920cc43a326083310e5c9860cc438f23e83310e2c96e0cc437f) (ReplayFast.packedGroup 6 0x1739edd000c13a77d803243c9c6e021806211d872605085363e09ed23c780022719ed5018c05e7a5813a43c8d3277d9e6e0189eaa00c81be7b388a207d8f823de8f1e3ee819a19f9e1a12e93d206241f704e9df61629eda7b9816b32e8761050de6e159872610e85367b4413b0179e9600c859e7b74087147921208f40330179e961a280327b740672469edd017c05e15c9ea9017dee614c8066078839e325805e14a8cc604e8fbe34a839a021413b01981e20e785a27b7405f7b78c860198d2a0789eaa1689d2277d9e2a04e805e3c5869213890ba3319e1a0e681f695d40877b187c602040677b885327aa808677d8fbe04e9c6e0508faa3c7816a017806678a9ed214d9ee5021dee202185a2372408714c9eaa172800622e808603941f71f19ec5078cdba7b741df0cf8321054c4ca0c5832e0c38bba2e78baa2e48d42a63825200183ba00a801a0548c060f781de0898469077c00e0e740773798ea501bc07601b41db01d8375075c07623641d301d8651073c07620241af01d8821067c076220419b01d8fc9060c07611e417701d885905ac076060400301d8001057c076209415b01d9485051c076105413701d83e1049c0760ef412301d9711032c076032411b01d8339045c0765a340ff01d95e1039c07608240e301d820102cc5562d383a902ad3ca86c84f62d88115028c3de09f9bae064819e1d7409b1d7a31618480fa08d409730a8c3201140771f9808101cca7e2e98bae05a804d01acc8e03840371dd8b620de8dd23738d2a36487223a19c4a00d87b9009c06a009834e001a4f600b80529368b922bd85563bc8eda01b809601c8ec636686e229187ed01cc3ca291880d01bc3be291882500dcc8a0e84027009a0e200da17601d8206004840e3de8fba5e9816e5d39c6e84a8c7201b800622ea3fe41ea62e936a62a86d809615597c60ef40575d389ee5e9403701d80265d397a60e185fd009e12a1d980a20268026110930201da1128568056144803683e40578568072015802614a857e1a386de1b0a63a81d40a3026a12a1d980264c08076844850e83ea15a00dc5be00d86de1b0a18681da3f2851409b1d98026004807684485ba026a17e1689f5e1e8807204e863a18d851a85ba0fa85ea15a1f0871a11f409b84a87660099302860809a1688dc61a3851a144a15a3c6a0fa22c80a1026e12a1d9802601da1127d7807204e851a050a17a856869222c8fb64c74077039807602687a201c80261d9862a046409b01d80e61b5a0e27d7801284a87a21bd8456186a16e02aa18283e8f7632aa432026a15902ac06202c842d01dc0e61e8a12a40d80e601c80121d980267d7a182046a0e243c806201da17631c80aa98a88b285640ab039807205780aa03f411b173851a37140ff0d5821503ac2d602583bd039c766167a17d02cc6da856407701ca0e27d787660048c8a01f9c6ea508912a3ca17901cd7de00740331618005009c23e004c01200c802613484fe83d4027004803201ca0f1004c03202c84ba00983e600480765d397a636e9c6e001907a9369cba93da62e2bd8afa82a8b922e5834e3bc8ec60ee87e901dc4ba004807a01d88c21e880aa001a4da72e8f520b340770048c8212e9bce001a4da98ba1b20b3402700c802601d80b378f9e361339e4501dc02612e801200c84c61c4807683c9f46090801d01dc4d201cc4da848402700c802601ca0f6009807294fa0dd01cc03201ca0f2139a0cd01cc4ce130a0d5009c03201c80267249c9e1339cad01cc4ba0048f2632082ce04fa1b232b8dc9009c4ba004871201e92ba009807601c85e21e8407712e8f5202a87a1009c0124ae818612e871203f807a3c9842600c87a2178807201d828e32c80b20d3a1620fe83760a287ae06b8096009823901dc0124ae807a12e87121e885e201c815e3c9842603983060de8075039c0124ae80721e880aa0bd818612e80fe320803232c8b1e02c807606b869a20a802608840b30de801101dc3fa85840730ac82f20d4406b98b8005010e09e3d44033004804200c8cba12e88d6016807201a8abe1cc815a1e888c2846406b01a80e901cd2ba03f8cba23580b201e805a10887123c9855e153877a009406b4ae80fe32e88d601684221a7869a1cc845100cc08200c801232e84ba01593d22af9c4213f9e3a1f09e4900cc04212e803201a8276230a13101ac01232e84ba4f4a34e01a808100cc0420048cba12e805a02c88d603f92ba020806a1c48f261578026849869e00c406b840a60e1f0873284940430048cba10884ba01a9ca2727a0d684884f278f805a02c80420f9974e5e9887231d807213d879a01d80e606481220b38125039c04e1a9a60e020407701c82fe1ce811a064406b0048cba010974e31d842212e806a01588d621c84f6016807605687621a798661a3407784284e6834406b00480425d38c7612e8cba1088abe8d380ea21c873e1d884f661987521a3404300484ba4f487a201a8042187859e372406b12e8012)) (q (ReplayFast.packedGroup 6 0xcb400b017802217d841e0028dd23738c323108c4e1dd85a21e787d24c0827a2af8041008c05a044823e03c810e01e800e09b82721078dd21ae8dce03b85ce738813200887d2039804a1ad965607685ea896915288fa022029a1f9012cc42012405b373800e09c841e1ae877600893023108d761f48042012c35636d40430ab823e310841e365806e2b5866e62d400b1f481ba00080e60108792371831e017800a0ba80323ef85c609a83d281740430109bcd011cd6a09e40430008042067804601785a217b801e0cb404722980f5010cc2a06ea2f9008c02200082723ef97a61e487d2648805e4c08ab60108f220754043010811a039823e01e8af62be83463d480ca12f81361288075010c04a075402300083da3738d3e13d8cc606385ce6f3400300387761d9800206e80220af81064f2861e03d4023008800e0008dc20ab87662ad827a869839d008c2ae003800206e87661dd81c207b81e609a8046364802217d87d204980e20d9815e2f7899e2b69dc9000c7760038766010826a06a80463648ce633b8362001821e08f834e01d80020378061010c04215d8dba6414043010805a3668075016c00e1d9805a32e864e191809a372405b1d98792372404300387663398cfa344823e010842210784262de9905010c792705400f09c800e01081aa1dd805a339837a33e8d120198dca01c8ab634c806a5e940730ab87760ed872213d941e0fa8f5204b889d019cce606a8d8636e87220198fbd016c7763738e8a3618d921c8404309c81aa003826e1dd805a01c8fbe31988160108dba04f8e9501cc006003827206a8776016809615487d9016c2ae09c81aa003808a01f800600d805201b8ee20698a460da404300881aa20597a6191889e01e9ce215b87b601ca962061804a8218041003c076366826e09c834e003810a70e805a0f7a5fa1db80ae373809e1468195016dc3a36681aa0ff887e622865e028850e0be400f08382ae08f8d9a09b80ce763800e0f7887ea2d801204980ca04d815e0248145003dd8e366800e97e876e02b8dce027805a065858675d40a3366864a193855212480b630c8c01024ca4a8f5408b3668ead01fc2ae0dc815604b8771019c61e1899a05018cef20324057389a38a3ef400300f88760fe8001007c27a0ec801d013c5560e5404b07a8129008cdce0019c82017804a0088036931984a0f140230088075012c42697e80b9008c04a12e9c8200f804e312802206aa1b20158469013dc8201781fe01380b2a5c83c1015c9ea2f0a451013c08a01f80a21e7404b013806208f8dce01781fe190864e147807ea5585e20128aaa071404f0408062017823e147804e015a942373405729c807e2fb9c8201781fe01587aa68e854e1d78c9a0248cb268684f62178dda37a8725013c07e2fb9c8201781fe02ea9560eaa452109854e37182c6096838a03e89e6276875e013836e01941030189c82017838202e862208f810201fa9560eaa452371846204489ee0a187a1040c05e14740a301790f25e9809b167862202640932a48a96093406301780a2018809208f805e07f848a1249c8210881b61ac83c1028c08a01f97a61868099018c0920508422720805e07f823e124848e13d8a7a05a810204e854e167804e028828e0a4811e27789ea2bb8be22c28b060189cb5047c04e0a5a45204782ba1a3413b02e8056192814a25e826a0e1410301781fe108849213d8a7a12390f25e9854e028907e121877606186f21c540a3093839a1b1846d026c93209e40930508422720805e07f823e12484f6024862e18580ba5e9805602681920408dde028410318b86165e9808a7208056244817e02e842212484f629e8bee0408139028c42212484f637b8725026c08a2448256108897a0288005024dc8201781fe108849213d819a0248de2026808a01f81a1026c48e108805e013818a98886720264093066805e053809201f84860934093017814e066848e024809a062808a068d7a6186822a09e418b10888f60a88189066c1f21538649062c42221181e6186897a5e9409b108805e015838e153861a0264093720805e09380921218912153805505ac05e37b8dde053c57a0ad41431089c8201781fe201823e122849206b86b63cc413b022897a05389b5040ca9e2a8824d02dc42602d40bb5d385fe5e9408724483a63248bc22d3907a7c2a49e0d0840101dc71e0d340672c78bbe3ae8075018cbee2e683f60688a01017c0060ab9f3900bc126293815d004c7d2020400f0ff8011002c59640d800d000ded601781e27b89eaa000824a1aa9df6791814a7b78c7600188ba00b805216a842a01880667a085d602183b2086821218880167a581b200240877b880027b3886e3ac8852293880d019c14a00080ba6f182167b381023ac8119018c0027aa824a77d86aa791805e7b7800600b85aa12e86622308ab6093847605a9211017dede0e780027aa9ed60929df61aa814a16890a615c806600cc1de17d40030179e9600c8002) (ReplayFast.packedGroup 5 0x2ae0008006014801200b815e049899e002800e11aa5fa2e4812229b801695a836640f80e1005c2ae001800e155a4da002803e004a5fa048834e04980520578002039801603282860d68136520868e02081ce28887e203380d208f837e3338dce0cc80c698540170ab80020048006014800e97e812229b8556936815e049899e00b829e060836640f400f0ab800601480120578126000801607480e6772800e40780ca3dc829e038a44e02040170ab8006002803e0d38b420048126014815e0008082763813638c8016032911a03881ca0bb88360364017001800a00f834e014801205780024fa800e03881c2567400b0ab80120498006014815e000801607081ca03892c2032801a0358b4601d8776002812223a82622a1401b0008012001805200581d205d803601d40170ab801204681760498006014815e0008016032801a01d837a00da566039823204d401b0ab801200580ca00180520578126267800200b9dca0f3812201da1e61dd40170ab801204681760498006014815e000800e01d837a00d80e608c83f204d400f0ab8006014801205781262678176000802e2489dca0358b46405901e0f38fee3cd812295589622d38bc233588e6632aa46059816e05e8e720d38e021e08e95002c2ae0018002382866a632a6e20b280860ab91f1000c0260208766002800608783de97e8032000801e014802221e8029000c03200183de005800a0038776000801a07f8c4201d8d120fa823e06b81b6125403300183de002841e00c8776000801a4c08c4231380aa0de807500ac02a0ab80ea3bc87a683b834d00cc2ae001a5fa01483de087802200c80ea3bc83ae1e94033014802b1f480ca038836605781224af9c7d008c2ae1b880e61fb811605680fe2678a6e2048445005c00a00580061dd800229e81860f7801a01d8d1238e8b6237e90de912401b76380ad005c00a00680060ab800a32e802212b80c2031801612a88d6087a5fa703804e00a8e462d880bd00accba00aa1b23728c820c7402b32e84aea4784aa36e85a201d81723b44023108800a34480222ad843e01d40230028512372801f36e831d006ccba006a3be2358279006c5121458045002c00a007827200381aa5e990f274a8a9a00a8dce00888a612d86861e4810a29e801a1e783560154023002818d006c03a006815206f808e05c81621c98aa60b4401f0e7800b00280220178dd217385a200c827a1f085ee007a53a))) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  intro h16 h30 h62 h64 h78 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u61 := (R u64 (R u62 (R u30 (zu 61 0 [60,63,29] (by decide)) 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 (zu 61 0 [63,57,29] (by decide)) 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 (zu 61 0 [63,53,29] (by decide)) 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 (zu 61 0 [63,45,29] (by decide)) 30) 62) 64)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32450 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 0 (by decide)),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.1.1.2.1⟩,⟨(R Z827 u78 78),(zp true [7,21,59] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1540 30),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R Z2483 u104 104),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z179,(zp true [7,47] [32] 0 1 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z179⟩,⟨Z1007,(zp true [11,21,22] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1772,(zp true [21,22,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u120 Z2667 120),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z344,(zp true [21,25] [32] 0 1 (by decide)),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z344⟩,⟨Z1167,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨(R Z1993 u104 104),(zp true [22,37,41] [] 0 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2986,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3320,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 5 (by decide)),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z921,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z921,Z921⟩,⟨Z1587,(zp true [14,41,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk1.2.1.2.2.2.2⟩,⟨Z1065,(zp true [11,22,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1840,(zp true [21,26,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,57] [46] 0 1 (by decide)) u58 58),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z365,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z365⟩,⟨(R Z1196 u88 88),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z2048,Z2048⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z602,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z602,Z602⟩,⟨Z1403,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3434,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 3 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z959,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R Z1619 u93 93),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,33] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u104 104),Z268⟩,⟨(R u30 Z1103 30),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1884 u104 104),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2816 120),(zp false [24,51] [46] 0 1 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(zp true [26,31] [32] 0 1 (by decide)),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1254,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2155,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2155,Z2155⟩,⟨Z3092,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u30 Z688 30),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1422,(zp true [14,19,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(zp true [37,41,62] [] 0 0 (by decide)),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3495,(R (zp false [5,17,57] [] 0 0 (by decide)) u58 58),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 3 (by decide)),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk65.2.1.1.1.2.1⟩,⟨Z991,(zp true [11,14,31] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(zp true [19,37,38] [] 0 0 (by decide)),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u54 54),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z300,(zp true [14,35] [32] 0 1 (by decide)),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z300⟩,⟨Z1150,(zp true [11,37,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1950,(zp true [22,26,41] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [30,57] [46] 0 1 (by decide)) u58 58),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),Z500⟩,⟨(R u30 Z1308 30),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3255,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z774,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z774,Z774⟩,⟨(R u30 Z1468 30),(zp true [14,22,25] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk109.2.2.1.1.1,(zp false [3,24] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3548,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 1 (by decide)),(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,22,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1575,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1575,Z1575⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z186,(zp true [11,21] [16] 1 0 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z186⟩,⟨Z1019,(zp true [11,21,35] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1780,(zp true [21,25,26] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u120 Z2672 120),(zp false [18,51] [46] 0 1 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z348,(zp true [21,35] [16] 1 0 (by decide)),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z348⟩,⟨Z1174,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1174,Z1174⟩,⟨Z1999,(zp true [22,38,62] [] 0 0 (by decide)),Z1999,Z1999⟩,⟨(R Z2993 u126 126),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1361,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3357,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),Z35⟩,⟨Z926,(zp true [7,31,37] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1591,(zp true [19,22,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,33] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1072,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z1072,Z1072⟩,⟨Z1850,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1850,Z1850⟩,⟨(R u120 Z2764 120),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z374 u16 16),(zp true [22,59] [32] 0 1 (by decide)),(R (R (zp false [20,23,53] [] 0 0 (by decide)) u54 54) u88 88),(R Z374 u16 16)⟩,⟨Z1204,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2054,(zp true [25,31,41] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,11,38] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1409 u92 92),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3452,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 0 (by decide)),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),bk65.1.2.2.2.1.1⟩,⟨Z969,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z969,Z969⟩,⟨Z1623,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z1623,Z1623⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z276,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u58 58),Z276⟩,⟨(R u30 Z1112 30),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1888 u104 104),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2820 120),(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),bk65.2.2.2.2.2.2⟩,⟨Z1278,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z2195,(zp true [26,31,47] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R Z3102 u92 92),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,(zp true [14,19,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk109.2.1.1.1.1,(zp true [38,41,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3501,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z158⟩,⟨Z995,(zp true [11,14,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(zp true [19,38,47] [] 0 0 (by decide)),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2626,(zp false [17,20] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z320,(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z320⟩,⟨Z1154,(zp true [11,47,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R (R Z1967 u46 46) u54 54),(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [51,53] [46] 0 1 (by decide)) u54 54),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R (R (zp false [27,33,57] [] 0 0 (by decide)) u58 58) u92 92),(R Z507 u78 78)⟩,⟨(R u30 Z1313 30),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,(zp true [7,19,41] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R u62 (R u30 Z1523 30) 62),(zp true [14,22,47] [] 0 0 (by decide)),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3572,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u54 54) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,25,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1579,(zp true [14,31,37] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zp true [11,26] [32] 0 1 (by decide)),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z190⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [11,21,47] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,25,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z352,(zp true [21,47] [16] 1 0 (by decide)),(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z352⟩,⟨Z1188,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1188,Z1188⟩,⟨Z2020,(zp true [25,26,31] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2997 u126 126),(zp false [3,6,33] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [47,59] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1381,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨Z2242,(zp true [31,37,38] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3382,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 3 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨Z931,(zp true [7,35,37] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1605,(zp true [19,25,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.1.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u54 54) u92 92),bk65.2.1.2.2.2.2⟩,⟨(R Z1093 u93 93),(zp true [11,25,59] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1859,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1859,Z1859⟩,⟨(R u120 Z2776 120),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [25,31] [16] 1 0 (by decide)),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),(R Z379 u16 16)⟩,⟨Z1213,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2062,(zp true [25,35,59] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z3052,(zp false [3,17,18] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1414,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨bk107.2.1.2.2.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3462,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 5 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z982,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R u30 Z1627 30),(zp true [19,31,38] [] 0 0 (by decide)),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z289,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [17,18,30] [] 0 0 (by decide)),Z289⟩,⟨Z1140,(zp true [11,31,37] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨bk109.1.1.2.1.1,(zp true [22,25,26] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2827,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z471,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z471⟩,⟨Z1290,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1290,Z1290⟩,⟨Z2199,(zp true [26,41,62] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z751,(zp true [7,14,21] [] 0 0 (by decide)),Z751,Z751⟩,⟨Z1430,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1430,Z1430⟩,⟨bk109.2.1.1.1.2,(zp false [3,5] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3519,(zp false [5,20,33] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,(zp true [7,22] [32] 0 1 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Z162⟩,⟨Z999,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2651 u56 56),(zp false [17,33] [46] 0 1 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z332,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z332⟩,⟨Z1158,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1979,(zp true [22,31,35] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [53,57] [46] 0 1 (by decide)) u54 54) u58 58),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(zp true [31,37] [32] 0 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z512⟩,⟨Z1321,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z813,(zp true [7,21,25] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u62 (R u30 Z1528 30) 62),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,57] [46] 0 1 (by decide)) u58 58),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3585,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 5 (by decide)),(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨Z905,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z905,Z905⟩,⟨Z1583,(zp true [14,31,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z194,(zp true [11,37] [32] 0 1 (by decide)),(R (R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u54 54) u88 88),Z194⟩,⟨Z1042,(zp true [11,22,26] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,26,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z357,(zp true [22,25] [16] 1 0 (by decide)),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z357⟩,⟨Z1192,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨(R Z2043 u104 104),(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1397,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(zp true [31,37,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3395,(zp false [5,9,20] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 2 (by decide)),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨Z936,(zp true [7,38,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1615,(zp true [19,26,38] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,18] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z261,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z261⟩,⟨(R u30 Z1097 30),(zp true [11,26,35] [] 0 0 (by decide)),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1873,(zp true [21,35,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2807,(R (R (zp false [23,57] [46] 0 1 (by decide)) u58 58) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z390,(zp true [25,59] [32] 0 1 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z390⟩,⟨(R Z1224 u56 56),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3070 64),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1418,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk107.2.2.1.1.1,(zp true [37,38,41] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3467,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 0 (by decide)),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk65.2.1.2.1.1⟩,⟨Z986,(zp true [11,14,19] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u30 Z1636 30),(zp true [19,35,37] [] 0 0 (by decide)),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z296,(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z296⟩,⟨(R (R Z1145 u88 88) u94 94),(zp true [11,31,59] [] 0 0 (by decide)),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,25,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2833,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z488,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R (R (R (zp false [23,53,57] [] 0 0 (by decide)) u54 54) u58 58) u88 88),Z488⟩,⟨Z1304,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2203,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z2203,Z2203⟩,⟨(R u64 Z3220 64),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,(zp true [7,14,59] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1434,(zp true [14,21,41] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk109.1.2.1.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3540,(zp false [5,20,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z174⟩,⟨Z1003,(zp true [11,19,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1755,(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),Z1755,Z1755⟩,⟨Z2662,(zp false [17,54] [46] 0 1 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z340,(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [17,30,57] [] 0 0 (by decide)) u58 58),Z340⟩,⟨Z1162,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1989,(zp true [22,31,47] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2942,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,59] [32] 0 1 (by decide)),(R (R (zp false [30,39,57] [] 0 0 (by decide)) u58 58) u104 104),bk107.1.1.1.2.1.1⟩,⟨Z1343,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),Z1343,Z1343⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 (R u62 Z3277 62) 64),(zp false [3,30,51] [] 0 0 (by decide)),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z823,(zp true [7,21,35] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u62 (R u30 Z1535 30) 62),(zp true [14,26,31] [] 0 0 (by decide)),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨Z2435,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2435,Z2435⟩,⟨Z3639,(R (zp false [5,33,53] [] 0 0 (by decide)) u54 54),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 37 1 (by decide)),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨Z828,(zp true [7,21,62] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1572,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z1572,Z1572⟩,⟨(R Z2484 u128 128),(zp false [5,24] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z181,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z181⟩,⟨Z1008,(zp true [11,21,25] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1774,(zp true [21,22,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2668,(zp false [18,30] [46] 0 1 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z345,(zp true [21,26] [16] 1 0 (by decide)),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z345⟩,⟨Z1168,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1994,(zp true [22,37,59] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2987,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2987,Z2987⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1357 u92 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3322,(R (R (zp false [3,39,57] [] 0 0 (by decide)) u58 58) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk65.1.1.2.2.2.2⟩,⟨Z922,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z922,Z922⟩,⟨Z1588,(zp true [14,41,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.2.2.1.1.1⟩,⟨Z1067,(zp true [11,22,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1841,(zp true [21,26,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z366,(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z366⟩,⟨(R Z1197 u88 88),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),Z2050,Z2050⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z609,(zp true [7,11,31] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1404,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3436,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 54 5 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z960,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨(R Z1620 u93 93),(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z270,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u58 58) u104 104),Z270⟩,⟨(R u30 Z1106 30),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1885 u104 104),(zp true [21,38,47] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2817 120),(R (zp false [24,53] [46] 0 1 (by decide)) u54 54),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(zp true [26,35] [32] 0 1 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨Z1255,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨(R (R Z2176 u46 46) u58 58),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,⟨(R Z3099 u128 128),(zp false [3,18,30] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1423,(zp true [14,19,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.2.2.2.2,(zp true [37,47,62] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3496,(zp false [5,18,20] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 4 (by decide)),(R (zp false [9,39,54] [] 0 0 (by decide)) u104 104),bk65.2.1.1.1.2.2⟩,⟨Z992,(zp true [11,14,35] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(zp true [19,37,41] [] 0 0 (by decide)),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z308,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z308⟩,⟨Z1151,(zp true [11,38,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1956,(zp true [22,26,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (zp false [33,53] [46] 0 1 (by decide)) u54 54),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z501,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z501⟩,⟨Z1309,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1309,Z1309⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3258 u128 128),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z775,(zp true [7,19,31] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u30 Z1471 30),(zp true [14,22,26] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3550,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 2 (by decide)),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,22,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1576,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk49.1.1.1.2.1,(zp false [5,33] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z187,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z187⟩,⟨Z1025,(zp true [11,21,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1781,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),Z1781,Z1781⟩,⟨(R u120 Z2673 120),(R (zp false [18,53] [46] 0 1 (by decide)) u54 54),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z349,(zp true [21,35] [32] 0 1 (by decide)),(R (R (zp false [18,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z349⟩,⟨Z1185,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z2006,(zp true [22,41,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2994 u126 126),(zp false [3,6,24] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z559,(zp true [37,59] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1362,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3372,(zp false [5,6,17] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 0 (by decide)),(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),bk1.1.2.1.2.1.2⟩,⟨Z927,(zp true [7,31,47] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1592,(zp true [19,22,35] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,39] [40] 0 0 (by decide)) u104 104),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.2.1.2.1.1⟩,⟨(R Z1089 u93 93),(zp true [11,25,31] [] 0 0 (by decide)),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1853,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1853,Z1853⟩,⟨Z2770,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),(zp true [22,62] [32] 0 1 (by decide)),(R (R (zp false [20,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z375 u16 16)⟩,⟨Z1206,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2056,(zp true [25,31,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,11,41] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3454,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 1 (by decide)),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.1⟩,⟨Z971,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨(R Z1624 u93 93),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z277,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(zp false [17,18,20] [] 0 0 (by decide)),Z277⟩,⟨Z1127,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1127,Z1127⟩,⟨(R Z1889 u104 104),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2821 120),(R (R (zp false [27,39] [46] 0 1 (by decide)) u92 92) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),(R (R (zp false [23,30,53] [] 0 0 (by decide)) u54 54) u88 88),bk65.2.2.2.2.1.2⟩,⟨Z1279,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2196,(zp true [26,31,59] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1427,(zp true [14,21,22] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk109.1.2.2.1.2,(zp true [41,47,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3503,(zp false [5,20,24] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,14] [32] 0 1 (by decide)),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z159⟩,⟨Z996,(zp true [11,19,22] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,38,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2628,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z323,(zp true [14,59] [16] 1 0 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z323⟩,⟨Z1155,(zp true [11,59,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R (R Z1969 u46 46) u54 54),(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,⟨Z2893,(zp false [51,54] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u104 104),(R Z508 u78 78)⟩,⟨Z1315,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3263,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z810,(zp true [7,19,47] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u30 Z1525 30),(zp true [14,22,59] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3575,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),(R (zp false [6,20,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,25,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1580,(zp true [14,31,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u54 54),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z191⟩,⟨(R Z1038 u88 88),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,25,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z353⟩,⟨Z1189,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2021,(zp true [25,26,59] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2998 u126 126),(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1382,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,37,41] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3388,(zp false [5,6,51] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk1.1.2.2.1.1⟩,⟨Z932,(zp true [7,35,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1606,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (zp false [6,53] [46] 0 1 (by decide)) u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.2.1.1.1⟩,⟨(R Z1094 u93 93),(zp true [11,25,62] [] 0 0 (by decide)),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1862,(zp true [21,35,37] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2779,(R (R (zp false [23,53] [40] 1 0 (by decide)) u54 54) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z380,(zp true [25,41] [32] 0 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u54 54),Z380⟩,⟨Z1218,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z2064,(zp true [25,37,41] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u64 Z3057 64),(zp false [3,17,20] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1415,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,41,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3463,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u54 54),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 0 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z983,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨(R u64 (R u30 Z1629 30) 64),(zp true [19,31,47] [] 0 0 (by decide)),(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z292,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z292⟩,⟨(R (R Z1142 u88 88) u94 94),(zp true [11,31,38] [] 0 0 (by decide)),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2828,(R (R (zp false [27,57] [46] 0 1 (by decide)) u58 58) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z472,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,33,53] [] 0 0 (by decide)) u54 54) u88 88),Z472⟩,⟨Z1296,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1296,Z1296⟩,⟨Z2200,(zp true [26,47,62] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [3,20,51] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z752,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z752,Z752⟩,⟨Z1431,(zp true [14,21,35] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3521,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,(zp true [7,25] [16] 1 0 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z1000,(zp true [11,19,31] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1731,(zp true [19,59,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2659 120),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z334,(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z334⟩,⟨Z1159,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1986,(zp true [22,31,37] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [31,41] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u30 Z1324 30),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2225 43),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3270 64),(R (R (zp false [3,27,57] [] 0 0 (by decide)) u58 58) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z820,(zp true [7,21,26] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u62 (R u30 Z1529 30) 62),(zp true [14,25,59] [] 0 0 (by decide)),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,6] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3598,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 0 (by decide)),(R (R (zp false [6,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk65.1.1.2.1.1⟩,⟨Z906,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Z906,Z906⟩,⟨Z1584,(zp true [14,31,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk1.2.2.1.2.1.2⟩,⟨Z1057,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z1057,Z1057⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,26,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z359,(zp true [22,25] [32] 0 1 (by decide)),(R (R (zp false [18,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z359⟩,⟨Z1193,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨(R Z2044 u104 104),(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,11,19] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1398,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3399,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 5 (by decide)),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk65.1.2.1.2.2.1⟩,⟨Z941,(zp true [7,59,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1616,(zp true [19,26,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.2.1.1,(zp false [9,20] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z262,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z262⟩,⟨Z1098,(zp true [11,26,37] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1878,(zp true [21,35,59] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R Z2809 u56 56),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z400 u88 88),(zp true [25,62] [32] 0 1 (by decide)),(R (R (zp false [20,53,57] [] 0 0 (by decide)) u54 54) u58 58),(R Z400 u88 88)⟩,⟨(R Z1225 u56 56),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z3071 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1419,(zp true [14,19,26] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.2.1.1,(zp true [37,38,47] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3488,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 6 (by decide)),(R (R (zp false [9,27,57] [] 0 0 (by decide)) u58 58) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z988,(zp true [11,14,21] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u64 (R u30 Z1638 30) 64),(zp true [19,35,38] [] 0 0 (by decide)),(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R (zp false [17,20,53] [] 0 0 (by decide)) u54 54),(R Z297 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(zp true [11,31,62] [] 0 0 (by decide)),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1939,(zp true [22,25,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2839,(zp false [30,51] [46] 0 1 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z489,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z489⟩,⟨(R Z1305 u93 93),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2204,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2204,Z2204⟩,⟨(R Z3237 u61 61),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z767,(zp true [7,14,62] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1435,(zp true [14,21,47] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk109.1.2.1.1.2,(zp false [3,18] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3545,(R (zp false [5,20,57] [] 0 0 (by decide)) u58 58),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z176,(zp true [7,31] [32] 0 1 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z176⟩,⟨Z1004,(zp true [11,19,41] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1768,(zp true [21,22,35] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2663,(zp false [18,20] [46] 0 1 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z341,(zp true [21,22] [16] 1 0 (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z341⟩,⟨Z1163,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨(R Z1990 u104 104),(zp true [22,31,59] [] 0 0 (by decide)),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2975,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,62] [16] 1 0 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),bk107.1.1.1.1.1⟩,⟨Z1353,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1353,Z1353⟩,⟨bk107.2.1.1.1.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z824 u78 78),(zp true [7,21,37] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u62 (R u30 Z1537 30) 62),(zp true [14,26,47] [] 0 0 (by decide)),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3653,(R (R (zp false [5,39,53] [] 0 0 (by decide)) u54 54) u104 104),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 3 (by decide)),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R Z829 u78 78),(zp true [7,22,25] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1573,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z184,(zp true [11,14] [32] 0 1 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z184⟩,⟨Z1009,(zp true [11,21,26] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1778,(zp true [21,22,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2669,(zp false [18,33] [46] 0 1 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z346,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z346⟩,⟨Z1169,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1169,Z1169⟩,⟨(R Z1995 u104 104),(zp true [22,37,62] [] 0 0 (by decide)),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2988,(zp false [3,6,18] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(zp true [31,35,37] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3339,(R (R (zp false [3,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z923,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z923,Z923⟩,⟨Z1589,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1589,Z1589⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z1068,(zp true [11,22,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1847,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1847,Z1847⟩,⟨Z2731,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z369,(zp true [22,41] [32] 0 1 (by decide)),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z369⟩,⟨(R Z1198 u88 88),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,(zp true [25,31,35] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk107.2.2.2.1.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,11,35] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1407 u92 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp true [31,41,59] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3439,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 9 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z967,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨(R Z1621 u93 93),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,53] [46] 0 1 (by decide)) u54 54),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z271,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u54 54),Z271⟩,⟨Z1107,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1107,Z1107⟩,⟨(R Z1886 u104 104),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2818 120),(zp false [24,54] [46] 0 1 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,37] [32] 0 1 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.2.2.1.2⟩,⟨Z1275,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨(R Z2177 u46 46),(zp true [26,31,38] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z724,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1424,(zp true [14,19,47] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk109.1.2.2.2.2.1,(zp true [37,59,62] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3498,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,(zb 62 5 (by decide)),(R (R (zp false [9,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z139⟩,⟨Z993,(zp true [11,14,37] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp true [19,37,47] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u58 58),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zp true [14,41] [32] 0 1 (by decide)),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u54 54) u88 88),Z309⟩,⟨Z1152,(zp true [11,41,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R (R Z1964 u46 46) u54 54),(zp true [22,26,62] [] 0 0 (by decide)),(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (zp false [33,57] [46] 0 1 (by decide)) u58 58),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z505,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R (R (zp false [27,30,39] [] 0 0 (by decide)) u92 92) u104 104),Z505⟩,⟨Z1310,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨bk43.2.1.1.1.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3260 u128 128),(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,(zp true [7,19,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u30 Z1520 30),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk109.2.1.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3553,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 3 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,22,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1577,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1577,Z1577⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z188,(zp true [11,22] [32] 0 1 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u54 54),Z188⟩,⟨Z1031,(zp true [11,21,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1782,(zp true [21,25,35] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2674,(zp false [18,54] [46] 0 1 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z350,(zp true [21,38] [32] 0 1 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z350⟩,⟨Z1186,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2017,(zp true [22,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2995 u126 126),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z565,(zp true [37,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1365,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,35,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3373,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 1 (by decide)),(R (zp false [6,39,51] [] 0 0 (by decide)) u104 104),bk1.1.2.1.1.2.2⟩,⟨Z929,(zp true [7,31,59] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1603,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1603,Z1603⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),bk65.2.2.1.2.2.1⟩,⟨(R Z1090 u93 93),(zp true [11,25,35] [] 0 0 (by decide)),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1856,(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),Z1856,Z1856⟩,⟨(R u120 Z2772 120),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z376,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [20,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z376⟩,⟨Z1207,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2058,(zp true [25,31,62] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u54 54),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,11,59] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1411 u92 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp true [31,59,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3458,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,(zb 59 2 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z979,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1625,(zp true [19,31,35] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z283,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z283⟩,⟨Z1128,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1128,Z1128⟩,⟨Z1890,(zp true [21,47,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2822 120),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z455,(zp true [26,59] [16] 1 0 (by decide)),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u58 58) u88 88),Z455⟩,⟨Z1283,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z2197,(zp true [26,31,62] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,(zp true [14,21,25] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk109.2.1.1.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3506,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z997,(zp true [11,19,25] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2648,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2648,Z2648⟩⟩,⟨⟨Z329,(zp true [19,22] [32] 0 1 (by decide)),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),Z329⟩,⟨Z1156,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1975,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1975,Z1975⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [51,57] [46] 0 1 (by decide)) u58 58),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R (R (zp false [27,51,57] [] 0 0 (by decide)) u58 58) u92 92),(R Z510 u78 78)⟩,⟨(R u30 Z1318 30),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨bk43.1.2.2.1.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z811,(zp true [7,19,62] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u62 (R u30 Z1526 30) 62),(zp true [14,22,62] [] 0 0 (by decide)),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,53] [46] 0 1 (by decide)) u54 54),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3578,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),(zp false [6,20,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,25,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1581,(zp true [14,31,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.1.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z192,(zp true [11,31] [32] 0 1 (by decide)),(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),Z192⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z354,(zp true [21,59] [16] 1 0 (by decide)),(R (R (zp false [18,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z354⟩,⟨Z1190,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2022,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z2022,Z2022⟩,⟨Z2999,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),(zp true [47,62] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1383,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,37,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3392,(R (zp false [5,6,53] [] 0 0 (by decide)) u54 54),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 5 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨Z933,(zp true [7,37,47] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1607,(zp true [19,26,31] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2522,(zp false [6,54] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z244,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u58 58) u92 92),Z244⟩,⟨Z1095,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1095,Z1095⟩,⟨Z1863,(zp true [21,35,38] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2785 u126 126),(R (R (zp false [23,53] [46] 0 1 (by decide)) u54 54) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z381,(zp true [25,47] [16] 1 0 (by decide)),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),Z381⟩,⟨Z1222,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨Z2067,(zp true [25,38,59] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u64 Z3059 64),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1416,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨bk107.2.1.1.2.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3464,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u58 58),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 1 (by decide)),(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),bk65.2.1.2.1.2.2⟩,⟨Z984,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1630,(zp true [19,31,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,21] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨bk109.1.1.2.1.2,(zp true [22,25,31] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2830,(zp false [30,33] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z475,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u88 88) u104 104),Z475⟩,⟨(R Z1301 u93 93),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2201,(zp true [26,59,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3211,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z753,(zp true [7,14,31] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1432,(zp true [14,21,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(zp false [3,9] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3524,(zp false [5,20,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,(zp true [7,26] [32] 0 1 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u54 54),Z172⟩,⟨Z1001,(zp true [11,19,35] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1742,(zp true [21,22,25] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u120 Z2660 120),(zp false [17,51] [46] 0 1 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z335,(zp true [19,31] [32] 0 1 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z335⟩,⟨Z1160,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1987,(zp true [22,31,38] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [30,33,57] [] 0 0 (by decide)) u58 58),bk43.1.1.1.1.2.2⟩,⟨Z1341,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z1341,Z1341⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [3,30,33] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z821,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Z821,Z821⟩,⟨(R u62 (R u30 Z1532 30) 62),(zp true [14,25,62] [] 0 0 (by decide)),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,9] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3613,(R (zp false [5,30,57] [] 0 0 (by decide)) u58 58),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 2 (by decide)),(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨Z908,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z908,Z908⟩,⟨Z1585,(zp true [14,37,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),(R (R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u58 58) u88 88),bk1.2.2.1.1.2.2⟩,⟨Z1063,(zp true [11,22,31] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1833,(zp true [21,26,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,53] [46] 0 1 (by decide)) u54 54),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z360,(zp true [22,26] [32] 0 1 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z360⟩,⟨Z1194,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨(R Z2046 u104 104),(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z592,(zp true [7,11,21] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1399,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,38,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3432,(zp false [5,9,33] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 0 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z957,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1617,(zp true [19,26,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z263,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),Z263⟩,⟨(R u30 Z1100 30),(zp true [11,26,59] [] 0 0 (by decide)),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1879,(zp true [21,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2810 u56 56),(zp false [24,30] [46] 0 1 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1226 u56 56),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3076 u58 58),(zp false [3,18,20] [] 0 0 (by decide)),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z676,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z676,Z676⟩,⟨Z1420,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3489,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 1 (by decide)),(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),bk65.2.1.1.2.1.2⟩,⟨Z989,(zp true [11,14,22] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u64 (R u30 Z1640 30) 64),(zp true [19,35,41] [] 0 0 (by decide)),(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z298 u78 78)⟩,⟨Z1148,(zp true [11,35,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1943,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R (zp false [30,53] [46] 0 1 (by decide)) u54 54),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z495,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z495⟩,⟨(R Z1306 u93 93),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2205,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2205,Z2205⟩,⟨Z3250,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z3250,Z3250⟩⟩,⟨⟨Z772,(zp true [7,19,22] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1439,(zp true [14,21,59] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk109.2.1.2.1.1,(zp false [3,20] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3546,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z177,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),Z177⟩,⟨Z1005,(zp true [11,19,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1770,(zp true [21,22,37] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R u120 Z2665 120),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z342,(zp true [21,22] [32] 0 1 (by decide)),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z342⟩,⟨Z1164,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R Z1991 u104 104),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2976,(zp false [3,5,30] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,62] [32] 0 1 (by decide)),(R (R (zp false [33,39,57] [] 0 0 (by decide)) u58 58) u104 104),bk107.1.1.1.1.2.1⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z825 u78 78),(zp true [7,21,38] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u62 (R u30 Z1538 30) 62),(zp true [14,26,59] [] 0 0 (by decide)),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨Z2474,(zp false [5,18] [46] 0 1 (by decide)),Z2474,Z2474⟩,⟨Z3654,(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 0 (by decide)),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,22,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1574,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1574,Z1574⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [5,30] [40] 1 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z185,(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z185⟩,⟨Z1018,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z1018,Z1018⟩,⟨Z1779,(zp true [21,22,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u120 Z2671 120),(R (zp false [18,39] [46] 0 1 (by decide)) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z347,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u54 54) u88 88),Z347⟩,⟨Z1173,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z1996,(zp true [22,38,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2992,(zp false [3,6,20] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1360,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3353,(zp false [5,6,9] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 2 (by decide)),(R (R (zp false [6,27,57] [] 0 0 (by decide)) u58 58) u92 92),(R u65 Z34 65)⟩,⟨Z924,(zp true [7,31,35] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1590,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1590,Z1590⟩,⟨bk113.1.2.1.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u54 54),bk65.2.2.1.1.2.1⟩,⟨Z1071,(zp true [11,25,26] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1849,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨(R u120 Z2763 120),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z372,(zp true [22,47] [32] 0 1 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z372⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2053,(zp true [25,31,37] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z613,(zp true [7,11,37] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R Z1408 u92 92),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3451,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 2 (by decide)),(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),bk65.1.2.2.1.2.2⟩,⟨Z968,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨(R Z1622 u93 93),(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z273,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z273⟩,⟨(R u30 Z1109 30),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1887,(zp true [21,41,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2819 120),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,41] [32] 0 1 (by decide)),(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u58 58) u88 88) u92 92),bk65.2.2.2.2.2.1⟩,⟨Z1276,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨(R (R Z2178 u46 46) u58 58),(zp true [26,31,41] [] 0 0 (by decide)),(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(zp true [14,19,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk109.1.2.2.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3500,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z141⟩,⟨Z994,(zp true [11,14,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [19,37,62] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z310,(zp true [14,47] [16] 1 0 (by decide)),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z310⟩,⟨Z1153,(zp true [11,41,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R Z1965 u46 46),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(R (R (zp false [27,30,57] [] 0 0 (by decide)) u58 58) u92 92),(R Z506 u78 78)⟩,⟨(R u30 Z1312 30),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3261 u128 128),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z808,(zp true [7,19,38] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u30 Z1522 30),(zp true [14,22,31] [] 0 0 (by decide)),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2382,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z2382,Z2382⟩,⟨Z3557,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 5 (by decide)),(zp false [6,18,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1578,(zp true [14,31,35] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [11,25] [32] 0 1 (by decide)),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z189⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1784,(zp true [21,25,38] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2678,(R (zp false [18,57] [46] 0 1 (by decide)) u58 58),Z2678,Z2678⟩⟩,⟨⟨Z351,(zp true [21,41] [32] 0 1 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z351⟩,⟨Z1187,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2018,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),Z2018,Z2018⟩,⟨Z2996,(zp false [3,6,30] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z579,(zp true [41,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1371,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(zp true [31,35,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(zp false [5,6,30] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 2 (by decide)),(R (zp false [6,51,53] [] 0 0 (by decide)) u54 54),bk1.1.2.2.1.2.1⟩,⟨Z930,(zp true [7,31,62] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1604,(zp true [19,25,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,51] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.2.1.2.2.2⟩,⟨Z1091,(zp true [11,25,47] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1858,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1858,Z1858⟩,⟨(R u120 Z2773 120),(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z378 u16 16)⟩,⟨Z1209,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z2060,(zp true [25,35,38] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z3047,(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u58 58),Z3047,Z3047⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,11,62] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1412,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3460,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 8 (by decide)),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z980,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨(R u30 Z1626 30),(zp true [19,31,37] [] 0 0 (by decide)),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2575,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z285,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z285⟩,⟨Z1131,(zp true [11,31,35] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨bk45.1.1.2.2.1,(zp true [21,59,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2823 120),(R (R (zp false [27,53] [46] 0 1 (by decide)) u54 54) u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z459,(zp true [26,62] [32] 0 1 (by decide)),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104),Z459⟩,⟨Z1284,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2198,(zp true [26,37,41] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨bk109.2.2.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(zp true [7,14,19] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1429,(zp true [14,21,26] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk109.2.1.1.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3517,(zp false [5,20,30] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,(zp true [7,21] [32] 0 1 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z161⟩,⟨Z998,(zp true [11,19,26] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2650 u56 56),(zp false [17,30] [46] 0 1 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),Z330⟩,⟨Z1157,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z1976,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1976,Z1976⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [53,54] [46] 0 1 (by decide)) u54 54),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z511 u78 78),(zp true [31,35] [32] 0 1 (by decide)),(R (R (R (zp false [27,53,57] [] 0 0 (by decide)) u54 54) u58 58) u92 92),(R Z511 u78 78)⟩,⟨(R u30 Z1319 30),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R (zp false [3,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z812,(zp true [7,21,22] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u30 Z1527 30),(zp true [14,25,26] [] 0 0 (by decide)),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3581,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z904,(zp true [7,26,31] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1582,(zp true [14,31,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,57] [46] 0 1 (by decide)) u58 58),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z193,(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z193⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,22,25] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,26,35] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,33] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z356,(zp true [21,59] [32] 0 1 (by decide)),(R (R (zp false [18,27,57] [] 0 0 (by decide)) u58 58) u92 92),Z356⟩,⟨Z1191,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2041,(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),Z2041,Z2041⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z589,(zp true [59,62] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1385,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,37,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3394,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 1 (by decide)),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z934,(zp true [7,37,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1608,(zp true [19,26,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z247,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),Z247⟩,⟨Z1096,(zp true [11,26,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1867,(zp true [21,35,41] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2787,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z384,(zp true [25,59] [16] 1 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z384⟩,⟨(R Z1223 u56 56),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [25,59,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3061,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z3061,Z3061⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1417,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk107.2.1.1.2.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3465,(zp false [5,17,20] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 7 (by decide)),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z985,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨(R u64 Z1634 64),(zp true [19,31,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨bk109.1.1.2.2.2.2,(zp true [22,25,35] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2831,(R (zp false [30,39] [40] 0 0 (by decide)) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z478,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R (R (R (zp false [23,39,53] [] 0 0 (by decide)) u54 54) u88 88) u104 104),Z478⟩,⟨(R Z1302 u93 93),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2202,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2202,Z2202⟩,⟨(R u64 Z3216 64),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z755,(zp true [7,14,37] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1433,(zp true [14,21,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3525,(R (zp false [5,20,53] [] 0 0 (by decide)) u54 54),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u58 58),Z173⟩,⟨Z1002,(zp true [11,19,37] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1754,(zp true [21,22,26] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R (zp false [17,53] [46] 0 1 (by decide)) u54 54),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z336,(zp true [19,35] [32] 0 1 (by decide)),(R (R (zp false [17,27,57] [] 0 0 (by decide)) u58 58) u92 92),Z336⟩,⟨Z1161,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z1161,Z1161⟩,⟨Z1988,(zp true [22,31,41] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),bk43.1.1.1.2.2.1⟩,⟨Z1342,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1342,Z1342⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z822,(zp true [7,21,31] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u62 (R u30 Z1534 30) 62),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3620,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 3 (by decide)),(R (R (zp false [6,23,53] [] 0 0 (by decide)) u54 54) u88 88),bk65.1.1.2.2.1.1⟩,⟨Z920,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z920,Z920⟩,⟨Z1586,(zp true [14,38,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1064,(zp true [11,22,35] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1837,(zp true [21,26,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z363,(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z363⟩,⟨(R Z1195 u88 88),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2047 u104 104),(R (zp true [25,28,47] [] 0 0 (by decide)) u93 93),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z596,(zp true [7,11,22] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1400,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,38,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3433,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 54 1 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.1⟩,⟨Z958,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1618,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u54 54) u104 104),Z267⟩,⟨Z1101,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1101,Z1101⟩,⟨Z1883,(zp true [21,37,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2815 120),(zp false [24,33] [46] 0 1 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1227 u56 56),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3080,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u30 Z677 30),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1421,(zp true [14,19,35] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.1.2.1.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3491,(R (zp false [5,17,53] [] 0 0 (by decide)) u54 54),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 2 (by decide)),(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.2.1⟩,⟨Z990,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z990,Z990⟩,⟨(R u64 Z1643 64),(zp true [19,35,47] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R Z299 u78 78)⟩,⟨Z1149,(zp true [11,35,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1947,(zp true [22,26,31] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(zp false [30,54] [46] 0 1 (by decide)),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z499,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),(R (R (zp false [24,27,57] [] 0 0 (by decide)) u58 58) u92 92),Z499⟩,⟨Z1307,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2206,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),Z2206,Z2206⟩,⟨Z3252,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u54 54) u88 88),Z3252,Z3252⟩⟩,⟨⟨Z773,(zp true [7,19,26] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u30 Z1467 30),(zp true [14,21,62] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2328 109),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3547,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z178,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z1006,(zp true [11,19,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1771,(zp true [21,22,38] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u120 Z2666 120),(zp false [18,24] [46] 0 1 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z343,(zp true [21,25] [16] 1 0 (by decide)),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z343⟩,⟨Z1166,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨(R Z1992 u104 104),(zp true [22,35,59] [] 0 0 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2982,(zp false [3,5,33] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3318,(R (R (zp false [3,39,53] [] 0 0 (by decide)) u54 54) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z826 u78 78),(zp true [7,21,47] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u62 (R u30 Z1539 30) 62),(zp true [14,26,62] [] 0 0 (by decide)),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R (R Z2482 u104 104) u128 128),(zp false [5,20] [46] 0 1 (by decide)),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3656,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
