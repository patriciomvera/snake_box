import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203659) (lf 8315629286219818) (lf 3589)) (node (lf 5513169417) (lf 13770115551286) (lf 5513169417) (lf 5513169417)) (node (lf 17343126792364) (lf 6767377853209630) (lf 17343126792364) (lf 17343126792364)) (node (lf 120483) (lf 7473268886903872) (lf 120483) (lf 120483))) (node (node (lf 27022144137) (lf 210235) (lf 27022144137) (lf 27022144137)) (node (lf 45438605) (lf 7258858749180952) (lf 45438605) (lf 45438605)) (node (lf 67470001) (lf 8737704047041576) (lf 67470001) (lf 67470001)) (node (lf 65920747) (lf 6697143594672136) (lf 65920747) (lf 65920747))) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (node (lf 33329) (lf 8950045084254232) (lf 33329) (lf 33329)) (node (lf 31730013380) (lf 8739903607184428) (lf 31730013380) (lf 31730013380)) (node (lf 16271059509) (lf 8385581687526412) (lf 16271059509) (lf 16271059509))) (node (node (lf 21381065870) (lf 26221245468) (lf 21381065870) (lf 21381065870)) (node (lf 5588619149531696150) (lf 14180391872540) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126615) (lf 7261198969503796) (lf 126615) (lf 126615)) (node (lf 66451131) (lf 16787446984724) (lf 66451131) (lf 66451131)))) (node (node (node (lf 99975) (lf 217369) (lf 14317294481456) (lf 99975)) (node (lf 14105727497) (lf 14182435036224) (lf 14105727497) (lf 14105727497)) (node (lf 8471211551) (lf 7049402587835422) (lf 8471211551) (lf 8471211551)) (node (lf 61196997) (lf 8954175500646478) (lf 61196997) (lf 61196997))) (node (node (lf 44899979) (lf 202053) (lf 44899979) (lf 44899979)) (node (lf 8468586023) (lf 6345027140737048) (lf 8468586023) (lf 8468586023)) (node (lf 60140229) (lf 7471891276133416) (lf 60140229) (lf 60140229)) (node (lf 62245549) (lf 7331424369671176) (lf 62245549) (lf 62245549))) (node (node (lf 7471476828873860) (lf 211325) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5516420680164066322) (lf 11566088993820) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383207117966) (lf 6767929756511278) (lf 16383207117966) (lf 16383207117966)) (node (lf 8883537143507124) (lf 8316587332369420) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 20003) (lf 34142485532) (lf 20003) (lf 20003)) (node (lf 8739122713) (lf 14593515615260) (lf 8739122713) (lf 8739122713)) (node (lf 65385161) (lf 8954172010985524) (lf 65385161) (lf 65385161)) (node (lf 66451181) (lf 11704337454116) (lf 66451181) (lf 66451181)))) (node (node (node (lf 43324037) (lf 197927) (lf 8601365677923376) (lf 43324037)) (node (lf 7931189803) (lf 17345008171086) (lf 7931189803) (lf 7931189803)) (node (lf 25954184879) (lf 8738939655454750) (lf 25954184879) (lf 25954184879)) (node (lf 62770887) (lf 6202088480577544) (lf 62770887) (lf 62770887))) (node (node (lf 23529856651) (lf 221519) (lf 23529856651) (lf 23529856651)) (node (lf 25682075307) (lf 7471064494922776) (lf 25682075307) (lf 25682075307)) (node (lf 5912387942937561096) (lf 7259960945171500) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 17486886587566) (lf 6202226456402956) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6414433838244998) (lf 20418672664) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664330277) (lf 12804386476060) (lf 7664330277) (lf 7664330277)) (node (lf 108179) (lf 7472304398303278) (lf 108179) (lf 108179)) (node (lf 66973415) (lf 9019312975142926) (lf 66973415) (lf 66973415))) (node (node (lf 30781297317) (lf 12392097146920) (lf 30781297317) (lf 30781297317)) (node (lf 5624718865320142888) (lf 17070110579740) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 33609585818) (lf 8740317266225206) (lf 33609585818) (lf 33609585818)) (node (lf 34560925375) (lf 15964957601828) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 39657095) (lf 199987) (lf 17618526308408) (lf 39657095)) (node (lf 88621) (lf 12802238986264) (lf 88621) (lf 88621)) (node (lf 6768549873409182) (lf 8953894180286494) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 17073763371208) (lf 7329637663262728) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 25101) (lf 197987) (lf 25101) (lf 25101)) (node (lf 32128196263) (lf 7471614250740760) (lf 32128196263) (lf 32128196263)) (node (lf 104011) (lf 6768204365984812) (lf 104011) (lf 104011)) (node (lf 12956659544530992) (lf 6696319497816076) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 8141339) (lf 17343520503832) (lf 8141339) (lf 8141339)) (node (lf 32930883237) (lf 17065547159580) (lf 32930883237) (lf 32930883237)) (node (lf 45639) (lf 8953896327770158) (lf 45639) (lf 45639)) (node (lf 34559356649) (lf 6204151675507732) (lf 34559356649) (lf 34559356649))) (node (node (lf 5299825134215644166) (lf 12530341407790) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 65894067) (lf 8737290388000798) (lf 65894067) (lf 65894067)) (node (lf 54887) (lf 8950599403475002) (lf 54887) (lf 54887)) (node (lf 33880641) (lf 8315628749348902) (lf 33880641) (lf 33880641))))) (node (node (node (node (lf 5639) (lf 208131) (lf 15965762908202) (lf 5639)) (node (lf 14105727527) (lf 17343528368182) (lf 14105727527) (lf 14105727527)) (node (lf 33873291436) (lf 8948808938970142) (lf 33873291436) (lf 33873291436)) (node (lf 117349) (lf 8740318608402496) (lf 117349) (lf 117349))) (node (node (lf 13766483841670) (lf 220475) (lf 13766483841670) (lf 13766483841670)) (node (lf 46488205) (lf 8947708622027800) (lf 46488205) (lf 46488205)) (node (lf 101059) (lf 6556685278144552) (lf 101059) (lf 101059)) (node (lf 61707947) (lf 8315624722817032) (lf 61707947) (lf 61707947))) (node (node (lf 4974933053048890372) (lf 200053) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25950509737) (lf 8880226095370264) (lf 25950509737) (lf 25950509737)) (node (lf 31730010252) (lf 8883527314632748) (lf 31730010252) (lf 31730010252)) (node (lf 6705586425683814452) (lf 6908250365648908) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 13078081645710) (lf 26222821404) (lf 13078081645710) (lf 13078081645710)) (node (lf 33199842983) (lf 17478939338780) (lf 33199842983) (lf 33199842983)) (node (lf 31765077) (lf 8950048842350644) (lf 31765077) (lf 31765077)) (node (lf 65922747) (lf 9023162071175188) (lf 65922747) (lf 65922747)))) (node (node (node (lf 83603) (lf 218397) (lf 16791205081136) (lf 83603)) (node (lf 31317118629) (lf 17068653080640) (lf 31317118629) (lf 31317118629)) (node (lf 17062196767) (lf 8878989950086174) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 8954181137791096) (lf 62245541) (lf 62245541))) (node (node (lf 72205) (lf 211273) (lf 72205) (lf 72205)) (node (lf 8468059687) (lf 7048714587756568) (lf 8468059687) (lf 8468059687)) (node (lf 20746823) (lf 8738940997632040) (lf 20746823) (lf 20746823)) (node (lf 33349199) (lf 8387367857063944) (lf 33349199) (lf 33349199))) (node (node (lf 14430743) (lf 217469) (lf 14430743) (lf 14430743)) (node (lf 24609384083) (lf 12803044293660) (lf 24609384083) (lf 24609384083)) (node (lf 21274185) (lf 8738254608165934) (lf 21274185) (lf 21274185)) (node (lf 126583) (lf 6203738553337870) (lf 126583) (lf 126583))) (node (node (lf 85667) (lf 13425303909406) (lf 85667) (lf 85667)) (node (lf 16255315481) (lf 13769684058140) (lf 16255315481) (lf 16255315481)) (node (lf 63069) (lf 8949636793922614) (lf 63069) (lf 63069)) (node (lf 66448109) (lf 6274934884556836) (lf 66448109) (lf 66448109)))) (node (node (node (lf 51714693) (lf 208167) (lf 15966836650034) (lf 51714693)) (node (lf 14376785419) (lf 17345813477460) (lf 14376785419) (lf 14376785419)) (node (lf 34276212399) (lf 7472852006637598) (lf 34276212399) (lf 34276212399)) (node (lf 119401) (lf 8313150821636104) (lf 119401) (lf 119401))) (node (node (lf 27829026447) (lf 217429) (lf 27829026447) (lf 27829026447)) (node (lf 23802498703) (lf 6415945641256984) (lf 23802498703) (lf 23802498703)) (node (lf 27030030985) (lf 8948810818018348) (lf 27030030985) (lf 27030030985)) (node (lf 29153897) (lf 8172551308057612) (lf 29153897) (lf 29153897))) (node (node (lf 7656974857) (lf 12391423174680) (lf 7656974857) (lf 7656974857)) (node (lf 15717393957) (lf 14591099686940) (lf 15717393957) (lf 15717393957)) (node (lf 6128138514200037396) (lf 7261747920015406) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 127609) (lf 16374323245070) (lf 127609) (lf 127609))) (node (node (lf 30783396517) (lf 17065021599784) (lf 30783396517) (lf 30783396517)) (node (lf 95803) (lf 17345794844700) (lf 95803) (lf 95803)) (node (lf 48719) (lf 8953897401511990) (lf 48719) (lf 48719)) (node (lf 17626477223102) (lf 17614231334948) (lf 17626477223102) (lf 17626477223102)))) (node (node (node (lf 52252295) (lf 214325) (lf 17624968783928) (lf 52252295)) (node (lf 6051088909) (lf 14588952197144) (lf 6051088909) (lf 6051088909)) (node (lf 98881) (lf 6415398032922664) (lf 98881) (lf 98881)) (node (lf 17073762832552) (lf 6203875186985992) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 75283) (lf 207203) (lf 75283) (lf 75283)) (node (lf 8386960926004366) (lf 6768201681630232) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 120523) (lf 8949635451745324) (lf 120523) (lf 120523)) (node (lf 64875251) (lf 6274244468558860) (lf 64875251) (lf 64875251))) (node (node (lf 41760395) (lf 21223980060) (lf 41760395) (lf 41760395)) (node (lf 64318101) (lf 12530312829980) (lf 64318101) (lf 64318101)) (node (lf 36375) (lf 7049405540625460) (lf 36375) (lf 36375)) (node (lf 17625670871272) (lf 12114506833940) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 24606232199) (lf 17343526271022) (lf 24606232199) (lf 24606232199)) (node (lf 8809174868251802) (lf 6345027946043422) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6381115388755739682) (lf 8951011720338490) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 67501817) (lf 12254361707558) (lf 67501817) (lf 67501817))))) (node (node (node (node (lf 69253) (lf 198925) (lf 9023577340828714) (lf 69253)) (node (lf 7663276581) (lf 13426116558906) (lf 7663276581) (lf 7663276581)) (node (lf 8740697631) (lf 7049265148880926) (lf 8740697631) (lf 8740697631)) (node (lf 30726757) (lf 8953898743689280) (lf 30726757) (lf 30726757))) (node (node (lf 11278859) (lf 205119) (lf 11278859) (lf 11278859)) (node (lf 31855037069) (lf 6415121007530008) (lf 31855037069) (lf 31855037069)) (node (lf 11427678725) (lf 8878853853308968) (lf 11427678725) (lf 11427678725)) (node (lf 32823909) (lf 7330599735944200) (lf 32823909) (lf 32823909))) (node (node (lf 28635900563) (lf 213369) (lf 28635900563) (lf 28635900563)) (node (lf 25816291496) (lf 8880638412233752) (lf 25816291496) (lf 25816291496)) (node (lf 6020685853485732878) (lf 6556686083450926) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32947153589) (lf 8597100238495756) (lf 32947153589) (lf 32947153589))) (node (node (lf 15897) (lf 27700010012) (lf 15897) (lf 15897)) (node (lf 16929599868054) (lf 14180660309020) (lf 16929599868054) (lf 16929599868054)) (node (lf 31765017) (lf 8950598598168628) (lf 31765017) (lf 31765017)) (node (lf 17346914925) (lf 9023986704902164) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 5511685) (lf 218399) (lf 8386960908909616) (lf 5511685)) (node (lf 31319216805) (lf 17480969944128) (lf 31319216805) (lf 31319216805)) (node (lf 17062190623) (lf 7260783699850270) (lf 17062190623) (lf 17062190623)) (node (lf 118375) (lf 14523475451942) (lf 118375) (lf 118375))) (node (node (lf 45423237) (lf 218441) (lf 45423237) (lf 45423237)) (node (lf 14914706987) (lf 8878301950007320) (lf 14914706987) (lf 14914706987)) (node (lf 52792967) (lf 8883526777761832) (lf 52792967) (lf 52792967)) (node (lf 17074802255) (lf 8388192490790920) (lf 17074802255) (lf 17074802255))) (node (node (lf 41759383) (lf 211867) (lf 41759383) (lf 41759383)) (node (lf 25146779283) (lf 14589757504540) (lf 25146779283) (lf 25146779283)) (node (lf 107215) (lf 7049679613228078) (lf 107215) (lf 107215)) (node (lf 31780407) (lf 8385307078052878) (lf 31780407) (lf 31780407))) (node (node (lf 13569905189) (lf 14594742986782) (lf 13569905189) (lf 13569905189)) (node (lf 7664325145) (lf 17343110479900) (lf 7664325145) (lf 7664325145)) (node (lf 38427) (lf 8738942876680246) (lf 38427) (lf 38427)) (node (lf 6886012574028586078) (lf 8315628480913444) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 6907426824589445) (lf 204075) (lf 8316592432643122) (lf 6907426824589445)) (node (lf 5372024290913567754) (lf 17488084270200) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275686071) (lf 7473264323501086) (lf 34275686071) (lf 34275686071)) (node (lf 31773257) (lf 5850794512885768) (lf 31773257) (lf 31773257))) (node (node (lf 14179607584394) (lf 214359) (lf 14179607584394) (lf 14179607584394)) (node (lf 32124526223) (lf 7260370577680408) (lf 32124526223) (lf 32124526223)) (node (lf 31329718981) (lf 7049267027929132) (lf 31329718981) (lf 31329718981)) (node (lf 29151793) (lf 8313701114325004) (lf 29151793) (lf 29151793))) (node (node (lf 29165431433) (lf 13214557423128) (lf 29165431433) (lf 29165431433)) (node (lf 15718443541) (lf 11980286482460) (lf 15718443541) (lf 15718443541)) (node (lf 32939281045) (lf 8950597792862254) (lf 32939281045) (lf 32939281045)) (node (lf 6777925770117435480) (lf 9023985899595790) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 8033879178167428) (lf 13426112888876) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11056284544029722) (lf 17488603052060) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 67219664) (lf 7472306008916026) (lf 67219664) (lf 67219664)) (node (lf 17347443321) (lf 9020278000614436) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 10760713) (lf 213303) (lf 9023168513626180) (lf 10760713)) (node (lf 14642600485) (lf 5921852599843864) (lf 14642600485) (lf 14642600485)) (node (lf 17071665) (lf 7470929203451944) (lf 17071665) (lf 17071665)) (node (lf 28628523) (lf 7329775102217224) (lf 28628523) (lf 28628523))) (node (node (lf 47000211) (lf 199021) (lf 47000211) (lf 47000211)) (node (lf 12869165) (lf 8738526533284888) (lf 12869165) (lf 12869165)) (node (lf 54892173) (lf 8738941534502956) (lf 54892173) (lf 54892173)) (node (lf 8813030826419378) (lf 8314938064915468) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12803069781130) (lf 24201947164) (lf 12803069781130) (lf 12803069781130)) (node (lf 8470687283) (lf 14591904996380) (lf 8470687283) (lf 8470687283)) (node (lf 111303) (lf 8878992902876212) (lf 111303) (lf 111303)) (node (lf 17625670340824) (lf 8597101312237588) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 6415535501558918) (lf 13218315528227) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 49113773) (lf 7048715393062942) (lf 49113773) (lf 49113773)) (node (lf 117443) (lf 8883529193680954) (lf 117443) (lf 117443)) (node (lf 67500737) (lf 16789862903846) (lf 67500737) (lf 67500737))))) (node (node (node (node (lf 99973) (lf 198933) (lf 8386136275182640) (lf 99973)) (node (lf 14107824677) (lf 17343529416762) (lf 14107824677) (lf 14107824677)) (node (lf 17062723127) (lf 8878852511131678) (lf 17062723127) (lf 17062723127)) (node (lf 30722597) (lf 8881057171548232) (lf 30722597) (lf 30722597))) (node (node (lf 40704651) (lf 220481) (lf 40704651) (lf 40704651)) (node (lf 6589011495) (lf 8737289582694424) (lf 6589011495) (lf 6589011495)) (node (lf 55939781) (lf 8738253802859560) (lf 55939781) (lf 55939781)) (node (lf 34019333805) (lf 15961199505416) (lf 34019333805) (lf 34019333805))) (node (node (lf 28635900549) (lf 219513) (lf 28635900549) (lf 28635900549)) (node (lf 7932765715) (lf 8951419473799192) (lf 7932765715) (lf 7932765715)) (node (lf 27836386959) (lf 8738117169211438) (lf 27836386959) (lf 27836386959)) (node (lf 34021419701) (lf 8386131443344396) (lf 34021419701) (lf 34021419701))) (node (node (lf 17054233) (lf 33337176092) (lf 17054233) (lf 17054233)) (node (lf 7664855593) (lf 17479207775260) (lf 7664855593) (lf 7664855593)) (node (lf 56994457) (lf 8951010915032116) (lf 56994457) (lf 56994457)) (node (lf 13378874296031324) (lf 8314941286140964) (lf 13378874296031324) (lf 13378874296031324)))) (node (node (node (lf 18098693) (lf 202021) (lf 9023165829271600) (lf 18098693)) (node (lf 15965644998792) (lf 17481641819208) (lf 15965644998792) (lf 15965644998792)) (node (lf 25954186935) (lf 8949633572697118) (lf 25954186935) (lf 25954186935)) (node (lf 62771943) (lf 17624163474515) (lf 62771943) (lf 62771943))) (node (node (lf 20717063) (lf 213327) (lf 20717063) (lf 20717063)) (node (lf 14910508559) (lf 6556270813797400) (lf 14910508559) (lf 14910508559)) (node (lf 14114132549) (lf 6415536008748076) (lf 14114132549) (lf 14114132549)) (node (lf 34288291535) (lf 9023160460562440) (lf 34288291535) (lf 34288291535))) (node (node (lf 48049811) (lf 219519) (lf 48049811) (lf 48049811)) (node (lf 8527149196461202) (lf 11842310131740) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 58963) (lf 8879266975478830) (lf 58963) (lf 58963)) (node (lf 65400551) (lf 6697144399978510) (lf 65400551) (lf 65400551))) (node (node (lf 5263726380768838660) (lf 17475986556446) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16257413673) (lf 17069305270300) (lf 16257413673) (lf 16257413673)) (node (lf 108187) (lf 8880230121902134) (lf 108187) (lf 108187)) (node (lf 6885977045520137278) (lf 8315765919867940) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 37556871) (lf 216365) (lf 8390122273298482) (lf 37556871)) (node (lf 8245948290520738) (lf 11840162641944) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25683648159) (lf 8740314044999710) (lf 25683648159) (lf 25683648159)) (node (lf 6489412817325690920) (lf 8172963088050184) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7689) (lf 212315) (lf 7689) (lf 7689)) (node (lf 25681548943) (lf 8949220450527256) (lf 25681548943) (lf 25681548943)) (node (lf 8177095005538440) (lf 6556823253969964) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33872433) (lf 5992632050796556) (lf 33872433) (lf 33872433))) (node (node (lf 14863981684872) (lf 14182424550424) (lf 14863981684872) (lf 14863981684872)) (node (lf 10844765592766484) (lf 13217241782300) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 8599858840176788) (lf 8740316192483374) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770114281528) (lf 8596276678510612) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7394316839) (lf 17065558470700) (lf 7394316839) (lf 7394316839)) (node (lf 50165403) (lf 6415121812836382) (lf 50165403) (lf 50165403)) (node (lf 52837) (lf 7261749530628154) (lf 52837) (lf 52837)) (node (lf 17347441217) (lf 6274935152992294) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 22722974343) (lf 201017) (lf 22722974343) (lf 22722974343)) (node (lf 10562739784402956) (lf 6414433812757528) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 11267803901882416) (lf 6345166727175208) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 62773995) (lf 6907837511914504) (lf 62773995) (lf 62773995))) (node (node (lf 76309) (lf 211313) (lf 76309) (lf 76309)) (node (lf 17064493) (lf 7261195211407384) (lf 17064493) (lf 17064493)) (node (lf 62235333) (lf 8739491290320940) (lf 62235333) (lf 62235333)) (node (lf 16807945813) (lf 6274519346467852) (lf 16807945813) (lf 16807945813))) (node (node (lf 16530959) (lf 24445217820) (lf 16530959) (lf 16530959)) (node (lf 8470160935) (lf 12531118139420) (lf 8470160935) (lf 8470160935)) (node (lf 126675) (lf 7260786652640308) (lf 126675) (lf 126675)) (node (lf 33355323) (lf 9019451219403796) (lf 33355323) (lf 33355323))) (node (node (lf 8104935922943110) (lf 14592731031604) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 66421429) (lf 8948671500015646) (lf 66421429) (lf 66421429)) (node (lf 118467) (lf 7472856570040384) (lf 118467) (lf 118467)) (node (lf 199555) (lf 9023576803957798) (lf 199555) (lf 199555)))))) (node (node (node (node (node (lf 5637) (lf 205711) (lf 12254898578474) (lf 5637)) (node (lf 14103629349) (lf 14182432414774) (lf 14103629349) (lf 14103629349)) (node (lf 33873294516) (lf 7048852832017438) (lf 33873294516) (lf 33873294516)) (node (lf 124611) (lf 8739906291539008) (lf 124611) (lf 124611))) (node (node (lf 11565309168772) (lf 212283) (lf 11565309168772) (lf 11565309168772)) (node (lf 62216875) (lf 7469964983286808) (lf 62216875) (lf 62216875)) (node (lf 34410429616) (lf 8878441536445480) (lf 34410429616) (lf 34410429616)) (node (lf 62772939) (lf 6908249828777992) (lf 62772939) (lf 62772939))) (node (node (lf 11416119813) (lf 219505) (lf 11416119813) (lf 11416119813)) (node (lf 23802501801) (lf 7261744967225368) (lf 23802501801) (lf 23802501801)) (node (lf 27970341004) (lf 8880641096588332) (lf 27970341004) (lf 27970341004)) (node (lf 16807938645) (lf 6274931663331340) (lf 16807938645) (lf 16807938645))) (node (node (lf 25543128214) (lf 25786598940) (lf 25543128214) (lf 25543128214)) (node (lf 25683650215) (lf 14592710305820) (lf 25683650215) (lf 25683650215)) (node (lf 16934037458070) (lf 7472305203609652) (lf 16934037458070) (lf 16934037458070)) (node (lf 66975475) (lf 17612083851284) (lf 66975475) (lf 66975475)))) (node (node (node (lf 75403) (lf 218393) (lf 15966568214576) (lf 75403)) (node (lf 14107824649) (lf 14594341644352) (lf 14107824649) (lf 14107824649)) (node (lf 17062196791) (lf 7260508821941278) (lf 17062196791) (lf 17062196791)) (node (lf 61196965) (lf 8883532683341908) (lf 61196965) (lf 61196965))) (node (node (lf 53288587) (lf 204101) (lf 53288587) (lf 53288587)) (node (lf 6589009423) (lf 6415395885439000) (lf 6589009423) (lf 6589009423)) (node (lf 55937669) (lf 8879266170172456) (lf 55937669) (lf 55937669)) (node (lf 66443949) (lf 8316586795498504) (lf 66443949) (lf 66443949))) (node (node (lf 14592727393412) (lf 212349) (lf 14592727393412) (lf 14592727393412)) (node (lf 5516420955041973266) (lf 11840967949340) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 16383071587470) (lf 7049404735319086) (lf 16383071587470) (lf 16383071587470)) (node (lf 8742593090398388) (lf 8386956077071372) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 22051) (lf 12391424747550) (lf 22051) (lf 22051)) (node (lf 16257413687) (lf 17067426214940) (lf 16257413687) (lf 16257413687)) (node (lf 56988313) (lf 6768205708162102) (lf 56988313) (lf 56988313)) (node (lf 34560404205) (lf 6696735035905060) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 51712645) (lf 200999) (lf 9023578146135088) (lf 51712645)) (node (lf 7930664459) (lf 17482447125582) (lf 7930664459) (lf 7930664459)) (node (lf 25954184863) (lf 8879677144858654) (lf 25954184863) (lf 25954184863)) (node (lf 62770855) (lf 9638995040264) (lf 62770855) (lf 62770855))) (node (node (lf 27824823947) (lf 211285) (lf 27824823947) (lf 27824823947)) (node (lf 23802500751) (lf 8737701899557912) (lf 23802500751) (lf 23802500751)) (node (lf 5912387943877872648) (lf 7471067179277356) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16455422287022) (lf 6272595201104908) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 78361) (lf 26212317208) (lf 78361) (lf 78361)) (node (lf 7664330261) (lf 13216704909340) (lf 7664330261) (lf 7664330261)) (node (lf 109141) (lf 8738941802938414) (lf 109141) (lf 109141)) (node (lf 66973367) (lf 12251140482062) (lf 66973367) (lf 66973367))) (node (node (lf 24337795717) (lf 12392071981096) (lf 24337795717) (lf 24337795717)) (node (lf 5624718383880622104) (lf 17344989535260) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 32815701) (lf 8881054755629110) (lf 32815701) (lf 32815701)) (node (lf 34290392767) (lf 16239836557348) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 43851399) (lf 202035) (lf 16245742149688) (lf 43851399)) (node (lf 6588487205) (lf 13214557419544) (lf 6588487205) (lf 6588487205)) (node (lf 8950050334534830) (lf 8954169058195486) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 17073763371176) (lf 8174062599686152) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 25097) (lf 200035) (lf 25097) (lf 25097)) (node (lf 32123997839) (lf 8738251655375896) (lf 32123997839) (lf 32123997839)) (node (lf 28089931) (lf 7049679344792620) (lf 28089931) (lf 28089931)) (node (lf 124531) (lf 8314800625960972) (lf 124531) (lf 124531))) (node (node (lf 15481371) (lf 17476664491032) (lf 15481371) (lf 15481371)) (node (lf 32930883221) (lf 17340426115100) (lf 32930883221) (lf 32930883221)) (node (lf 61017) (lf 8954171205679150) (lf 61017) (lf 61017)) (node (lf 34559355625) (lf 11702189970452) (lf 34559355625) (lf 34559355625))) (node (node (lf 5299825683971458054) (lf 12805219316782) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 49108635) (lf 8878027877404702) (lf 49108635) (lf 49108635)) (node (lf 58983) (lf 7473268081597498) (lf 58983) (lf 58983)) (node (lf 33878593) (lf 8385997494050854) (lf 33878593) (lf 33878593))))) (node (node (node (node (lf 9735) (lf 209815) (lf 16240641863722) (lf 9735)) (node (lf 7661178377) (lf 17479217511478) (lf 7661178377) (lf 7661178377)) (node (lf 97855) (lf 6415946446563358) (lf 97855) (lf 97855)) (node (lf 30724709) (lf 8881056097806400) (lf 30724709) (lf 30724709))) (node (node (lf 13766483841668) (lf 197951) (lf 13766483841668) (lf 13766483841668)) (node (lf 62218925) (lf 6063277284020248) (lf 62218925) (lf 62218925)) (node (lf 102083) (lf 6767791512250408) (lf 102083) (lf 102083)) (node (lf 121453) (lf 8597099701624840) (lf 121453) (lf 121453))) (node (node (lf 4974933053049678340) (lf 205173) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 13217941772456) (lf 8950594840072216) (lf 13217941772456) (lf 13217941772456)) (node (lf 106063) (lf 8953896059334700) (lf 106063) (lf 106063)) (node (lf 6705727369733253172) (lf 8174887770284044) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 8141337) (lf 26886311964) (lf 8141337) (lf 8141337)) (node (lf 13081309170838) (lf 12806265531420) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374361) (lf 7472854959427636) (lf 23374361) (lf 23374361)) (node (lf 65918651) (lf 8390118246766612) (lf 65918651) (lf 65918651)))) (node (node (node (lf 99987) (lf 220445) (lf 17615841947696) (lf 99987)) (node (lf 23800925833) (lf 17343120734272) (lf 23800925833) (lf 23800925833)) (node (lf 8470158879) (lf 8949358694788126) (lf 8470158879) (lf 8470158879)) (node (lf 64342725) (lf 28355620872) (lf 64342725) (lf 64342725))) (node (node (lf 11811341) (lf 213321) (lf 11811341) (lf 11811341)) (node (lf 6319525391) (lf 7259820821862424) (lf 6319525391) (lf 6319525391)) (node (lf 27038279) (lf 8879678487035944) (lf 27038279) (lf 27038279)) (node (lf 33349167) (lf 8598474091169800) (lf 33349167) (lf 33349167))) (node (node (lf 14429715) (lf 219517) (lf 14429715) (lf 14429715)) (node (lf 32662973107) (lf 13215362726940) (lf 32662973107) (lf 32662973107)) (node (lf 41551) (lf 8878992097569838) (lf 41551) (lf 41551)) (node (lf 31780467) (lf 8314800894396430) (lf 31780467) (lf 31780467))) (node (node (lf 87715) (lf 13216058474526) (lf 87715) (lf 87715)) (node (lf 8739121705) (lf 14182002491420) (lf 8739121705) (lf 8739121705)) (node (lf 42571) (lf 7050093003833398) (lf 42571) (lf 42571)) (node (lf 17626208790764) (lf 12116654317604) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 43330181) (lf 197931) (lf 16241715605554) (lf 43330181)) (node (lf 5370334616419582986) (lf 17483244043348) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34276212383) (lf 8739489411272734) (lf 34276212383) (lf 34276212383)) (node (lf 31773287) (lf 6202225919532040) (lf 31773287) (lf 31773287))) (node (node (lf 11978432910470) (lf 218453) (lf 11978432910470) (lf 11978432910470)) (node (lf 32124526247) (lf 6556683130660888) (lf 32124526247) (lf 32124526247)) (node (lf 28104298121) (lf 6415948325611564) (lf 28104298121) (lf 28104298121)) (node (lf 33873517) (lf 8383657542163468) (lf 33873517) (lf 33873517))) (node (node (lf 14955017) (lf 12528862129176) (lf 14955017) (lf 14955017)) (node (lf 15717393941) (lf 17065010286620) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523092) (lf 7472854154121262) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17345866297) (lf 8390117441460238) (lf 17345866297) (lf 17345866297))) (node (node (lf 30783392389) (lf 17068646789160) (lf 30783392389) (lf 30783392389)) (node (lf 8471209515) (lf 17483234322460) (lf 8471209515) (lf 8471209515)) (node (lf 65119) (lf 8954172279420982) (lf 65119) (lf 65119)) (node (lf 17626476174526) (lf 8316590553594916) (lf 17626476174526) (lf 17626476174526)))) (node (node (node (lf 70153) (lf 219445) (lf 9023167708319806) (lf 70153)) (node (lf 14641550885) (lf 17062862796824) (lf 14641550885) (lf 14641550885)) (node (lf 8740696625) (lf 6556135522326568) (lf 8740696625) (lf 8740696625)) (node (lf 120427) (lf 6274243931687944) (lf 120427) (lf 120427))) (node (node (lf 13380115) (lf 209251) (lf 13380115) (lf 13380115)) (node (lf 8386960926002318) (lf 7049676660438040) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 104075) (lf 7050091661656108) (lf 104075) (lf 104075)) (node (lf 64349875) (lf 11426238319628) (lf 64349875) (lf 64349875))) (node (node (lf 49102491) (lf 26213891100) (lf 49102491) (lf 49102491)) (node (lf 32930876053) (lf 12805191785500) (lf 32930876053) (lf 32930876053)) (node (lf 60951) (lf 7260511774731316) (lf 60951) (lf 60951)) (node (lf 17625670871256) (lf 6697145205284884) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 31052354215) (lf 17478143769646) (lf 31052354215) (lf 31052354215)) (node (lf 50689717) (lf 6415396690745374) (lf 50689717) (lf 50689717)) (node (lf 118501) (lf 8740317803096122) (lf 118501) (lf 118501)) (node (lf 34560930497) (lf 13491315437606) (lf 34560930497) (lf 34560930497))))) (node (node (node (node (lf 71301) (lf 203021) (lf 12255703884848) (lf 71301)) (node (lf 6587435529) (lf 14182433463354) (lf 6587435529) (lf 6587435529)) (node (lf 17062723131) (lf 7260371382986782) (lf 17062723131) (lf 17062723131)) (node (lf 28625477) (lf 8954173621598272) (lf 28625477) (lf 28625477))) (node (node (lf 11279883) (lf 209815) (lf 11279883) (lf 11279883)) (node (lf 62216845) (lf 6555858496933912) (lf 62216845) (lf 62216845)) (node (lf 11406618186253316) (lf 8949222598010920) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 28625453) (lf 13074970472456) (lf 28625453) (lf 28625453))) (node (node (lf 24333593221) (lf 214393) (lf 24333593221) (lf 24333593221)) (node (lf 91699) (lf 8951007156935704) (lf 91699) (lf 91699)) (node (lf 6020685853485730830) (lf 6767792317556782) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484557013) (lf 9019312706707468) (lf 33484557013) (lf 33484557013))) (node (node (lf 17055257) (lf 28496930844) (lf 17055257) (lf 17055257)) (node (lf 16930540702870) (lf 14592978742300) (lf 16930540702870) (lf 16930540702870)) (node (lf 111317) (lf 7473267276291124) (lf 111317) (lf 111317)) (node (lf 6849983639570143324) (lf 6203878945082404) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 9705989) (lf 220447) (lf 8598067143015472) (lf 9705989)) (node (lf 31317117577) (lf 14595423774792) (lf 31317117577) (lf 31317117577)) (node (lf 5730834862954798110) (lf 7471889933956126) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 29151847) (lf 14523746509872) (lf 29151847) (lf 29151847))) (node (node (lf 23122482308) (lf 203083) (lf 23122482308) (lf 23122482308)) (node (lf 14910510607) (lf 8948670694709272) (lf 14910510607) (lf 14910510607)) (node (lf 8106588688450694) (lf 8953895522463784) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074789935) (lf 8599298724896776) (lf 17074789935) (lf 17074789935))) (node (node (lf 40185479) (lf 213375) (lf 40185479) (lf 40185479)) (node (lf 32664022707) (lf 17063668104220) (lf 32664022707) (lf 32664022707)) (node (lf 54894281) (lf 7260785847333934) (lf 54894281) (lf 54894281)) (node (lf 33353271) (lf 9018625780370446) (lf 33353271) (lf 33353271))) (node (node (lf 5262036981152760836) (lf 17068644167710) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16255314473) (lf 17480549957660) (lf 16255314473) (lf 16255314473)) (node (lf 63003) (lf 8879680366084150) (lf 63003) (lf 63003)) (node (lf 6886012574028577854) (lf 8385997225615396) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 69127) (lf 207147) (lf 8386961177345074) (lf 69127)) (node (lf 5372024291182003210) (lf 17488621141116) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25684696735) (lf 8739901728136222) (lf 25684696735) (lf 25684696735)) (node (lf 31773225) (lf 6202638236395528) (lf 31773225) (lf 31773225))) (node (node (lf 14179607584390) (lf 217431) (lf 14179607584390) (lf 14179607584390)) (node (lf 25681548967) (lf 7471476811786264) (lf 25681548967) (lf 25681548967)) (node (lf 31327621769) (lf 7471479496140844) (lf 31327621769) (lf 31327621769)) (node (lf 33873457) (lf 8384069859026956) (lf 33873457) (lf 33873457))) (node (node (lf 20574709896) (lf 13216056901656) (lf 20574709896) (lf 20574709896)) (node (lf 15717386773) (lf 12392604915740) (lf 15717386773) (lf 15717386773)) (node (lf 16796599297220) (lf 8739903875619886) (lf 16796599297220) (lf 16796599297220)) (node (lf 6777925770117435448) (lf 6203739358644244) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 8034428933981316) (lf 13767023562796) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5660817893911712794) (lf 6063278089326622) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 110800) (lf 8738943413551162) (lf 110800) (lf 110800)) (node (lf 33881725) (lf 8389845516341284) (lf 33881725) (lf 33881725)))) (node (node (node (lf 19149321) (lf 219447) (lf 9023585662327912) (lf 19149321)) (node (lf 14642600461) (lf 6062590089247768) (lf 14642600461) (lf 14642600461)) (node (lf 17068593) (lf 8737566608087080) (lf 17068593) (lf 17068593)) (node (lf 29152811) (lf 8174200038640648) (lf 29152811) (lf 29152811))) (node (node (lf 47001235) (lf 203117) (lf 47001235) (lf 47001235)) (node (lf 12869161) (lf 8879264022688792) (lf 12869161) (lf 12869161)) (node (lf 62232261) (lf 8879679023906860) (lf 62232261) (lf 62232261)) (node (lf 125557) (lf 8385306809617420) (lf 125557) (lf 125557))) (node (node (lf 7612941) (lf 26219669532) (lf 7612941) (lf 7612941)) (node (lf 7664854567) (lf 17065815596060) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 8949361647578164) (lf 126681) (lf 126681)) (node (lf 128635) (lf 9019313780449300) (lf 128635) (lf 128635))) (node (node (lf 8104935923207842) (lf 13218341486644) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 66418357) (lf 7470927861274654) (lf 66418357) (lf 66418357)) (node (lf 117411) (lf 8953897938382906) (lf 117411) (lf 117411)) (node (lf 67498689) (lf 9020278269049894) (lf 67498689) (lf 67498689))))) (node (node (node (node (lf 71303) (lf 205077) (lf 8597242509288496) (lf 71303)) (node (lf 14103628297) (lf 17480968371258) (lf 14103628297) (lf 14103628297)) (node (lf 17062723119) (lf 8949221255833630) (lf 17062723119) (lf 17062723119)) (node (lf 26511909) (lf 8953899817431112) (lf 26511909) (lf 26511909))) (node (node (lf 44898955) (lf 222127) (lf 44898955) (lf 44898955)) (node (lf 8468586027) (lf 8878027072098328) (lf 8468586027) (lf 8468586027)) (node (lf 60134085) (lf 8878991292263464) (lf 60134085) (lf 60134085)) (node (lf 62248621) (lf 16236078460936) (lf 62248621) (lf 62248621))) (node (node (lf 12389946041476) (lf 221561) (lf 12389946041476) (lf 12389946041476)) (node (lf 15450533427) (lf 8883524630278168) (lf 15450533427) (lf 15450533427)) (node (lf 32132402831) (lf 8878854658615342) (lf 32132402831) (lf 32132402831)) (node (lf 32943483573) (lf 15961736376332) (lf 32943483573) (lf 32943483573))) (node (node (lf 33309) (lf 33865660444) (lf 33309) (lf 33309)) (node (lf 7664855577) (lf 13219120837660) (lf 7664855577) (lf 7664855577)) (node (lf 111305) (lf 8951423231895604) (lf 111305) (lf 111305)) (node (lf 13378667733375068) (lf 9018628733160484) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 18106885) (lf 204069) (lf 8390122004863024) (lf 18106885)) (node (lf 15966585310344) (lf 14596220692558) (lf 15966585310344) (lf 15966585310344)) (node (lf 25954186927) (lf 7050089782607902) (lf 25954186927) (lf 25954186927)) (node (lf 64869095) (lf 5005819820644360) (lf 64869095) (lf 64869095))) (node (node (lf 20725263) (lf 215375) (lf 20725263) (lf 20725263)) (node (lf 14914706959) (lf 6767377047903256) (lf 14914706959) (lf 14914706959)) (node (lf 5912387943877872708) (lf 6556273498151980) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34288291503) (lf 5217064030575628) (lf 34288291503) (lf 34288291503))) (node (node (lf 41758343) (lf 221567) (lf 41758343) (lf 41758343)) (node (lf 8527424074368146) (lf 11979749609500) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 109267) (lf 8949635720180782) (lf 109267) (lf 109267)) (node (lf 65400503) (lf 8174888038719502) (lf 65400503) (lf 65400503))) (node (node (lf 5263726381305709572) (lf 17480961031198) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16257413657) (lf 17344184225820) (lf 16257413657) (lf 16257413657)) (node (lf 128715) (lf 7473267544726582) (lf 128715) (lf 128715)) (node (lf 34560931575) (lf 8597240898675748) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 39654023) (lf 216367) (lf 16243326221368) (lf 39654023)) (node (lf 8245123388097674) (lf 11977602119704) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275684015) (lf 8881051534403614) (lf 34275684015) (lf 34275684015)) (node (lf 33481412265) (lf 8384069322156040) (lf 33481412265) (lf 33481412265))) (node (node (lf 12852745) (lf 218459) (lf 12852745) (lf 12852745)) (node (lf 32128196267) (lf 6556820569615384) (lf 32128196267) (lf 32128196267)) (node (lf 8177644761352328) (lf 6767929488075820) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33870385) (lf 6203738284902412) (lf 33870385) (lf 33870385))) (node (node (lf 29031214216) (lf 14590446446616) (lf 29031214216) (lf 29031214216)) (node (lf 47539877) (lf 13766999693340) (lf 47539877) (lf 47539877)) (node (lf 16796195850388) (lf 8881053681887278) (lf 16796195850388) (lf 16796195850388)) (node (lf 6777925769845846072) (lf 9018489146722324) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 13838863879) (lf 17068647837740) (lf 13838863879) (lf 13838863879)) (node (lf 65896123) (lf 6555859302240286) (lf 65896123) (lf 65896123)) (node (lf 54885) (lf 7472855764734010) (lf 54885) (lf 54885)) (node (lf 33881665) (lf 12116922753062) (lf 33881665) (lf 33881665)))) (node (node (node (lf 27017941639) (lf 205113) (lf 27017941639) (lf 27017941639)) (node (lf 46488235) (lf 6555171302161432) (lf 46488235) (lf 46488235)) (node (lf 50691761) (lf 6415535471877160) (lf 50691761) (lf 50691761)) (node (lf 65919723) (lf 7330049980126216) (lf 65919723) (lf 65919723))) (node (node (lf 11415071251) (lf 213361) (lf 11415071251) (lf 11415071251)) (node (lf 25133) (lf 7472301445513240) (lf 25133) (lf 25133)) (node (lf 54889101) (lf 8880228779724844) (lf 54889101) (lf 54889101)) (node (lf 16808995413) (lf 11701116228620) (lf 16808995413) (lf 16808995413))) (node (node (lf 5155429569463331854) (lf 26220194844) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7395364375) (lf 12805997094940) (lf 7395364375) (lf 7395364375)) (node (lf 108183) (lf 8879267780785204) (lf 108183) (lf 108183)) (node (lf 32298555) (lf 14313536385044) (lf 32298555) (lf 32298555))) (node (node (lf 86569) (lf 17068649934900) (lf 86569) (lf 86569)) (node (lf 66421421) (lf 6345165384997918) (lf 66421421) (lf 66421421)) (node (lf 118435) (lf 8739493974675520) (lf 118435) (lf 118435)) (node (lf 199939) (lf 6274935689863210) (lf 199939) (lf 199939)))))) (node (node (node (node (node (lf 9733) (lf 206083) (lf 8315766725174314) (lf 9733)) (node (lf 7663276583) (lf 14592999467062) (lf 7663276583) (lf 7663276583)) (node (lf 33873294508) (lf 8737702704864286) (lf 33873294508) (lf 33873294508)) (node (lf 124579) (lf 8880643780942912) (lf 124579) (lf 124579))) (node (node (lf 13764332424324) (lf 217403) (lf 13764332424324) (lf 13764332424324)) (node (lf 31855040141) (lf 8736602387921944) (lf 31855040141) (lf 31855040141)) (node (lf 35395) (lf 8948810281147432) (lf 35395) (lf 35395)) (node (lf 62772907) (lf 7330462296989704) (lf 62772907) (lf 62772907))) (node (node (lf 11422415381) (lf 210291) (lf 11422415381) (lf 11422415381)) (node (lf 25950510765) (lf 7472851201331224) (lf 25950510765) (lf 25950510765)) (node (lf 31730013324) (lf 8740315924047916) (lf 31730013324) (lf 31730013324)) (node (lf 16807930421) (lf 12113433092108) (lf 16807930421) (lf 16807930421))) (node (node (lf 25543128206) (lf 25812566044) (lf 25543128206) (lf 25543128206)) (node (lf 25683650199) (lf 17066620905500) (lf 25683650199) (lf 25683650199)) (node (lf 111193) (lf 8738942608244788) (lf 111193) (lf 111193)) (node (lf 66975467) (lf 9020275853130772) (lf 66975467) (lf 66975467)))) (node (node (node (lf 83595) (lf 211229) (lf 16241447170096) (lf 83595)) (node (lf 23800925861) (lf 14594751899712) (lf 23800925861) (lf 23800925861)) (node (lf 8471207455) (lf 7471615056047134) (lf 8471207455) (lf 8471207455)) (node (lf 64346853) (lf 8953901428043860) (lf 64346853) (lf 64346853))) (node (node (lf 44906123) (lf 206149) (lf 44906123) (lf 44906123)) (node (lf 14911036967) (lf 6556133374842904) (lf 14911036967) (lf 14911036967)) (node (lf 8036632260609156) (lf 8949634914874408) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 17349179197612) (lf 9020274242518024) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 14592728181380) (lf 213919) (lf 14592728181380) (lf 14592728181380)) (node (lf 5516420955310408722) (lf 12390725860380) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 107089) (lf 7260510969424942) (lf 107089) (lf 107089)) (node (lf 8883330578753716) (lf 8390117173024780) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 26147) (lf 12528863702046) (lf 26147) (lf 26147)) (node (lf 7664849433) (lf 17342305170460) (lf 7664849433) (lf 7664849433)) (node (lf 65385113) (lf 8738530559816758) (lf 65385113) (lf 65385113)) (node (lf 67500789) (lf 8315216164049956) (lf 67500789) (lf 67500789)))) (node (node (node (lf 39131781) (lf 202023) (lf 13080607617074) (lf 39131781)) (node (lf 14376786475) (lf 17070927179860) (lf 14376786475) (lf 14376786475)) (node (lf 34276212407) (lf 8950045889560606) (lf 34276212407) (lf 34276212407)) (node (lf 64868007) (lf 6694669693491208) (lf 64868007) (lf 64868007))) (node (node (lf 23529856647) (lf 212309) (lf 23529856647) (lf 23529856647)) (node (lf 32124526251) (lf 8878439388961816) (lf 32124526251) (lf 32124526251)) (node (lf 5912387943877871624) (lf 8737704583912492) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17486886575278) (lf 9776970865676) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6564361) (lf 11979106311192) (lf 6564361) (lf 6564361)) (node (lf 15718443571) (lf 13766462820380) (lf 15718443571) (lf 15718443571)) (node (lf 15725791765) (lf 8879679292342318) (lf 15725791765) (lf 15725791765)) (node (lf 64868023) (lf 8386131711779854) (lf 64868023) (lf 64868023))) (node (node (lf 30783394469) (lf 13426111840296) (lf 30783394469) (lf 30783394469)) (node (lf 5624718865320136728) (lf 17482429013020) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 24422941) (lf 8951423500331062) (lf 24422941) (lf 24422941)) (node (lf 17626477227246) (lf 16377276035108) (lf 17626477227246) (lf 17626477227246)))) (node (node (node (lf 52240007) (lf 205107) (lf 17623358165048) (lf 52240007)) (node (lf 6588487181) (lf 13764315330584) (lf 6588487181) (lf 6588487181)) (node (lf 8950050334534814) (lf 6133923054114856) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 16042568028328) (lf 8385168833792008) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 41481) (lf 202083) (lf 41481) (lf 41481)) (node (lf 32128196239) (lf 8878989144779800) (lf 32128196239) (lf 32128196239)) (node (lf 11618137542525962) (lf 7260785578898476) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 30729779) (lf 8385169370662924) (lf 30729779) (lf 30729779))) (node (node (lf 15482395) (lf 17480959458328) (lf 15482395) (lf 15482395)) (node (lf 47532693) (lf 17477865592860) (lf 47532693) (lf 47532693)) (node (lf 45591) (lf 6556824327711796) (lf 45591) (lf 45591)) (node (lf 33484559065) (lf 6696732888421396) (lf 33484559065) (lf 33484559065))) (node (node (lf 5299825684776764422) (lf 13426113413166) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 65894059) (lf 8948396622106654) (lf 65894059) (lf 65894059)) (node (lf 52803) (lf 8739905486232634) (lf 52803) (lf 52803)) (node (lf 67501821) (lf 8597103728156710) (lf 67501821) (lf 67501821))))) (node (node (node (node (lf 34315) (lf 218023) (lf 17615036641322) (lf 34315)) (node (lf 14107824679) (lf 17480967322678) (lf 14107824679) (lf 14107824679)) (node (lf 8740697655) (lf 6556683935967262) (lf 8740697655) (lf 8740697655)) (node (lf 27576901) (lf 8951424842508352) (lf 27576901) (lf 27576901))) (node (node (lf 71179) (lf 201023) (lf 71179) (lf 71179)) (node (lf 45435533) (lf 6133646028722200) (lf 45435533) (lf 45435533)) (node (lf 104131) (lf 7260372725164072) (lf 104131) (lf 104131)) (node (lf 32823915) (lf 9019312169836552) (lf 32823915) (lf 32823915))) (node (node (lf 24333593235) (lf 203659) (lf 24333593235) (lf 24333593235)) (node (lf 25816292524) (lf 7473263518194712) (lf 25816292524) (lf 25816292524)) (node (lf 6020685853485732934) (lf 8954170937243692) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564181) (lf 8315625259687948) (lf 33484564181) (lf 33484564181))) (node (node (lf 15901) (lf 26894700572) (lf 15901) (lf 15901)) (node (lf 16930540709030) (lf 13218583964700) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765065) (lf 8739492364062772) (lf 31765065) (lf 31765065)) (node (lf 8954181570909370) (lf 8601224480872468) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 6836920372497540) (lf 215327) (lf 8175854674803760) (lf 6836920372497540)) (node (lf 31319216807) (lf 17343530989632) (lf 31319216807) (lf 31319216807)) (node (lf 17062194735) (lf 6768202486936606) (lf 17062194735) (lf 17062194735)) (node (lf 64342693) (lf 14527762571272) (lf 64342693) (lf 64342693))) (node (node (lf 9432439138292740) (lf 214345) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 14910510631) (lf 7470927055968280) (lf 14910510631) (lf 14910510631)) (node (lf 54366919) (lf 8950047231737896) (lf 54366919) (lf 54366919)) (node (lf 29138479) (lf 8177086256685064) (lf 29138479) (lf 29138479))) (node (node (lf 14433815) (lf 221565) (lf 14433815) (lf 14433815)) (node (lf 25146254995) (lf 13765120637980) (lf 25146254995) (lf 25146254995)) (node (lf 41545) (lf 8949360842271790) (lf 41545) (lf 41545)) (node (lf 33354359) (lf 11426506755086) (lf 33354359) (lf 33354359))) (node (node (lf 91811) (lf 13426109218846) (lf 91811) (lf 91811)) (node (lf 8739121689) (lf 14594320924700) (lf 8739121689) (lf 8739121689)) (node (lf 63059) (lf 7261199237939254) (lf 63059) (lf 63059)) (node (lf 130687) (lf 6697147352768548) (lf 130687) (lf 130687)))) (node (node (node (lf 51718789) (lf 199979) (lf 16791473516594) (lf 51718789)) (node (lf 5372024291182269986) (lf 17483252431956) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25684700847) (lf 8880226900676638) (lf 25684700847) (lf 25684700847)) (node (lf 27577929) (lf 7328125834763272) (lf 27577929) (lf 27577929))) (node (node (lf 14177456166022) (lf 221525) (lf 14177456166022) (lf 14177456166022)) (node (lf 25682075279) (lf 6767789364766744) (lf 25682075279) (lf 25682075279)) (node (lf 31327621829) (lf 6556685815015468) (lf 31327621829) (lf 31327621829)) (node (lf 29153841) (lf 9016976244481036) (lf 29153841) (lf 29153841))) (node (node (lf 5047131659050690568) (lf 13424765463576) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664323093) (lf 17339889242140) (lf 7664323093) (lf 7664323093)) (node (lf 6128982939130169364) (lf 8739491558756398) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 16271069753) (lf 8601361114520590) (lf 16271069753) (lf 16271069753))) (node (node (lf 6345029317903492) (lf 12392608852012) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 11056284949046298) (lf 17350626701340) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 48671) (lf 7050093540704314) (lf 48671) (lf 48671)) (node (lf 17557085609150) (lf 8386959298296868) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 6558215) (lf 220469) (lf 9023580025183294) (lf 6558215)) (node (lf 14641550861) (lf 17337741752344) (lf 14641550861) (lf 14641550861)) (node (lf 17071673) (lf 6767241756432424) (lf 17071673) (lf 17071673)) (node (lf 29153899) (lf 11425701448712) (lf 29153899) (lf 29153899))) (node (node (lf 39660179) (lf 199017) (lf 39660179) (lf 39660179)) (node (lf 8386960790473870) (lf 7260782894543896) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 54892229) (lf 7261197895761964) (lf 54892229) (lf 54892229)) (node (lf 64874163) (lf 6696456936770572) (lf 64874163) (lf 64874163))) (node (node (lf 49100435) (lf 23128201244) (lf 49100435) (lf 49100435)) (node (lf 16791892478100) (lf 13217510218780) (lf 16791892478100) (lf 16791892478100)) (node (lf 6165082517612825622) (lf 7471618008837172) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17144231350488) (lf 8315626333429780) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 24607805063) (lf 13424772803636) (lf 24607805063) (lf 24607805063)) (node (lf 50689709) (lf 6556134180149278) (lf 50689709) (lf 50689709)) (node (lf 120549) (lf 8881055292500026) (lf 120549) (lf 120549)) (node (lf 67501761) (lf 15965226037286) (lf 67501761) (lf 67501761))))) (node (node (node (node (lf 75397) (lf 206093) (lf 6697286402335792) (lf 75397)) (node (lf 14105727525) (lf 14594750326842) (lf 14105727525) (lf 14105727525)) (node (lf 8740695599) (lf 7471477617092638) (lf 8740695599) (lf 8740695599)) (node (lf 28625445) (lf 8739907365280840) (lf 28625445) (lf 28625445))) (node (node (lf 19682827) (lf 211265) (lf 19682827) (lf 19682827)) (node (lf 8315629705185420) (lf 6766964731039768) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5840189336398889988) (lf 6556822717099048) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32823853) (lf 13487288905736) (lf 32823853) (lf 32823853))) (node (node (lf 28628560517) (lf 215971) (lf 28628560517) (lf 28628560517)) (node (lf 7933291059) (lf 8740313239693336) (lf 7933291059) (lf 7933291059)) (node (lf 28105873039) (lf 7049267296364590) (lf 28105873039) (lf 28105873039)) (node (lf 33484548789) (lf 12250872046604) (lf 33484548789) (lf 33484548789))) (node (node (lf 33311) (lf 28505319452) (lf 33311) (lf 33311)) (node (lf 8668436843023510) (lf 17066889341980) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56994505) (lf 8739904680926260) (lf 56994505) (lf 56994505)) (node (lf 13378874296035436) (lf 11429459545124) (lf 13378874296035436) (lf 13378874296035436)))) (node (node (node (lf 18094597) (lf 198949) (lf 8599304093605936) (lf 18094597)) (node (lf 12117354301576) (lf 17069324955720) (lf 12117354301576) (lf 12117354301576)) (node (lf 5733016363415923758) (lf 8738527338591262) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 27577895) (lf 28366106672) (lf 27577895) (lf 27577895))) (node (node (lf 73231) (lf 206155) (lf 73231) (lf 73231)) (node (lf 8468057615) (lf 6345164579691544) (lf 8468057615) (lf 8468057615)) (node (lf 102985) (lf 8954170400372776) (lf 102985) (lf 102985)) (node (lf 34288293583) (lf 9021511193108488) (lf 34288293583) (lf 34288293583))) (node (node (lf 48050839) (lf 215423) (lf 48050839) (lf 48050839)) (node (lf 6556824359486610) (lf 17338547059740) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 107209) (lf 7471892081439790) (lf 107209) (lf 107209)) (node (lf 65400563) (lf 6274931931766798) (lf 65400563) (lf 65400563))) (node (node (lf 5263726381306497570) (lf 17343522076702) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 16255314457) (lf 14183076237340) (lf 16255314457) (lf 16255314457)) (node (lf 6237280849675981850) (lf 8950049110786102) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012574026480702) (lf 8597103459721252) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 10231303) (lf 208171) (lf 8598067411450930) (lf 10231303)) (node (lf 25144679083) (lf 10878086297624) (lf 25144679083) (lf 25144679083)) (node (lf 34275686063) (lf 8880639217540126) (lf 34275686063) (lf 34275686063)) (node (lf 27562537) (lf 10188750858248) (lf 27562537) (lf 27562537))) (node (node (lf 7693) (lf 218455) (lf 7693) (lf 7693)) (node (lf 23533014671) (lf 8738114216421400) (lf 23533014671) (lf 23533014671)) (node (lf 8177645701663940) (lf 8738116900775980) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33872489) (lf 9017388561344524) (lf 33872489) (lf 33872489))) (node (node (lf 14863981684872) (lf 13426107645976) (lf 14863981684872) (lf 14863981684872)) (node (lf 10844765592773668) (lf 12530044393500) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 14872050501780) (lf 8880641365023790) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777925770117427256) (lf 6274108103346196) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8034429470852228) (lf 13770112929836) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50165427) (lf 6133646834028574) (lf 50165427) (lf 50165427)) (node (lf 131288) (lf 8879680902955066) (lf 131288) (lf 131288)) (node (lf 17347443265) (lf 8390120394250276) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 19157513) (lf 220471) (lf 9023997979191400) (lf 19157513)) (node (lf 14641547789) (lf 6132958833949720) (lf 14641547789) (lf 14641547789)) (node (lf 17331155505) (lf 8878304097490984) (lf 17331155505) (lf 17331155505)) (node (lf 32298539) (lf 8385306272746504) (lf 32298539) (lf 32298539))) (node (node (lf 47003283) (lf 207213) (lf 47003283) (lf 47003283)) (node (lf 17064495) (lf 8949632767390744) (lf 17064495) (lf 17064495)) (node (lf 53316237) (lf 8950047768608812) (lf 53316237) (lf 53316237)) (node (lf 16271074901) (lf 9018625511934988) (lf 16271074901) (lf 16271074901))) (node (node (lf 9998687764228108) (lf 24441800220) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 7664854551) (lf 17340694551580) (lf 7664854551) (lf 7664854551)) (node (lf 111255) (lf 6768205439726644) (lf 111255) (lf 111255)) (node (lf 33356411) (lf 12251945788436) (lf 33356411) (lf 33356411))) (node (node (lf 8104385361822854) (lf 13218316320820) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 66418349) (lf 8737565265909790) (lf 66418349) (lf 66418349)) (node (lf 120551) (lf 8954172816291898) (lf 120551) (lf 120551)) (node (lf 17695063011520) (lf 8389845784776742) (lf 17695063011520) (lf 17695063011520))))) (node (node (node (node (lf 75399) (lf 206101) (lf 13080339181616) (lf 75399)) (node (lf 7663276553) (lf 13770118172736) (lf 7663276553) (lf 7663276553)) (node (lf 17062723103) (lf 6556821374921758) (lf 17062723103) (lf 17062723103)) (node (lf 62247653) (lf 8740320487450702) (lf 62247653) (lf 62247653))) (node (node (lf 53287563) (lf 198981) (lf 53287563) (lf 53287563)) (node (lf 6589011471) (lf 8948395816800280) (lf 6589011471) (lf 6589011471)) (node (lf 52791941) (lf 8949360036965416) (lf 52791941) (lf 52791941)) (node (lf 66444005) (lf 16373517938696) (lf 66444005) (lf 66444005))) (node (node (lf 14588969297028) (lf 199555) (lf 14588969297028) (lf 14588969297028)) (node (lf 5514450355327091730) (lf 8953893374980120) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16383207118022) (lf 8949223403317294) (lf 16383207118022) (lf 16383207118022)) (node (lf 8883537143515348) (lf 16236615331852) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 33305) (lf 33874049052) (lf 33305) (lf 33305)) (node (lf 16255315509) (lf 13768878748700) (lf 16255315509) (lf 16255315509)) (node (lf 127705) (lf 8883528388374580) (lf 127705) (lf 127705)) (node (lf 13378874294458460) (lf 6204153822991396) (lf 13378874294458460) (lf 13378874294458460)))) (node (node (node (lf 37032581) (lf 207141) (lf 8601228238968880) (lf 37032581)) (node (lf 15966585309320) (lf 14596229081166) (lf 15966585309320) (lf 15966585309320)) (node (lf 25954186911) (lf 7261196016713758) (lf 25954186911) (lf 25954186911)) (node (lf 61198023) (lf 5779876012365832) (lf 61198023) (lf 61198023))) (node (node (lf 20733455) (lf 216399) (lf 20733455) (lf 20733455)) (node (lf 5444222897855679502) (lf 7048852026711064) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 5911824443228325896) (lf 6767379732257836) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34288279215) (lf 5780013988191244) (lf 34288279215) (lf 34288279215))) (node (node (lf 48053911) (lf 20410284056) (lf 48053911) (lf 48053911)) (node (lf 8527424342803602) (lf 12392068042780) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108227) (lf 7050091930091566) (lf 108227) (lf 108227)) (node (lf 66973427) (lf 8315625528123406) (lf 66973427) (lf 66973427))) (node (node (lf 24338846373) (lf 11842341328936) (lf 24338846373) (lf 24338846373)) (node (lf 16255308313) (lf 17481623703580) (lf 16255308313) (lf 16255308313)) (node (lf 104091) (lf 8739904949361718) (lf 104091) (lf 104091)) (node (lf 34560931567) (lf 9019453366887460) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 43848327) (lf 220463) (lf 16793084132408) (lf 43848327)) (node (lf 8245948021818506) (lf 12389920552984) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34275683999) (lf 8951420279105566) (lf 34275683999) (lf 34275683999)) (node (lf 31332864681) (lf 5851894024521736) (lf 31332864681) (lf 31332864681))) (node (node (lf 25103) (lf 207763) (lf 25103) (lf 25103)) (node (lf 32123999887) (lf 6767926803721240) (lf 32123999887) (lf 32123999887)) (node (lf 8177645701663880) (lf 8738254339730476) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12956659814015024) (lf 6274107029604364) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 29031213192) (lf 14594741413912) (lf 29031213192) (lf 29031213192)) (node (lf 47539861) (lf 14179318126620) (lf 47539861) (lf 47539861)) (node (lf 45651) (lf 8951422426589230) (lf 45651) (lf 45651)) (node (lf 34559356661) (lf 6203876797598740) (lf 34559356661) (lf 34559356661))) (node (node (lf 5298136284355380230) (lf 17340436379692) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 49112747) (lf 6766965536346142) (lf 49112747) (lf 49112747)) (node (lf 58981) (lf 8739493169369146) (lf 58981) (lf 58981)) (node (lf 33880697) (lf 6908253855309862) (lf 33880697) (lf 33880697)))) (node (node (node (lf 22722974341) (lf 207161) (lf 22722974341) (lf 22722974341)) (node (lf 31856089771) (lf 6766277536267288) (lf 31856089771) (lf 31856089771)) (node (lf 67470015) (lf 6556272961281064) (lf 67470015) (lf 67470015)) (node (lf 62248651) (lf 6274931126460424) (lf 62248651) (lf 62248651))) (node (node (lf 7121154581) (lf 215409) (lf 7121154581) (lf 7121154581)) (node (lf 17064489) (lf 8738938850148376) (lf 17064489) (lf 17064489)) (node (lf 62235277) (lf 8950597524426796) (lf 62235277) (lf 62235277)) (node (lf 16808995381) (lf 6696731814679564) (lf 16808995381) (lf 16808995381))) (node (node (lf 25677346447) (lf 24979719708) (lf 25677346447) (lf 25677346447)) (node (lf 15986353703) (lf 13218315528220) (lf 15986353703) (lf 15986353703)) (node (lf 126663) (lf 8949636525487156) (lf 126663) (lf 126663)) (node (lf 66976507) (lf 16237689073684) (lf 66976507) (lf 66976507))) (node (node (lf 6587436581) (lf 13218609922102) (lf 6587436581) (lf 6587436581)) (node (lf 66415277) (lf 6415534129699870) (lf 66415277) (lf 66415277)) (node (lf 124651) (lf 8880231464079424) (lf 124651) (lf 124651)) (node (lf 201607) (lf 12117459623978) (lf 201607) (lf 201607)))))) (node (node (node (node (node (lf 34309) (lf 207763) (lf 13079533875242) (lf 34309)) (node (lf 6587436553) (lf 14594749278262) (lf 6587436553) (lf 6587436553)) (node (lf 33871718572) (lf 8878440194268190) (lf 33871718572) (lf 33871718572)) (node (lf 8530729332999330) (lf 8951012525644864) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13766479907972) (lf 219451) (lf 13766479907972) (lf 13766479907972)) (node (lf 46488229) (lf 8877339877325848) (lf 46488229) (lf 46488229)) (node (lf 38467) (lf 6415947788740648) (lf 38467) (lf 38467)) (node (lf 65918635) (lf 8174887233413128) (lf 65918635) (lf 65918635))) (node (node (lf 4974933052512019460) (lf 199029) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25950510761) (lf 8739488605966360) (lf 25950510761) (lf 25950510761)) (node (lf 31728437388) (lf 8951422158153772) (lf 31728437388) (lf 31728437388)) (node (lf 6705727369736931380) (lf 6697144131543052) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 25543126158) (lf 25787400220) (lf 25543126158) (lf 25543126158)) (node (lf 24608853655) (lf 17341499861020) (lf 24608853655) (lf 24608853655)) (node (lf 23374409) (lf 8879680097648692) (lf 23374409) (lf 23374409)) (node (lf 66975419) (lf 8600949602963476) (lf 66975419) (lf 66975419)))) (node (node (node (lf 99979) (lf 212253) (lf 16378886647856) (lf 99979)) (node (lf 22726658697) (lf 17068242825280) (lf 22726658697) (lf 22726658697)) (node (lf 17062196783) (lf 8738252460682270) (lf 17062196783) (lf 17062196783)) (node (lf 62245573) (lf 8954176305952852) (lf 62245573) (lf 62245573))) (node (node (lf 53302923) (lf 209221) (lf 53302923) (lf 53302923)) (node (lf 14911036943) (lf 6767239608948760) (lf 14911036943) (lf 14911036943)) (node (lf 101959) (lf 7261197358891048) (lf 101959) (lf 101959)) (node (lf 122479) (lf 7331836686534664) (lf 122479) (lf 122479))) (node (node (lf 77335) (lf 215421) (lf 77335) (lf 77335)) (node (lf 25146780339) (lf 12528165338140) (lf 25146780339) (lf 25146780339)) (node (lf 21274185) (lf 7471617203530798) (lf 21274185) (lf 21274185)) (node (lf 8883537139837108) (lf 6202639041701902) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 84643) (lf 13424767036446) (lf 84643) (lf 84643)) (node (lf 16255315497) (lf 17479744648220) (lf 16255315497) (lf 16255315497)) (node (lf 47691) (lf 8879268049220662) (lf 47691) (lf 47691)) (node (lf 67500781) (lf 9018903611069476) (lf 67500781) (lf 67500781)))) (node (node (node (lf 43326085) (lf 204071) (lf 13492926050354) (lf 43326085)) (node (lf 14376787499) (lf 17070935568468) (lf 14376787499) (lf 14376787499)) (node (lf 25954180767) (lf 7261745772531742) (lf 25954180767) (lf 25954180767)) (node (lf 60657319) (lf 7327988395808776) (lf 60657319) (lf 60657319))) (node (node (lf 27824823943) (lf 214357) (lf 27824823943) (lf 27824823943)) (node (lf 25682075303) (lf 8948808133663768) (lf 25682075303) (lf 25682075303)) (node (lf 31325523653) (lf 8878442073316396) (lf 31325523653) (lf 31325523653)) (node (lf 17486885526702) (lf 6694807669316620) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14955029) (lf 13423691717656) (lf 14955029) (lf 14955029)) (node (lf 7126927893) (lf 14178781253660) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214411523140) (lf 8950048037044270) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8953906156129462) (lf 15962004811790) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 24338844293) (lf 14182428744744) (lf 24338844293) (lf 24338844293)) (node (lf 5624718865319612440) (lf 17070915889180) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 32815645) (lf 8883528656810038) (lf 32815645) (lf 32815645)) (node (lf 17626477227198) (lf 16789594468388) (lf 17626477227198) (lf 17626477227198)))) (node (node (node (lf 43855495) (lf 212277) (lf 16386939738168) (lf 43855495)) (node (lf 14642600491) (lf 14176633763864) (lf 14642600491) (lf 14642600491)) (node (lf 8949980942916766) (lf 6345029288220712) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 17073763356840) (lf 8596275067897864) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 9575653212428296) (lf 204131) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 8386960926004390) (lf 8949357889481752) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 106187) (lf 8738529217639468) (lf 106187) (lf 106187)) (node (lf 6669628066400871474) (lf 6203875723856908) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 41760403) (lf 21215591452) (lf 41760403) (lf 41760403)) (node (lf 64318117) (lf 12392873352220) (lf 64318117) (lf 64318117)) (node (lf 60999) (lf 6767930561817652) (lf 60999) (lf 60999)) (node (lf 34559349465) (lf 6274932737073172) (lf 34559349465) (lf 34559349465))) (node (node (lf 24607806119) (lf 14182430317614) (lf 24607806119) (lf 24607806119)) (node (lf 25684698795) (lf 6133921711937566) (lf 25684698795) (lf 25684698795)) (node (lf 58987) (lf 8880642975636538) (lf 58987) (lf 58987)) (node (lf 34560932545) (lf 9019316196368422) (lf 34560932545) (lf 34560932545))))) (node (node (node (node (lf 4650039322884967428) (lf 220075) (lf 8316591358901290) (lf 4650039322884967428)) (node (lf 14103629321) (lf 13219146793018) (lf 14103629321) (lf 14103629321)) (node (lf 8740697647) (lf 6767790170073118) (lf 8740697647) (lf 8740697647)) (node (lf 27576869) (lf 8883529998987328) (lf 27576869) (lf 27576869))) (node (node (lf 3938827) (lf 203071) (lf 3938827) (lf 3938827)) (node (lf 62216869) (lf 6344752262828056) (lf 62216869) (lf 62216869)) (node (lf 100933) (lf 8738116363905064) (lf 100933) (lf 100933)) (node (lf 28628525) (lf 12250335175688) (lf 28628525) (lf 28628525))) (node (node (lf 28628560531) (lf 211321) (lf 28628560531) (lf 28628560531)) (node (lf 25816292520) (lf 8739900922829848) (lf 25816292520) (lf 25816292520)) (node (lf 6020121941324106766) (lf 6415948594047022) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34021435061) (lf 8385994004389900) (lf 34021435061) (lf 34021435061))) (node (node (lf 17055261) (lf 27691621404) (lf 17055261) (lf 17055261)) (node (lf 16930540709014) (lf 13768341875740) (lf 16930540709014) (lf 16930540709014)) (node (lf 23368217) (lf 8880229853466676) (lf 23368217) (lf 23368217)) (node (lf 129661) (lf 9023574388038676) (lf 129661) (lf 129661)))) (node (node (node (lf 68101) (lf 217375) (lf 8316592164207664) (lf 68101)) (node (lf 31317118601) (lf 17480559688768) (lf 31317118601) (lf 31317118601)) (node (lf 17062194719) (lf 7049677465744414) (lf 17062194719) (lf 17062194719)) (node (lf 60132005) (lf 16383591111688) (lf 60132005) (lf 60132005))) (node (node (lf 45423243) (lf 216393) (lf 45423243) (lf 45423243)) (node (lf 8468059663) (lf 8737564460603416) (lf 8468059663) (lf 8468059663)) (node (lf 60658375) (lf 7472853348814888) (lf 60658375) (lf 60658375)) (node (lf 17074804303) (lf 8317823746088968) (lf 17074804303) (lf 17074804303))) (node (node (lf 40185491) (lf 210303) (lf 40185491) (lf 40185491)) (node (lf 32664021683) (lf 14177439071260) (lf 32664021683) (lf 32664021683)) (node (lf 54894281) (lf 6768204634420270) (lf 54894281) (lf 54894281)) (node (lf 31780455) (lf 8314938333350926) (lf 31780455) (lf 31780455))) (node (node (lf 84517) (lf 14182426123294) (lf 84517) (lf 84517)) (node (lf 16257413685) (lf 17068231524380) (lf 16257413685) (lf 16257413685)) (node (lf 63051) (lf 7472305472045110) (lf 63051) (lf 63051)) (node (lf 17347436095) (lf 8174890991509540) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 51726981) (lf 203051) (lf 17616110383154) (lf 51726981)) (node (lf 5372023466279846922) (lf 17350645315704) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25684700831) (lf 8950595645378590) (lf 25684700831) (lf 25684700831)) (node (lf 31773285) (lf 9016975707610120) (lf 31773285) (lf 31773285))) (node (node (lf 14179603649670) (lf 210263) (lf 14179603649670) (lf 14179603649670)) (node (lf 32128197295) (lf 7049264343574552) (lf 32128197295) (lf 32128197295)) (node (lf 28104297097) (lf 6767792049121324) (lf 28104297097) (lf 28104297097)) (node (lf 33873513) (lf 6202638773266444) (lf 33873513) (lf 33873513))) (node (node (lf 20574972553) (lf 13425302336536) (lf 20574972553) (lf 20574972553)) (node (lf 15718443557) (lf 17477328719900) (lf 15718443557) (lf 15718443557)) (node (lf 32940337813) (lf 8880229048160302) (lf 32940337813) (lf 32940337813)) (node (lf 17345860153) (lf 9023573582732302) (lf 17345860153) (lf 17345860153))) (node (node (lf 8034429471640226) (lf 13217267744812) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 11056284949042202) (lf 17488066179100) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 67482321) (lf 7261199774810170) (lf 67482321) (lf 67482321)) (node (lf 131713) (lf 8598065532402724) (lf 131713) (lf 131713)))) (node (node (node (lf 6558213) (lf 210231) (lf 9023992342046782) (lf 6558213)) (node (lf 6588484109) (lf 17475181230104) (lf 6588484109) (lf 6588484109)) (node (lf 17331158585) (lf 7048716735240232) (lf 17331158585) (lf 17331158585)) (node (lf 28628555) (lf 6907562634005512) (lf 28628555) (lf 28628555))) (node (node (lf 40708755) (lf 204137) (lf 40708755) (lf 40708755)) (node (lf 90673) (lf 7471889128649752) (lf 90673) (lf 90673)) (node (lf 62235339) (lf 7472304129867820) (lf 62235339) (lf 62235339)) (node (lf 65922739) (lf 8174200575511564) (lf 65922739) (lf 65922739))) (node (node (lf 49100427) (lf 26217568284) (lf 49100427) (lf 49100427)) (node (lf 93751) (lf 13767268129820) (lf 93751) (lf 93751)) (node (lf 111315) (lf 8738255413472308) (lf 111315) (lf 111315)) (node (lf 17625670865112) (lf 8385995078131732) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 31052357287) (lf 13425309676596) (lf 31052357287) (lf 31052357287)) (node (lf 66421435) (lf 6767240414255134) (lf 66421435) (lf 66421435)) (node (lf 124645) (lf 8951424037201978) (lf 124645) (lf 124645)) (node (lf 67500793) (lf 16240104992806) (lf 67500793) (lf 67500793))))) (node (node (node (node (lf 83589) (lf 220433) (lf 8315767530480688) (lf 83589)) (node (lf 7661177353) (lf 17068651507770) (lf 7661177353) (lf 7661177353)) (node (lf 8740695583) (lf 8738115021727774) (lf 8740695583) (lf 8740695583)) (node (lf 30722629) (lf 8740319682144328) (lf 30722629) (lf 30722629))) (node (node (lf 37558923) (lf 215361) (lf 37558923) (lf 37558923)) (node (lf 89647) (lf 7259545943953432) (lf 89647) (lf 89647)) (node (lf 11406619796866052) (lf 6767928951204904) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 12815647313020972) (lf 14311925772296) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 28635902613) (lf 217465) (lf 28635902613) (lf 28635902613)) (node (lf 15449483827) (lf 8881050729097240) (lf 15449483827) (lf 15449483827)) (node (lf 32132931215) (lf 7471479764576302) (lf 32132931215) (lf 32132931215)) (node (lf 34021427893) (lf 8315762698642444) (lf 34021427893) (lf 34021427893))) (node (node (lf 14873) (lf 33328787484) (lf 14873) (lf 14873)) (node (lf 8739122741) (lf 17341768297500) (lf 8739122741) (lf 8739122741)) (node (lf 65385173) (lf 8880642170330164) (lf 65385173) (lf 65385173)) (node (lf 13378874296035420) (lf 8174203796737060) (lf 13378874296035420) (lf 13378874296035420)))) (node (node (node (lf 9710085) (lf 199973) (lf 8389847126954032) (lf 9710085)) (node (lf 15966585310372) (lf 17344202864712) (lf 15966585310372) (lf 15966585310372)) (node (lf 5733016363414871070) (lf 8879264827995166) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 29150759) (lf 17623358165075) (lf 29150759) (lf 29150759))) (node (node (lf 20717067) (lf 210255) (lf 20717067) (lf 20717067)) (node (lf 14914706983) (lf 6415533324393496) (lf 14914706983) (lf 14914706983)) (node (lf 14112034313) (lf 6345167264046124) (lf 14112034313) (lf 14112034313)) (node (lf 34288293551) (lf 8389841758244872) (lf 34288293551) (lf 34288293551))) (node (node (lf 41758355) (lf 217471) (lf 41758355) (lf 41758355)) (node (lf 8527424343074466) (lf 17475986537500) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 43603) (lf 8738529486074926) (lf 43603) (lf 43603)) (node (lf 66974455) (lf 12113701527566) (lf 66974455) (lf 66974455))) (node (node (lf 5263725831013024772) (lf 17475986540062) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8739115545) (lf 14595394670620) (lf 8739115545) (lf 8739115545)) (node (lf 108235) (lf 8739492632498230) (lf 108235) (lf 108235)) (node (lf 6886012573489609790) (lf 12254093272100) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 18632199) (lf 212269) (lf 9020279879662642) (lf 18632199)) (node (lf 6556273527833738) (lf 11565283686424) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275686047) (lf 8951007962242078) (lf 34275686047) (lf 34275686047)) (node (lf 16267907625) (lf 7328538151626760) (lf 16267907625) (lf 16267907625))) (node (node (lf 12852749) (lf 210267) (lf 12852749) (lf 12852749)) (node (lf 32123999911) (lf 8878851705825304) (lf 32123999911) (lf 32123999911)) (node (lf 7614145052117128) (lf 8949223134881836) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28627505) (lf 5851894561392652) (lf 28627505) (lf 28627505))) (node (node (lf 29031214228) (lf 13770107686936) (lf 29031214228) (lf 29031214228)) (node (lf 10844765592773652) (lf 12804923349020) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 16796599297172) (lf 8951010109725742) (lf 16796599297172) (lf 16796599297172)) (node (lf 6777679273082794040) (lf 11289873106964) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 85543) (lf 14182429793324) (lf 85543) (lf 85543)) (node (lf 50165419) (lf 6344753068134430) (lf 50165419) (lf 50165419)) (node (lf 131280) (lf 8950049647657018) (lf 131280) (lf 131280)) (node (lf 33881721) (lf 9023576535522340) (lf 33881721) (lf 33881721)))) (node (node (node (lf 9808654857) (lf 198969) (lf 9023586199198828) (lf 9808654857)) (node (lf 10562739784406028) (lf 6344065068055576) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 33849913) (lf 8948672842192936) (lf 33849913) (lf 33849913)) (node (lf 28087851) (lf 8596412506852360) (lf 28087851) (lf 28087851))) (node (node (lf 7400970914441363) (lf 205711) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25135) (lf 7050088977301528) (lf 25135) (lf 25135)) (node (lf 62232205) (lf 7472853885685804) (lf 62232205) (lf 62232205)) (node (lf 16271074869) (lf 6204150601765900) (lf 16271074869) (lf 16271074869))) (node (node (lf 81439) (lf 24470383644) (lf 81439) (lf 81439)) (node (lf 8470687271) (lf 17478134029340) (lf 8470687271) (lf 8470687271)) (node (lf 108231) (lf 7049680418534452) (lf 108231) (lf 108231)) (node (lf 32831035) (lf 8597238751192084) (lf 32831035) (lf 32831035))) (node (node (lf 8104935117636742) (lf 14182431890484) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50686637) (lf 8878302755313694) (lf 50686637) (lf 50686637)) (node (lf 124647) (lf 7261750335934528) (lf 124647) (lf 124647)) (node (lf 197891) (lf 8390120662685734) (lf 197891) (lf 197891))))) (node (node (node (node (lf 83591) (lf 211225) (lf 13492657614896) (lf 83591)) (node (lf 14107828777) (lf 14182024780864) (lf 14107828777) (lf 14107828777)) (node (lf 8471211567) (lf 6767927609027614) (lf 8471211567) (lf 8471211567)) (node (lf 64344805) (lf 8953900622737486) (lf 64344805) (lf 64344805))) (node (node (lf 40705675) (lf 200005) (lf 40705675) (lf 40705675)) (node (lf 14911036971) (lf 6133920906631192) (lf 14911036971) (lf 14911036971)) (node (lf 28641168005) (lf 6768203829113896) (lf 28641168005) (lf 28641168005)) (node (lf 34019330733) (lf 16785836371976) (lf 34019330733) (lf 34019330733))) (node (node (lf 14592728181394) (lf 201607) (lf 14592728181394) (lf 14592728181394)) (node (lf 5516420955310679586) (lf 8954168252889112) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 14321487285390) (lf 6556823522405422) (lf 14321487285390) (lf 14321487285390)) (node (lf 8883537143515316) (lf 16374054809612) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 18979) (lf 34134096924) (lf 18979) (lf 18979)) (node (lf 8739122729) (lf 14181197181980) (lf 8739122729) (lf 8739122729)) (node (lf 111257) (lf 8953897133076532) (lf 111257) (lf 111257)) (node (lf 67500795) (lf 6274522567693348) (lf 67500795) (lf 67500795)))) (node (node (node (lf 39129733) (lf 208165) (lf 9023440707180592) (lf 39129733)) (node (lf 87595) (lf 17070130262094) (lf 87595) (lf 87595)) (node (lf 34276212411) (lf 7472302250819614) (lf 34276212411) (lf 34276212411)) (node (lf 61197991) (lf 5990982246471688) (lf 61197991) (lf 61197991))) (node (node (lf 10615537167) (lf 218447) (lf 10615537167) (lf 10615537167)) (node (lf 23802500775) (lf 7259958260816920) (lf 23802500775) (lf 23802500775)) (node (lf 5912387393181747208) (lf 7048854711065644) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 17486886587598) (lf 5850382732893196) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 48049799) (lf 21917349912) (lf 48049799) (lf 48049799)) (node (lf 92725) (lf 12529507520540) (lf 92725) (lf 92725)) (node (lf 124627) (lf 7261198164197422) (lf 124627) (lf 124627)) (node (lf 64874167) (lf 8597100506931214) (lf 64874167) (lf 64874167))) (node (node (lf 23264053893) (lf 13423427475496) (lf 23264053893) (lf 23264053893)) (node (lf 5622748059043647512) (lf 14596199980060) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 128667) (lf 8880642438765622) (lf 128667) (lf 128667)) (node (lf 34560931519) (lf 13078728568868) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 52236935) (lf 197939) (lf 17617720998968) (lf 52236935)) (node (lf 8245948290253962) (lf 12527360030744) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34275679903) (lf 8883525435584542) (lf 34275679903) (lf 34275679903)) (node (lf 33481396905) (lf 6203737748031496) (lf 33481396905) (lf 33481396905))) (node (node (lf 6665) (lf 220075) (lf 6665) (lf 6665)) (node (lf 25681546895) (lf 7260508016634904) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701662856) (lf 8949360573836332) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12956659812966448) (lf 11288799365132) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 79387) (lf 17068642594840) (lf 79387) (lf 79387)) (node (lf 64318131) (lf 14591636559900) (lf 64318131) (lf 64318131)) (node (lf 48729) (lf 8883527583068206) (lf 48729) (lf 48729)) (node (lf 33485089513) (lf 11427312061460) (lf 33485089513) (lf 33485089513))) (node (node (lf 5299825684777029154) (lf 17343525746732) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 49112731) (lf 7470652983365662) (lf 49112731) (lf 49112731)) (node (lf 51779) (lf 8880230658773050) (lf 51779) (lf 51779)) (node (lf 17346916929) (lf 8174891259944998) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 27022135941) (lf 208185) (lf 27022135941) (lf 27022135941)) (node (lf 45438629) (lf 7047752515075096) (lf 45438629) (lf 45438629)) (node (lf 34544647857) (lf 6767379195386920) (lf 34544647857) (lf 34544647857)) (node (lf 62248619) (lf 12112896221192) (lf 62248619) (lf 62248619))) (node (node (lf 11416121877) (lf 216433) (lf 11416121877) (lf 11416121877)) (node (lf 25129) (lf 8879676339552280) (lf 25129) (lf 25129)) (node (lf 62229133) (lf 7473266202549292) (lf 62229133) (lf 62229133)) (node (lf 16271067733) (lf 8315212942824460) (lf 16271067733) (lf 16271067733))) (node (node (lf 25677344399) (lf 24982090780) (lf 25677344399) (lf 25677344399)) (node (lf 5588619561984091158) (lf 13768073439260) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 102039) (lf 7050092735397940) (lf 102039) (lf 102039)) (node (lf 66451187) (lf 16375128551444) (lf 66451187) (lf 66451187))) (node (node (lf 7661178405) (lf 13426115510326) (lf 7661178405) (lf 7661178405)) (node (lf 25818654892) (lf 6556271619103774) (lf 25818654892) (lf 25818654892)) (node (lf 120515) (lf 8950600208781376) (lf 120515) (lf 120515)) (node (lf 201987) (lf 6697148158074922) (lf 201987) (lf 201987)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8899032750858e3fb83a200883ea0f88c7e1b787067569d2230681d61b39d662a28e9a372a20e190503326fa226112a1b288790313fbc13a72b8c5a759850e26f844a86b8c4626c913e74b9d5a3a68c122f5a1c673da22686c9d4e01c890a0d383e60fa80a60319c9a049a2128869d421c19d220758dca0078e128808fed884c6de04e9cae3169d6614389be112a1ae31189b244f9d2e7568e9a304a22686c9032750870688461c7112834e15fa2220e88bd62f6a1c5889c44a86c850e0d383460d29cf6748857e88883a22f58bda0f9864e885622300880260fa8bea12d621f112a1b2143834e1e4a21a73d857e88584ae2f680260e8621b1e590f9885c57e12c61b3143a1ae753834e0e7a1b20e662137488dca18ea20f38490be880d23a483503374b90321b890fb1ad9d2140cc13a14389be112a1ae753a2021ad9cae7598a8a01c9d22075863a42f8ff240c90f9880c9be112850e87dc34e316a19f1b3839d26fc13a72b850e74b834e738834226f9d66316a1f675086ee1b3839e0ea83f6118802600a808e7569c8e31aa20215a83be4218ffa42690c28829cf618ea19e748463b0758639882c1221298cd63389d5e881cf52352456b154856a73d62031e4a1ba748879673d84ba33f8d0a8739d5d860ccfe352456b14b856e15aa18187fc4b63429d6187ec3be870863987dc9be759a1f6316850e0d386ce0ea808e0278a1187dc9be759850e1b38f5223d881187cc782877d0be876d23a43b49bf738850e74ba1de74889be1b786ee750a17f0d386b685f51df840821544fca862a29d4e244809e3178949403ccfe12e4cd314b861926fdce204e9cae74b89be0fd84627568c163a68c6a3348a862a29d4e244809e317894a25a8cb2477900643da1d9334dce2143a1de748834e3349d4e0278c5e385c6b60ea4cd304e9cae01c891e24289be1189d5a31a9d2e3a68c160fd83424038ff242083be87690f23fe913e484892a3348e15876e1da74b4cd31439d2e3a6a1de7488de604e9c5a3c78cd27578d2a1ad99aa669a1eb2cb8ab1334cc523528cf233f8cd1403c90a305900d26fc13a72b850e74ba1ae753890a30b80722a2a1ea7568e9a26f908287bcff2403d13a24b49bf74b841a31a83420ef89be14b801640350fb840820d403dcae74b8616234878284090fa083900e40e61eb1438c468779d220d386b60e761e7483a1e348e9095877c34204e9cae1439d2e0758dca1b9864242f8ff244e920e877a1ae753890a30b80722a28e1224a8e923a6896a3339d59877dd2e1b98342372813a72b81d619090be3fc90ee0fd84627568e9a876e1021e1413b143834e025813a7578c52875c6ca0ea61c3421923e430413b1b2a1c27238096143834e0ea8c5e04e61d3091823609a8b320ad413b345816604e8a01873cd9275861c31b2a1c1872c01619061c70fa803612d61c30548d16025850e0d383aa3178a11450d21a45061bf759a1bb375867586dc58212b61b30259cae0239c8e017802a009890a0d38bda2f78c123118c5231683967569d5e7598a8a24b913a4508ff2400908242591c2479a1b273d8346338812213684a234b87923c7880d86cc4b614b858a161857e7589c9a7388cda31980aa0d08bd20f28dca1b7867274861af0d3809e31783a186ac08e05961a71b99d2d344cc2a01b8375053cd1205384b9868c1e2867cdd6866c7ba19d618f8639cae865dd2e1a186a27489d661eea1933168dd619d802a0ea618f02583aa2f78c5a74b9d661a29d221ee81e219d618b0ea8c52861cdae7575023408913a056820a24b51cb40091ca2f461837269d620508d0a12d617f1eaa17b19a866e00a8bde0ea61772c98ba585cc34602a85560f0616f31c8d3e7598e9674b41a73108cc1068c1a200d81a51b0cdd61b08e4585ac7721d187765485d571d3877a56e4973242807624b892675589722a29cad755dd6625c9d55457c47611a8c4633050470508cfe12f501f489922a44b501b48b9232406901e45790462618ad20a6616748ba163480915d857dce2742853273d5d5353f8ca25425cf36088ca260b4cd3334855a75889727544cd373d897273c4ccf3348bd6333615b29d8b262c16157298a1532738a3d268c5ae854498f268898e2c161533428d853c5cf163c48c0d853e1160c4a14b0b48059851c95e25883f1850de0a1519dd526fcc6a0f149b326f8ae226c4d073418d022e0613f2d182b584ed24a462517f407917d84dc95a2738a6628f61333c38f9184bca6a2e8612b7349cfe1069d0d849cd0a12f4d8f2fb8bfa3778d863e64d8b3638bea36261232d282b5847d06246f9271846c2c61e642bb1f184ba1f28b810a9c2ba2ba82a51f1c7c605284b9845c26e0b38311844c5c60fc4d3f30f8cc134ccd3234f8c0d843c2d60c1610b18a86fd841cb221d48ea91d6e1061d69b621cd9b09841d5fa571872e56a475b1d687426b7610372b828e74b60ff7589d5e3669d0983ec13204e8b8183dc1e219c60f30cf836d) (ReplayFast.packedGroup 6 0x33f87c60059c5a19183aa1ad9d2274ba1d275389e63d08d49279c9e62e050073fc90be190464704e9d0a1329cf613080160d38026027a21212e9d4e74887922428c2e2a2834a37281d6191a1ee42f4383005813a742834e0e084c286b9d4e24290060e8839e017808e0259c8e72b84ca73da2121b39d22759a1c674b50070e084c286b9d4e242801604e9d0a3048c523169d5e75984e6723a19e1b286b672b9d2274b8a8a01c9005883dc8e04e81c274262030328b0587ac0d22c151473e08d81118cc7233143a745191ee48543831189d6604e9d0a0d39c5a0e986ca72b9d2e0e0808e14683a286b8c467539d5a2a2843e3a698e287a98e50e0c3a674b86b674886ca72b8462759801672380620e0a1ae753a1d3242a1c730b8a8a401c92e083c1d6372834a44e91463fc900642f9036485820e19043830e986ca72b86b674881d61189d66372834a74b801604e84fe14787ee73d83827578ce2048849e42790024318646190a21a1b99d428719ce1083ce121d4820d871dd0a83f860217f85c263f43a704e9d0a89483a5867c34e023851a0e643a71189d668959d4e30b890a0d3839e0e984fe146851e017809673d83827239d5e72b83460488ce22a2849e24b909648e9139865c0c60fa502314b813a742834e15285467589c9a306c142849464b31f9d59118cc5a0d38462867438373d813a742a15e14e83820319c990e0dcf604e9d0a0d3852e857853e0fa8c8675840170e08c1a0059d66118c51e118401719f83820d3a1c60e9809672b808e723805e00a8c1a130a256753890a86580161e4813a30b8696748866a13f851e88c9cf61928122127a1e240861c7314a1c5306c38219f834e0e78c52306438386580161e4867e0d3838274ba236748a19275986a287461930d3a191874dcae02581e20ea8bde19d617b0d3a1790e0dd2e0e0a1b31479d5d0e0e1b2748a196005879219f838275986a28749cad0e0e1b2748838219f813a7428dd688361b374b868a759a19613084fe005862a73d851a72381221479d5e1e59d420e0867e04e9d0a8809cf633883f67429ce2857849e4268ffa421a1b20ef83ba2fb8bfa31b80aa7589c9a36c85ca88f619b48e9081865c34673d84fe0d29d220d19cf619f834e8659cae02581e20ea8bde866401719f813a742834e005a25a130839e0e68c520239d5e1399c8d896c67e005834e8968c52147839d896c67e005a256753890a0d39d5e1189d66308864a30684fe73da1c60e9805e02380967239cae048902287884a1871dd5e04e9d0a311a1c5895c34e0278c5e0e96227308890a01a892e3828d2d306c462759867e0d3839a025a22672b464b757867e0d38ce273d84fe86b839a0238a11118c13a3169d5e7428dae36ca0fe7569d6a31c8ec6331401719f8462748a25a74b868a895a2367599cf60e0851e8879d5e426909e3fe900242190c60fd813a7428dae36c9d5a75a84523069ce237186e619280160ee62674009089475c34e0ea8c5e3148a11405cbd240591d5898c08e0ea625f130813a742834e00981360ea9c8e31484e6757623719f834e1a1868a72ba236759625b1189d2219f813a742834e896a15e1149d2e75686861a29cae759809631683aa861c51e861625b74ba25719f834e1a1868a72b9d6613fa2370258c5a0ea4a9f2a78aa22c189b2320c9160328a363208965118c67e04e9d0a0d3846272b809688d83aa894cc46314a186756624f133a24b1ee9cf5891cce2126623788d9d2d890cdb688fcd823e09d6988de23613f9cf6130846272b81e202583f619f813a742834e88fa0f63759d66146851e1ea87da1fa9c8e7579d4208d812214d88d60a184964258ff243b8dae756845273886ee6d98dfa1e2623f147a23d33eccf633e8b8188fc4fe73d813a88ca21e4268ffa44690963fc90ee1b7a2361189cae07880960fd867e7429d5e1ea87da1fa9d4208d88d621a82863d6878a36c8e923fa9d6988ec92a753621f130813a8879d0988cdcf688c9d0988dc46272b867e874623385785361c19d41874c1e20d3866a025a1d188bc91a2e0622b09f8725118c46273d84fe865c34e19fa195884c08e723802604e9d0a0d384e6757900f1ee900d118c67e11886de884a222759a2271a89d2d888c34e3168dd60ea802a19c4463118a2138849d2d887c9be1269c8e338852275762130e0867e04e9d0a1a89d661478dd6757a20f86ca203114a1c736b9d5986cdd0a11d8c1a863cdb275a4c1b3d28ec638f446374b86a21189d6526fc1221328495118c3f619f813a742834e31683aa00a805e023809e86e9c8e75387aa04884ca2429d4214d8496425909a3fc8ffa421846273884527568c1a408446324283be2ec9021112ccf2757413b0d3850e74b813a72b89be19f868686386a286c9d2273d9d660fd844a1188dd60d18c5a7389d5a0ea8c6a00a808e86e867272387921ea86de750856a0efa20a40cd0863fbd23e42649bf04e9cae1439d2e0d389be112a1ae753a1b2)) (q (ReplayFast.packedGroup 6 0x27809631c9c8e7539cae457812226f896a12787922eda19224a8a8a75940a70e0813a11d8c460e2a15e01c80160d380a60ed86b665b83aa172808e87e43b7029838274b8e1601c80160ed84921f3999d124c13a0e2a15e0e080a601c801638584921f3c386059a20d1b0c34642090960f08523004849d124d96e220887685e43b704e9d0a23488ea75a86b61ea88023d3a0fd029c0a604e9d0a83f852287440a70e0806204e847674b838a8579ce273d834601c83f631c80a61b783be4218ffa426a21e1e483b672681261278ce2757852287e43b71b783820de838a04ea15e0059d0a0d385ca30688e6689803a222887219d40a704e838a8579cf60d180a688783b612487cd0edc38a04ea15e73d834686c80a70e0813a11d80620e29ce273d83f64268ffa421a17272685ca0e0837a04e9d0a0d3851e1ea9d5e19b8bfa863406304e9d2e0e2a15e7389cf60d18bc22f286c202986de1b983b674887ce42790023ff851a4759c8e07481e2048801e0189cad1f3c38a73d834601c837e12740a71b0838a73d80a60dfc1221469c8d029c3821b0837a0df9ce231b9d623188bca2f08bb274b8e160e2813a8579cf60d180720fd8016742834e872849e74890964268ff23fe90ee44e90860ee800202980aa7268c1a75088d61f387821df9cae3a482860788242457805a2a1896a244a239306ce160e2813a857801674285ca68788e6689888606547cf07c838a04ea15e73d83460e083f601c8bc212790963fc90ee74b801674288d630646c37388c6e7588c622f28bc22ec838204e84763119d2e0e2a15e73d834601c83f60059d0a1f3805e023809e0258386723a1fa7539cae65b8122172a1ca1279d42748909623586ee3fc90ee44e87823a4915e25a892a2a18a8a1b09d651f3cbc60e0813a11d8c460e2a15e7389cf60d183f6005834e0ea90fa1ad8f427489cae87281d600487cd869c3221df50fb04e9d2e0e084763119ce20d383aa1b990f9385e1a6748a1f2009813a0e0834e11d8c46385624f75885ca72661a787c811a0e2813a8579ce273d834601c801686990863fe909a430849e2f38ce27578c523d09cae74b81d61b98641869c11a872838a04ea15e86961cb0e2813a8579ce273d834601c83820fd80162f08bc6127909a4278ffa4009d2e42190c61b9a1ca0ee61a77389cf60d183820fda1a60ef62330e29cf60d1a1b301c849e338a1b1884d09e899a17187cc13a742851a874c1c272351d70e0837a04e9ce20059d0a0d3866a1f687aa7509d2e23586ee6b350233399d61306e1021df48732fe8d811f3c64287083b9197c1ba742438b0e083f6005813a742834e74b84fe475838a19788d67508f421eb86ce1ad9cae7599d220758dca0d2a23273890221b986424308ffa42183be0ee8c6e02a9d6272685b6306465f04e9d0a87c865e8749ce1197c65e75084fe74b813a0d388721b99d221f3a21212b84ba16da23f33fa0fd21cc13a742a1f21979d4204e887216da23e83f48731979d4213f807204e9d0a0d384ae12d8d0a758854a65e887265c6233884a1d30e0845275684fe04e9d0a0d38dae3689d5e7588cfe16b84b5197e2120e091d60e284fe01c813a742834e87493a288f9d5e83f8dae3429d5a12e8c72303865e114881674b9ce21bba23266d623f0e091d60e284fe0d38cfe12e87e6352621304e9d0a87cc136050a1f1874c13a884a1d20e091d60e184fe04e9d0a0d384b683f85ba059a1f188dc1ae72362130e091d60e284fe0d38cfe12e87de35251d713f9d2e01c801604e9d0a0d391d688d8c460ea808e87e85ba16c9d42235999e83f8cfe35287de8846237475838204e9d0a756847616b8645475c4fe04e834e47584b633fa1d1475c4fe475618f863914731c914588cce7e1c661f387c9c8d87bc52e87580aa750a1ee0f051d70098136475621300984b987edc8e04e9d0a87cc1ae72642bb0d0852e0ef83c21bc80aa75085b2726407374b813a74280723149d5e1339cf62f684c20d384e6723813612e87ae750a24e748879212d8c5a7598c4675683820fd80163a682ba23586e287c61ef31b85b675861d714b83421bb83be0ee8c6e02a9d6216e9c99191cda275842bb0d28dca191863d083cf1e3524073130813a7428f4272b820e01880727239d4e27f9d5e1339cf604e834e716813627f82b9191c6e21b99d421699ce1083c4c23d09cae04e9d0a0d3864675784e61339c8e73d808e0ea86b674886ce7599d2e04d813a0d39c5a0838a8a875420f7578c2204d801604e834e716820e42fa1d775382bb27a82ba874cd0a83f46471308f4272b80160d38646723808e0ea86ce1ad9d667489d2e86789fe7538c2e08390bd871c1ba726619f2a289fe75350bf2428c2e2a2892d191c4c23d09cae0e083f6005813a742834e1329cf633f864675986ce0eaa25e88484b612e9d2214b87921eb834a0759d4206b9c9a16e85aa7589ce231b86f287e4f430d380968754647130813a74284ca73d834e) (ReplayFast.packedGroup 6 0x13d9cf6130833e339855a074923a41a86c655d872e0da851630a9d5d1b1dd2e0059cc20cf87361d0a1020da9a261b18c6128ddd6a40186de04e84f673d82fe84087aa078835a1ae86690bfdd2e23b859a0059cc20ff83ae716957654a855a11c9d6231c8d823618f8628d900e53e82fe2c18b3a2cda16e57e500f0c694c5401c8fe2eb50030cb96953ffdd2e0d687821df8e968409d663fec1e21b1a1b93fcc33e3078e9e0da87823fbd06e48f90f104ec13a1b0c5127234213049855612741d31568c6e1b0415b23f861d04ec13a1459d5d04ec4f673d81220059cc20198cd62fa84c20d6833e30a815a1e487aa1289d424279096486923a41c813a0db852e15785520fd9c9a8659ce1056c15a0848bfa0d686761ae81d12f3ce9a1e0421307881d30b99cad056c01613d9cc230a9cf60198cd62fe84c274b835a0cf815a2a18fee3fc867607481e272b869a2f382113fcc12201984c20cf87921f684a2427921a41c83760db87561d894c53fbca860059cc201984c20cf867e1ae837672b907647b9036477415b13d9cf604884c20569d2d32fcb4232f8ed9056c0167308c2a0198cd62fe8bda0cf815a409902a48691ba41c91ea0dd8d2e19f869e3c78e4a7594f430cf83fe15b83bd3b8c016730857e1609ce275083fe8754ed354f97ce0c596a1385cbc20f2492f242892d34cc2f2219497325c9d4d32ce1e241a4c670059cc2134a249318cc327594c1b8669069305c9ee2e04bcf40e837646e90792f2cce2048813a878849d27ac9ea2e04963258805924ac90a2a2892923ac35a2fa8bfa0fc887700e8679112c35a14b844a14fc03601183f22fb8679112c52e0d6853e0fc803a031867a7268bfa14e844914fc52e2fa8c8612f9d6214f9cf521cc1e20d68016730833e83d86761b787921ee83ba73d90863fb8495191c35a0059cc213084de13184e27239cf67578136403451f0059cc2017807601b9d4e72b8aa20788245124c01673080760199d4e27f9c8d11dd096420849a1258bc200483c1114c01673084c213184ba73d444b12f9cf504ec1220059cc2019833e41a813a1278bb6338a0f275785161f3413b4279002431813a738909a3fe908641a801673080667508016730833e112a0f22ec83be1bb9d2d112c01673083b70ff9d2d04ed13a41a80167308066750835204e9d5a31f83b6748844a19f845283c8476753851e757849275383f637586451f3dd0a1089d2d191cc3a2428cc63328eca25a89ae24a89162a18d32392451f2428016730906a019a0f20fd91e244e8ce28898926759896a30f8cc911dc67e0059cc211d9d6674b869a72b81e20268aa209144770058476730449375984771a79d2d114c67e0059cc23048c2a30c8c367579d667538dd62448d323928aa274b869a72b444b31f83520059cc20cf9c5a0dd83663048c3230d83f67599d4e3318cca3af898e1c380ce0fb43b741a801673080660cf87960df83762ee838b18f83831b89d2d0dfc01673082df1a09d2d04ed06a0059cc20198c1e83c807310c9d2d018cdd683d40170e080160188452756813a8619d09005c0620e29cf601c801604e9d0a0d382de3358ce23399d5e7588c52321837e0ea8022023a1fa171a11265b848e14d999a75088a2360437f018838a73d82de3399d623218cd62f083821149d5a74b813a74286b6748844a1b89d42170a2410b7c382018845275682de3199d6201c801604e9d0a0d383b60df996e171a1fa023a1890dfc38a73d813a0df9d090edc38a73d813a742837e0e0806274b845275686ce7598e9a1ad9d220b78c66758807204e9d0a0ed9d42170998a11d88fa239997911dced22b98ee10edc38274b838a73d834601c83f6005813a74288d688686e2126878287690950b7c38a73d813a74282de75085360ed86b611d9d210edc3820189d2e04e9d0a0b79d42235838a73d85361149d5a0d180720fd801665b83ce66586e2748a17a8888792759849a5a98e9a4258ff243b832e1e342df0b783b5112c38a73d834600586ca1b39cae75981d6372900611243b701883b674883821149d5a01c801604e9d0a11d996e170864511dc3820188452756838a73d834601c86ca1b39cae7598dca305844a3fc9096470849e0068bd1112c3820189d2e1149d5a3a68c160fd8016476920e32c8e1225a913d0edc70685f437f14d9d420b7c0620e29cf604e9d0a14f9d62321852e0e084527568dae112a241029c2de0b68059018c38a04ea15e7389cf60d183820fd9d2e11d8c4601880a674886e60ef90863fe909a430837e0e29cf60d18072005834e3d09cae07586422f38dca1279d6604886ce8989c8d0dfc38a73d837e88c40a70189d2e0e2813a8579ce273d834601c83820fd80a675086ee0ef90863fe909a0ed851a1479c8e7578122338849d0edc6b60e083f674b9ce20299d421bb801604e9d0a235838a73d834685780620ef90823fc90ee1e08e9201c90863fe909a44e8476311834e4e6996e0ea85ce017808e))) (q (q (ReplayFast.packedGroup 6 0x73083fe73884327568c7e21d813a2309d5e3188c3a3328b423e186be3b590072408ffb3d3880921dc35a376871221d83ed3e1c35a377880e3d48ed6376871219b4ddf2408f4e2004d5f0d681e21ae8bca19d8bfa3768d4a3d38ed5156c20e0569d420059cc21569cf635784d67578dde383d51e0cb9679377dd2e236870a1ae906e48f90f28408bb654a8dab2409d69357c15a04e95166338a431aea101156dd4204e9d2e0d68016730855a2908ee212b84b204d8cfe72384ea7574a430d6813a053820e05680167309082421923a48f906a471870a547a1020788bca19d9d662fe8dc63778dda30c84b24e18016730833e15f85861629ce27588a4231b991a3e68bd235799251c2c016730833e1af86ba7599cae30c806e0dc455b056813a74b835a1568ee2420923a41a86c1156d8ca12b84b215a80362fa83ea73844a303183f1083dd4274b801673084a2757855a738820e0fd84327568c3a31f8cca0d682a684f81e21ae826a19a420f74b813a1c29d6a0a1815a0d680167308bb643c923e48482a607886ba2f286767598bde2fe8dc630c8e960838e0d318cc3a2f3cc7e1168cc51c2c9021c24bb774b88de1e38e923a78e967569d6630e86be3758f5238f470b3d388021ae82a5156c286056813a74b835a0059cc20ff86ee15a855a000c33e43b90f648e91ee42090760ef83ba2ec80020dc44a30569d4204e9d2e0d68016730833e30a84a275688c21c290ee43d923a47b908241d836a0dc88220009ce21bb856a0ee48c30059cc2345815a04e9d2e0d6833e0fd83fe7388c7e28d9c9a20888c273d8ce2049855e127909e48690723449cae07886ba2f286761ff880e37789023d548c315f84ae00d83e9208c01673084d613a9cf6723857e04d84ad1c2dd421289d5a0a1870a0059cc230a82860569d4274b835a0cf836a41a923a42090962089cf6338855a1b786ee7388c7e1168a360f99c9a14b82fd208c2860569d4204e9d2e0d68ee212b84b200d8026011804e0508bfa342867a7269d621b7826a15d877e853997620897cd1c2c016730815a04e9d2e0d684d613a9cf6723813612b857e73886ee156c8da1df44a30a1815a04e9d2e0d68016730843212884d613a9cf6723813612b8ee215f9082738923a1bb90ee1df87862348559128dd2e0059cc210c8c2a0a1815a0cf836a41b923e43c84a20a9455b74b8e9e3a69d6a75986be3d28801128dd2e0059cc210c815a0d681e21ae8bca19a9d661b78e9a1e1415b74b80161c29cc104edd2e0059cc20cf84c204e828613d85161449cf67579c8e30a8ce201981221569d5a10c836e41a906e48e923e42590f212784a21e4815a750883e207877e1c2c69a1a79cae2f29d65056c4f673d851272381221308016730833e1459d5e338806630a9d2e1569d5a10c836e41a923a42584a21e4849e14b88f63649d6236a9d6a3e088c61c18159156c8c213d9cf61449c8e048801673080661459d5e3388c2a04e84c274b833e716855a1ea88f61b19ce20ff836e41a907241e923a48691ba42581d2479914a1279d6214b8c721c28bb67538d2e3c788061af86ba75990be72b4bb7310898e34b8f1e33088062d286ba0ac46c70d6870631f845a16383e5156c4f673d835a75086c61569ce21578bb5230c4f673d813a0d68ae62c08dda0ac81e21ae867683d87aa1c486c6738470b098870a2304bcb0d68ff92edca3672647573158e3d074cce607445677589c9a155cce615982ff049849d04ec13a13d9cf614485560489c8d04ec2fe738813a0318592192875528dc59231f845a865464b74b835a0059cc20fd843219283e91d5c4f673d851272381220059cc201985167578ce230a82fe738813a16480c61309d2e0d6833e0db906a41b923a48f909643c84a21e48756750883e158881e7588c860fca1961c3845a7568a362eda1ba759869e2f34bb774b867e1af87823a69d6528dc04607a830606547571459d5e0bf9ce204e8592031835a1c183e20fc845a321a1ce756413b0bf9ce204e84f673d835a726875614b855e1599d42758870621ccc860fc80d28548d851d5c4f673d812615546c30059cc20cf86c1155c2fe73884f673d84c274b8016730833e14585121569d5e723858e1c188f630a8ce2019849e427921a41c83760db87561cc9a410bfc4f673d84c274b801673083fe1b182fe726812615580aa084867e1a6869e72b9d663758871084c0aa155833e28d83c22ec8bc20da8cb20844a370cf9082421923a48f906a426836a2ed82111b1dd4215485591b0c36a0d98c2a1249d5d156c4c20059cc20cf85161449d5e2f29c8d0bfdd2e0059cc20ff83ae04e84f673d84c20d6833e40186c61569d6228d9d6a14585121ea9d5e7238c2a019836e41b923e43c82fe23ba1023ff81e21ae869e86f455b74b801673083fe130833e339855a31b83be421923e426849e04886c128dc59a31846c716690060eb813a0058a361b19d62318d146056c47205646c774b801673083fe) (ReplayFast.packedGroup 6 0x750806274285360059cc213187920cf9c5a1f087be08380ce04e420f0189d0a0059cc21319d2e108833e716867e1a79d6614781e60db80cf41a923a42589be89180ce72341e70059cc2716897104edd2e0059cc20189d0a108870a2304063018813a1ea815904ec0621ea806204e88f607986ba1ff41e701888f60059cc20839c8e0cf9cae0799d6a14f9d5e13a8d1241a923a4209096290455b0528b8114fc06223d813a3fe41e701888f604e87fe0799d2e1af870a759906e3a5923e43c855d083c1e6018813a74b835a0059cc2083815a14f9cf615684d675788f61ff86be1c286ba759906e48f90f24019d6a3a5855d158d0be753455f74ba10223b878d156c35a04e8062083853e73d815a0798016730855a163859a7388212726455b018813a23d861914fc13686d42b30d6853d083c7aa01841e70189d2e0059cc20ff843273886c67564063083806289240cf3059d5d018c20e0188c6672380167309c5a1359d5e1f087be30540630838792750813a74b835a0059cc20ac88d201886de198864e19980ce1a6869e72b9d6686887c224087de73d9d6a079855a183855e738870e1c48596164a10e3e39d627268f5e0bc97f1157c33e0ff847663a855e59c455b75080620838662193866674b801673080ce1a69cae1a79d660ac87de0d6a1a273d81e62409d6a1f086de234879204e833e5a8998e1569ce20ff8476157d23a43b8fba0cb8789156c70e1c4a10e3e38ed2664a1223e89989079c13a0d69c5a15a855e1589ce27269d621c3871228d8a9e08fa12239040cf083806219386de0ac88d274b80ce07988c241b923e43c832e1df41e7083806219386de0ac8792750813a74b835a0059cc20cf83fe10c9ce27568a3672681e614b857e73d81260bf849644891ee42842ff2348d31079dd2e0059cc20ff9ce20d6864a65b8036157857687f9cf5033c20e018864e04e96a5018c2b2033860e0839d4204e9d2e0d687d6018999665b86ee216885673899ae5f482d60bf867207983050bfc35a2fb8dda36383f227380c60348a3d018dd2e0d680160189cc1033c2b2083813a03387d674b835a0059cc201898cd033dd2e0d680167309c5a0ff84327389d5a31f83ee00e80d203387d619c8bde3768cca3318b422c142b304e82fe15686161ae8016730813a75082fe156876e7598c32185867e083879274b833e72b806e1ee837673d906a48e909620898da634874620b874263997a654582622d282b1208dd2e0d68016730833e0ff84327389d5a31f8a360f99c9a14b8126125476f1af861774b835a0059cc2018999e665873e633455b0bf820e750813a74b835a0059cc2193855a66798ce1db87720ff843255099aa7389d5a1f087be09a8e7628d86160c485965f48f9a20e99ad156c20e19382fe750813a74b835a0059cc21a6869e72b9d6686887c273d88da63683fe10c87667389d5a678871228d8ec63e39c9a75a99ea1578f5e65e859675842ff0838792750813a74b835a0059cc20cf9c5a0fd82fe73d855a73886ee15a847648e906a208864e230869e759851e1f087be0db897330d8c2a75389e675748c30059cc20cf836a0d98c321479d65208dd2e23699b5156c3f60bf9cf6083879274b835a0059cc20cf845a7568c1e156852e0f385967588ce6126909e48690720da867e018c69a1a79cae0189d65156c0167309d5a30782fe73d820e750813a74b855a193870e1c488da667997a1a79d661f088223e399ea218a10e5f748233d28811156c7927509d2e0d68016730833e15683f23219d623398562126997a65c909e1cb921a41c8369156dd4203180ce726855e65e997220b97ce1ef83110bfc7ba083c0167309d4215688c27568c1e11c83f6083815a04e9d2e3e1906a48e9096208897275782fe2ed996e666883e2078ff236a999d2edc15a0059cc27568c1e3e1906e48f90f274b86be1ae9d663a68bb6234a1021e34bb7756815a0059cc23078f8641a923a42582fe04e86190bfc016730833e14b857e1649cf67268ce20bf4a4304e8016730833e2909cf63388122334849d290c13a74b8ee21864973208815a083855a0fd80167309d422309d5a3078f8641b923e43c813a74b89721ae900675aa1022ed49730fd80167308dde6669d6a2378ff2667883e183996d208c15a083855a0fd80167309d422309d5a3078f8641e91ba452847204e835a2089d5e3719cf61349c8e2908dde1af86ba27f8971290c016730835a04e855a75088c211c88227578dc673d84d22909c8d371ccfe8854a437509d2e75a88de056855a2309d5a3a783f608380167308c1e3e1906e48f90f21e086de2ed907647b9216290815a0d6866e19a8dc637581e27599cae8678e113e1c016730833e1c28372017806e72b81e208d48c30fd815a04e9d2e0d68016730845a73886ee15a80022309d6a2378ffd230c15a04e8902230908248e906a1c287fd230c016730833e0ef83ba31b80aa7589c9a21dc5a2186455b750855a74b8016)) (q (ReplayFast.packedGroup 6 0x1e58126129909e48690c60b7863d01cc07275781ae04e9d6106bc00e750852e0019d220059cc20cf858a16585a273d9ce272681d21bc80aa427a2660f2413b01c9d5e0039d4214b80067488016730833e04e923e41b909a43081d273d858615f9c9a73880aa1bc83ca422921a4478d9675a81ae1e48f4a24084f620241af0019d220039d4215f9ce21bc8586726852e0059cc20cf82fe08384c23d281ae18e9cae1b48811083c57e73881e774b8006748801673086820ff86c1074c33e1e584d689141970039d4214b800674886e23b888de73d879621a413b01c9d5e04e8d9675a413b421800e7508016730813a7568c3e3b19d2e1288bce738413b42180727579d2e0039d4214b80067488016730833e1a08ee210c9cf61e584d68918cb20da40730039d4214b80067488016730833e1248c4a04e9d5a1458f528609cf61e5819673885961649d627268126129909e48690723679d6a24080720059cc20cf837206bc67e20441970039d420019d22312813a75684921458f528609cf61e5852e0059cc20cf86f210183be420908648e923e41a909a0dca20a129868e723811a72b815b022816504ecc4a124800e750852e0019d220059cc20cf85163d48d4a33f9cf61e580ce72384d2882909e48690720b78375033c5163128f523528cf633f8c022fa800e0019c5a27fa0fa0339ce2318845a3af8eca33289ae2bf80d21c783ed033c00e75080067489cf61e5852e0059cc20cf86f2059808a72b868e18e90ca47b908e428801b0f28012129400f003801673087ce0038016730858e0ed9ce1003c0067488016730833e0039ce216385a617085be7429cf67589c9a1318556427921a41c8019018c016730833e0db849283f400f0019d220059cc20189cf60039d5e13580cd003c06273d852e0059cc20cf800e1e4813a1319d0a166859e7269d620498ce631ba212129413b00387b61ec87920189cf614b8016730833e11d923a41a81e6124836d003c0067488016730800e033c2de0189cf60059cc21b0821241a9c9a48e85ca0749d61003c06273d80067488016730833e13084c6742859a16788f67269d623398c6e85c9082421923a48f906a47180ce04e9d6630c8dca0dc800e2f4413b3d48809033c0067488016730867e1a488023d49d65018c0067488016730835616085b67429d6231b82ba420923a41a806213784e27239d5e1eb8509018c0067488016730801b0b786c1001c016730833e74b80627428422033815a006813a41a923a4208006738819606b9d420839cf616ca1ee726420f06b9d42065800673880ce056801a04e906a48e9d2e0059cc20189d0a10881d2084a24d06bc19614b800673880ce056801a04e906a48e90964209d2e0059cc20189d0a108833e1bba1d60ef83ba73d8bc21484197001801a033815a74b801673080627428422147846a85788e615a4007033815a006813a41a923a42580620d68016730833e0019d421c1819623a82b208384be7269cf6155887275841970019d42033815a006813a41a923a4258016730833e16985c216f856673d4007033815a006813a41a923a42580167308062742835a0cf81961b7844a0019c8e06b9c9a08385c616a9d6273d8ce6048849d083c0c6083847a0f8400774b80167308062742842203381961b7844a235801a056835a001856a11e820e871401b018864674240070189d0a03381961b7844a0568016730833e04e906a41e923a46e9096452853e73d855e72685c6758a0fe0068ce63688da61279d5a75a80061498c3a3b18ece7598d5e27f856272b455f018865d14fc0ce018835a16b8575065c062033835a065853e73d85aa16b9c9a1579c8e15dc50a83f455f01881ae742450b33f813614284b914fc19614b9d2e0189d0a23580ce05680167308422131813a41a906e41e923a48f91ba42590f245287823a4801a171a1c5006dd0a0059cc2131833e758a0fe3398da21279d5a001801a0488c7e30e9c8e330896a27f9d4e30d8925065dd2e0189d0a23580ce056801673084220cf851e73d84c614d813a41a906e48e923e42590f21e08e921578196758a0fe3398556368849e7269d5a04880c60678c7e30e9c8e330895a27b8a39065c55e74b8016730806274284221479cf614d88d613180ce056813a41b923e43c87823a4907a46e914a41a923a44590960d6833e7168c8614f9d5e30a8dae3389d5a1278006006812672680c608381961c387120bb886e3d68d822f68cc225a898e2499d4d14fcc860189d0a1479cf614d9d2e235801673084c610880ce056813a41b923e43c877e41a923a4458cf214f456b63298f21fb98fd157c062742851e73d853674b88d60059cc21318422033815a04e906e48f90f21df906a48e9116425833e046849e3358ce67588c8614fcd823d6832221b451f0189d0a1479c9a14f813688d453f03380620d6a12688f84bd147c0ce018835a0509046849a0fd033c0ce89244a31bb8c6e3d0420f31f84a1033c7aa) (ReplayFast.packedGroup 6 0x2f0c23208880592efc27a2eec2d60c44bb73288985263cb86263471b49292211c5c7162c087192ecd05246f9255263ceea3968a6e2c48df62634aaf3bb8aa737e8f2d1c2c70a3a84a9f3a189ed290c26a27fcb320ab49ef3f387cd279ca6e37d8a9526fc8a2125498f2a5918a465924a46f922249992563a88f623648f2525ce13a48847c33808ea918cd6721f0967218c832e545463318c827a4de937e2cf833663682b60ab807e19c413b396813925bc6fe23bc79a23ad0e2237d24a44144773ba8475235d26243748c335b886921cc4a6487486f498919e2b6486b39e8e82303486744d913120bd26e208d20245e47cf3be8f8d1f2c0e673f463359c86321f0c31a5e947bb398873a842476f2e386c337d8f2d18cd67263486322c28aea2b9876e636864a6358b362cf8b2663795166388a6e07f86c263b8fda17646c31b098e61d482523988b963bc88461ee8f66497926a498922a487903e4688eb20a6896e2b647bb1b08fae639476f0cc8b3e545463359c98d218c876e63b8fda2ea476f1b098e63988b961ec98ea3ba8b8e3e8832e545826219298d62118f664979266498924a49091063cb878e3798df61db98cd1eccfe22ea478f18aa1191e2c8ae84347833f28ba91dbd8e21c4ca7608b8aad1c3cb1a3288eb1157cb96218855d1c2cace261470739d8ed51b1d0f62f491ee47346c30e2863119cc88619780b20c342ff3f982fd197c88614f80ce0b38059192c87a8434647016863f0b4830118ed1364194633636833659c461739c8e6a30341af06b925d176c8963e38b7e0c145c33c28f0630345bf3c388ae3e645b329d8aad16bc9322a945a72708a0d045ca762a941130448022045457f35b8d7630345772ce8fd22ea45673bb8f2d158cb4a0ab455f3558f69155c7361bf453f221852309e8305147cb4a0ac450b3e7836113ed13643a44a7498925d126ce7609e8497193871d124cb9639988323d944772e58e662178f650edcb2e0ed445b399883204e445325689b9112d24a49143cb493837e2a543bb4638f2e48a924d0edcfe62ea438b3f983610e0cb4a0b7437f48a918d0ddc89e09ea10d04ecb963ba8faa04e8f660dbd2460dad24a49941e72ce81e50d8cb3a2ea42ff2d28ba90b7c2620ab42bb31c8f890acc26a0ab421346f9061083d24a41341e73f78ba906bd26244a419709a8e861c7413b3ea81273ba8f2d047c26284340cf0b4830501cc0760db401b24c8aa9005cc8e3228b05003cd0a360400b3a18f8d001c0167309c5a0029d0a00184c213184e21379cf67579c8e0d58cfe14287c61f28c15001c072006800a742800e750852e0019d220059cc274b86e210888d61b0906a41b923a48f911643ca1a62194073001837e7484063022a0fa059401b0029d0a0039d420019d221e59cf600685aa726a2360039d420019d221e59cf600685ae0d587920028575006c00e7508006748879673d83561e4800a742852e0059cc20cf9ce21bc83fa0069c9a16e9d6231b83be420923a41a8072723850a7578c2a138806101cc01673084de079401b0029d0a0059cc273883fa0019d220039d421bc879673d879214b833e05a80aa17583ba3429082421923a48f906a3fd801a1b0863201c9c8e019811e0db8bbe00740730d5813614084b9006c3560059cc2137845204d9c8d002c00e750852e0019d220059cc20cf8072759869230c8dca006879673d858615f858a7269ce275880aa1bc8c6e0f29082421923a48f906a430864200283b60dc401b0019d2201c9d66372801673086920039d4214b833e0339cf60069ce2164813a7268126129909e48690c60e2401b0339cf60019d2201c9d66372801673086920039d4214b833e1bc863e43291ee42390a20659c9a1689d623398c6e006419704980aa38584a5033c00674880727598dca0059cc21a4800e750852e0cf858615f858a7269ce275886f202a8c6e18fa1c20f240730059cc206b80723048c2a75780ce13e8cfe88140cf06b80720039d4214b800674880167309cf61e58196726859273880ce1bc909e486820d033c00e750800674887960059cc206b80723079d5a30a9d5e2ec852e0cf849a13480ce723420f2ee8bb20cf908a43183be0d8863d065c00e75080067489cf61e5820e758801673081ae01c8c1e7568c2a757852e0cf816a04985da1298c62427909a3b1921a48f9d2e75a908a4468f5e065420f06b80722ec800e750852e0019d220059cc20cf858a16585a273d9ce272687961bc80aa04983ca40c84a506bc00e750852e0019d220059cc20cf8cd62f0813a73886f20839d6216285a206b9cf67269d5e1e580aa0498c4a0f2908648f909a12584c2881420f3358ce63369cf675784fa074cc4a881413b15f85964089cf501cc00e750800674880720e0800e750852e0019d220059cc20cf813a758858a16585a273d9ce2726879602a8126129909e486908a0ed83b904ecbc60039d4214b80067488016730833e31b9ce215f859273d9c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x22e871d48ec152283522b3a188ba3e6522702c8109486cfba3ba91ef39691ed485c8ae4825213042920f00e8235482cf0e3e35207208905d480cee63be91ee67a51ff3558f6947bcd523d851eb021807a28449d32748c0d478c8b245b51df39f865637851db28691d72d78f61474cada8588985473d2661129179471cb221da9039470ceea3968f6146fc04608d4ff71d48ff546ec95228751b737d870b328870946ccace3a851af3128d4946ac9d22e04f4743a89323d151a7289882e3da517f45f92052edc9522ed51a309b8059467ce5a465ceea3d9518f0c082d62314e7b2738a39393cd5a2894e433938bde3904d073418d852f4ce7a2f4518b3bc8f65459cfca459517b2e3856545bc3ce1c9516b0f4a229458d1623a84c5f0278c5e0ea51673a187cd458cace25d4f8b3be8f89456c64e1c5514f2d78f31452cd562168f6d451c3ce1c5455f3ba855d44fce763b6513b01f80862aa513709f913302f8b05449c9420454cf33eb8cf1197c27a197467309e86713fcc4323fc501b2c79019263cfae263500f0c8900d01ccc3601c4c27309892d448c7727554d130cf8d11190c35284443c30d286410d0c3420f043bf0d083bd127c346127492724289252a6ca6e2a64a1f2e48a1d2a5ca6e2a54a8f29b8a8d3d9cb963d942f72e682f53dacb963da4f632e58f613dccb963dc4a272e48a25286cb922864a232e48a210dcc33e0dc43670cf8365444d13644450db44d90d92dad1be2da50ef46f90ed414d1be414511f46f916141bd23e41b50b348090b143cd22a43c511b48a9225434d22a43450fb49290f9433d24a43350af49290ad373d26237351074989105440d2624405117449914d272d1ba27250f747b90f540dd1ee40d4dcf4828dcd2f4d1d22f44b6b46d8b69441d1ae2da50fb46c8b692b6d1a62b650f34688ad943bd1aa2b649cb45a89c9404d166272401f404801d0f1cc6a0d083c543acb2a16b50e309883053dbcb963db50df398a105432c35286550c70d6a1b9430c35285149a332189a142fc35684943ab0d383a9252c9122524de329f8de11f1c3561f141ef2a081ed0e7c34e0e743a30d383a10e6c34e0e643ef0d483ed0fcc3520fc44af0d584ad0fac3520fa43e70d483e50f8c3520f84ab729d8ab52aaca762aa4ab329d8ab1259c91625944bf0d584bd12cc35612c44bb0d584b912dc35612d46770d6867519ec35a19e466b0d6866919bc35a19b50bb0d6a0f542dc26a84850432cd90412efc89e2ef4a9f2228a9d28dc35228d414f0d5814d428c25e0aa509b2cd8ba9425c086281508f2578b05422c9ce28250830b588a60c2507b21c8ea93d1cf4628442bb3a082b941ccefa3f3502f2c082ad2d0c89e09e871d0f2ce0a0f240eb40b80ea2d09041419ca662e9506317f8dbd03ad02e2ce99de413863240b99d62ea80ea3f499e903ad06232a8b0e2e98a6217f80ea6768952354898636f8ecf3b39159418ca4a2e950070ab826240143cb29b8b8e0f250573719255413cf9e2ea43cb3cb820a0f2502f40b8d31411c9723ab502f038902e202504329a8ba540bd02e323900540bd9e203899e618c99ea3e88e5a40b954e1de8bce6778b26410502f67899ea39680e26798fa23ba86324108b0a2cc8b4667799d637d8cae40b8ea1410c0e23fa8ba940fca62280503b3968fa23ba8b8e37e8c123cb50334888ea140bd2221dbd24a491876d290c22e290501f40788f140ac1ae23c40e30cd80e1409c5fa23c502348a9159402d1364154f870cc955d3b8ceb248792622e5925e3d940e307980e133dcef22e588463998f650dac36a4414c173bc88461e340e333d99c218c99e23e1954e2c8877a3298c1667a8fca1888ee217f8b360384c176788b963bc8e5a3eb8eb248792624978f66211885266d97de09e8c153e1cf86401c31a5f74f873e199ea3ffcfca36b4ffb1d38ff73988eb11c4cb321c44fcf22e80093e1c2626788cf667086323968dae3e78ca62cf8ba629285fe305925e49891f236f8d5229899d9305cef22e58f663d888162138d520c38c1665e4a9329b8a913d7ce5a67a4f43254898533dc31a33d4ee318c85fe188a04684b8ccd3b4cdc24898ecf48a91f93b2ce6e3b54e7b00791ba402419722881951c4ce321c44e172758b81377e1624104cf733d83365f74cd33ac8d52334922d371d1be4654daf2cf8ba936ad13640b4d9f75b9cca1019ce9363d26245b40e318c811273f80e203a955135bc07a0594cf70cd8cf533ccb963968cf1357cce636f4cf733d81e66784cf718c8cf634cc32e5534cf72cf837604787822e98baa66d881622999ea2928f9e398997a2e585e63298cf33558dbe3db8ce712991f1336ca6e2c4820a3808b8a2a545af29d85ad006ca760064cd732b8b1a03a89522948985334cdbe32cd20247f41971938195323c8ae0474c8b7ef844684a4c673548dbd318d13642e4c3348090b5305c1926764c133aa871b1c692452f3cb222e38a6e07f8df62a58bc725c8ea9) (ReplayFast.packedGroup 6 0x164f5f3bc8f5d7ddcb1a32898e9734cca24c65cbf72f87321cd953172fd5aa1d2991d2cace5a2ca442f72f83fe10b9ce572fdd321009fd972ecca65a250db436842a104844272e50db43684361019cd1436df7672f4ff31b98ff12e8ca622e846b33808cda082919a43686b17d3e01a1a09f4d1f1c14e34287c62e05ff734284b17ddc41e7c95d6b60b9d6a61349ef27b8ae61ec5f3f7cf9f7680b84c67dc5f7713384d67d45f3f8029ff61389f3d7dbe0fa02481657aadeaa1d4873a55a5eab55b876a68746a37dba1e27dd86a27aa61e31a7869a7bb5f6f8269eea1a99f6d76ee1e276e84c678161e313484ca7d45df377c9ff61379f3d411ce024114c53314839d876c08a09146433218641875cb262ea4c7b3d69cca31e518b5788dfa5794ab73969189025c0962ad61d3025809e2aa61cf2fc8bfe3614c0b2f9802e302823638f85b1416d05e208905a2e6817625490f22d58a1d872cd5681861c72d78a196b4d0426b461bb0c38b7a2bf8a4586dd11a1c350bb2c9a1b637590ba86e61c33128e3d86fcb2686cc11686c85b186ece3e3158aa986dc5b204581e286cc09a08d61a73e88eea2caceaa21c8f61006cb2a006409302280922aa61a3861830e0c28276852486b21a8f953e4c12e06748c33e388c23e4619f2dd8a01865c2d60c261931389f45863c1925df59e733d84fa679618b33d98b9861c2ce09b830575ac62a61a492734c8925439c2ca3bb88ed084c8420969d6a0b290e608482f5860c87a0c2617f09b864985eceaa1c68f3985cccda082862a435616f305836a33d615f3eea0dd854cb763e451a309d91a1851c31662c48ef18a884223b9d6984bcb122c69609849cfda849612b3988e5a5cc61272ea8ae62ba85d948cd2323ac61132258f8d842c88e0c351d32e4895247461074548985840cca26c850472c490462a560ff0c6982983dc1920c25d6b0969d69481d2060bd5d6b21087b9759cb6a4955d6339899e9435d0d61ab5d5f3988e5a6e55d5b2ba8ba923acdfa23a42830768281755c096753cc5a0ea5d4375088622139839750d7fa2149a3d748c856211885e5ff5cf73288cf1215c85620f885a61c4c7b39995c531dcc7a31d8b0573ad0560495ce337e907b3ba907a3d95b8b3968e626e25ccb3968e6257344fb13e927567acb1237d8b862f150d737190d5679c8461ee59e33808dfa58b59df21c8cf5676c4a633d48eb3048aad1bfc62a2118e6630588ea1bf59d7040826a84f424b3ba885245e836e3d9423f092802a08f59c31d497d5667cdf63aa596f00981091c1cb3a1c157df1128f2d5accd563db501317b8d5636f40db4729011007d016036801d545ceea0f252074818a254e8cef22138f654dfcdfa4df539f05e8a25445ca625ae507f3828565401cb020c44f5f21391fd35cce5a3aa4cbb32e893626a4d6b1de8ca63ad4d33445907d03ac0ea3e78dae34c497f35c8d6a30341870b481860c040eb34c80ea40196b208a821e85d8a4a29d8b3e4e793a24108a6267599da254897e07980e26788b1a328831a5f782620ad80d603c8986016915227582d21298f5e2e0497f41099d603aa17629899da2548d32401822e66796b22cf8baa29299e625f99e23fa8dfa2c68ca273897de0988c8e0ad99c2035917a261911e495497f34c80ea40196b22e3a17629899da2cf9042675822a0878baa292939e4e88fd267a8eea0c697de09882b665e9152490897e65b951525fc0d60988d52254897e25e8caa2b186323d880f249b805a20882d2289816a0c0597b3548eea12997a63da816a205830d476c9662c151072cf82ad25cc9723a847833bb910503ad9de29b8d322cf90422e999d62928a622c399da2e4895203a81e61e099e267a8ca23968d52646917649a91d9646d02243c8986093991903ad0426758d322cf8ba629899da25499de2c38a4a6798b8640181f273897de098997a03a999e3828a96461919a363900a5ac83ca2d98b5e0ba81aa28740eb34c8b3e4e793a208682265ac805a03a80f20ad597b34c826241099d62cf8ba629899da2548b0e29289d60b4830205a818204b997a17b8d5a2899172363a13a47c8a927328db9738c31a5ac500734c8b3e40196b148cd0ee48c5ccb345891e2835cc330f8d3e72bcbee38f5c9b1e6911344492593b2cfd23b25c8f2758a0d716c26604359b704b8165665c73a3aa59773c38f9965bcde63cb591b03582b563cc95a28e58ef09a82b563ad11a4089161639c312638c1820628059190c0c619058df32b8ff9636ca2606d8dbd378c66637858d7399919546dd02244691b5634cb020ad58cf09882b5480c91e26d4f5f3be8f5e48058cb2478a915e9c4a63638eea3548f622b38a2559cc0ba11b554f2478de604550733f290712becafa291551724781154e6c12e24e81654e1c8ba0c14d3334c96b14dfc76a3aa537b85989852f1cbc62a54f274158f25498cb960948e6643b92723d8525f286882e3d8524b44e8479491d022262523f09e8e86)) (q (ReplayFast.packedGroup 6 0x250c94275b4aa72d78b4e2a9517f36f917e289637f2958a5a581637b17c8d091d5caaa1d585b18ddccb24944eb73288b1a4468eb62b3870d8dcdf76493636f1d9a3658d0cb1a8d0595f328995d886c85e886636b0de8479423ce8a42348a33a188a265d51632c6916185ece6285e62ab4e181ae8aa519339682ca2148ef20d2a282499926a237911a3a8868a1e651632a3919284ea16248891618d9cca63a963633288dcd8d7cb2616c635b2cd895a29989ad258c9162585b3737e9b35553c76a1d49acd456c3ce4564eb744690223ad954e25d63573a188b63e663533288dc18d3c3ce11a5d4b1819d490eec2020ee634b3faa1d58d1ceea3bb9bad3aace621d18ea98d0cca23b4633f30e8cc1752c3ce7525caf2f59cad726dc9a159633b2f88c0638f63372fc8c063a390a18cccbe22fc8cc18cbcc763305b3737d9b352fdcbe62fd83520d3a32b330846d2f1cb122f163271c9871639f86751e9c76a1d49ae10d2ce5a3bc88523b843470d1834a1e963232f68bde3c6631f8129f861379e398c6cca28c363173748e3e2f58e8d8c4c47a11a8c7e34f62d33f6887e8b48ba98c3c5ee33c4ce73398dc1657cca6657630b21c870d89ee27a49449e72c489e528aca2a2e063072f68bfa38f630305d8a1d8bfcbfa12f62fb3f6888a00262f72f68bfa38e62f33bb8eea65242731c5872609c86758bbc5f68124b9b3a18f951e0cb9a1e062eb1ce88e98b9ccfe12c5ce33969ce18b8c4aa173567359c84798b7ce427c062db67895ad59cd67204262d72148ab58b4cae6482599739899958b3c89227b62cb03f838611a62c7120879d8b0d13a0aa60d71c68ea5114cb3629984513b4ced23ac45fb17e85f218c515b2269159459c8b645947cf3f287cd788ce623969b696c1de2237e8df66c15e236c38e027055d4b0de8469428c91629e8b05196cb3208790a1165c5961638f9907bc65a07b502f7888a8a76741ef09781ed316cae640b4c53314839e3168f5510ddd4a83584367e862bf0d683521c860c38349f062a2a0c11f0cb121f062bb49988de1e65cbb4c9932a01652f74bd92ee016534f3289cb9334ce5a3344ea73a98ac63ad47830b287813c9cb123c9516f22d8e8609a916d4d2d34a4d38059618cd5261862b32ea8ae68ac62b7229a10d756dd5a0c362b33be88be3e362af3968ef2354925d8aac5f223c50672cd90658a7c30e2ba8ba5869c826206973184bc27a22c830d750cae22e94c032fd83520d58c0235f85cd748ce5a86948ef0b288ed5e9cfa65e94d6b2c88d69642c832642514b39991493fddd423d69d21157cfa61574dcf2c88ff529cca7237349cb24389c9403c32a40353873eca29d124ceea1244ecb2c8a12d1c1cfe61c14c272ce8ec90cfc27a4e140730cf807101ac06a309498f2e5898d8a9c26219262a32c98aa9755cb3e1ec46d71b59d558a7cef2209a2818a6c26a4416297354a1c63da62833968f6589eccb237049bf3a189bd304ce5a3048125264c0be2648965898c2d60c05f8b29e89162d28e6e2c15e9b3f8a1d50eece0a0ee8a95367dfea2448c062f8838a3678e3a38f8b268a08aa9367c38a7fa8bfe0138bf201082ee898819a89f8d9e3ee9f8a0c6932205d9ea23f69e9a89e62933f68dad8a3d2668a2c44a0495e9b35f8d527a66263898903f244891a40f5f8b2449d6e37d831a4ca5d6f2c98115367c31a4ce44473679d6e11184367e26287224890589dc9123018be22cc8aaa045822e38f62638988be27fa8bfe35282ee36b8fda1f6a2758a0c22e898627f0c6933189ec31a4d062772468bfe3018a7a015804e0b8a2733c68b8189bcb0e2c6948d3c9cdf63c9429f0a78b0526dc10226d5eb31a89f021a09eb189acca23b35feb3f88dae8985fa74af8ca24ab5d6f75b9fea1009fa5898c31a0c8928526dc9122458b4626d625f896a0161389ff9896c4c6135a049895d00a0ba625329e8916731ce86731624f3c08b81892de0a78e84ce77d62472d28a7a2458e76731c26a2c150db09e87253b3ca4e3d08ece3704f272e18f262a5442f436842e8919f8210e9cc5891c42e7d762430f3889a1c944933ea849188fc8aa4824d0331c8d023034f3b17d8d093cacf2a2d48f39342cd2a36e44b70508d0a12d59df2c899de3fd623b217885266c623700d816588cc84a5fc43a312b84b200983a188ac35612e8bfe01643a32f683a1889cc4602383a1119cc4611980820e86217117a215888d7265d088465e5621f0c5936963ed8fa622621b2149b45885cc7e02e83ed884c0c60f85d6701f810d3cdc0ba0fa4ceb02e8c7e0fa4c1b33a8cee7598f3502acc1a02a590b217884661658fb2109bad02ac0aa15ca2115ead8fa64288525ea621331b8341883d88a0c6976534dcd36303620b0c69695881c14242f61ff32190c95f6c84e21897d987ed6c287cc31a5fa61ef019a0f112dc5ba12d61e33968fae3d8601b1a686867d45f73806869a1a19f71806df861a3a095467cfa2467600b077813e) (ReplayFast.packedGroup 6 0x19e86d9921ca2e3624f9b3e6884a21397c93e6d7b621899492ddc2628734aff0d683521c54a473ec8e5a3db431322f81923e68b762df8a462bf83110d0c68a0d064833808bc504ecb8637d813991fc10284f647b097821a15864777e2946191cce5a59194e67a697e62e281fe91b87f25f4646f380876a2f15063329906191aca56334404b00f804a0675f3b9139f39919c35a0d587d129fca7e19d4cd78598cd5377c17a377630317b9a85665cb92398825a665921e363886e2d5a301416cd9a3ca4b4f41682f5287d1524558d8e1128a1e2d38aad918c1b2740645f06c9d11916e44e60b5f3b7ce9831915de1a06f9d11914c146067644f91398be38298b1913cdfa38098b5816e05a8188d9281763b706c81aa7205f3b37d982944cc26644c5c971369f392f5cbd68ed59938bd91ad660db067079c123829b095f3c99602f896528adc9606f9d811f0ce5a1f042fb0be8a29126c89e126553f54f8b3e2ea99825f38fda664644b37d917a415d056279487f21f89ed481c952294817648161df3f48dad0d0c786877834187bcc2a13aa1ed898c2628986447354a416486644339d871d8fecb8e8fe643f14790b601f824590bc7521c363e7112a3fd8aec62a8ae8cf58b1c2c68b162173bba2c582fceee8466057885a0be23da05582fe0be885c8fa240a03947fceea47f4c0f46a8c0d882c5ea73d61cf2cfa42e661449739d8495726c47e14a53933bb9c9942aceee18a9c9906bc1ae33d50074018f99424c64e1f443933ba8fa63d8415f0e48d4214a815e0588059269c84e8f9494b02e89a63338112759856209aa215172cf821728d8924acc4225243a72a2892a0e98e1102ac0aa0dc43c305981320c0410700d8026041434337283c1004d09242a8342004849d3eacb7e0c44b473eaa40526bcb46258805a03d89ad400d392400953183dc88e83d600b22589ed5f0c4a63638d527e082f28a553934e4a20a5f053934e482620c08b3e0ad82ae02c93974109d654e4cdae0988b3e4e593925a5a00a0c3833623e99517bccbee19d5c5b064a12d3afc2ae71682a5109c4261a6868e82744277c186827bc440310084267f34d8730f8ebe38f45c300e804606741a3171864232181a28738d8a3618fce2f685c190ee256466643707782e190ccd527e0520b22b82d6482a1322c084b60c4642f8028305176c2623f58e6e176642b2d2a00b0ad82ae02c807e802642764889ee649642305084ad907ca8229d8245906cc0600c86760918c5a1c762c32cc822a8b04dd7375866d905c82e28964130b2825a21082f58acc02606756a32b28ad2261553f5a8953d660d98203a5f8336384a64755f6f3f6a1d53b5cb4a3b55eaf7d59f821049f291a5deae1a59f8d476c016476598f20d96b1463c2624639985662ce863e651d72898a222b391d5661c2620c356a30cb96a1660c3365a8597f08ba35d5f3d7ce0bf99895f3dd566638fa63ba8b962cf8e5a5f3998685d8a4a4108a6265f99823288d52486895249a997b49799732d599195f3dd566638b3e37d898e2c481f28a6997265e82de5f3597b3968fa611d926a4468ea24108ca265f512709a8e768af4e273898b2e44959773f2a2b1378ce7e378591b2c69919636ca566364c1b3388c19302ca767db40530148c0963acfa665e51b72c391b5416ca524164f972c698e92becafa3e549ab2b38f71257c95e26a48ab22a9975903ce0a8e5640b1ea8725901ceea3cc62973db8ace8a564033549aa58d5e1361688a5d22dcb2e16c472b3a188b61caa355553d54e566873a56e622f29ea22d8d9c7728d94e472f88c0639163ff3bba3fb34a8f312aac7526d949472518aa91c2c0e61c263f734a8dc317d8dc163ccdf63a84a5f2738a5e63c63f33a1888a3e563ef32999358f5e3d649958cb84e98c925cc9722a563eb0fd877d179c5e633c63e73bc8ee13fecca63fe63e3097821a0aa63df354975500bc02e01482358f6c7fa03a63d7237879d645d91654a876656659171da877a64558d30ae8d3f8cf8d3e3d54ae32d38a1928fcae228f4bd32b998d1248c9222f44ee33968ee18f4c75e1dc877654741ef08681ed8f3c7461d796f124fcb4608a893d1cac35a0d487298f2ce328d763c7379a35d8f0d71208097951dbc76e49963bf1d990398eee1623d04c4f07c82a5312cc4e312811545fcdfa6654ddf356917d0a6c29a3778f418ecca4e254817e8ec52332c8875239892318edcbea3524caf1d98cad8ecc84a35692058ebcd1689284da1399ff90eecb860ee57df11d97de499599f2c4999d89ee27a3ca626b34a8b1a89a63ab2c48b8637d8eaa1c68565637cb1a63763a732894c90b6cd4e39e41ef0b681ed8e8c0fa08982a58e7cdf61594e1738580598e6d4b20de94ad8e5cd2a3ca493f24f913a024a1d2028635715fa3558e4c3ce3a188b61c9638f07c89e72e189e532bccae3a9638b3fa8dad8e1e1d6390a0d18e0d01e3a95d432e1856539eca627508e79385c0a63854b5f2988ba5))) (q (q (ReplayFast.packedGroup 6 0x2c28b3649889526a657ef692a3626a456c73e89079558c262091856131dcc763b653bf0ed8e49478c2c6387cef28ae48a3211832739984fa33d40e32288e1e0c98b9a47880e282893b31ec8aea19240e307995625b180ea038872e1d193be66a93b64ec8ffe2cf826287382b60aba3a223180f2086863f01698e218f56c7755a4ba1ce87521fc9541558c50a079a0a28499d561ec8b0a92e832e0ae954a55988463bc93bb3288ee1478cb9a38788a247881e63f293ba5b2850a3f880ea0ae88325b087462c68ca25588ee28988ef25ab55631428b1a0ae8602328853691a8ee254f8ef2477819267253bb3f8a1ea03a51e32e68e1e22881e64ee80ea2eb8a4a1ec8b0a875850a84991e236b8a625b094b25af96ba09480e629b8ca247453bf1d0874655753bb36ba1e9478ce663989a15228c32622880ea459c3365aa48a30c98b9a75588a1387cb9a3879d5603a8f870ca8eff0cd9645387ce1e591832e5394e1f0c68f85228d6aa0cb95450c9cb9a0c988a23878efe2a78fca03a8e9254f82ba17a850a25a8ca2424861a81c50933be98d13bfd6ca8289d568844e1f3bf8e1e2a780ea079a2413bfd072387496326e89b224e8961387c1e668548a345996ca0cd916603a9d560cb95650c9cb9a0c98e1e22881e692a496f2548a4e354a1c687848a3387832e38788a20ae833a03a8fe21fca1d65a9896e08f876a7c14e1f22894b282888a252c82ba3f8888238794e609e83761fc87b286181e6875954208f8ae6557955a0828e027c890c61c74e1f228a4d92efc3fe8114a373878efd228dd5603a832a22892de4b6855259148a3755a0a1154c8b22dd43272e6832615488a252c91e203a8a360c694e528dcfe254f8d563d682ba221837628d8bae552a486213a0d9228d53e75580ea2cf850a2e98a4a22845532e683261549d5603a81e69294553079955d14dca5a22843272e68bbe07985360c9850a54f88360ae8d561544bbf2e6853603a81e60a183220aea4725fa453754f82ba355853628d80ea20d850a0cc81e615496c128dcfe22219d59154ce5a1dda30a291453754f8d563d682ba1428376079a4220ce80ea3f888862eba486836a022213853615499ce8219ff23288a3683948a320da209155cbbe0b588a23c384b6424881113ec4fa1554b9b2e695620cb96c5155c25218a8555198e43e198a4412e6d3ba2e680e94eed9a26848b3e4ef93ba0ae850a2c68ca22968dae2e98fda2989a1a68189525b1831a5fb826287382b620580d65f8a105670c22e22d59a35b1833680457e31298d8e3548a568a553ab3f9890534cc17621482ca34ca4462b482f54e9cde665f450b410850a67080e9142c50a75599f65ada17a67c93a64eaa49e5f8a126098a2a667e99c66689242129919e205a1cd668cb8e0ae917a2ab8de637d99a265f99ed927c31a5ad617b670a0130e280e9670c3365ad59a70649081554cb1237da179478c33652c450b4108509413c5a22414f870c894b134fc1fe263450b554832e5ad42bb14282ba9258d3e3eb96c934fc50a0ae832e3eb9565142cf9e36b850a92a955d25bd9a625b4b4f09e8e7647845332c381762d342bb14282ba14ca49e03a4b9b0cd96c514ec8ba2e64533849850a14c97ea4138b3e0c8955d14cc2ba84985323e78dae92d831692c45333ee97ed0aec2ba3e180ea8b3953e27b8a9e21f8f9e6708d3e2ea8ae63e29ff6804853223da04514cc53214e9fda1909e8d34fcf9e4268f8603a9d5693589ee205a2ce54f8a9e849850a9348a620c8a4bd0aec50a3e78efa0ae909a34f59c31428f8603aa1267558a9e670a4a2936c31a52c64d73e78bad928e4d692864bf52c9556554a4be0b08d5a48164d71d483165aa59c35fa99c253964d35fa8ca25f861eb0ce94b13e1c50a3e78fc65b08dae3e151db87a91d9828c33603a4c1780b88f6828436b3998ef2305836a3dc64cf1c88ceb1178ce90f9c25a0f964cb7ca868e7f4649b2e1a499931c8822414bef2fb8e8a92bc6761c7521301f921185cce021cea171435ccda08290d510adfda10a9fb5926cb0e2a5621392b956525be49a5a943e718a82ca25b43e30f9a2120f88bf2008a1a1930c04e01582e288b64bf551825a5395047082904592ec32e55764b73ee956192ccfba5b150472e29045669c1fa66964af0cb96c992ac32e5b064a70cd96c1928c3165b0649f3f08fc668459a707f99a5926c20207e96bd925cf9e36b62435fa831e5b043270c997e9753c07a66d4def1b39d4d29cd8e2853462f3988dee18b8a71475c26a8904d3318e9276417882205d8d5247540df34c8071027ca4e25491a5007c0de0074097027809548ac33e2df9229924d1a22c14b4f0968e662178b4d923c95271aca522895c670db8f69469cd66469507b37d8e5a41e5c6371a9c661b99c610b7cb3e0b751df229811d3bfcefe47761533e7a1d52bee1522be48b738a88b52f0cfe22eb45b32f085b12eccbb20ba610b098a1098b1c84e49988de8b1648b) (ReplayFast.packedGroup 6 0x5294b4b0798b4a48ec3364ce4b4b4fb8cf649d886649b882249988de49a8d523bc8c064ac87922ff81e63c68b4a09890a23948b922448032015804e010923a4108dae88b931a29486023ae82be25488f275b879a28686ea72e8b562c390f148eccf6499844a2e38b463458b8e0b1820e0988b4a244891a0ab81f248e82e94fbd2b24e3c3364d0535f2e18b454c8c3364b552b30989f89478cef23548f69474d41a09e85d9429c3324ca45db39d85d9391cb3a4784bcf2c583b9090c24251083364c846b30b5a22d090c6b209094823c08e464aca22e4c882d62f34e4759d86b1090c2424c84bcf0c5935d090d6c61ac87d61ac82423c7a2763018be238e8bce501947e51e8df600c80564fb8246082873a7c04bcf00c80568a687d609146b34c886b20c6935d1acd1d2520824251f86b23e8938d1acd3224749482090947e1ac93ee5098bce4ac826227f90a651e4bcf47494824c8824251f8e465018e621ac93ee24487522f3947a4f3e2a21b49d6d474c6b21fc93ed391c6b24fb9426090947e29e89163919d568a68b3e4c88a4252081f2731947a9128fa25214e474ac86b24fb94264c88e4651e91d21fc9481474d1d2090947e91283163e8935e4e3e1265214e474c886b24fb9426090947e2448bfe301a2a275b8bca3798e32520a1d63e78fda45e94863c692424938e5a93084a644688864e88d6a1c593ce0f3938d1acc2423018be219f86b251e8e467a68e3d391c91275b46b30158c0619f8676509824251f8a863808e461ac94061ce862a82646b32a18056301867e19d8032091824219f8a86391947e38093ae0d79322090947e1ac876a8a692b14ebc6a27ac86861a39f8d176cb3a4284243079824250183b61768be23018e4a1c1424317693ee0ed947a00c8c060158be24eb92b209082021cd81e65208e4a3829f014ebc5da0ed803201593ae7fa95624d753af17683b63018be239280320158fe63b5824631645db55e93225b187d650993220ed97ee1fc948250182c651e8b8a176838252181f21fb93ae05582ea41284a63e98cf55fbd32289196c70cb92b159de2a655ecd9e4d753a739d91e309e90a1474c91207c81fe8a8947937bddbe77d84d678e4dcf7038d5a6a34cdf13f8ded036c95225580d90c9d1d23378dce221888e22588164109a466a88fae4789a9e755957a0c987f268a51e32058dce337889622390426a891d24789a9647396dd478c8163738cde225888e4109aa24748fae2ad9266112888669196de478917a0cb9a2a379997e55e51d3337888e6684ee32cd87b1337c88e2258cde3b8838a6b04ee3223889633793a63738ee256382627558dae6b196ee3e790a7429a4493b8c88622388963379a5a3988ca23a48a5a4e98b0e29b8ee237388160a1825203991d26ab8a622eb8fe259d4cdf337888e3e98fae6368cde0799d562238fae6849585337d3a63738886223881633796c669597ee0e29a515fbd19e396887235856c72968b0e25a81e67558fe2694956e2eb8ab632880e649a911a4088f4229897ed337cdce33d926a4468e665b1a42e3378dce3bc888e63c81e63f898d267cca622eb58f30a199f15b1cdce33d926a408911a39993a62c3888622396c663c8ca21c39a1a7558b3e63380d62968f422d79aa9686d58a1fc9ea963cd8f256181e656258f375598db0e29abd5b1cdce33d926a4468e664e98d6233750a707c9105337c81637393a6272888e3374d632c38ca263c4cdf0e296e5242c90a2a449cb29692661128b868ff926e32c882249a90222378ef22e58b0e29b82c682f917a0d190fa3cc879e3728e062438cde04a849e42790a647289ca2558d6232695836368f414e9cee2373888622388962059a4e6ae8ef25b18cf64e99266560844a7559ab65b891e28fe9a2e1fb953d5b1cfa63eb9ab60799ab14e9c32e5b84ee3373888e2258b2687583b61ec8f9e3b89ac26b18b1a4e9958e0cb96ed4e9c88622388966968e62098910608b96ee68e8b8e8ba4ee38758f9e2c987b20ed8dce221888e2058ef25b19a566af8e6633d8b1a328926a3b8911a1ce87523a89a364e995895b1cdce3bca1d63e783b6221888e20596c6221888e2059a526869586098910608b96e64789a31686c88e684c32e5b956c78758f9e85d8a4a2c9919e2c68e5a328926a3b8911a4088ea23799d6e2478976262895203598ce5b180e655b56c71d4957f298957d373c87a221888e225881668f9a7639996c63e78fe23f99a7269b919649a911a4109a62328870e2c68dce1ce8ea255c9a2237d826227f9a695b1c87a2238baa2cf95720cb96d559dd6765b15a0709180228ac59fb7829dbe1319df567dcfa21d490795b1d58e56194b656091ce562567767c832e5b996d22c887525b1551b546832e59d59f35ba832e56259ef3e89ce1473cfa24678df647349ff08b89fd671c22e0e044671b284668899caa0b99c855b1d6ee5b196e1668c38a4109a99634c8962238d8a2219a526af9aa690087b23f89c72)) (q (ReplayFast.packedGroup 6 0x506877641e50a320588d248c87463ef8032015804e010907a4ae833272e4a472e492c252494124f49d5e51b94a629b8252359895243c926a2914ab31d383ca3a482622ac90a22cf9239428c74e3238ab31d383ba0f28ab247494213a3d17649a896d2acc2622cf90a23a48c062fca12675594363a3943289da29a50a81f2263486f398825221b4237244803201582368ce8ab148ec3768cd523351894424d0487f21f85bd441d21621fcb021e2474f48c874e4d8887e4da9d5638c487f244874e4d89d6e3018be20f28e923c78e3e0ee87d64d4474f4b5887e1d3936921fca864b583ba4d483ca3a4824200c8bfe0158bf27558fe221f823a42693761dbcd7e3eb92391d3c3ca0ee93520908fba8b493763ba876e48643cb0f2838a1d3910648cd2d60cd9359441c32a4fb838a0f24a7b2468a7a8934f6f3548fb63db474f44183ba1d391d30cd93011d3c74e0cd9389441c3ca0e293120ee94221d3832e4aa4e473548e663d84a2732a8f410f2ca260f24b170b5a181289ca2689f9365289c3ba50b874f013804289891de06743bb2898e461d383ba75583cb4af832e4cc43bb2898e46527874e0ee8fa6528a12636793650eeca260eea2760ee891200c805648c43bb2898e465278eee1d3891200c891a2ff804e2f8948e0f292be2c583ba4fd87ee352816628343cb2898e46090949e4cc948e1d38eee1e48bfe3018b3e36b90422e98fda51a8a4a5288f1a89b8d5293083ca09893f663a91f23ce87ee4ed4ee33bc91ed391c74e391a4961e48fba3eb8ee24ce934a4d04ee33eb87923b8934a0cb92c93b8cfae3ee92c2529a1268874e471d38a260908032015804e0108ee239191062c891d272e8e327db933a2449d6e3798b264d08e5a486926a4468ba63a88a6a73451d3090874e3b88a26391832e4414e47755a2765248e465268d52486926a49b90222088cb24108faa5194e478498e45441c9124ae928675b8e3237992c245e8eee49084a647b9f6e4b24ee31d38a26090803230180562f88a86441823a3b88f1e3bb8df638e91d24a1917a49084a647b92ca3f6909a8cc9401474ca863018a262f88ee23c78e3a37d8eee00c8056441823a2c4874e09093ae4e391d23f69342354828e2ca538f37d898e7c88fda4d04ee3441874e289938e3b8832e4b04ee300c8a86015910608e874e28987920908bfe2fc8fe24d28d7e3b8923b8cc939e07f92ca7e992394e7df127c78ca235494714e3d33a3f891d34a18032010909a8cc931a7349439441c74e7558242441938e52991d235491ee49a926e408882232c90423ea946d4e3dd568498d9e4da5107289874e4e3a2924d0898e07c8d9e44182624b5538f3019d562cf87922ffa44a07ca29a8a48f1a8cd8262930534b802939d4cac896438471b1c6a39d4bdcdf64ac474f4bd874d1c6c71a66752f72448032246804e29a8a062808526059523b354a0e526dc27a8e4474f289874e090891200c80564e3923a26d92338a89d6e1b4823526dd23226d8fc60cd9cd24a1933a4ca877637da0d6750523326d8fc68cc87922e48032015804e0108efa3f2a4c23f3934a4c69cd24a192f62549c6e09492314d2cfca4d254032449fa64aea0ea7c48a8a838534b3f183327e9929a1d1a0c938cc91200c80568a89d6e38c823526dc9b64cc523b3ff940689d94262458a7a2cf9cc63ff923a51b94028ea946548ec91629e8b3e7318032015804e0108b1a328923a4d2833672e523b3ff92394d2cb3e00c805601380423bb8df62e192b23948e620ca90a209893494e3c74e289938e509c3364cc538f1d38242509938d510c3324b2543b04280e675c54274e1926e32c882249a90223548fc63ea83364c654073f08fc6527538b0ce9285417c82604e49b70cc92bd1d3c74e3e78dae26a474f50189b64e28a265148a7a245905e26a82622cf90a23ff9cc64c48e52516a2764ff944a1d38df6667871a45e54074d693ef0c693114ebc1fe912539f3bea4c11b5e2a21b59d6d4c8c2ca8ec49b7289905e26a945229e89162cf9cc64c493fe39889b63ff945a89d8eee5128df62e38b123ee92b33cb9033112903126dcc9232889b650e505f0908a2651494623eb8d523bca1e249a902249b882232c8faa50e891200c891a013909a29a8fea2818a0235181653eaca562c68ca225495813aec8ba3f3827a3ea46a31cd862a7ba46974eb86a21a286921a54b4b7a29e921b99e61289cb4a0908a2641792b24d681e6516a2464ff826291d88462ce90a24c489124108dae2e9943a3e78eba2928d5225491e275b926e51288224e789c94acd2b207994594acceee89193fe05da412295863a15d9461417c2fe2894e473679361289cb4a0e289ab4aa832e4c4463b18e92764178822354885226a8a252d2cb4a0ca93212d2c33a3918b49474cef23bb94a5391c82620691d239b92b239192992d2c33a2d283364a14b4b2d28241409c73e4094b4b4ac81e64fba24600c805601380422d283364bd53ef3ed8fc2) (ReplayFast.packedGroup 6 0x81d605084ba33f8bea2f6806e9088192090858612d816a0d5863284989063e78fe63f88b764008cc620383aa1c586be8d783660ec832e2e3952654e952e8ff924229597a50ecd69e5a3969235485f637da0810eac36617d8d2a8169fc27b6a04a1bb828e548436754d832e5a6434337283a5085e2f692241d701b80020c28b722df82d21f184ae1758902756406f00088d223d8326223888623ea2e612ca42212b9ff62f68bfa00980460b4813619e8302098806e0198cde0ea87f207582160d082ba0d99ff21539e650d9c54a1519e9d075c3660759fc10d9c3667fb854e797436715285467a5434308584e60d0854a1519d950d0dde61539d7d085c1d67ae9fce7739fb67f282e60a38f2253641d708585728139ede821a032075a081085de4e7a09e6e79a9e7e075c28e07586e63a5834101bc06e02ac0aa13884ea7739e1e15c9d8102ac0aa7f0a07615c9e7902ac4de778854a792406f0ae83fe01ba07e152a0ed01bc42630a82167b9a0867a0806e02a4217152874d019c0660d982160ae9f361529fad0d9df267d9857279442171399dae1529dc9019df627cc854679540031f68002085806613d84fe140836606a81c2794436776d81ba75e406701983be1f6800213d87ee13f85021308216234836616d832622188fa00390be11b804619a83ca0b983b21a3869a15b85467a143cb0f29d867629d9a764868e3fc43cb151a142781856e7858ff278943670858356861830e2ba826209e866a0d983ca06e9e0e78186f21a395924f696f20a281fe8689c8244e9ad90f2dd8e76186f21a395920a39d890d9c2e606a81c279c88e279a40670ef87da00084f61fb85061fd84fe14084c20d99f2677380667f043670d981c276b436708583ca861830e09e866a0d9830e09e826212882e652e828e06a9e59128ddd67769dd20a386e256443cb08585b6225888623e800e42f846e01182d219a83020d98aea2c082623b783ca0ff81c27759dde3a79cbd0ffddea06a9e650f2dae66b796f26b88fa20b99de90efc00213d87da14082160ef9d9e06a9e4d0efc1c206e9d75085c5ba881400f31c85b6225800d000c4c214084fe1fd85061fb84f6000821614081c277985021418d9a77843671a6a4c9085df267739fc27ae806701982e67ae9fb61a6828e344970e52e907609883820ab90365c28b320858e4237d9fc9000c4f61fb85061f6850213083be0f280022258326223888623e83667b99ede3659ed90d9c8d20d9857215b84a20b99e1a7829d8234483fe0a3814241d84be43d8bfa1df866e1b99e0515bc68e1a9869a8098dd681444a335597110d9de1e81382e61a6828e0b794b9000c3ca0ef84f61fb87da140a1860009e1e7b782e68188542813869a1bb96f1000e1860f283be13d87ee14187da13f850213088d2150866a1dd8002783a03a80a82e61a6876d000c56e0d99e0a1a686ee0ff828e000877d0d9c2e60d9906a86684a280988e31bc868e5bc43670d983fe812a0261a38d110d9c06e0d9a1ee7dc47777b59ed27679ece12883fe0198682421906e0d943cb0ef84f61fb87da13f85027d99db67a982e60f2a1867d69f561bb854219aa01a5bc454309ea3250f2c4f61fb87da13f8326223888615c9f56794814212f8bfa19b9f52806876d0efc7ee14187da13f850213083be14b854215283ca7e69faa23e8db27eb43cb1fb85061f684fe14084c223483ca221877619a866e011a2fd1ddc74e7929f168339f7282c82e61dbc6e65bc474f0fe8c2a0709da678f9e3201b869a1b9828e83c8fee1df43cb0709e450efc3260f283be1d381c2792474f0708c2a0fe88d27699e4601ba0f241d90f678f869a1bb828e1df43bf0fea1860ef874e36681c2768474f0fe806e0d9a0f21a68c2a0709e390efcc6e41aa19a0ef86de0708d9a19a9e2e1bc9e410f2c3ca36681c277143cb0709dc90ecd67a0ec96f10eecfc220d91fd0c4cd7a0c4433322f8d7a0648afa0c48f764014243090831a0cc93120ca82410cccd9e090c3ca3a483ba09080322ff80562fc874e2ac87764c088e250d88e638c942a08e8332426876d0cccab20ee87764a793022398fe20cc48e71dd83ba0f2874e2ac88e250d93024a794322398d3e50a48e70ee87760f2874e2ac88e250d93024a791c64f789124f348e34c0929e84983330cc94211ddc74e0dd82420f2874e2ac8a462ba82d629e8776849a18205a88e24108baa3e789aa0cb92ca23992ad26ad3424c688e73549079238d2c20cb93391ddc7762ac89a91ddc3ca2ac87761d382d629e88e23ec88d23a48fea244803230180562f8a1d608e88e638ea0c1239d0a64ae48e31d38f0e1ac48db23888da239a05d238e04a238a0b53eccfbe3ec94a5291c74e1e28a451ddc7761d19299291c74e0b58a7a2ac83ca3a4a3362c28b26291864a84392aa51693fe512946220599f541ec952470926e2089c69291c3ca3a4874e8cd8b262cd8b0a0b58a7a2ac82428ada10e2058a463ef90a2503929a))))) (q (q (ReplayFast.packedGroup 4 0x20839633f80960d0890207543432fa83f624184120d08fd633143432fa86b61c583f686b84120fda1f63328cc625a8e920d0840a103841a0e99ed21059ca5106e0521059d150e9cdca106841681283a680f441b7449d060e9cc220e9440f809841673e440b0fda1f6102840e1199d3e74a9d2672a8a8a8884343107841a10e9fde7af9fd27f59fe23088341106dcee7379cd61069ca1107dfba7ae9fb27f2841b30b8341104c4121068c8a10f843a739441b1049cda7ed84427f64413106841e103841274c441f1069cfe107a045106c40a106841674343fb10883fa7ab840a1069f5d108c4a210a842210c9fbd128df2a7c9843e7cb43fb0fe84062ef446f0d5a186013a22a12b8042062a1a10eacb822bd83050e7c00201b83f619f839a0e786962038f4a3d483aa19f839e2418326223a42212b9ff604d806602a82ba109404f0d580260138142868439f0d5839e12b84ba2238bfa86186750e7c0360098046013865e19a439b0e7839a2f6802612e43cb00089020eac8f6075836790884ae0b48309075c586756406f000806e075a4221618142861818a88a84ba2f68bea0ea83650efc5665d343ab0ea880e0eccfe224143ab2418fe60e1a2ca8ca4367) (ReplayFast.packedGroup 2 0x17c6be1ef81ea431400f58d832e5e64003017806e0f283fa0fd800200388fa01384ba2f68bea3f98cc5003c3fa0fd89060c9888e003a2e690884ae0b481360c0806609880aa04182ba1009c9e0ff8546746408382586f282d405f0e7806e0fd80020e8a1f60e6888e013846e12e805e)) (ReplayFast.packedGroup 0 0x67171a1fd)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,6803388630646420),(1,14317174956040),(2,17626477198519),(3,17350634043512),(4,3746602165178009931815),(5,15903245291158),(6,55939732),(7,276136600307031752741229577),(11,24201998485),(18,27694548623),(19,25546276491),(20,4548369020710110872),(23,64317083),(24,17208100072077),(25,32122162831),(26,22279762250253),(28,20075359784997),(32,4258095325511708199),(36,29046938245),(39,1182883747260163186190),(41,6838640511356036),(51,25543126155),(54,539329260566751084037130),(55,22343102517285),(56,45152300),(58,25814925356),(68,26887663753),(69,32805857988),(71,25550470809),(73,13378874565257308),(78,4477021452534334),(83,27295045803),(86,23124581002),(87,1083214525562789613347974),(97,27824827531),(101,17548613347993),(104,9023650902393999),(105,17073763356869),(107,22076165223991),(116,32945591468),(121,129785),(123,25146241683),(131,213789),(132,4261370867760654),(133,312561662090451577768747542674),(141,4548369020714051736),(143,28501422229),(144,105667),(146,1182883855499109613085),(156,4440069733091207334),(160,6414433838246534),(166,251872878025808138563233800),(167,4439156315409164937),(169,40183944),(172,29039080084),(174,45154860),(182,106095),(183,41759380),(189,10066995192540174),(190,4511002735713009295),(191,65372825),(196,17556538482335),(201,25954172462),(204,17551295594138),(207,34273574554),(209,11056284949038618),(210,1182883713795790499871),(216,131321),(217,6697835918612127),(218,2291703160174832157),(219,196477),(220,10280715587439108),(221,49114783),(223,215893),(224,33461973652),(226,127681),(228,26267918593134),(234,17207031053978),(236,34007776432),(237,65383105),(238,26267918565935),(239,1796845355178224147019804),(240,6062658566036100),(241,10351428197436934),(248,3429151252303135903),(249,1127379273013450795551),(250,15828877659782),(251,15829951401606),(252,15829952974470),(254,15966584522793),(265,9019451219405349),(267,8174891275718697),(269,2365369278208000687145),(273,4295601049061874729),(274,213885),(276,31192879752),(278,4477020783280695),(280,17074569463976),(285,13449243309403679),(292,26267918565943),(293,8773990497479318),(294,17136296487583),(295,10492233332577802),(297,211839),(299,12805221734026),(301,32123213455),(302,16105367230090),(318,6903670653578930713),(322,45125676),(327,33468265108),(328,25549422234),(332,2290824720982752794),(333,8743633060399),(334,17626474049183),(335,25952075418),(336,3429292609877130898),(340,6838367380127385),(341,2356506266303645702303),(342,17208107947659),(343,26267918556703),(344,33460399252),(345,13378874294450235),(346,3140420720198703144),(349,130809),(351,4602202692570930850),(357,8989227815886503),(361,31726835787),(363,32805857993),(364,2254401394697782760582),(367,17556546614943),(368,27694540431),(370,17693037657743),(374,33471426198),(377,2292093077306236457),(382,23129522737),(389,8777913827689634),(395,14539545719369269),(396,23129511976),(398,2649399901189596528142),(399,1792492405703832046724),(400,32125832847),(401,1792258112351079304324),(402,25953123990),(406,28628559496),(407,3501596492101913732),(408,2300445387566697493142),(410,12806297577106),(411,16655125670067),(412,3501596492101915268),(421,16791486146613),(424,3211774283601949204),(428,33605645983),(432,6849983639571445845),(433,5642525049866978338),(437,28639844517),(447,2289908344344033814),(449,33484276407),(450,1778637373695376494727705),(451,13238136269738552),(452,34013014681),(453,25549431974),(454,1182847685961387898424),(458,2356471999337510821526),(469,4548370807827818644),(470,4474338760936452153),(480,7444350964144305695),(482,34274623126),(483,5660817893913029149),(489,4546044366290186777),(492,66433217),(494,5588725115503012374),(496,6777926182828798005),(498,6201805149069337),(499,34291969214),(520,217935),(523,196431),(533,8949633556180527),(537,222017),(538,2365785303046307806370),(539,3811435706829984263705),(540,196473),(541,16449771231375),(543,34288006815),(552,4512334934207001),(554,17556546614959),(557,33476143764),(560,2365785724841891552930),(565,211767),(566,16243344070721),(567,213819),(570,605618015212231006646325),(571,4300816384813599),(578,11969020535539220),(584,72387552951062479972253127152646),(585,20148247366148),(586,16040144767620),(587,22278554290692),(591,28641145477),(592,64080597),(593,29046941829),(594,16039733710473),(599,8178677569393348),(600,2143720754812147012744),(601,15833181032070),(603,13463399520575049),(604,605581067611344493128212),(607,4602202692574348450),(611,8744182524436),(612,15833180768905),(616,32132126375),(617,1182883713795790499887),(619,984109663875323186975876),(620,15970888681608),(621,17548074373791),(623,17548613347990),(626,926642814357657453140401181),(628,8530454180103330),(633,23381431069204),(634,17208106628237),(635,34291942078),(639,28635902614),(646,11759150178276422),(647,796078807320300326054816270),(648,11759150178276366),(649,5911824444034404872),(650,6202226479489038),(653,34020880053),(655,14940098106510),(656,28636441241),(663,62496457),(668,917894696594267584400516),(671,14524821366418),(675,11970670340647492),(676,11969020535539732),(677,11970670340647444),(678,11970669802981396),(679,34291942071),(681,13378874295752245),(682,2327754929894416478745),(683,6849983639429609013),(685,13449243308358715),(694,7642263195390348310),(696,11759151923371590),(703,49901219),(709,25953123982),(714,1182883750152165175352),(720,16930138055839),(721,13378805572876353),(722,4293701090009443854),(723,17135757513375),(727,110799),(730,7732475925962986522),(733,13357122403993),(742,33868019756),(744,67219663),(748,13411571856844812),(749,5912986078204957192),(750,13081841052814),(752,66429121),(753,1182775522676794748948),(754,32932193941),(755,4512205958834713),(756,64828040),(757,33885114028),(763,4168023892818996370),(765,17069320000163),(768,8951012270366371),(770,17208916138125),(771,2310210601754846381210),(772,1182883855705276723256),(773,4258200878629545008),(774,1155014946033760753178),(777,66974452),(780,217903),(786,31869743317),(787,40177685),(788,4620604868639412389),(790,64828052),(791,26488166565),(792,221999),(793,6633810992469941808),(797,4494257383008216214),(798,8738251657244184),(800,32130567823),(803,34274623129),(811,6777925769837701673),(812,217969),(814,8072092585397417),(815,17144231334569),(819,33347178664),(820,605636461463447560548400),(821,25923503821353),(822,23380884744733),(825,13484425125863472),(826,31318429321),(828,2292093077306236975),(829,26268053304887),(830,31871313050),(832,4530145099213014178),(833,8424898648693914),(834,6633810855836278829),(844,1182883855700441462303),(845,4367838971611929250),(847,4477021452515865),(855,13484425394298928),(856,6777926045398510153),(858,13238136269197849),(859,23122482313),(860,6777926182836940856),(865,8883468424041140),(866,34154060974),(867,211791),(874,221969),(875,131225),(880,12956659544530989),(881,219989),(883,4582918419585228352),(885,16861284100275),(887,2309507692090646575),(888,17212682106551),(891,4257390680292219404),(899,12392094263336),(901,2309632871541194165380),(903,2310315693009824282),(905,65391317),(908,34013021848),(912,17350658468020),(913,13449243308629559),(915,11757088457383438),(926,122063),(931,28879257640521),(937,13238136269230136),(938,6777925769841639991),(941,3886938240677518021176),(942,17626459618958),(943,7613590855297156),(946,14595412521561),(947,1182540840989068910600),(948,605581067329868977434672),(949,17625670871193),(952,13449243308367419),(959,11840973461534),(965,8847113526539938),(969,2310249455769659924),(970,26130613856364),(973,15828877659785),(974,12956661827805229),(976,5912387943879447048),(977,9059798297449100),(983,26268053304879),(984,13449243308649582),(985,13449243308649534),(986,13449243308645438),(987,13449173369913918),(988,13449173917031486),(993,23126901292),(994,17626478013678),(996,14179603651206),(997,3885349735819536011844),(998,4582213080711978536),(1002,3400229267951131860553),(1011,17626477194911),(1021,6556823548657215),(1022,13238136261865001),(1023,66976409),(1024,33330098216),(1026,221981),(1027,50409503),(1028,12956662094667823),(1029,7335878509758284834),(1030,3479087575113048270856),(1031,13273313110945840),(1032,215881),(1033,11267803901881897),(1034,13484419343478832),(1035,2253678528049456635916),(1036,6867997762664845400),(1038,2292234984097868317),(1039,61972163),(1040,201),(1041,2183901133802596893),(1043,9023649163599503),(1044,219933),(1045,26198929615380),(1046,13378874294459953),(1047,4477021452534331),(1048,12956661290934313),(1049,106185),(1052,34291936927),(1055,6849983635535459893),(1056,25144671886),(1058,31730015884),(1059,8142461598002838),(1060,9024756743525064),(1061,14320799912581),(1062,131273),(1066,605617924223379307260442),(1067,213805),(1068,217901),(1069,33468265096),(1070,4548368810390939288),(1072,13839371951271),(1073,16861283575442),(1074,15828877659791),(1075,213813),(1076,215861),(1077,2183829455495259165),(1078,16930540702879),(1079,13238136269205017),(1080,25543128217),(1081,4406369501080095),(1082,64072393),(1083,7732335187937758230),(1084,7588219999861902358),(1086,7516303143849202714),(1088,211771),(1089,34426680991),(1092,195387),(1093,14385476556828),(1094,215929),(1095,219977),(1096,6767926818665001),(1097,33468270233),(1100,8670227166728839),(1101,8670227174593159),(1102,29046936197),(1103,17143959761079),(1104,203589),(1105,13081309175465),(1106,26268053302831),(1107,13378874292353099),(1110,12875151531689),(1111,4475677003494018184),(1112,605581031159509433750084),(1113,12530047282220),(1114,16930540704391),(1115,17548074373785),(1118,13378874294433309),(1119,6777926045390630453),(1122,2328763878872042727960),(1123,4582425151189889678),(1124,1182883713795790498335),(1125,13449243309435966),(1127,26267918594622),(1128,6836922120737924),(1129,605636478632801317969422),(1130,33616143514),(1131,17350253728940),(1132,6777925769845846087),(1133,3885349876898071613960),(1134,11757088458445326),(1135,12389946037892),(1136,13449243309437550),(1137,4477021444127257),(1138,7155734524663464994),(1139,2292234983696791069),(1141,8668230683808409),(1142,4439156316495236758),(1143,25144671897),(1144,13449243297348667),(1146,31729980037),(1147,13449243308651087),(1152,8177644761321541),(1153,1984368426289476630),(1154,9024747865200287),(1155,12389946035844),(1156,13768094460553),(1157,17626476148383),(1158,26267918594639),(1161,13764333998724),(1162,34288004767),(1167,34273584287),(1169,7587727005259696136),(1170,4186954939486259333),(1175,605636479971939107771462),(1176,605636479688952568639001),(1196,605618033333973108701272),(1213,605618033333971494940757),(1224,2784589848002070),(1226,17549412349081),(1235,13766475698716),(1239,13378805572872769),(1246,6795093470842489864),(1247,3470298135244037974553),(1249,26267917517371),(1252,1182847508248787706906),(1253,22587708038),(1254,13839100878477),(1256,13449243307570735),(1257,17140191948447),(1258,33470905520),(1260,34007774879),(1262,1182883750148397366328),(1263,4548406201851937460),(1349,2310320026237037085),(1350,11979777399848),(1359,23398997036),(1363,3465180459479367737),(1364,1182847685274193129527),(1375,7365511377083416),(1436,4186389445971357828),(1448,11547631627283976),(1452,13449243307572271),(1513,14539889844461070),(1514,2346093309130715192360),(1520,14539958832373279),(1523,15833585258121),(1526,3356740709502443052),(1527,1182883855773996183071),(1528,28398357093950),(1560,3717521260913914910),(1586,14685433269103124),(1587,29032788616),(1589,13449243309407287),(1591,13238136257932841),(1592,3500961729889246852),(1593,917894696594268122326148),(1594,7445551224578154575),(1595,29039080072),(1598,2346201817042747686455),(1602,6768202503454263),(1605,3465109266101469241),(1606,521695736133447875720623723078),(1623,7472853358531156),(1627,13764332950150),(1628,521695736133447875720353976902),(1629,34291932831),(1630,35850658006940828097370376582969207591494),(1631,32805055129),(1632,4548368743013608000),(1633,25543127694),(1634,17557083487415),(1635,13449243307573807),(1636,8883537142196396),(1637,310057487665015827799501343),(1641,27832180383),(1645,23123008132),(1648,33476143769),(1649,17139785612953),(1653,27025822361),(1654,28398357083703),(1655,2310319753499799065),(1656,4547097972903799320),(1657,2310319747458951702),(1658,2310249386641485844),(1659,2292234984099442741),(1660,131279),(1662,3176526769723300364),(1665,3826312857559311503),(1716,12531122859060),(1729,4547100729602796096),(1741,4583128694741332597),(1762,8951423499038292),(1814,27831131807),(1816,7436158243466800),(1817,13414058936556606),(1827,31726835851),(1829,1626381703966952278029),(1830,8315629703600171),(1835,17350658477748),(1840,8883537141141684),(1842,8949357888204312),(1850,12006684053792860),(1852,4474620095509063710),(1853,2292091427099271215),(1864,2292234987870138424),(1874,6451201851085448),(1875,23123008137),(1876,4474618582875257880),(1877,66421401),(1878,34409627278),(1880,2310249382204698132),(1881,13766483055238),(1882,2290753359209211913758),(1883,64072388),(1902,3212766672973224491),(1916,1644936749329871821354),(1928,8950049109503552),(1958,66431681),(1980,15899210901138),(1998,2328764795595381860894),(1999,4257672983957496877),(2003,4617678648870463018),(2011,66955969),(2013,7588573702766236228),(2016,7444458926201937422),(2045,16448965138603),(2050,34291942047),(2054,3212766661833941013),(2069,13280055160880),(2095,11056491107476509),(2101,13414058129674296),(2109,14250881662618),(2110,33609554571),(2111,7471477617092637),(2112,4582706482275209780),(2114,13286388871822),(2116,9024756340327071),(2117,25543124622),(2118,11056284949046301),(2119,196383),(2120,33460399240),(2121,66945695),(2122,17479206497820),(2123,24607800974),(2124,17626474052795),(2125,54366862),(2126,213845),(2127,27017948296),(2129,4475040791039851033),(2130,3500504126356786308),(2131,1792762621681473227908),(2132,109185),(2133,54365326),(2134,33073499286),(2135,4620284078726637630),(2136,217929),(2137,193353),(2138,6415121025106489),(2139,4512334934207005),(2140,4263158111562269),(2141,109264),(2143,25953123987),(2145,49888915),(2146,1806290557573987767709214),(2147,3825220694737722396),(2148,1755508912484799240746),(2149,25550470798),(2151,33750622404),(2152,6838846670838916),(2153,8949346196026908),(2154,23128775306),(2156,8599858832289938),(2157,14821433013735992),(2158,8388131031955086),(2159,16796187963538),(2160,8883537143519924),(2162,4294123987643424815),(2164,29046950533),(2165,131285),(2166,14592727393421),(2167,66974361),(2168,26267917808238),(2169,191275),(2172,8737565265909789),(2174,17065557159980),(2176,8670227165945479),(2179,17480558378048),(2180,17477872450604),(2181,5660923447027194394),(2182,3465321331036290591),(2186,3356741605425482884),(2188,2345840541702659268140),(2189,23122480772),(2190,3357093515296004127),(2191,17626476148399),(2194,4257602198841612812),(2196,17552508808857),(2197,15241159205464076),(2198,8315613968881189),(2199,8315629272586789),(2200,25140474510),(2201,203559),(2202,1182847683278768462344),(2204,2347284656512144340122),(2205,17350650070681),(2206,2310249041706917936),(2208,13449243308651070),(2209,17626462249135),(2210,14680696332544092),(2211,13484427681523804),(2212,66945689),(2214,48050836),(2215,27967176334),(2216,55937172),(2217,25953123993),(2218,1182883711112241246253),(2219,1182883712145319038011),(2223,33065617046),(2224,28628561029),(2225,6903991436094233117),(2227,34291942063),(2228,66945723),(2229,13449243308357151),(2230,2328115149420424915480),(2231,2328764795594038341652),(2232,4294124750164023974),(2235,16241447170093),(2236,8949634914645544),(2238,34291155639),(2240,8738941802938417),(2241,17350658479796),(2243,4476744291613743),(2244,4476204769075349640),(2245,4584540758821137588),(2246,4476741068553263),(2247,4257601786538389549),(2248,17488635873978),(2249,3429292609877126290),(2251,4475784486135107734),(2253,8953901983034518),(2255,17074301029576),(2256,1182775522125425176624),(2257,8950049647425088),(2258,17488635079360),(2259,6450858252650632),(2260,6633810580689949232),(2261,27835851439),(2262,27835861128),(2263,64072340),(2264,13238136257932825),(2265,13238136269210153),(2266,8175236217655944),(2267,13238136269204009),(2268,6867997762386956868),(2269,195441),(2270,6633810855836287533),(2271,14183095640600),(2272,1182775451479786942512),(2273,4620569546816809016),(2274,17488635068569),(2275,23384653361749),(2277,26130613856301),(2278,3266422002887440408),(2279,6849983639429622331),(2281,7047336046114840),(2283,6204150617763885),(2285,12113454063631),(2286,7659784599299199496),(2287,2292234984097075741),(2288,4583128694715855381),(2289,55912565),(2290,34013014676),(2291,6415941483393564),(2292,6344752280928825),(2293,13484006623171610),(2294,17411844898860),(2295,7261191864614940),(2296,14867740567176),(2297,14680696055428653),(2298,5626442899552495640),(2299,4546043541656490550),(2300,17626474054327),(2301,12956661826232365),(2302,13378874295999005),(2303,13378874288141869),(2305,13378874565253212),(2306,8668230684855446),(2307,13378874286303789),(2309,13483184410627086),(2310,1002943681208161340304530),(2311,28367202948),(2312,12805221734031),(2313,1783539883578565355560),(2314,4492422150445411471),(2315,6777925770106138137),(2316,14539958832373262),(2317,12803069782666),(2318,12004196973291532),(2319,8775501788295826),(2321,2292234983030164494),(2322,2310249382205471252),(2323,4548368738433657374),(2324,14183504092806),(2325,8315625267058736),(2326,2328764795595381598750),(2327,8315624722817039),(2328,6697143594672143),(2329,17205419656858),(2330,1182883713795795742768),(2331,1182775521026579378708),(2334,33467740819),(2335,27022144150),(2336,1182775521026580179476),(2337,17486880005263),(2339,22967089926670),(2340,1163698193149439382459524),(2342,11971292036370964),(2347,2273315703342698146962),(2353,17618138128559),(2355,4439752591629954185),(2356,4474619545753245726)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31987,get4 s31987 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31987 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d184da770457713a84d677e44f77909f96134a01d10dcdee13684ea7d0435b0d6843680d86827da44371a7868a7d4435b8149f561a4a0250bcc27a22c98e50b9c142067427f09f952a85a953109fc27e64b8752654427f1d0a16a64c42732cb8b0507ecfba58a402f1db802e3be8f0e203860a3f6a285048cf063c2857e21a406b0c694ed00bc76e01a802e2228afd00bc97201a876e0bc802e4a4a12628e402f25c806a00b834e2f9835a1db82f21bb85ba3c18efa0488a863928695048c1223e781fa7db92b507ec35a07e86a28759409048c2c62e3812207e834e0d68fda1099eb5048d28a4a592b620fa3c642a406b0bc831a25c87be048876e0bc85ba1bb827201aa1261a99506542820a24b406b1db827225c87be08f812201a82f21bb8f063be81fa3f6a1261a9a3f29138e427c89ee23ee8db236d93667c69f0e30e8d0109cc9721ef823e048876e0bc85ba3c38f0619b8efa849857629141231dba1260bc831a25c82f20cb94ed01ac9721db82f21bb85ba3c18efa3c385de1d5880e240851623d851213d8612143803a19b843609f8f0e3c1866e3be880e13089721db82f21bb85ba01a827204882e63058f22238a0a90b9c6821a288e27e741233c38f0619b9f7e8228692238a0b901ad51a1cc806a18a832e55b406b801a09678a8f2233882e6048a09a1279eea427823e4508a862a8806a823443710d884a09c951a2a2a09e1ccc7321d8956d2a2c7967d3484b8159fa21a0a0ad10dc31a15d909a5fd97ae0448cce09c843509fc31a2a24273212883e0cb94f100ecf063c38e8609ca3f232183ea00e827e92b4a8b3ee857660b48e33be85762384a7f66d80223e44a7b0549c99291ce429138a46542950685c94f1291c1fa7bb9f021da9d6928ec3164d14a33008920d26ae0d645e49738a4876d24bcfba91246877e486867de492b24a8a0d0f5c3d61c9491b08281fa57d491700991bd23bc32e239c31a53e48030c6988116ec5761bb82f22e385ba3c38ee62009ba66ba8dfa3ee8f2e495924e371911a3369ba20c6985a3c39ba62c98f0e2df8baa0cf8f7e6d190e243795d1200c8023c382f2849a292606831656548031bb82f28a48b8e3c38ee62008dfa3ee8f2e4958dc633688e68499f6e61948e73c383167db95dd200cf0e578a1260c598690bcc76e2008fda36b82f215d94d50bcc6ee3ee82f1238df6e39042f31db8fda36b880252e86ee3c394c284994aa43994be8fc888a37e8e923be9f6e390a0de21282f252d904e7a8482f41097511a9cfd63c18efa1c186a64ef480315d86ee16e8f063be8f0e20096f65be970a3f6a12659288e23a1888a20b877a09c967a0f396ce212a1d6390970637da15d20bc5ba20096fa3f686ee3be9f6e20b9709238c80216e96fa3f6970a1bb8efa5bc87527db882f5c18df63908fba83448031dba12620040134058011200cefa1ef8e420a1823e1f183221d396611f1c32259947bf7db876d1dfc322595477708097591d3c76a0808e027c046ef1bb8efa1d394da16e9762849832259a474f36b8efa1bb85ba3f697611bbcb7e1bb874e4ca876f3be8f0e201474f1bb85ba0c68efa8a498851c2cc4230f81151bbc76e1c28fda8fc87561d386ee3be85767db823e39087761da87366e3477707e83169139f011dbc7561d385ba3be831662147573be8f0e84988051d3c70a1bb85ba3be95fe1d3a126543474f3be8f0e5798ee63f6a3f257288ee15d96351c2c32e3de85ba3be870a36b95fd1c2cefa3de832e36ba1261bcc31a54346ef16e8efa6c386ee84998311bbcefa5c386ee3be85ba8a49b0d1bbc31656b46a739b8b3a3098c3e3b7467b2c9875519dcb8e0b18bb245e45fb0cd964d175c33659445bb3c38efa234880516dc32a59a45732a08a7d153e1de153857217e86321cf80e20ae83365b2883240a98d515cc32a459826a44985da1548efd15bc89a125454f3e180e2098a122158807e03c83360988562477854e3c788d219f8801153c26215383024b6819209098e208696a5153c1de0b492de4b68059152d9fe3549a0d151d7da88c99d1141c5aa90845035aa96ca217964513fc7e203a44cb23e84c9113c44e3cd44e33569c0d137cc5628344cb3e08fe912fcade2e044b38eba24a132a015128e3ae812446f11b84de13984ca7d2446f1199dc61319dfd119c4ce1389db1110caee28c8b8110fe266479443b40b9e110d4d9fa0d49f561329f410d4c4de1349ff9068c2420688a622eb8ba63f68b3e4f2833a4a341a309089162468bfe2fc8d822988a3901dc352068406f01d806d10ccfae3b8442b3eb91ed0dac8460da44233ed998d07acc3607a441f3e891c1106cdd2361441740f8241104cb1a1c2429b2c78299103cfae334440b2c48971100cfae8ab43ff3ee91b50f2cfc28de43a72c8937d0e8cfc68d9439f2e1907d0e6e3d264543973ef8aa50d0c83a88641eb01d892d075cf62041c82e92340ab1b9a0ad025cda641640733c48de101bcc362498071) (ReplayFast.packedGroup 6 0x24b4a272ef8bf253497965e390425db8a662d68a252fccbbe4108bf22f08a4a29885f627b832e58a960a5868ca23548d5e10c4bf32ef891a2ffa3fa49084a627b8bf20cb8e7a58a8d4e1074bff0cb962d2fce3fa490832e129962a586843258c4bbf8498a3a8498bbd0c5d8b60c5962d2fae3fa8dd8f392f9d25232ca3f52f8c3266614bdb17d82427558b3e63b80d621a831a62c989262da26a628486b2218afe1dd454b2cf850a6829a0e15299fe3288e5a2e5895221a4bcb85196292efc9722ecc32e5414b5b849827a221853e5e5830e0af8ef2396816a1a696e2064977e2d5cd5207548ff0b18b8e23f4afb8b18f5d2b7c31a62e4ab317b8ddd2a9d892628803f3548fa900cd95e00c803e2a2c846214984900fcab649a911a0c6984a62498de5ef40332cf8ba6292826263382ae759803e00c88168c38325027db827129c2e70e809e3998d52075816a05da10a62c44035e5978e5db977e2e58e5a3288e8e2549972100409f7129c3a6ac817a213809d29ed4d20c69505027dc2e0279c39299d78e5c9976e32899dd291ca5a8c64a3b5348a270c8966127bc32e58c49a3598950662e98b647198b125cc3220c694d1096dada6c59b2668b825a4c8492f24b97e68f9926524be18a612472b3458a79165e186638830d057c3da3a1998a165872a35e89a2057491b3bc8eee71348ff8ff911288548e300ba11260a4663226849709a849619848ab064824107ec1fa58b489721482ca387488b17d8156782486b65e8e8d1d2cb5a1d2486386d8e8d1ddcb3e63b867201fa2991dbce8e354895265e474b2d5925d1a9e3ba48b469f874924905fc86205f91a51a5d25e2d5926103bcb1e03b8a25110d7a2631831658f42ab2cf82a9032c0ca2bb8b82110a45107ace7a9148b81037c0de07a44d32468776531443710da01637b84d27e1468f76e9df10ecc7f20ec96a51a0ce025e5457729d8b810f0c68215d42a30f083b10a7c2a2907829d0ecc3b21fc964a0c89d5652e43c30cb83b21fc83c1178c20a2e2a43a3364593638a1a115dc6967d545730f38541131c26a45183ce8c987260788c59111c4c615c440f07c82e90f0dd5601a43b31a387de1fd87f28029d5607983b20c9888e23d848210387b22c98aea08f86a61789ec20a39ff90ecc3c20ec440f52e95b255a95aa0b18e5a3eb86990f0c1e6755868e1f787f61fc890210385de80287b22c99d5a08fa4220f08bae292909a56c956a56795aa2139cf50f0c4460f0832e5c443c3120884e0f0869d111c32e5b3440f24085de861a00a1f787f61fc860e15d85421ec909a7568bae2ba8b0a333811206485a229283062df8c52383844610395b235495a1103c32e5bc97125c297024d3874a1034577240859275643c30a3a00d01ec07a75383c111bc46e15d47570b186991a9c4ae908814a0c0469b3bc8482213a3d64e8468f1f787f25bd9d560cb959512cc8462179819128c4b2128457715d84eb1a384ea725468f76d84d677b46871a19a222119a1d1a1c84e2169ac915cc5727d646838979f421339f85109c4261a19eb5011c0461a09ed21a3a0251a0c69a1a09ecd011df568069ea500ac04600a816515ce05e1359ffd017c572017469f120884e7b244c71a79f96131a01d1a7c4ce86446978969ff9017c05e2e046137b49efa1339ec515ac0b685644fb17d8b990f8cd763a088a90dacc7e3cd826a42da13e33340673a1827a1c9922a019830d010c22e0a940332dd8b3e010803209098ce0f88ba5002c7ee184800a23f836a36b876d0dac00a23f8dae0da43e3299810d0dac00a21e86120da95260cb96810dac612002888622583e20c9881613e94ae54e9522355836913ec32e59f969e3998d563bc84fa3dc43e3184800a23f967a36b832e547431f47c8db902acdfa3ba8d568788b8e8a3403b3baa28e8a0400b240860a18485de13087da14387f60e280aa22286a6002886a0c7803a6598fba65a403b3e98fae658400b00e80090c7e0567e8884a1a7869a8378bca7c240ab234856a1a59382643991e1d599120c7883e86183e28159fe619a80a91a5e1d639086960c790011a5e1d68618dae19a823e1a5456b15a990264198f61ce8dfa3eea385222e18609e830e1508bee432486b3e697a91efc02e8be476f1db87be538476f0c8876d1efc3220cb96411dbc31a52b47573eb8fba909474305e91a51cccba62eb8b3a3fa46ff1ce90391bbc8de82f431f0c786a759e831a5eb431f1a9969a65197c664d825a1ce86fe0c7831665a99568a495351a9c6a664a97b65a08fba0c7993e2e3873a3988dfa1bb9f6e650820a2f146ef8bc97de65246a71a9967e5ec8b8e0c595223ee8aae49084a68b5993a8a4832a64b46a737e90e61ce862a59090d65efa152439873a37e862a0b18b8e39888ea85b93922c897ca20694e28a497b919bc66e3758dda3b546a31709a051a4cb3e63345bb2d48b290aac2620aa457f21c841d15dc46e7d8a0021349e1913dc8f627b44db13d8576)) (q (ReplayFast.packedGroup 6 0x308cb8630847d33c387d10ecc7f60ec49cb00c9759243cfa62724057015a419036c90e0364557227855530bcfae91a4413296841118ecef218e471b3ef871930acb8655443e73bb83e5252c45e252486f2c8886d309cfba3584c233efa39d305ce927ce4c0f080a46d301cca226a4bff4108b5e4764bf300686d243a496772ba3162594bdb2e3812645e9871260cca22c689811b5cc5e1b54bcb09889fd2efd5e256aa16e58e412322f81212eec6ba1afa35d250ce3625049af1c28cc124fc232251493329d909a24c893e29a8f4683e89ad0bccb7e0bc4bb709a88b2165495b35989592ecc09287485291cac79e1ca8f31230e1e6384412304888c12d6d2661128126379891375b891285d8a762ce8e262d789da0128b821858c763c546af37986ad2cbcb3a2cb407301ca35e75b809a39d8b3a3b68cb62d64b2f2c08b2e0294b5b0298b012cbc22a2514187098a2c285d99c629d8b3a39d85da449851e42da15a087818626591da5f39ef21c84b0b09885da4498551259c966856495f2ce909a29a893243a8e1a3b1895e2c045b32cb8e2a16c4b0329d8e263c58c0d185ce721858f1646a40830209fdd25fccfa35242c30b082c661a41870988186063897e0164aef2c39515032c0ca2c14adf20d8fb617a914a282c72e40a49d303598cd194c8b21c7872619483da29c464703c86450dac7223b6845e0da497f25f913118fc0f218f49372848a0a24d89d12acce76475431f2958d525f8831d15bc26a15b4aa7356a48d2a5caee85541af06b90252a2cc42332452322c852129edcea2a547872cfa25209a8e868af88ba2dd46c732a8c9a1b18785299d8ca2834a5f69b90422d78ba66ee9bca292895205e8e4d28ecd4234d4a2738b8d3a3d549ef2a18f1e382a2dd1f3cfca27b87cd288ca6242249ef28885a227b49bf09e89bd268ce8622e90d90c4c8be0c4a18609085910c4c8be0c481922c0830d16fc9a216f4a2322ba13127bd216268c8ae2c08bb91f4c8ae0b587d1173c47e173497f2dc830125ccd463d540ef29380ed063c1860638059256c17a92346ef00c86ee0cd9c111bbc3361bb477715f8ba51bbc6ee00c87767068fae2cf89721bb8b3e00c87767068fae0c6987e4778ba66e8895a6d78cf649a926e408882232c8fae4108a626fc803e700495b512944615447771dd8ffe1bb47771bb80328e286ee00c8b3e1dd895a25cda824108ba66fc8a4a2988ca21799c01256c0321bb831a61f944a51188be2dd47cf0b58fca22b87ce84c8ae62bc8e822e88d0524bcc928da491b36e91f247d8d8e112914e28848e3297895a32e897d224ca5a3a390221db47771dd8fc63f09c451dddc123ee9c151dbcb220398bb51bbc33600c832e57d45e72548ab115fc8ba09e8e8629a833e48a830e2dc8b7e3208fce2e78b05152c902786440332985e50b6c626096c6ee49941fb0db8f5d00cc0323e78dae00c838a07e825a0cb840107ec2da07ea00a29e44035e4978e3eb97968028a390c5c326756425b00c838a096a1263ee8bca5e342db58a8fae58c4107359817a041425b3ee8fa6712403300ca2d241084020968b3e755a2a62e9854a62e989262d8a5a2988ca22e58e5a3ba876e628425b100803209693b22ec9661096c40241080328b4854a09682da5c99b8a53497925e5976e90b831615f454b410838a8b49c4671298b270b8eea0dd864a2c59b822ba816a3998ba62988b5670e42db100904200ca2d209682da1928b162ba816a2e98a622ff89ee6e28eea152832e582454b2d5832e58642db6e2904254198ba62498b6612a42e487911a1298e8e10782da628425b100838a00ca2d20dd87d609644031009d5625c4403410838a00ca2d225c8b3e2e98a620c697925e397965db977e0c58eea396817607543173538d5239e977d092cb8e37e92b100cc0320928b3e36b9d568a48ba63f99bda4109bde2928a626f59bb62e58eea3969bc6328876d092c032577832e5d0409f3548be900cc38a02780320c58b3e36b9d562e988fa24690422928a62152840209087ee092948a2dd831a62c424b0909d5622488e285b824a6e19c3221a8b1a328919262d424b85b8e5a0908b8e37e8aae0929242495925236384a64478cb210c8aa651d87766dd48e309093f22dda0fd224d4962dd8add0c5c09e00c90420c594d25af97965e3976e1fd87ee3bc8a663b28ca25e49706464876a37e96622698b2a221827a5b88d52863830d0c5c03202790422248fe20cb955a58a960a1fb8eca3288316569489300c809e4108baa2c2832e556962a58287ee32895a61fd831758c8e5a246962e2e399e24ac425b2689829027c38a3f6909a8a4a12600c8baa2eb8ae6298892e1fd87ee00ba2fa3e388920968a3a0c5832e58a809e541425b09688e124bd7e60c89559027d0e657040330e28a262cf8dae755a2922e988fa240891a4108a4a29882421008bda027892e00c8bf62dd8a8a2ad92660c6844a8fe98b524bdd5613094967138b762e3831a) (ReplayFast.packedGroup 6 0x332850e00e400b01c81a2002950e54494ea53d80aa542870637981fa2f6400b14f827a22182ce0c3838a0a7839e579958a58d8ef2213a282499926a84e911a336803285da1be379a4868db8d5617b800a818439f0e28b8e10695e25618f5e499844a049839e143cde686f8031106cb8e37e812649092561298dc61078cda00ca176355957210c957d0a7c53e0e2827a221830e0b3963e4b292c657a963a37e8aae495924e371911a33680322c9a1be431a36e002953a150871e031841a1a7865d068c33657495fe55d960253e8eee213827a33f95fa2ce8e763d79266112839e57da1768568b5e292894e1d095f101cc336068837601c87da60740731f68071034d81209b98c101cc3760cd9802621988a14398823558e763ba8b8e0dd826a2cf83360ad851e01f829e01c987e1258e0a2059c66049407302f93564d6a1762659876759807237981264908d8e2568a6261e401739d826a8568a762cf871e1c9866600580d22cb450f0cd837602a9885068c7da0cd837653e40cb03288062d681a223388563fd85c221c984e6058fe619b8906177850e212487306888561708ff621c838a60b48732cfa16e297986d215d8c6615981260d98722e388560b190aa37e8e0a2a898c1068cd0621c81a22cf82fe6d29a523d7926e20890422d79b6e2569b79068c87234181a231d838a6ce4c771a198d649b88220bf8b3e68c90422d79b1a2569b29068cb3e85b81a2297838a6f84a5f85b8b8e29798d600c9266382a289068c262205885a438998669b81a24f1a429297c3b669b914a49b8822297487334182622cf8e928cd88723169a1e1a18a466b44c5b39682623169b4e69593a2213926684e8c76336803131de17629285ee73d8cf26dca47e8fb4c5b2e38dfa00e81262059242129841e35593c22dd48730988d361a18c5a6bd9a3633d926e32c8c7600c8b1221c992291f8a466c74c77355a1762928a464189b1e91f9921316c2622e38eea00e98d63798df6499803208388de112a1d685da35e3cc8a4a07c8d1631d82c61e782ea11f8152240852a0d38c5931dda221008a4631d4d37396826285b8cd21ce803285da2c22928d1269c85ee216a055344e16e0988b8e37e803a04988162169242661a1864f198ea0639a65341caa66d48d060e29b91341d41a6b994166e58aae4958dc633680328758c5b23e8b752a9caa66d09afa68e8c5a0e29b3d316ceee2e38e6231680326cd8b1291292b207ca10232982aa0409925316cb3e85d8a4a3164aa73418aa60e29c512a9c2622cf8b8e1e380323828aa60b1862a4e4881620f90e266181a26b093d690a4aa70e29be51e3cb8e0ed9be66b082c63bb883e1e390aa442910e3798822414a35e07c82ea4108b5e06a9c362a99c3d341c73a3179bea6b185ee20fa055317cb3e37e8b8e1ce8e624108c5e0b188ea42a8b1a20f9aa1317cc5e69d4b5b0328b5a2014ce353c951253ba16e53d4b5b2d68ce2341838a5714d070e28bbd338cce256d956e56495ca340c84e33fcdfa00e4ce3338956a1a19042291959d338ce9285b918a57995722168039332d59647395ad2d6d63e56395ce57a95b22e382c620f90aa37e8e0a2ef8aa30ed8031244d83e616988a85b981d1a8c336574959a56ea16e58040cb1f680c9170cb3e4108b5e0ab85c25fe97f66018b1a1bf980d170c85a6118c3a61042af2cf90422d78ba629282ae62a980e30e98990abce92467803a49b8dfa32c97f673c901109bd0422d7989e30e98ad032c336032983e53e9802621988a3998b3e216919649b88224108b5e61d895a61e40cb332826e89882620b582ae898816a04788160988b3e0b583368e28b5e2e982420128a4a0b786a229d8e261858b06032894e3b985c26a291a670245c320583362e38b5a3ba98d63da8d5669042af0cd9c2670883366a385ee2e39462517816a2cf90422d78ba66ff85c27038a4a1798d5a2468caa345995a84882ae03e80f21a8805a3e49c8e2a8891109bccca0b5833657f95fa566957656e96022e38b3a399885a465926611281263798e0a57da1b209b89120c04ccb3a48cca04788168d283367889b06337803a7059b0e3349b6500ecb8e00e4cdf0cd9e226c49b6a7068cd31ce85e9332c33657f959a55d95ba5808b8e37e885a8a398d50f5ce8a0f54cc73988cc31d18eb12cccde637d997e1bb487339696b221c8ff90bcc02a30280920bc40cb0988a762cc80c932ec70a3314cb72968eb5123cef6123879d2abcb8e2ab4c8b3baa3f931ddaee91f991131cc8b22bf88a931bca4e305cca230548ab66188aa2dd4c5f4108b5e6f08c3a6f44c5b4108b5e8409b221799b31315cb1237d8a79314ca4e8d44c434468c250e1c3868d34c3f29683fd30eca5632885e530dcdf63288a5a458891e2808d1689e45eb2e2820a920442317a842220d9029305cd5236f91f236384a625b4843328989d1c6cb861c643e721083e513ac6028c044e7305a459061c376061406722e8065119c4ea1398465))) (q (q (ReplayFast.packedGroup 6 0x3d7926649b88de30c8cb2123840235585ee05e8742404831e15e80ae3278d2e10f83c50ebd0426e6439f2cf8ba6292839e2d79b9e2138a450e7cca22c68e8e254902227489850e6c2622cf88c68cd82fe2dd424b7558b3e0cd9a8e6c49c2209286ee3378cda380a13a488a36e65699d60e69bfd092dd560cd9c226a38b3e2e9826229da2c2092839e6ff906642399d63629c0e187995a32e8d5a17b8ca681b439f0cd9c222cf839b30e8b5e703424b6eb94625179b126a3826246388c66daa486861883e18a866a06384e282942470dda2623c0811e2cf8ba675583366a39c223378a760be9c0e29a8c3a6ff41e31fd81e20cd95fa566960253e8e5a1fa86a222c824657d85ea0e6a18615c424722c8b262eaa1863d2a1b1078c7f60cd957657e959a5808e5a1fa95d23bc884e4e8926649a88de446a11a00480cb41095ed004cb1a1c38ca21a28ea1002c00a2e6833603a80120788b9a091850a25a824a5fa97d203297f1092d1de20342470cd80ea55795665399542223850a8618b1a8ef86fe18c95460dd8071004c00a2e6833603a953e00481e33f98dae0cd80ea55995420ed850a2bb8031004cb9a00481e209197ea5f497f21518cfd091c33603a850a2e6805609180322c3824a54599aa1a191ce666424b0cd80ea0158aa666f42470cd80ea015850a09199aa66b868629142470cd80ea0158b3e098a3362e68246092a16e31699b9092e17629282628b099ce34499b1091c33603a8b3e66f8c5e1e341e3557954a5598d0255040130cd80ea004a2a614297ea5f497f225a80cb2c68e5a3baa4d209240135579566539954233f83762169545002c01200240732238571005c2628b08bb5004c0120058072201860a3f9a4c501cc07222080ca0e78b3e09aa29a63b84c607c807e0eb803213982462e281e21c78e520f698be60c97c61d98bc50f6cbda4958dc6279a49a41098950ebe29a2cf98ee22084c609a821e8c983da4e5439f53d950e54494ee5428aae49092561298dc633680322c9921a2d79501032c60a015a12e14881920af80ca0e7803208f8e420eb8b8a56b963608299e23369ee246681c289543af2e38eea0eb95aa56886c249084a648643af38295160829ee22c495e207086750e7e12e0648242220a186015827a1828b26014a1be16590c61c7a3260a7ce7e16aa1c22ec40cb015829e56c40730cd80728e294f901cc33601c945a515855257f40738e28336574959a57e8aae4958dc63368071005c01203287da22683360dd94fa12583364d5935a00540cb00487da22683360dd981e621988a6208eea3968dfa09b924249384a64468f62353839e8b883ce032439f18180cb8db97b9004c0ca0e7860a0eb838a2cf80121138406605981a60b983212c82c633d8b8e473803a4998032379820e85da35e29281f20ba8a6a2d781c26088c1660944071019852613983a3ba8e5a2ab9242129921a61190666108b1a3288249101ce6685b986e61a8b8e3ba8dfa1bf8f2e2c6924261784a641998623d8401314b844e61c98c6615936e4dc983663082c63bb862a2ab8b8e1ce8e6237e924249388ea26a88d6440862e4348abe2b28aba1e886aa1c08c1a307840631a8011113c52e2f8888e0648c0222a43f73828e0271443af338888e4ea850e0eb844e2e38eea0fd80322c486c2545924256499da565450f2ef95c5113d5e6572a16e56b43f7223a18686f8de631e8eea09b92421298f62353841a1138cf60fd9595113d5c648695bd106c88e83d819286e43f72efa16e1bf8b1a48695d641995d90ebc88e861963e57395ea56c963a2e382c63bb862a7328cd21ce8aae23a80324908aca2c6a1be23591021c0961672ba3061e883ae4198d7e173439f03288050dbce0a09b42ff0cd941e4fea16e4f942cf0af80de2d542af85b9b6109bcb8e04941870cd8911032c0ca1f691de0cd981e60f98866228e660618eea2cf833639181fb2d79879061ceea2e38b3e0cd9266083844a0498de6382987e8d781f243a98762968b5e61e8d522d589524978b62037c1aa0ba40cb1f6833656e95fe566960253e8b8e3ba88a6420a18605a819257c80de57d8e0a0328125037cb8e85da1be2928de604997a649040cb0db8e4501ce34a57d400b032807200280de06180560bf981a5fd983660b884e0ab41870cd9aea6079b0e6c49a2621381866c2803a8d29981037c80601582fe07e80de62f980e61b8e5a3bc884e3d9926684e8cda00ca1762928a46100989a67597c5037c2fe2e380de602986a21385ee3d79266237844a82f81261a2a055037cb8e8a681f22cf98ee09a8dfa33f8c562f6881600c9242493a17608784a6292a3262fb841e3cd8456117844e0fd810235597fe60186760708ca27dd80de7d741fb60498c22cf826d015c26a221886a176a276015418709a8b3e39d8186147a43e2a081e2068cbfe1c840ab0cd9c263a48aae4958dc6336a34a706400b01c8336002959a53b956a56595b256b853e21382ce0e295aa) (ReplayFast.packedGroup 6 0x61c9523ba8cf6211874224340af0cd88e5020c31a622405f312897d015ceea2f340530c698c1011c32e002c05600280820c6804607980460a880463f89d56130909a7a6803208f820a1f787b22f08aea2928a6205585f676a9ee627e89e223d80520c180ce2dfa1aa3d5805e109404701181862cf84c20e290422d78ba629280ae0fb8eea8fe924206284a609082628a9886a63a9af233d9ad502bcb3e2e98a4a2d790420e280322e2820a0db824a13998be6268e5a02b424b0828b3e2d78242410838a2e2a2a621a83ae0928e5a0e6436f08295160db898e2c392426259c2a09898e90a0c15617d8549061c3b62cf84c24108b5e0a081860fbc4fa6ce9b1e31b9b2d0a0cb3e2d7904285d8a4a0ed81860a098be0d6d89a0aa98a90a0cb3e2d7904285d8a4a0eda2768a9886a0eb824a0aa9b7e85b9bcd092db7285b9bbd061c3b685d8a4a4108b3e2d78186062ceea8fe925232c8bea8fd8d526298ca26234187130a2a62034047011838a00c8b8a410818656b95aa5678eea3968df62c48ca24ac418700c8e4208f820a0619f2224085f67b8418738299e258d40470ed8b2601195ae56a8eea4108b5e56781b656840472c9815617d90422d78baa8df8052130880e2408376011405354294fe3059501011cb2608d805213086d642e80460d6891628c921272ba30673091ae259a3120fb8282468842e024953634a9e19020c31a02040d32e88f4e2884083002808207980d1020c05600280820348b3e2e98a4a0cd90422d780aa2cf8b5e0558dae13083361ff8f4e04791de89887ae172861a0f68a7e7929e1e1339e01034c4c220440ab620987a0aa9875020c4c20cd94fa57e959a396808257d8cd256e83761ff40830cd8b2657e85f64108b5e57b8c6e57c40570c6800a01595b260d83366c4a2a6061405700280aa0e2808202a80d200c818a755824a6319c526fa805685c9b95092dd560fd820a90392563719042336a49a70d418b0828b8a58e95ea33682c6466900a05582e9061c4c2755880d034c0aa2c9808213087b2203408302a838a02a8186034808200c8e0a082818a8a998c2279837e091d24e8e5418b544963a0dd9cca33495cd020c0aa06180d2020818a8a9a1766308a4a37e815634a85f68e5924e494911a42c8cb28db84f28fd97ca0d78c92328860e11e8102627418b2c9818603484c254492ca4b1963a0dd8b1685f815657398e286f873a024a30646b8d2a78e418775593b254440d3631a2a658f408302a8b26020a2a603440833c784c2544963a21e837685f864a57390ba86f82761ce9cae8c183f246b8d2a02040ab0cd988a580824602a81e620140ab0cd988a0919c2202a824a061818902ac336708824602a9bad091c4c209181e6204424747783760cd9c22091a34a337421f24c821e006400b0c68009100c5161448a210f6cd563549a7d0f1c07206742e712a82e50ebdb8e85b9be10e7ceea3bb9be5002c32e00242ff29381e32c78e6635489521a5412b0dd8805004ce7e1998b41002c012002403f3358cad004c1e63c780e20cd81e2755803e004812a62241b73288b1a2968e5a2d58e8e2548c1640881b6261412b0cd9d56620812a410987504acb3e2e98a4a0cd9d560aa81f9004dd563c780e20cd87ea00486ee04a9ba67089b0a85b8c726d8412b3c780e21fa852e755818a31c81290abcca617f8c2d04ace5a2e58b8a29b8b3e2e98a4a75583360ab9aea4fa93e26b382c63bc884633d926649a88de43e879e1e68cee04a8636127909e0eb911a2c48a6e328991a3a8895637f91c90abce5a2e283360828cda3808cd2461840a6d184a632884320e7418b0cd945e51885523374013755833600494526e9944e7089b0a00582ad004c2628b09d560cd818600482fe0f1818a0e7a16e6c090666bf439f6d690666d542ff098a2c20cd839e0bf83af4109afd0e7ca1609088b22bf8bb50bfc2fe0cda16e4109b550bfc3360eb4013098a2c22cf8ba629282aa0cd80122d79b01004c336004818b22ca12e8618192062824250f8a71004ce5a8cd82fe16588160e782c63bc8ab6499926a237911a00487990e7c3362d79b9d0aace5a354839e2548749061c2628b08b3e2e98a4a0cd9b1251794626eb80161659b6a788881606190426ff418718a873a2c68ca21c3921e488922e23590ce85887ba2b496a225d80d624782aa75b81f21ab403f7558b3e3c780e20cd803e600981e622988239687ea61681860b18ef221393a2499926a237911a1e6801261d8ba66758a4a10097b90e7ce5a2e58ca23a38952646439b38080af328840900fcf1e03887ea0928b3e2e99d560cd803e6a19ba602b8b5e70140af3d7926e208833629a895a6fd403f3c780e21fa824a2cf8ba62929d560cd839a02b9a5e00f8b5e69f403f354843249a926e408882232c803e69e99d641898fd02bcb3e2e98a4a7558f1e0cd839e02b83c621384022d79bee675994d0f1db9e4199b9902bcb3e2e98a4a1b783360eb82c63bc884e)) (q (ReplayFast.packedGroup 6 0x32388ae0b5866a410887e0dd878a86584be0ea87ba2ba827619089d62e982e606789e227783e2168852a4578462180934e81140a316b8f1e23481623fa83363e7904202884aa1948b3e0ca98ee2e9965a152964e29286022c687463988cc63b4923634a886659188f21f8881a59440a31a4883a3c387e222b82d61ac887e1e2a19691983aa2ba84b62758ba61f491a227889da1ae86b6028483b19a88334108336180833a53094ca15c8b1a20c94be1d188a520cd042532857e0cfa1762de94d2195cb8630d411b0468961171c6561c7415f22e827a171a11605747bb0cda3cd19bc7e223488ae21fa19621d88d9194c33619b45cf2cf98ed0f2c6ba1c7438f0cd96465988d2a4d741633f4833605888ce3f483360588b3a0ce98ce537416316b81623e7838e0f285ab0cd86020ca964a1ec964d153c33620e883259343cb16a838f23485ae3c781622018b3a3e7812a63383360e3852e0ce88aa52e86021ec412b2348f1e04a41633f481620cd88ce0cd869217341633e785ae3f48b3a3c78336234816219487e216a84aa2d787320f78726292849220c8d5249b87ba32c83ca15346533e785ae3f481623ba8b3a3c78336234865217687a22d787320a98bd21c98a4a1b48d523b68f6a324926e32c860236f47bb0588eea2ce8f1e0cd88d2172838e2d787320a98bd229286d23b68c921c98d523578f691c9c3360ca965d194c5ae3e78fd205885ab2ce98ee1e841632ce83361a481621f8849a0e399a60f7849249b833a32c94b21f094cd0f7ceea0cd96aa34a87ba5c841631a48b3a3c78336234880a1308162176838e0ce94be530860212481ae49b94ae8e68cb2181847a4108b5e324a37e31994cd0e3c3360e383ba0ce88e50e3c33616a41632348f1e20286922ce93a639d827a8af88d622c8b4e19487261c781620e383de1ae86be028913e24e8a89235c336234850e23594b60ee88e749b88224108b5e532895a53348d70cd88d217285c235583ba49d88662d788f2362828e0a59cb671786ba06848cf0ca966d22ad4be47796d1229c81a4078cc5001ca5a03980061869d09226dd3606f9e39223c606231488344b88f112fc9ce2988b5e39e87323de84bd21ccd525f091f234247c33548a563ce47bb3548a563ce91f247d8d8e129844a3d88b462b38ae11ecc49220c8a0916bc7b22cf98ce16b474b5e0972a71696e517cce5a0cd88f244a912e129911a4e18f6e1c3973e419973916bc74a3f28fde1ec8b3e0cd8f9e16b87e61fe80e20ca966659b96521ee87461f045af1d28fca3f78f4a1ec8b3e0cd8f9e21c87ea038832a599966e592875e0cd85f216b88f220c87c363b964d16bce5a44b911a1f0870e59885ae596487b4468ca22968eb61a08ea521cc74a3f28fde0cd8f9e0ca966659b9652592875e4e1882649d886618088f11d2c7b20cd832a1d2434f638859a0d3846d21ad72a2b796e51ecc3361ec88570ce8855218ca5690c48575358fde536484b5d3973a5cf8e5a218483f32c8c5120dc5f20cd87ba5ce8c6e5cf47bb209a2a91ecc78e3f28f9e1ec87e61fe80e2410833a14dc33623494de53094ca17c88263bc84aa2c6853631b93ba52d94ce1d1819284b94bd1ecc78e1e8833a10841df85da35e86f9d6e07789da15d44233f283363e794de52e8e5a1d7860210894b641094ca31b94ce29889ce0648a3e2d747a30cd88d212a478f0cd833a536474b1a496691cac336173413b0ce8336534872a04e837620c94bd1cac336534905e53047172c48df62e18a791c1cb864ac47030cd832a52a46ff199975d1abd7621aac31a62146a35d986970cb96011a2d5fe0cb97611a1c6ee27246772e186c119bc32a599466b0cd833a53544d771e9c921359c7d199c32e57e465f2e1862f37d8b12304403700d996d008c02288d461f02fa49109cca7609c460b53780e65de44633118461050c142066a202030c0c206645df8f79765176c5da869974e20c9715176d7365d988465c645cf0ce94dd143c50e173881e20d974d173d6d620996ed172c5ee18096d9170d6da16ac33a52d45738e994d5152d6663289659151cd525e045235bb8d5a5e2450f5b697362139765141c1765d544fb5d78df627244e70ca9761138c32253544cf37da0d512ed65612cc32253144ab40396560ce94a9125d4b635594dd123d66a0c894d9113c27a1c58afe19780c60c3404b2cf804a2d782410d9c36675b404b2cf8b766618b5e300804910fc31a54244338a8836727ca175085cbde2fe8d49013cd0e3c6400386187f21f580021418366013a12e2fe821510bce5a3ba92f5013c04e12e44273bc8cf66d8842a6d6440b6e99b9a6e7840717d8c150fde19e2848a022db80610fbcb8a279919a0df900a49382ea2d986c10edc2c62e38cf6211926608388de112872a0ba43af2e98fea39d913e25287210e6ccf666ea2d65f5438b6749a168dc91790dbcf96493430757d8df657e425b0cd824b0c6983d079ccf62118259062c3360c69859) (ReplayFast.packedGroup 6 0x29897550d5ca5a32880e60bed01a1c342535cd97663bc8e5a2e5971a176825233d99de4ee926a324975243c8b362538a6a26e42e30be80e9092cef21069575052c02200080a2092814a010868a1f98585052c7920928b26008800202880421a28f4e3cf87fa38ca3ca30280ea1b2822208c84360d5814e15d814a0b884ae1648582222424b1328002028824a3d38f3e1f987fa03a82fa161c32e57444cb1e483d23a486ee00080a23e7824a3d38f3e3f287fa03a82fa0cb80ea0b18b125808e5a3bc869a55d80ae106d04257b81b64ee95f2205840329881928a742fb2cfa3e20a982b608986ca2bd826601884360bcc14e156a229092c02200080a21b78689072c7e21f4861a162858616f419b2fc95ed023c5f60559d1681e902e07289fa81a402300083d23a48f1e3fa80a23e7802202394c6066824a069877d092c08e5318e921a184fa2e1824a1f897361599256493911e446841220b424b3c780ea202861a1888d2a4568c2a5c6419b023819a12a81a785d8b264c2904224f8a625d483125d58c3a5b6419b5318e921a184fa2e1819a1f89736159924e4468d6a3a9892e5a1419b3c780ea34a85f68129992814408f2cf98ee0a980425c681f275889c9008c3d23a48f9e02880023c78fea008832e3a4808e1bb8b2601092a60669042100893e57b95f230e95760c480ad066cb263c780ea202843234a8f0e3028899023c19a06987e202395d1069cf1e03a880a186862234a915a30a95ba1a48249066cdf61e489aa0238ca203240230f480020cb802104bc47a11a899a31f81a5008ce923c78fea0288f9e008819a04b84ca3df86ee29da17601080ae22f957617b9cfe81381b23569e6e0be95f1066ce920288f9e008812e1bb804202b92a64aaa1762c9904224f8a6257b859257c8c3a55d412f1f88df602395d226a8c92329a36a54a408f1a482a607ca44a06240233a480ea00886ee1eea175008c0ea34a8b8e2c48df63ca92564938dc644689e62a38ea607c891e3248ca20a995ee1ee89b1000cfda24087ee1fc88fa0f48e923e7841a03880225e885f605580020cb804258f40231fb8f9e0f488fa2408fda10680e21f587f23a480224cd933a5d285f68159cfe214884621381ca06f966a5cb96ea81080027828b9e0bc40231fb80e20088b2617d8156022dcfe78281b202499b679b40231fb80e23a4815617d80031fb9cfe78281ca06c80228109e6e29889fa66d812e022808e06680020f0441b1fb841a0a1832e1c296ca17d9cfe41086091c2c7ee197803210c87d61c28d2a8bb443310c86d20d9470b2c98a762c88e925ab850a25a8ca203999de0d29d325aa96461c2827a8cb45938618591106c7ee1fc8e92106883a2cf98ee0a9a12a07c822e67a803120ed4b234a85f68128bd6410a33e15ca045106c7ee1f5841a20e956617d87ba73f81ca810483b2cf98ee0a981f208b803291299ea3989b51106c7ee1f584620c6841a20e462f81581c6749441b2e3862e00ca1761ee841a55247bb34a85f605587b9106e1762928b263ba850a3288b1a3ad81b6269926a555953e1078d4e106483b2e394e634a85f6055862e8129e0a00c89fa85d44630a981f208b871600c43d30f480a21188fe63f7868a1f2cfde3f980a25d886df1a486a917fcef22be446302884625d7832e16b44630f48f9e3f687f25e6800e0cb86921b743d31188fe63f689021fb87d63e783d217f979e5d194d615b8b3e63ba056211972917fd0421fb86de1a4955e58385fe34a8156296a0421eee04a27e9e091b7c7ee1f5831a54298c261a97ea2cf98ee17d984e211a0551acd7ea88e9a1517fc5f6557456f17d96c10f4c4624108fe624087ee0cb84bd0f3c53e09e83d60b4830e45783ce0f4819d12fd6c25dc85f61f2446315b846202884be16bc31a0e5456f2ce8fd21188f1e0288f9e12f90421cc8b5e292855e127856e1f880ea02085a33ba8bea354831a61e456f020831a02b818a0ea987661e99c2061987d14cd90a60f449f2e3867e1a4960256e95ee57c8eea3998532354895239181d649795d22fa926605b817a2d889c6079884606188de11286361e7826e901849e34888c1157c6de42d960257b95f20ea8d5209e98ea47c924209b8de644f8c921798dbe55d85fe2d3952914cceea1f880ea14acc8a49084a6391914a57c99a655d44bf0cb8463028975e0288fd25d98f9e11894c61a499c259584772728b8612f87e203a8d2a9019242129855e11d96da15b971912fd9c22728fd25d98b3a5cd82ca4108b5e42d97525d585325c64463028877e0288fd25d98eea3c78f9e5d98b3a41087322d79752292975617780e6078971a39d827a74e9c562c18d8a320a12d0f8ca5a0399d2d0eac0ae42d82590e5d8821a495f9058cd2a0a040a316b88d205883363e780a20ea84aa19490420ca8b3e592965a1528b5e37e875e2968b1a3a98726487922248b8952363844a858839626181b246e43ab16b8f1e23481623fa80a200b88122018336)))) (q (q (q (ReplayFast.packedGroup 6 0x129921a533876a5c044635c4876a537444f15c8ca21da96fd10dd70a53580565e741db00c8b3e63b82a60ad81f2076a1da0e683e6263970e0fdc73a5cb43e75c4873a5cc439b5e7801e06f40c31fb87d600c8fe63f88fda24088fa0008f9e41080c20e683e30e783d30cb848d0e7c6f2536439b0508eca37d815a34a8f2a4958dc6279828e0b0cdf634a8f2a49084a607094aa537a2d653041c32e181c2328842e085c31a54441c30c694fd056cb861428ca210ba211050c1420cb87c5051d79e5d18852599414310f94d504fda160e699cd030c7ee1f58b3e63b82a62f482b62e98b5e1b286ba08580e2030815a27e81367cf84461b8972e0c69851030caf607080c2050813e051846e2e0a32225f42af5e6831a62f42172cf82b62bd82a61ae86ca07c8b5e2e998ee1fb87d62e1821637d8462279837e4938f2a1598d2a67442172e18a4a07c839e0f68d2a3cc92564148216054815a27e81367cf84461b8972a0b082e9085c3d20ab821633e89de89c43db5b0850a6859a0266e818667342af0ab82e61ac43d390d813e070435757e95f630a95b90d0cca20c2c4ce19d41c79179e79070c1c28ed8a29070c1c606e81c271d42e717da4550b8c3da37341bf06f81c20719c8906fde0e06f9d010abdd4606f9e410a7ca56246428b05d8ad62d5421f574884656e408b02298fa6da41df34a8b868fda376901405f29d805d060c2ca18e82f5022c34214c40030288f9e000808a060821e0778fca3f481e3531975e5be9762078882e85d8a4a2c98dfa3288ea648ba1621db8289078d75e53196fa390868608f874d077c0a202281825d9821e00081de3f788063e794c65be8fde5d88eea2f389ca2ce900e59583765c681e20a2cb5e5d541e385d8a4a3ba81e220b41df06080a2022821e0008f9e3fa8f4a3cf96fa07782775d9975e39694c61a182762d48c0d09dd7665d78e5a531868613482760d58b365d4421f028808a00081823e7821e3f48fde5d988065d8825b3ba8b3e42d971a39990422d797525d58b5605a85068989655087c0a202280020608f9e0968f3e3f297665d78b3e2e98a4a0a2821e272428b5d797663968b3e5be8e0209d8b523138bc5087cb3e4c293120878b5e5d482aa5d542775d98b123808b2a2d785dd096c08a02881825d780025be8f9e3fa88065d88c8e094d65637e90420948b1a5d442532cf90422d78ba65d49756292895200f8c3a66596865b6916e5c642373f486fd060c0020228f9e0118fca2018812028818208d8fd23f28f9e074c31a0cb94fa56683760b5878a21f88ae56e830a09d8e6217a86ee85d90ba28b81d108dc182000808a3e780463f480a21bf41d30b987d1060c0020228f9e0118fca20180a232386aa02880020228f9e0118fca201818200b8fd20118c8e2cf82a60ad81f22bd826a09981da08d86ee89d822a074423767a8e6209641d30c693563854183323814b3f48801025c096026865e6cd94de8f09f01026d70e1d394d9025d70a5e694d608089ed022c0023e78fda3f98fe224088fa011809a02280965e8971237e81821f696ca17d8d2a052418301194de5e897124d0974e3bb8bce00c8b260c8966e861a1b2431818218a973209e853e113871e2de809239f8e3e87084dd060e0260719d1d025c08a02680460748252861862e02587da2c5864a0dd81f62ba8b2208d80e25cb85f62169cfe5ba81be0a28182782815a7b44237197803285da1b23798d727489222354844a3ca8d2a44540972038046026808a0748252861862e025970e5d294da228884e2c8972e5baa12e01c81925a682ae5e14097861804619780322c9a1b237980222c88d7274892221128f2a0258d9281190427304023861a1b24318236530884621394be00894b5094d66a59294aa1978dfa2c880327488b26354823b2d7965d074c1d21f6832207dc83a53641d318b88520c894c1046c8522179715022c09a0118b3e63398ee0ad824e04687da07d808a5e896ca074971107dd66a5929646074cd2a37e85f6052e052812a306074408b0118b3e63398ee0a981f20ad824e04687da84a862e140885e17d972e73f99ea06f808a00c411b84a811a5e8974e5c4966e0f99731046c11a5949716217862d046c11a59299e6593411b214862d026c0465c2979a5e78eea18b801e5358bce00c8b260c89666861a1b200a87da41084bd00ae1865e6970a3ba8bce00c9332203974643188a2213972a5b9802309e8542113871e0a7a12d007cb3e63398ee599885e5ca40030288f9e0f48002008814a5d88f4e3cf8fca5d98e5a00789ca8f2871207c94c60d58bf25d4401f1fe87e60b887e612c96565318b122a18a6e5cd97663bc87fa03a930a4c4825228d827a0f897522cd8a6a00a809a08e81f600780d28d6939a84d401f2c485f65d9930a4c1930e5d585de2958c2e2caa0c674b8c923278c9637a8d1e046801d08ec0ea17d9ed27bd861a8d58a565d5409b0fd809a08e402b2a0802a42389350f8c3e206d841b) (ReplayFast.packedGroup 6 0x1a4806248a88ba0cf827a019923e3a19d4a45a8b7a0b4830e2ee819e1bb906628b832e57e957657b85ee19540631a4832e57e95d24488eee09f837a01095fa56e8e622e386ee0c18b121b092b24958c923288dc611e847257b8a8e1818b364309201010e1762928b264a9819a24f8b5e328831257c85e655d40230028002028802201096fa01c97623f7806101cc00a01084aa028800a01080723f497660088f1e2018f9e0964073008800a02880425be8002018d75e1da873a53185ce5c640430cb80220028f9e0118fd200080a20c6988253e981e2cf873a63b983d008c00a02880225958322028800a00896563e794c60108fd21f297666708475010c0a2002802201097623d38f3e3f287e61fe8061010c0a25d78f9e01c97361f880ea34a975e01082a627284fa07c90563ca40733bb80422728b861b092560a98dc68e340230cb802100ace922cc402300280a2008802a3d38f3e3f287e61fe80ae018c0ea2cfa3e20a982b663b82261b28af609988ca02280620bc84d900ac0a23e786aa02b8e9201082a61bb81f237d89e6912837e4938f2a06287e234a80e9008c00a02880223f785ad008c00a028802270787ca57f402300280a23e788023f4802202b80822f48b3a0a986d23b68c920ad8266089a3e2010802a1f880ea1888d2a3228cbe494831a61d8cb22968dc100ac80a14485160c6935a4d5805a41089d624a402300280a23e78fea02b82a607c86ca0208b3a00887e203a8c8a4948cb20c687c207e402320283aa3ba83b6062400b0008f9e23e89023f68fe23f9800a02380461a480225c381da5e640231a48046861802200a877a1d484621da967a5bc92e64b8837609e854212396f601c830e03380c600c96ce0168b26213809206f402b011a1865c2979e10d87361d880325ca96962c9a17686c837609e807200a830e5b9a48617ba1c9008c692011a18602994ba537873a1d9848e52f94ae00c837609e80722c9a176203830e52d8496921802217ba061029d32e4cc8b76535408f0028fe63f88fda24088fa0008f9e1a487d61fb808e04680c25e697a25d280e24cd933a1de8752396969a5cb853e0af869a02996e9030cf9e2408fda3f88fe6002808e23e80021a4811a1fb87d608a8b221de87520a58d2a17d828e030974e5cc8eee14f8f262df80322c9843230282e5030c28e263803210c80c10a5e18614292de4b6815a18c96aa25a803209e83ce2c9830e0f5818e26b869d08ad79e5d1856e5b08d2a071a3fe3ca90422e18de65dc80320d980e674441c749092521298cb233d8f5e1f08749046c7ee1f594da53094de52c8d2a17d8ef204680322c9843207182e5046d4d62e186c22c4842e4908c9215c84a6114921a53340a70e18591023c32e02987ee1f5800a1a48fe63f88fda24088fa3e7811a559963e4b295ea4b18d2a17d81562e382c63bb8f3249592524148dc642c82ea13b81f2120958e164808e2c984320248281023cb8e17d8d2a1fb80322c48df62a3808e1af999280b8796817411b02987ee1f5800a1a48fe223e8f9e396811a03895e63bc875604dd58a410961206d8402588411b02987ee00286923f98fe23f689023e7811a10c8b263e7813634a85f60a081c702481c504dcb263ba850a06d8b5e555411b3ba8b8e1fb80321c586c22c48df607c92424959252056842e00e84a637190b234a8c92329841e2a38da21fb87d6055808e13b86be1b3999280b847a1e59525029c7ee1f5800a1a48fe63f88fda026c32e3e7963a578955e58d85fe322958649092521298cb233d87c25719c5a587400b3f88fda24088fa0008f9e026800a029804604681365c381db1da94d904dc04685d8a4a04d87da1b581da11894ba52c8dfa1ce87668e594be52b92428d384a6125841d04dc4622038136076c76a0c8964904dd4ba52a94c21ce8766214a2d652f94ae06f926e1468cb211ea34e324901252d411b3f68f9e02980460028fe61389665029c00a3f883e202687ee10c87d60028fda24088fa0008f9e00780a60c8964634a85f6030c29674440a752a94c253794b22148d2a17da05d007c32e85d8a4a0858b263ba831a53994f60558bea34a85f617f9e1a35394ea024816666d8136174400b0268b263f98fe23f680023e7828663b8042002801e5c383f65e6401f0268b2600082b60938fda3e780420a1800a63b8fe63f8890223e801e04680c21f680023f680423e782860028b2663b83e60ad82660a9822a3f88fe689da17624088fa07696aa4bb8d2a17d80a601782e6071d9b607141db1ce885e5a981be34a85f627ea05d030c11a0f980c2076411b592873a59340c3046a2d684780c1076d6f61ce9715030c2ca0bd81ba918401f2c982b609980420a1800a0a9822a196a27663ba1765c2932e5e796660e6972a016801e27e889604d97461f686d611196c1026c0323f98fe23f6890223e80023e780c23908046076823e123809a5e6448f0118b8610d8b1237d846210b8126324844e4908452)) (q (ReplayFast.packedGroup 6 0x51831e5e0409b2cf8ba62928b5e06096c1013c1f20b7400f1fb87d63f98fe224088fa0008f9e410804e00d80b635b809a03881be003832e5798ef217f8135026c0322e290423f98fe23f68f9e3ba81620268eca37d898e19d815a07c925634a8dc62a385f60558282664902d058c14234f8eca070404f4108fe63f88fda24088fa3e78b3e0128b5e2e98a4a01382ae0c68359013cb3e2e98a4a2d789023f688fa01290421fb87d63f98f9e2e3804e00a809609b8032493822e10ca2a224789f67dd816214240973ba8b1219d842e4908ca2129842a623a2d66ec404f87c8c8a4948cb20c687c2629401f3f98fe23f680023e7804e0078046410921207780323908095077d0422c989468d7a2a219e8b5e0429cae2648dd215a41db2c989461b5a35e730967104bc31a5fc401f1fb87d60138fe63f88fda24080023e7904200d80b600c801e35b81da04b81de5d3977a5e78eee0d041df04b81de3b2888a05641df2229a15076d04207680e207781f65e6977617d8a5a224a0422989785077c03635b8889076cf9e1978b8607697465b081c68ff41db3e7865e026401f00089023f9804e41080b600c87ee1f58fe23f68f9e0508eca007844205682c20cb813f0c8966d007cf9e1fb8fe20138fe600c8902007813e0f481f502dc11229d8b26250893e04280b68cb96721b386ca8d7401f0138fe200781bf0cb839d007c7ee1f5804e3f98fda24088fa3e7813e00c8432007413f197814104bc0e222297a1013cb3e3f98fe23f6890223e80020358f9e4108b5e0128ba6292804e01180ee04b87da04f97125e7966e5d3977a5e281762c68ca22548a1e3d0413f04f884a06e96fe596976a214817667b8ac291141bb2c682aa3289702464965d04fc1465dc97465e0854681591e206e8952905412f2cf8ba629280ee04b97125b2813e5de8dfa21e824504bc12e396818234a819a5da85f68d0419b486926e32c87c1060cb3e14282aa5ae412f5b0856e59988725e040ef5e697a25dd82aa5e1404f2cf8ba62928b5e09089023f688fa01290423f98fe20008f9e1f587ee03b803229d913a65f89fe290822e10c8ebe37986ce388824e02d825e8a88bf6016891e27d89da04b80e20f0804e156412f060850a04b838a5b2418334aa31d04bcb3e142812e0aa8ca25ae89aa672412f67397ea68086b205d818103bc7ee1f58b3e2e98a4a2408fda23e804a2d790423f98fe23e780ee0ab8b1204b819a5e881b30c698c5066cca20aa9bce0d298a904bd7760c6989903bc04a03b8d2a142812e5b29a16674802a301412f197a1f903bcb3e2e9804a2d780ee04b82b209a81f20f28e5267a813e685412f292812e04f8c2a5cc831a615413f1ee979d04bc3da30a99bd03bcb86197a40649084a603b97820c698a503bceea3548f6a0e4814639480ee046c2b209a83c903bc7ba04f40cb3ba87c247c84a62188e4605d983d028d60257b95f28df840501bceca57f95ee574830656e95f63bb8ca23988705018d5ae1ce95c9008cca2077401310d9799002d54e1d64007328842d000c062028800a00080221a494c64c293123e7806e3f48fde5d9976200196fa20187361d880560b5971a5a189ca09e889e00483d62c04007018800a028806e3f78fd200180221a494c63e787e203280db09e97625d98eea2ce87324108b5e29297525d5895263a915203b96862d3850e1d096d9032cfde5d88fd25d98eea2ce80673e7806501bc0061308062028800a00080221a494c63e7975e1da8b221de87525be96865c687fa1f8837a5d88fea5cd923e3bb86be2ee868613e8b861b09256493911e371911a10489e62a3829201b9ccd001c062028800a00886925318f9e0018fd23f78b3a5d99762204880a3ba80c312680675c690422d797520bf9755001c062028800a00080221a494c65d787525c680663f2976620b80ea17d80062248419019cfea1558809018c062008800a019832e3e78fd21a48fde02880c257f40c709e8de61af826e1c7924222c84a63d79575030cb3a1cc90422d78a4a15740673e78fd22ce8fde3a480a20cb869257f8ba60118a4a29a8a621274063008800a00080a23e780620118fca2018066024cc8e0dd954d019cc8e1994063008800a00080a21a4806201987e61f88fea70795fe1558aa9019c062008869200280a2019808f3f28689019c02200280020288f9e3fa8f4a3d38f3e019408b5748cf656e40671fe80ea1a480661a5832e57485f617f9576022a12e06495f231b80c9022c32e1a487fa03a95d217f95763bc82c617d92a64aa8e5a2e5815644895ba087827e33d926649c820e42b88de1e6879e18986361ba86e611f848a12180721bb8b26045a3ca302a1761b2822208c84da04b84d6638858e06c9d7d01cd2a229b8b8a2c48b6a43b82ea07c86da0d784f234980da03240670bb8065018c00a3c78fea00880020288f9e1a482ee01887e226f88ae21fa19621d84b619087d21ad846a09f9122019c32e0e540633c7880a) (ReplayFast.packedGroup 6 0xac86ba1b483ad016c05a08b99c20b780c9016c00e3c7880a0128b3e000813609880a63f4a47a0e081f201f86ca05183364d0933e5cc8b7623198e20c08b720b4805a02e80f644c80f25de8ec25a7873e32a83fa7a3851206a9e35051cfd2098800e3c7880a2cf8002035976651794627068b8e2dd88c64108b5e6388ba66ff9c0e0c08a4a2c38b722de82d201680ba44c80f23b08e7239a995a28e8caa0fe8f421448a6645540a701281363c7800e0008f9e3fa81460cd978e2e186020cd93324cb8b3e0a180d64108b5e2e997725e08a4a2c382de02981f201f821a22f96e605e8d5a179891a9238caa3459172460969684e8daa03c8a92073805a2478152723416f1698a19051c00e3c78fea01281365d79c126d89ba629b8b3e4108b5e6fd9c062c38b92254814620588be13a9a8605e8d5a923917246088222378c6282f857a1bd86fa2b6414751394522dd413700380dd032c00e03240df0328fd2883833623340cb19488025d7404b3c7800e3d68fea670804a1f8800e3c78f5a3fa8b3e0008f9e03780ca0b591de047838289887aa1ed800202c86d2003861a3c78f5a3fa8f9e4108b5e1cc9d663628a4a07a8af23b6845e04d85ca71883de5c641370038f5a3ba8f9e0cd80ea0b88be9037ce7619882b209a864e1b48369032cb3e3d68f1e2d7873229280de032854e0f798d6499844a0ca838d032c0ea0329755037c33616880e9014ca021498a05012c00e3c78f5a3fa8b3e00080520e082621ae86d2012806339d8b0a1c88cea44f404b0038f1e3d68fea01483821ae86ca000807e07c804a91e880a3e78f5a23182622058f1e2cf80d64108b5e1cc8a4a01880de5d083366e840df3ba8b860378336180973a5c592fa4bf973e0c798d611698ea3488d1a49c8df245480ed037c2423ba97365079b9e6d19b9a63898ea399830241282cd018c242098881619f806203783365c9932606b98e21919691049c0f285240df3ba9b5e2729c026fc8e662e382c663a809b2d5904a037406309888160a180d62e180620cd809a5c8971e4ba92f218098ea2c3831e44a915229e8f423488d1a23c8df21b1409b0cd8b860908eea0358cf611681ae4998df2381844a9018d1a049809a04bc2624c5863e5a2409b33d926684e8b0e2428099049c242098968e4c7863d026ccf649a902249988de49c8e66354895203b925e2d88345018c52e20580626d5971a6d6890e47840632e18cf6499844a0498df29018d1a348926a40892723ba80624c393065d480ee5d5406333d92660838b8614b88163ba82c60ba83b624381aa167858e1669bee3548b49014c00e3c78f5a3fa8b3e00080d63e7805239d82b209a86ba1b4872244f894a1cc404b0038f1e3d68fea2028b3e00080d63e7809a014838209880ce66180b22cf90420128b5e759860606740533ba806202d832a6d790422d7805102dd87e0cd9661018c0b63d68f1e4108b5e1cc8a4a01840b702d85d661640b70ca831a5cd4063018811a02d85fa60f411b61d833659640b72e18cf6499844a0498df29018d1a348926a40892723ba80b60cd92d24b3872603bcb0e3998a6e2e589522d58f4243b897a05c816e326825624840b7595818661e409b39d8119018ceea014832a0c69719014ce660ca831a5d597521418b55007c7a6018400f3f680523e7800e011801e3f9979e11880025c487665a781025de8b3e0f98fe25e888fa03580b62d796ca5e287da30e84c65bb40533f68f9e00380460078fe63f880525c3979a1da80ee53640533ba8fda3e7800e011801e3f98fe224088fa000904201487da0269212077812d026d0423ba8b3e0128b5e2e98a4a0268eea04d973a5968d325da413706e81b65cf40972e18095026d7465dc966605185465e082ca0a29205014d0423ba8052026811248481da04bc0320048b862c48df6396844e4ac409b34a90422cf804a2d78ba6292809a396819a5c0976a37e8b1a32890323ca409b59985465e08f3a05d97a647c40535a996c2026876a52c400f3f98fe23f680020358f9e1fb800e01497a25b2979e02dc5f634a90425de8b1a3288a5a8fd8ece47e978a0ff8b5e2c98031014c0523f68fe200380b60cb963d02dc0523f68fe2003890223e804a06c405300387ee3f98fda24088fa00080d63e7904201480b600c812e34a81360cb8df65858f2a29681630ff924d04dc32e58e412f14295660589a15014d0422cf804a2e98a4a04b8d2a014802a3ca925232c831a210a3f5003cfe204d800e0078fe65e68f9e3f687ee1f5974a03b94da1d4972e3bc933a4cd800241080365dd8d6e06d83d25e1867229889ce42540ef2cf90422d78ba629280ed04dcf9e23e89023f68fe61f587ee00381363ba800241080b600c8b860608d2a3cc924249384a64468142396841e10a8c263538e7a5da41433ba8b8634a8f3205081c65d1418314296c252c81632c7815904dcb3e410804a2d78ba6292809a34a8136066973e5da965e17da2d63288ce504dc56e))) (q (q (ReplayFast.packedGroup 6 0x5d48a4a7e08952075915205f8ac639996da261971a32a8ab25a1404b3e7814a011402b013804a00a8b3e0008f9e0168f4e3f287e61fe871203880822cf8ba629280d61058b5e41080aa4108b3e2d78ba62928336029973e0aa973902ac3364cf97965e2977a2c48c3a2548ca25bb8986154a16284a973248b8cc1029d0422cf8b5e1058ba6292826201e86020cd883620993861dc926649a82de84e902207c807e08680aa283891e029976e305977d02acb3e2d784160988b7a05389d6438830202c834e06740a72c480d62a68e9a33c898a04b96dd020c6023f28f9e020409b47a89ce0348a02753816604c8a9627a40830cd8b5e4108ba6292832a018d66e5978c16596405b013833600a8602003804a3a48fea2cf8f9e016966a3238bca1dd8b5e4108ba65d297925cb97865dd8a4a29b8746398881a2e48952328991a220405b013833600a800e139404f012802a003804e5d88fca1f997365d98ef22cf8f9e2d7805a10a9755016d26e32c882249a90222d7904217797563ea9751013c02a003804e3f2804a3a480023e7805a2f286ee2c494562cf80d61dd8b5e4108ba66d99c0a6fe8a4a30e89523289a8a261831285880fa48b8ffa655405b0038fca1aa404f0128e922cf800e00080d63e78fea1f987fa1c480ea1bb8b122e2805a2e98a4a4108b3e2d781560189bae7039bfe0b18ca23d0804e455406305590422cf8b5e3a48e5a10287560b180ca3bc8e9210a842631c9a7d016cf9e2cf8ba62d7904229280823a4831a02a404b00a804a0cd809a00380023e7805a09880a63f7838291e97a24cd933a2dd807e1b286ba1b48602205806203c87e2477a2621eb80e201e861a06384660c79785018c2622cf806103cc3365d288164ce93365e88262231972e63881ae0c081265a640a700a804a0cd809a0168bca0988b3e00380020358f9e3fa979e5e38f4e1f987fa5d1807a3bc88262e98a4a2d7904215197825dc8f6a5f889522c3926e454897a208891e05b409b3f28fd25e6405b012833600a86523f785b5012c00e00a80b60148002012826201687e61f881ee477a2627099c1e516945603a807a1869a8a0e085f60558d5601f9e1e0638d89016c02a00380b6012805a2e2805203c8fde0e09c266ea945a5158b7607c8ef20b188160039c262cf8f9e0298b5e4109b667029bfa39997e202640f300a800e02d804a0168b8a0148f9e3fa9c22514944e6e987fa0b180ea17f81566a185526d88cf6032d266013c20e01382e902dd7623f7975d016c0520168fde6709c15016cfea1c49c11014cfca3f49c1d012c00e2008fde1aa402b4108f9e000804a01487e20038f1e3a48fea0658c8e00a805a0cd80d602d997e08ba2a2379891e032832a59640cb2c68ca23e18d2a3ca9256493911e44680f1016c3360358b1237d8f8634a8f2a493911a3aa83a259f810230f971d00ac0521f8800e03a8d2a3c7804a3a48fea32380023e7805a00a89ca65f822e2fca2a237997522478f2a3288a5a0db402b34a8e9200380020358f9e00a86ee3ca822e2fca2a2495924e247911e44680ca2c68ca203cd1b2260405b03a8d2a06580d62c48df63ca924e4468c3e01697525c681023fe9685016c0d603a8d2a37d8f2a4938c3e32390420324053014805a09883360038f1e0128e923fa8b3e00080d63e787762d790422e98a4a27f80f62c48df603c97165cf973a3aa8952328937903dc3365db97265df8b1a32886a633140f30cd8b1237d8c22493911a0ff8eaa5c7405b0148336003804a3a480020358f9e016997e08b8bf28a88de624780f2046854a2c68a5a262a16248b8eaa290964d03cc32a014405b016805200380b70ca80b5016c052003804a2cf800203583360ca90422e996520468a4a0588c21014c00e3c7880a0128e923fa8b3e3e7805a5cd8eee0149656037ce921dd9042069971a5d484fa2728e622c68ca21c1405300393064c3804a19f8b3e0a180020358f9e0148a7644e997e08b8bf28a88de65d4891e2c68ca22969f76262924e8588f2a48b8d223468ea63a88e523978e563989132405810e43fa3e9014ceee3a4800e00080d63e784fa2728a6e2c48b8619d9242495924e1e08dc62708a8e24780522928a6a0ff9751016c04a01682620038f1e3a48fea2cf80020358f9e1dd8b5e4108ba629280de27f86ed037cb120379b9a6d19b9e3288e623d0a16630940df013a449016c04a00a8e922cf800e3e790422e98a4a03786ee08ba2a224780ca7dd8059037cb3e2e98a4a410804a00a800e00080d63e7805a0ff80cb0c69875016d24e45e8189012c04a3c7800e0008f9e01687e207b80ca477811e323837689882621ea87ae3fa816a02c9d4e670838201f86ca037833618093425b2933e5e5818e34a8b865e285220a740df18680ea5179b6a518835211b868e17d818e2f586e636282e20fc9fc5016cf1e2cf800e000805a09a80ca0b78c721e186ba1b48fea44f8e7693340cb003804a03740a709a8b3e0038002) (ReplayFast.packedGroup 6 0x1fe80e21f9802a0058f9e410853500fc02a00587a100dc02a0cd801600d803e010804900fc02a005803d012c02a0ce802a0cd80260058f9e53694ba52a94de18087b204a94bd00dc02a0cd801600d80433c7885500dc02a005803600fcfd219a403700a833a0038fea00a83360098016000927e4a194aa00f80620038fea00f88b61b28b3a000913a00a80160cd802652a928649f880a410811200d9226042804a46880be09c8ec259c888e868403f005802a0cd94d200994aa0038fea0008f9e410833653794da0358112532803e52f8b4e52d83ba49b88221cc895a29894cd00fca5a0cd94da2e194de3ba927a4a08492116926649a927237c8e0611290221cc8b463468a6203b94cd00ac03e003802a5d88f4a02d801600080420138b26045a35e484899e85d404f53196fa1da8fca3f78f9e09d404300f800e00a97623f297661f997363bc87fa02d8f4e00580023e7904200d975235b81b6288975500fc02a005800e3e7803e023804500fc32e00f8e9200a8026005800e00080d63e792aa57f92a653e8f4a3f287e61fe960257480ea17f957601086ee2c981168f2913a2478222638a17684b8a4a267808a57b926a2c68ca24914043574960203a85fe55d815617d92a64aa804209e88b284b807a165819201f8086028843a03f8621010cb1205585f657485fe3bc82c63968b9608795ba022824a499927208390ae237879e1e6848a121862618d86ea01c403f00a8016003803e3f7868900fc00e199402b005800e3e78f1e00f8e9201094c600a8026003804259580165318f1e00f8e923fa8f9e01387e20b589be03a971a34a85f61d48c2a1a18b262ee805e072a049013c02600380425958f1e00f8e923fa8f9e5cd804e2c98eee037404f0038f1e01097363bb803e00594c600996563a48fea0008f9e13e89ca2e186c2495924e371911a2798d6a43796865c689b626885ca48f84561af828e81440430038f1e00f8026005804220488060cb8f1e3a48fea3e794fa0248e9207440430cb800e01087e203a8d2a3c7803e3a48fea3c3867e009801600080d63e794fa0b589be17d815601495ba398815617d8d2a2e38e920c186ee0d58f2a2c483ee448925649392520818dc64468c3e42c8a8e3a884f232789260dc40430038f1e202803e00980160cb800e3c78e923fa80024aa92a653e80423a189a209e857e22e804d010c00e3c78e923fa8f9e0108e923c7904201b403f3c78026005800e0008f9e00f930a4c494c6595975e3f4976601696fa201805627280632ce913a29d82d6389895e18580361878109016c03e003975e3f497663ba8b3a009965600594c63e780c200f8026003975e3f4965600594c63c78f9e036800e00f975e3f497663ba8b3a0058066531403f005800e3e7803e08d8045014cbba0728b26302805e786403f0cb803d013c0ba48a8f7a32185c628e815e47a83ea042a14e2cd88e23e48935012ce7609ea2be4e98a7644d85b100fc026005800e3e795fa53e8fd25808eea00f87e212680ea14a95b900fc016003802653e8f1e202800e5748fd25808b3a0008f9e00f8e760318eda0129042044404b09e8e762d3845e55d872221382da3d7403f57482c63ba8b3a2e3808a56e926639981e6083844a189826e4108b5e379811257b95f20de8b561b681aa103402b5be876a0784027005800e40340173e7802a00f80263f78fca01280520cd80022cf8f4e3cf80d6003841600587ea0138602016875e3c780e24108ba6292806209891de047807a18687ae12840172cf8b5e1808336016875e410801621280825e24017295875e18083362cf9042018884a020933e5de8b1a328887a30e8f4244b96ee85888f248ba1a63a980161a0408320985f1016d7025c48c6e41096fd014c3362cf970a5e796662d790422e997825dc8a4a25480525d191de0dd8869014c6020cd8ef220997e21d0912a5b988f21cb8c725ca404f2988099009c02a00388060098e923fa8c8e00f833616d802a00388060098e923fa8c8e00f83362cf80020358f9e012964a1d78dfa410965a296823a3a4965a1528b1a1a98ea5012c32a00f402700a800e201803e0098fd23238651009c00e3fa802a201803e0cd80023e7804a00985b60ca804d009cb3e2d7800209882d6477811e8988d8a1ed80b206781ea009a41e158404f0cd85aa59b404b4108b3e2d7826a39d851e01fa41e06891da902403f00f8fca003802a3e780465d98fde5d78b3e2d790422e997565d48a4a0aa403f00a800e201804a3a48fea32386ae00a800e201804a3a48fea3238f9e00f82525be403f00a800e0128e923fa88060008f9e2cf8ba629290422d78c8e035831a607987a61d8dfa00f8c3a2548b1a32897ba600898645ba16260f922e45f404b003802a01388062cf8f9e0128c8e47783762d7904201196da5c697565d497660419149013cf9e5d88052011404b00a800e20180020358f9e012975e5958fd25d98eea5d98b3e2d790422e985de5d58506)) (ReplayFast.packedGroup 6 0x236b80020d8800267c800a0018016003961e004a12610f4013000909a583963a00496361f787f21fd95e256a955e87582c605580323548b8a08282ea4128d8e0c6895a923801a542401358e80123e98045004d63a3ba8002426960e29487ee5578fa6027400f000a1d60058006002800200c800e849801200b823e8be801e3c78df63908fba7c8820a01a401f00787de1fd80e20a88156178831a0b194f5007ce4256ba2da007820a7c04013002800e849800600c8b8a005800242687f21f587ee1bca37e3ee831a53d94e67548be68ff400f00280320058006003804600880123e88215004c046008800242680121f786f1008c0024268baa2ba864a004c0223ee8011008c7f60ae82a20558cda17891860b18d8e12995da57a896e575400f001800a00c801600087f21f587ee003800242686f20c695123ee8095003c0324268baa8df8aea0048df600a8026581800e5898022555402b205832600a95ea5598fba23f402b3e88039009c03237d8b8a3b2830e05a8fba05685f634a891a3ca8d52494883e585401358f95e65848012588401b05a8315005c32e001400f3ee8fae7104007002800653594ce00394de84994aa05d80161f783b22a794c208494bd005c002426800653294d600294ce00394de32889522948b1a53680263eea12652a8df62e1801652e802e665a2fa52f40171f587ee53094b22f98565003c00242694ca535800e1f794c2004cef23eb81b5003c00242694ca53594da3e88eea06d40070028006003a1261f1400f00180024269772039800a5e7854600387de1fc87f60ec856e2eaa1d60c88ae62ba803208f9666080801600487365ca888645a830e86180ce0f140175dc8112333969632a9cb1004ded27bf860e362400f00080265e7979a3e980121f587ee05096c1001c00a000909a0018f1e1f787f21fd83b2038876a2eb8baa8758a4a2b9803208f820200380168b38f8a13d9ff61848f521d34017080876a005978a0398ca23968fae0be40170808e021da8b220398ca20a6901a2b58ead003c3b2000a1d600c82021da8f1e1fd80e25da85f6003977a13d9ed1003c76a3548fae0034007002801a0058005009e1d600c40178498002426802a8498a520c8966a1528fba1db902285891fa48ba3f68d8964659387ee1ef4007002801a000909a0058002001802600ac3225974027224813d001cb222eba1d62ea8a4a00c8aea2e1864a009978a3ee8005009cdf62e180e63ee83fe224924e0ef401b000909a5dd976a006977a8498322596401b3ee8e5a486926a49b911a32c83a61f096fe1fb96b5002c00267c801a002803602b400b00683360098002426803657e95ee328803e41c8efa42495ba3988042566800a411868600a95d21ff862a25c8dd682440433be833657c92a609087fa28980ea04885f605595761869e1605e8a7e79d403f0cd96023eb8046028a3d900dc32e006c026000909a00697565d494c65d784ba2e48a52254876e22491525d990725c6886e29b8041006c01a12a402b0098efa2c98f1e00087ea1f987ce1b580e2302920a0d4401b0098002426801a292833a53594ca53385723f186021798c6e52d9976537402700099f200a802623b84b9009c03e00a8026000909a00d804a57e95fe3eea1d601b404b000802600a803e201832e090909a5d494c65d8930a5d797565cd8a5a1db8eee3ee915630e844a5b6867604889421a1403f00a8026000909a00f8baa2b9a23e12a832e57e95ee57f95f255d8fba30e403f0098002441402b19a802a009878e3ef833a20c870100dc53a3ae8076268402b00980020ce91061c0402700099f200986a200d8026000909a00a86fe8d180024268fba396803e0108b8e1b0832e4938c4257b403700986a20098002426802a3ba80365d79bf67018a5a3e98d520118bea13f4037000909a00d8043875868500fd75253188925d540373ee8eea1c58b861b09242129841e177804607f87e202880e900ad5fe7079c0a2249bf9009c00267c872a000a1d6000909a0cd801612a813a19a401b0008bad005d79a5e8977653688925e1400f2c88e5a3038e0216e400300a833a00a8336009801652a800e0dd8026005802a0cd94aa00382d600f8fca536803600080d63e794be00694ba37e90421d186023a4833615c94ca3a9a3822968b1a48b882a85894b63d08332533401b00a80360cd801652f874600994aa00382d600f8fca5368f9e1f894b234a8c2a5348b26017866d003c02a0058336180802652a803e3f294da00d800e0008f9e20194c201094be3a189a222e827a0f2801a1dc923e52b86be2ee89b611594d252d8df6207a065006ceee0cd86023a4804a00694d2308830a4968ca621994ae23c89b620785c1012c11215c845e115a045010c6020cd8746398881a1c688f2534912e2c98cb62fc94c900fc02a0ce804200f800e00d8e923fa802a0058421010c02a0ce800e00d8e923fa8f1e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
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
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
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
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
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
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  intro h8 h16 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z992,(zp true [26,35] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R u94 Z1567 94),(zp true [14,22,31] [] 0 0 (by decide)),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨bk113.1.1.2.2.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z187,(zb 28 0 (by decide)),Z187,Z187⟩,⟨(R u94 Z1129 94),(zp true [11,14,38] [] 0 0 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u94 Z1666 94),(zp true [19,22,59] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨bk113.2.2.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,⟨(R u56 (R u8 Z1221 8) 56),(zp true [11,31,62] [] 0 0 (by decide)),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R (R u102 Z1990 102) u110 110),(zp true [21,38,59] [] 0 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2962,(zp false [5,20,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1384,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨bk107.2.1.1.2.1.2,(zp true [25,31,38] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 11 3 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z1008,(zp true [31,38] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1584,(zp true [14,26,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.2,(zp true [38,61,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1153,(zp true [11,21,25] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u102 Z1774 102),(zp true [19,28,41] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2779 102),(zp false [3,30,39] [] 0 0 (by decide)),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z509,(zb 61 0 (by decide)),Z509,Z509⟩,⟨Z1278,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R Z2046 u111 111),(zp true [22,26,31] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2995,(zp false [5,30,53] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1419,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk107.2.1.1.2.2.2,(zp true [25,61,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u94 Z3193 94),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 0 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1044,(zp true [38,61] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1603,(zp true [14,31,59] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.2.1.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z340,(zb 38 5 (by decide)),Z340,Z340⟩,⟨Z1176,(zp true [11,22,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1861,(zp true [21,22,38] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨(R Z2835 u120 120),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1309,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,31,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z922,(zp true [19,25] [16] 1 0 (by decide)),Z922,Z922⟩,⟨Z1435,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1435,Z1435⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp true [26,41,59] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3246,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 1 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z1095,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1619,(zp true [14,59,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R Z2675 u120 120),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zb 48 0 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1192,(zp true [11,26,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1890,(zp true [21,28,31] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2866 56),(zp false [5,17,30] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,61] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1342,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk43.1.2.2.2.1.2,(zp true [22,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3083,(zp false [9,20,23] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z959,(zp true [22,26] [16] 1 0 (by decide)),Z959,Z959⟩,⟨(R u94 Z1499 94),(zp true [14,19,59] [] 0 0 (by decide)),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk49.1.1.2.1.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u56 Z3279 56),(zp false [18,23,53] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 0 5 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z996,(zp true [26,61] [32] 0 1 (by decide)),Z996,Z996⟩,⟨(R u94 (R Z1571 u78 78) 94),(zp true [14,22,62] [] 0 0 (by decide)),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2522,(zp true [31,41,59] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z192 u72 72),(zb 28 5 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 Z1135 94),(zp true [11,14,62] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,25,28] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z484,(zb 57 1 (by decide)),Z484,Z484⟩,⟨Z1238,(zp true [11,35,61] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R (R u102 Z1995 102) u110 110),(zp true [21,59,61] [] 0 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2970,(zp false [5,23,33] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1401,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1401,Z1401⟩,⟨bk43.2.1.2.2.1.1,(zp true [25,31,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 4 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z1019,(zp true [31,59] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1588,(zp true [14,26,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp true [59,61,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zb 35 0 (by decide)),Z247,Z247⟩,⟨Z1159,(zp true [11,21,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,31,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2795 56),(zp false [3,33,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 61 3 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1283,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨(R u8 Z2056 8),(zp true [22,26,59] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2999,(zp false [6,17,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,28] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1423,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk45.2.1.1.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u94 Z3202 94),(zp false [17,23,24] [] 0 0 (by decide)),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 5 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z1062,(zp true [41,61] [32] 0 1 (by decide)),Z1062,Z1062⟩,⟨Z1607,(zp true [14,35,41] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2628,(zp false [3,5,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z346,(zb 41 3 (by decide)),Z346,Z346⟩,⟨Z1180,(zp true [11,25,26] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1867,(zp true [21,22,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2841 56),(zp false [5,6,51] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z579,(zp true [11,25] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1316,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2177,(zp true [22,35,38] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3052,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z927,(zp true [19,59] [16] 1 0 (by decide)),Z927,Z927⟩,⟨Z1466,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,59,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3261 u111 111),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 2 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1101,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1625,(zp true [19,21,26] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2680 u120 120),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z406,(zb 48 4 (by decide)),Z406,Z406⟩,⟨Z1198,(zp true [11,28,31] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp true [21,28,62] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,18,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,14] [32] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u94 Z1352 94),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk43.1.2.1.2.2.1,(zp true [25,26,35] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3100 u92 92),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z970,(zp true [22,61] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1518,(zp true [14,21,25] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(zp true [28,38,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u112 Z3296 112),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 0 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1000,(zp true [28,31] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1575,(zp true [14,25,35] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.2.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 30 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1140,(zp true [11,19,26] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1746,(zp true [19,25,61] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨(R u56 Z2745 56),(zp false [3,24,39] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z495,(zb 59 1 (by decide)),Z495,Z495⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [11,38,61] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2020,(zp true [22,25,28] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2982,(zp false [5,23,57] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1410 u92 92),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp true [25,35,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3169,(zp false [9,57,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 14 4 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1028,(zp true [31,62] [32] 0 1 (by decide)),Z1028,Z1028⟩,⟨Z1592,(zp true [14,28,38] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2575,(zp false [18,23] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u102 Z292 102),(zb 35 4 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1163,(zp true [11,21,61] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2804,(zp false [3,39,54] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk107.1.1.1.1.1,(m.conC 6 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1292,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨(R u112 (R u102 Z2077 102) 112),(zp true [22,28,35] [] 0 0 (by decide)),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z898,(zp true [14,41] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1427,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk45.1.2.1.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3232,(zp false [17,23,53] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z87,(zb 20 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z87⟩,⟨Z1067,(zp true [59,62] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1611,(zp true [14,38,41] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u56 Z2645 56),(zp false [3,9,18] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z350 u72 72),(zb 42 2 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1184,(zp true [11,25,38] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1877,(zp true [21,25,35] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2847 56),(zp false [5,9,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z606,(zp true [11,31] [16] 0 0 (by decide)),Z606,Z606⟩,⟨Z1323,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨Z2201,(zp true [22,35,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3073,(zp false [6,57,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z932,(zp true [21,31] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R Z1491 u30 30),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp true [28,31,41] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3265,(zp false [17,30,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 26 1 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨Z1108,(zp true [11,14,19] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R u16 Z1633 16),(zp true [19,21,41] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1205 56),(zp true [11,28,59] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1973 102),(zp true [21,31,59] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2942,(zp false [5,18,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1361,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk107.1.2.2.2.1.2,(zp true [25,26,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3104 u92 92),(zp false [9,23,57] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z983,(zp true [25,31] [16] 0 0 (by decide)),Z983,Z983⟩,⟨(R u94 Z1550 94),(zp true [14,21,35] [] 0 0 (by decide)),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,59,61] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u112 Z3306 112),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 0 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1004,(zp true [28,61] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1579,(zp true [14,25,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.2.2.1,(zp true [35,41,61] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 31 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1149,(zp true [11,19,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u102 Z1768 102),(zp true [19,26,59] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2769,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z505,(zb 59 4 (by decide)),Z505,Z505⟩,⟨Z1260,(zp true [11,41,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2035,(zp true [22,25,59] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2991,(zp false [5,24,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z789 16),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1415,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨bk107.2.1.2.1.1,(zp true [25,38,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3182 u30 30),(zp false [17,18,53] [] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 2 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z1039 u92 92),(zp true [35,62] [32] 0 1 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1599,(zp true [14,28,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.2.1.2.1.2.2,(zp false [54,63] [40] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z307 8),(zb 38 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1167,(zp true [11,22,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1849,(zp true [21,22,26] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2830,(zp false [3,51,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1304,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [22,28,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z907,(zp true [14,62] [32] 0 0 (by decide)),Z907,Z907⟩,⟨Z1431,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,35,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3237,(zp false [17,24,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 21 3 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1090,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1615,(zp true [14,41,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2652,(zp false [3,9,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 44 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1188,(zp true [11,25,62] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1886,(zp true [21,26,28] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2855 56),(zp false [5,17,20] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1333 u30 30),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2205,(zp true [22,41,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3077,(zp false [9,17,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z941,(zp true [21,59] [16] 1 0 (by decide)),Z941,Z941⟩,⟨(R u94 Z1495 94),(zp true [14,19,26] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨bk49.1.1.1.1.2.2,(zp true [28,35,38] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3271,(zp false [18,23,24] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z175,(zb 27 1 (by decide)),Z175,Z175⟩,⟨(R Z1121 u30 30),(zp true [11,14,26] [] 0 0 (by decide)),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1647 u30 30),(zp true [19,22,25] [] 0 0 (by decide)),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.2.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z459,(zb 55 0 (by decide)),Z459,Z459⟩,⟨(R u56 Z1216 56),(zp true [11,31,38] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1981 102),(zp true [21,35,59] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2952,(zp false [5,20,24] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1371,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.2,(zp true [25,28,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,24,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z988,(zp true [25,41] [16] 1 0 (by decide)),Z988,Z988⟩,⟨(R u94 Z1558 94),(zp true [14,21,62] [] 0 0 (by decide)),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨bk113.1.1.2.1.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3318,(zp false [18,54,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 3 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk1.1.1.1.2.1⟩,⟨Z993,(zp true [26,38] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R u94 (R Z1568 u78 78) 94),(zp true [14,22,35] [] 0 0 (by decide)),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨bk113.1.2.1.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z188 u72 72),(zb 28 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 Z1130 94),(zp true [11,14,41] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [19,22,61] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z477,(zb 55 4 (by decide)),Z477,Z477⟩,⟨Z1228,(zp true [11,35,38] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R (R u102 Z1991 102) u110 110),(zp true [21,38,61] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2963,(zp false [5,23,24] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1397,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [25,31,41] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 4 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z1009,(zp true [31,41] [16] 1 0 (by decide)),Z1009,Z1009⟩,⟨Z1585,(zp true [14,26,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.1,(zp true [41,59,61] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1154,(zp true [11,21,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u102 Z1775 102),(zp true [19,28,61] [] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2780 102),(zp false [3,30,53] [] 0 0 (by decide)),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z510 u78 78),(zb 61 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1279,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨(R Z2048 u111 111),(zp true [22,26,35] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2996,(zp false [5,30,54] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,25] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1420,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,28,31] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3195,(zp false [17,20,30] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 1 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1050,(zp true [38,62] [32] 0 1 (by decide)),Z1050,Z1050⟩,⟨Z1604,(zp true [14,31,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 41 0 (by decide)),Z341,Z341⟩,⟨Z1177,(zp true [11,22,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1862,(zp true [21,22,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2836 u120 120),(zp false [5,6,24] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z565,Z565⟩,⟨Z1310,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨Z2155,(zp true [22,31,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z923,(zp true [19,25] [32] 0 0 (by decide)),Z923,Z923⟩,⟨Z1437,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1437,Z1437⟩,⟨bk45.2.1.2.2.2.1,(zp true [26,41,61] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3255,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 2 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z1096,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1620,(zp true [14,61,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R Z2676 u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 48 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1193,(zp true [11,26,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,28,35] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2893,(zp false [5,17,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,62] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1343,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk43.2.1.1.1.1,(zp true [22,61,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3089,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z960,(zp true [22,28] [16] 1 0 (by decide)),Z960,Z960⟩,⟨(R u94 Z1500 94),(zp true [14,19,61] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk49.1.1.2.1.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u56 Z3282 56),(zp false [18,23,54] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z997,(zp true [26,62] [16] 1 0 (by decide)),Z997,Z997⟩,⟨Z1572,(zp true [14,25,26] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.1,(zp true [31,41,61] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 30 0 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1136 94),(zp true [11,19,21] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,25,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2734,(zp false [3,23,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z485,(zb 57 3 (by decide)),Z485,Z485⟩,⟨(R Z1249 u120 120),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1996,(zp true [21,59,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2972,(zp false [5,23,51] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1407 u92 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp true [25,35,41] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [9,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 13 5 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z1021,(zp true [31,61] [16] 1 0 (by decide)),Z1021,Z1021⟩,⟨Z1589,(zp true [14,26,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z261 8),(zb 35 1 (by decide)),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1160,(zp true [11,21,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,31,61] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2796 56),(zp false [3,33,57] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 61 4 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1284,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R u56 (R u8 Z2059 8) 56),(zp true [22,26,61] [] 0 0 (by decide)),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨bk43.2.2.2.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1424,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1424,Z1424⟩,⟨bk45.1.2.2.1.1,(zp true [26,31,35] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3205 u110 110),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 0 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z1063,(zp true [41,62] [16] 1 0 (by decide)),Z1063,Z1063⟩,⟨Z1608,(zp true [14,35,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u56 Z2633 56),(zp false [3,6,23] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z347 u72 72),(zb 41 4 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1181,(zp true [11,25,28] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1870,(zp true [21,25,26] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u56 Z2842 56),(zp false [5,6,54] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,26] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1317,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2178,(zp true [22,35,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3065,(zp false [6,53,54] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z929,(zp true [19,59] [32] 0 1 (by decide)),Z929,Z929⟩,⟨Z1477,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [26,61,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3262 u111 111),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨Z141,(zb 25 4 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z141⟩,⟨Z1102,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1630,(zp true [19,21,28] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2681,(zp false [3,18,24] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 48 5 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1199,(zp true [11,28,35] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp true [21,31,35] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1353,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk43.2.1.1.2.1.2,(zp true [25,26,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3101 u92 92),(zp false [9,23,30] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z971,(zp true [22,62] [16] 1 0 (by decide)),Z971,Z971⟩,⟨(R u94 Z1546 94),(zp true [14,21,26] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨bk113.1.1.1.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3297,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 2 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z1001,(zp true [28,38] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1576,(zp true [14,25,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.2.1.2.2,(zp true [31,61,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u94 Z1141 94),(zp true [11,19,28] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z1754 u38 38),(zp true [19,25,62] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2747 56),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z499,(zb 59 2 (by decide)),Z499,Z499⟩,⟨Z1254,(zp true [11,38,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2021,(zp true [22,25,31] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2986,(zp false [5,23,63] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1411 u92 92),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [25,38,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3179,(zp false [17,18,23] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 5 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1031,(zp true [35,41] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1593,(zp true [14,28,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 36 2 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1164,(zp true [11,21,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1833,(zp true [19,59,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2807,(zp false [3,39,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1293,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨(R u112 Z2080 112),(zp true [22,28,38] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z904,(zp true [14,59] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1428,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨bk45.2.1.1.2.2.2,(zp true [26,31,61] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3234,(zp false [17,23,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,(zb 20 4 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),Z88⟩,⟨Z1068,(zp true [61,62] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1612,(zp true [14,38,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u56 Z2646 56),(zp false [3,9,23] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z351 u72 72),(zb 42 3 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1185,(zp true [11,25,41] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1882,(zp true [21,25,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2849 56),(zp false [5,9,54] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,31] [16] 1 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1327,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨(R Z2202 u110 110),(zp true [22,38,59] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3074,(zp false [9,17,23] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z933,(zp true [21,35] [16] 1 0 (by decide)),Z933,Z933⟩,⟨Z1492,(zp true [14,19,21] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp true [28,31,59] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3266 56),(zp false [17,51,54] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 26 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨Z1111,(zp true [11,14,21] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u16 Z1642 16),(zp true [19,21,59] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.2.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 53 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u56 Z1208 56),(zp true [11,28,61] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z1975 102),(zp true [21,31,61] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2946,(zp false [5,18,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1362,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(zp true [25,26,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3105,(zp false [9,23,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z984,(zp true [25,31] [16] 1 0 (by decide)),Z984,Z984⟩,⟨(R u94 Z1552 94),(zp true [14,21,41] [] 0 0 (by decide)),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨bk113.1.1.1.1.2.1,(zp true [28,59,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u112 Z3309 112),(zp false [18,30,63] [] 0 0 (by decide)),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1005,(zp true [28,62] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1581,(zp true [14,25,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.1.1.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 11 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1150,(zp true [11,19,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u102 Z1769 102),(zp true [19,26,61] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u102 Z2770 102),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z506 u78 78),(zb 59 5 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1267,(zp true [11,59,61] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2041,(zp true [22,25,61] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2992,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1416,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [25,41,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R Z3183 u30 30),(zp false [17,18,63] [] 0 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 3 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z1040 u92 92),(zp true [38,41] [16] 1 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1600,(zp true [14,31,35] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.2.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 38 2 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1168,(zp true [11,22,31] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1858,(zp true [21,22,28] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2831,(zp false [5,6,9] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 62 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1305,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [22,28,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z908,(zp true [14,62] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1432,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk109.1.2.1.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3238,(zp false [17,24,57] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 22 3 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z1091,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1616,(zp true [14,41,61] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2663,(zp false [3,9,54] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z359 8),(zb 44 4 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1189,(zp true [11,26,28] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1887,(zp true [21,26,31] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2858 56),(zp false [5,17,23] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,41] [16] 1 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u94 Z1338 94),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2206 u110 110),(zp true [22,41,61] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3078,(zp false [9,17,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z956,(zp true [21,59] [32] 0 1 (by decide)),Z956,Z956⟩,⟨(R u94 Z1496 94),(zp true [14,19,28] [] 0 0 (by decide)),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk49.1.1.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z176,(zb 27 3 (by decide)),Z176,Z176⟩,⟨(R u94 Z1123 94),(zp true [11,14,28] [] 0 0 (by decide)),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u94 Z1653 94),(zp true [19,22,26] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z463,(zb 55 1 (by decide)),Z463,Z463⟩,⟨(R u56 (R u8 Z1217 8) 56),(zp true [11,31,41] [] 0 0 (by decide)),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u102 Z1982 102),(zp true [21,35,61] [] 0 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2958,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z750,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z750,Z750⟩,⟨Z1374,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1374,Z1374⟩,⟨bk107.1.2.2.1.1,(zp true [25,28,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z989,(zp true [25,59] [32] 0 1 (by decide)),Z989,Z989⟩,⟨(R u94 Z1560 94),(zp true [14,22,25] [] 0 0 (by decide)),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨bk113.1.1.2.1.1,(zp true [31,35,59] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3319,(zp false [20,23,24] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 0 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z994,(zp true [26,41] [16] 1 0 (by decide)),Z994,Z994⟩,⟨(R u94 (R Z1569 u78 78) 94),(zp true [14,22,59] [] 0 0 (by decide)),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨bk113.1.2.1.1.2.1,(zp true [31,38,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 28 3 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1131,(zp true [11,14,59] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,22,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(zb 56 0 (by decide)),Z478,Z478⟩,⟨Z1229,(zp true [11,35,41] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R (R u102 Z1993 102) u110 110),(zp true [21,41,59] [] 0 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2965,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1398,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨Z2242,(zp true [25,31,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 13 0 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨Z1016,(zp true [31,41] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1586,(zp true [14,26,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.2.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1155,(zp true [11,21,28] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1781,(zp true [19,28,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2782 u120 120),(zp false [3,30,63] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(m.conC 7 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1280,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨Z2049,(zp true [22,26,38] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2997,(zp false [5,53,54] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,26] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1421,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.2.2.1.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u94 Z3197 94),(zp false [17,20,53] [] 0 0 (by decide)),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 2 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z1051,(zp true [41,59] [16] 1 0 (by decide)),Z1051,Z1051⟩,⟨Z1605,(zp true [14,31,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,5,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z343,(zb 41 1 (by decide)),Z343,Z343⟩,⟨Z1178,(zp true [11,22,61] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1863,(zp true [21,22,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2837 u120 120),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,22] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1311,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨Z2175,(zp true [22,31,61] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z924,(zp true [19,31] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1438,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1438,Z1438⟩,⟨bk45.2.1.2.1.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R Z3258 u111 111),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 3 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1098,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1621,(zp true [19,21,22] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R Z2677 u120 120),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 48 2 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1194,(zp true [11,26,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R Z1913 u38 38),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨bk49.2.2.2.1.1,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u94 Z1350 94),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨bk43.1.2.2.2.1.1,(zp true [25,26,28] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3092,(zp false [9,20,30] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z962,(zp true [22,31] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u94 Z1501 94),(zp true [14,19,62] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk49.1.1.2.1.1,(zp true [28,38,59] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨(R u112 Z3293 112),(zp false [18,23,57] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 9 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.1.2⟩,⟨Z998,(zp true [26,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1573,(zp true [14,25,28] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.2.1.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 30 1 (by decide)),Z194,Z194⟩,⟨(R u94 Z1138 94),(zp true [11,19,22] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,25,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2736 56),(zp false [3,23,63] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z488,(m.conC 2 (by decide)),Z488,Z488⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [11,38,41] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2017,(zp true [21,61,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2975,(zp false [5,23,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1408 u92 92),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp true [25,35,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3153,(zp false [9,53,57] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1022,(zp true [31,61] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1590,(zp true [14,28,31] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z272 u38 38),(zb 35 2 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1161,(zp true [11,21,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2797 56),(zp false [3,39,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 5 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1286,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp true [22,26,62] [] 0 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,31] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1425,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1425,Z1425⟩,⟨bk45.1.2.2.1.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3211,(zp false [17,23,30] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z1064,(zp true [41,62] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1609,(zp true [14,35,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R u56 Z2634 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z348 u72 72),(zb 41 5 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1182,(zp true [11,25,31] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1875,(zp true [21,25,28] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2844 56),(zp false [5,6,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z589,(zp true [11,26] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1321,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2179,(zp true [22,35,59] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3067,(zp false [6,54,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z930,(zp true [21,25] [32] 0 0 (by decide)),Z930,Z930⟩,⟨(R Z1489 u30 30),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [28,31,35] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3263 u111 111),(zp false [17,30,54] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zb 25 5 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),(R u8 Z146 8)⟩,⟨Z1105,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R u16 Z1631 16),(zp true [19,21,31] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1200,(zp true [11,28,38] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R u102 Z1970 102),(zp true [21,31,38] [] 0 0 (by decide)),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,18,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1357 u92 92),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2225 43),(zp true [25,26,41] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3102 u92 92),(zp false [9,23,53] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z979,(zp true [25,26] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R u94 Z1547 94),(zp true [14,21,28] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk113.1.1.1.2.2.1,(zp true [28,41,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u112 Z3300 112),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 4 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1002,(zp true [28,41] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1577,(zp true [14,25,41] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.2.1.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 31 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1144,(zp true [11,19,31] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1755,(zp true [19,26,28] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u56 Z2749 56),(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z500,(m.conC 8 (by decide)),Z500,Z500⟩,⟨Z1255,(zp true [11,41,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2026,(zp true [22,25,35] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2988,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1412,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.2.1.2.1.2.1,(zp true [25,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3180 u30 30),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 0 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z1036 u92 92),(zp true [35,59] [32] 0 1 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1594,(zp true [14,28,59] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 36 4 (by decide)),Z300,Z300⟩,⟨Z1165,(zp true [11,22,25] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1837,(zp true [19,61,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2827,(zp false [3,39,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 2 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1301,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨(R u112 (R u102 Z2086 102) 112),(zp true [22,28,41] [] 0 0 (by decide)),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,23,24] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z905,(zp true [14,61] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1429,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1429,Z1429⟩,⟨(R u45 Z2312 45),(zp true [26,31,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(zp false [17,23,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 5 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1070,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1613,(zp true [14,38,61] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u56 Z2647 56),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zb 42 4 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1186,(zp true [11,25,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1884,(zp true [21,25,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2851 56),(zp false [5,9,63] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,31] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1329 u30 30),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2203 u110 110),(zp true [22,38,61] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,(zp false [9,17,24] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z934,(zp true [21,35] [32] 0 1 (by decide)),Z934,Z934⟩,⟨(R u94 Z1493 94),(zp true [14,19,22] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp true [28,31,61] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3268,(zp false [17,53,54] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 26 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨Z1114,(zp true [11,14,22] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1643,(zp true [19,21,61] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.2.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 53 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1210 56),(zp true [11,28,62] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1976 102),(zp true [21,31,62] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2949,(zp false [5,18,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z696 u30 30),(R (zp true [13,26] [16] 0 0 (by decide)) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1363,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1363,Z1363⟩,⟨bk107.1.2.2.2.1.1,(zp true [25,28,31] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z985,(zp true [25,31] [32] 0 0 (by decide)),Z985,Z985⟩,⟨(R u94 Z1554 94),(zp true [14,21,59] [] 0 0 (by decide)),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨bk113.1.1.2.1.2.2,(zp true [28,61,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R Z3312 u120 120),(zp false [18,51,54] [] 0 0 (by decide)),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 4 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z1006,(zp true [31,35] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1582,(zp true [14,26,28] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 33 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1151,(zp true [11,19,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u102 Z1770 102),(zp true [19,26,62] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2777 102),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z507 u78 78),(m.conC 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1275,(zp true [11,59,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R Z2043 u111 111),(zp true [22,25,62] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2993,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1417,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp true [25,59,61] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R Z3184 u30 30),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 4 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R Z1041 u92 92),(zp true [38,41] [32] 0 1 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1601,(zp true [14,31,38] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 38 3 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1173,(zp true [11,22,35] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1859,(zp true [21,22,31] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2833,(zp false [5,6,17] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1306,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,31,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z920,(zp true [19,21] [16] 1 0 (by decide)),Z920,Z920⟩,⟨Z1433,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1433,Z1433⟩,⟨bk109.1.2.1.1.2,(zp true [26,38,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3239,(zp false [17,24,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 22 5 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z1093,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1617,(zp true [14,41,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2670,(zp false [3,17,18] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(m.conC 4 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1190,(zp true [11,26,31] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1888,(zp true [21,26,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2864 56),(zp false [5,17,24] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1339 94),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk43.1.2.2.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3079,(zp false [9,18,23] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨Z957,(zp true [21,61] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R u94 Z1497 94),(zp true [14,19,31] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk49.1.1.1.2.2.1,(zp true [28,35,59] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u56 Z3275 56),(zp false [18,23,33] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z181,(zb 27 4 (by decide)),Z181,Z181⟩,⟨Z1125,(zp true [11,14,31] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R u94 Z1655 94),(zp true [19,22,28] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z471,(zb 55 2 (by decide)),Z471,Z471⟩,⟨(R u56 Z1219 56),(zp true [11,31,59] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u102 Z1985 102),(zp true [21,35,62] [] 0 0 (by decide)),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2959,(zp false [5,20,30] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z764,(R (zp true [13,28] [16] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1375,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1375,Z1375⟩,⟨bk107.1.2.1.2.2.2,(zp true [25,28,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z990,(zp true [26,31] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R u94 Z1563 94),(zp true [14,22,26] [] 0 0 (by decide)),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨bk113.1.2.1.1.1,(zp true [31,35,61] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3320,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(m.conC 4 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.2⟩,⟨Z995,(zp true [26,41] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u94 (R Z1570 u78 78) 94),(zp true [14,22,61] [] 0 0 (by decide)),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2521 113),(zp true [31,38,62] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u72 72),(zb 28 4 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 Z1132 94),(zp true [11,14,61] [] 0 0 (by decide)),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [19,25,26] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z483,(zb 57 0 (by decide)),Z483,Z483⟩,⟨Z1232,(zp true [11,35,59] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R (R u102 Z1994 102) u110 110),(zp true [21,41,62] [] 0 0 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2968,(zp false [5,23,30] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1400,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.1,(zp true [25,31,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 1 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z1018,(zp true [31,59] [16] 1 0 (by decide)),Z1018,Z1018⟩,⟨Z1587,(zp true [14,26,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1158,(zp true [11,21,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1784,(zp true [19,31,38] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2787,(zp false [3,33,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z512,(zb 61 2 (by decide)),Z512,Z512⟩,⟨Z1281,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨(R u56 Z2055 56),(zp true [22,26,41] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2998,(zp false [6,9,23] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,26] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1422,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk45.1.2.2.2.1,(zp true [26,28,61] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u94 Z3199 94),(zp false [17,20,63] [] 0 0 (by decide)),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 3 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z1057,(zp true [41,59] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1606,(zp true [14,35,38] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z344,(zb 41 2 (by decide)),Z344,Z344⟩,⟨Z1179,(zp true [11,22,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1866,(zp true [21,22,61] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2838 u120 120),(zp false [5,6,30] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,22] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1315,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2176,(zp true [22,31,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3047,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z926,(zp true [19,38] [32] 0 1 (by decide)),Z926,Z926⟩,⟨Z1439,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1439,Z1439⟩,⟨bk45.2.2.1.2.1,(zp true [26,59,61] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨(R Z3260 u111 111),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 1 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1099,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1624,(zp true [19,21,25] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R Z2679 u120 120),(zp false [3,17,57] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),(zb 48 3 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1196,(zp true [11,26,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [21,28,59] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2916,(zp false [5,18,23] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 Z1351 94),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk43.1.2.1.2.2.2,(zp true [25,26,31] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3095,(zp false [9,23,24] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z967,(zp true [22,38] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1503,(zp true [14,21,22] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk49.1.1.2.2.2.2,(zp true [28,38,61] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3294,(zp false [18,23,63] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 10 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z999,(zp true [28,31] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1574,(zp true [14,25,31] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.1.2.1.2.1,(zp true [31,59,61] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 30 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u94 Z1139 94),(zp true [11,19,25] [] 0 0 (by decide)),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1731,(zp true [19,25,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2738 56),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z489,(zb 59 0 (by decide)),Z489,Z489⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [11,38,59] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2018,(zp true [22,25,26] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2979,(zp false [5,23,54] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1409 u92 92),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp true [25,35,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3158,(zp false [9,54,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,(zb 14 3 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z35⟩,⟨Z1025,(zp true [31,62] [16] 1 0 (by decide)),Z1025,Z1025⟩,⟨Z1591,(zp true [14,28,35] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.2.1,(zp false [3,54] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u102 Z283 102),(zb 35 3 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1162,(zp true [11,21,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2801,(zp false [3,39,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1287,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨(R u102 Z2076 102),(zp true [22,28,31] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨bk43.2.2.2.1.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z883,(zp true [14,38] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1426,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1426,Z1426⟩,⟨bk45.1.2.1.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3220,(zp false [17,23,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 2 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1065,(zp true [59,61] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1610,(zp true [14,35,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u56 Z2639 56),(zp false [3,6,63] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z349 u72 72),(zb 42 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1183,(zp true [11,25,35] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1876,(zp true [21,25,31] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2845 56),(zp false [5,9,23] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,(zp true [11,28] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1322,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨Z2197,(zp true [22,35,61] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3070,(zp false [6,54,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z931,(zp true [21,31] [16] 1 0 (by decide)),Z931,Z931⟩,⟨(R Z1490 u30 30),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 Z2478 112),(zp true [28,31,38] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3264,(zp false [17,30,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zb 26 0 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),(R u8 Z152 8)⟩,⟨Z1107,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1632,(zp true [19,21,35] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk49.2.2.1.1.1,(zp false [3,18,33] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 51 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1201,(zp true [11,28,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u102 Z1972 102),(zp true [21,31,41] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1360,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(zp true [25,26,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3103 u92 92),(zp false [9,23,54] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z980,(zp true [25,28] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R u94 Z1549 94),(zp true [14,21,31] [] 0 0 (by decide)),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨bk113.1.1.1.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u112 Z3302 112),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 7 5 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1003,(zp true [28,59] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1578,(zp true [14,25,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.2.2.2.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 31 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1148,(zp true [11,19,38] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1756 u38 38),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2759 u38 38),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z501,(zb 59 3 (by decide)),Z501,Z501⟩,⟨Z1258,(zp true [11,41,61] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2032,(zp true [22,25,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2990,(zp false [5,24,53] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1414,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨bk107.2.1.2.2.1.1,(zp true [25,38,61] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3181 u30 30),(zp false [17,18,51] [] 0 0 (by decide)),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z1037 u92 92),(zp true [35,61] [32] 0 1 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1597,(zp true [14,28,61] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨bk49.2.1.1.1.2.1,(zp false [51,63] [40] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z304 8),(zb 38 0 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1166,(zp true [11,22,26] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1847,(zp true [21,22,25] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2828,(zp false [3,51,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 3 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1302,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,28,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z906,(zp true [14,62] [16] 0 0 (by decide)),Z906,Z906⟩,⟨Z1430,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1430,Z1430⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,35,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3236,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 21 1 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1089,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1614,(zp true [14,38,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2648,(zp false [3,9,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z356 8),(zb 44 0 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,(zp true [11,25,61] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1885,(zp true [21,25,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2853 56),(zp false [5,17,18] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1330 u30 30),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2204 u110 110),(zp true [22,38,62] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨Z936,(zp true [21,38] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u94 Z1494 94),(zp true [14,19,25] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp true [28,31,62] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3269 56),(zp false [17,54,63] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z161,(zb 27 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z161⟩,⟨(R Z1119 u30 30),(zp true [11,14,25] [] 0 0 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u16 Z1644 16),(zp true [19,21,62] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.1.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z455,(m.conC 3 (by decide)),Z455,Z455⟩,⟨(R u56 (R u8 Z1211 8) 56),(zp true [11,31,35] [] 0 0 (by decide)),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u102 Z1979 102),(zp true [21,35,41] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2950,(zp false [5,20,23] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z724,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1365,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.1.2.2.1.2.1,(zp true [25,28,35] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z986,(zp true [25,38] [32] 0 1 (by decide)),Z986,Z986⟩,⟨(R u94 Z1556 94),(zp true [14,21,61] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk113.1.1.2.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3317,(zp false [18,53,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 0 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z1007,(zp true [31,38] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1583,(zp true [14,26,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.2.2.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 33 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1152,(zp true [11,21,22] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1772,(zp true [19,28,31] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2778,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z508 u78 78),(m.conC 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1276,(zp true [11,61,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R Z2044 u111 111),(zp true [22,26,28] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2994,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1418,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [25,59,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨(R u94 Z3188 94),(zp false [17,20,24] [] 0 0 (by decide)),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 5 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1042,(zp true [38,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1602,(zp true [14,31,41] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.2.1.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z320,(zb 38 4 (by decide)),Z320,Z320⟩,⟨Z1175,(zp true [11,22,38] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1860,(zp true [21,22,35] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2834 u120 120),(zp false [5,6,18] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1307,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,31,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,23,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z921,(zp true [19,21] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1434,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1434,Z1434⟩,⟨bk109.2.1.2.1.1,(zp true [26,38,61] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3241,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 0 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1094,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1618,(zp true [14,59,61] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2674,(zp false [3,17,23] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(m.conC 10 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1191,(zp true [11,26,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1889,(zp true [21,26,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2865 56),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z618,(zp true [11,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u94 Z1340 94),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨bk43.1.2.2.2.2.2,(zp true [22,59,61] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3080,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z958,(zp true [21,61] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u94 Z1498 94),(zp true [14,19,41] [] 0 0 (by decide)),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨bk49.1.1.1.1.2.1,(zp true [28,35,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3277,(zp false [18,23,51] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z183,(zb 27 5 (by decide)),Z183,Z183⟩,⟨(R u94 Z1126 94),(zp true [11,14,35] [] 0 0 (by decide)),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1660,(zp true [19,22,31] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z472,(zb 55 3 (by decide)),Z472,Z472⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [11,31,61] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u102 Z1988 102),(zp true [21,38,41] [] 0 0 (by decide)),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2960,(zp false [5,20,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z767,(R (zp true [13,28] [32] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨Z1383,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.1.2.1.2.2.1,(zp true [25,31,35] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z991,(zp true [26,31] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u94 (R Z1566 u78 78) 94),(zp true [14,22,28] [] 0 0 (by decide)),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3321,(zp false [20,23,30] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
