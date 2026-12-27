import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s9155 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 8389615675) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 123156242071648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485861384) (lf 14161362986) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15101264080)) (node (node (lf 92919001391241) (lf 3375377) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169870) (lf 1116979577328959518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 8707746001783609655338) (lf 5436416017) (lf 5436416017)) (lf 1908841)) (node (node (lf 87420906365063) (lf 3457353) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925142) (lf 1008906378532094006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777863) (lf 7315497005)) (node (node (lf 12282224791) (lf 3318163) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244527) (lf 1117005965339246656) (lf 35738356244527) (lf 35738356244527)) (lf 15101272217) (lf 16712114419))) (node (node (node (lf 1335431) (lf 14020088513050675347548) (lf 1335431) (lf 1335431)) (node (lf 1035927981128999074) (lf 1116971880747565072) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12249124497688531386436) (lf 8560081958509419560968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 15101264080)) (node (node (lf 7379454317793767399556) (lf 3408159) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288703017) (lf 123151745286188) (lf 3288703017) (lf 3288703017)) (lf 123709085556937) (lf 136904835915945)) (node (node (lf 11879456911) (lf 3457357) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558553) (lf 123151745286202) (lf 35737953558553) (lf 35737953558553)) (lf 1108004269683425430) (lf 15906668748)) (node (node (lf 118759605084296) (lf 3482023) (lf 118759605084296) (lf 118759605084296)) (node (lf 12819292319) (lf 116556554731584) (lf 12819292319) (lf 12819292319)) (lf 614427) (lf 2040055))) (node (node (node (lf 1613957) (lf 16510730430) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1008889887736987672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 129754720993336) (lf 1712209) (lf 1712209)) (lf 1925351)) (node (node (lf 1187979) (lf 3522861) (lf 1187979) (lf 1187979)) (node (lf 4362477585) (lf 123153624596524) (lf 4362477585) (lf 4362477585)) (lf 1745107) (lf 16040960235)) (node (node (lf 46730922074117) (lf 3457359) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622839) (lf 136347764326458) (lf 16711622839) (lf 16711622839)) (lf 8120901717) (lf 131407344877774)) (node (node (lf 10551960982613777399822) (lf 3416479) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1008916276016054344) (lf 46734412161093) (lf 46734412161093)) (lf 6510321749) (lf 2039929))) (node (node (node (lf 11208417415) (lf 991329) (lf 11208417415) (lf 11208417415)) (node (lf 11476942986) (lf 1008893184392560670) (lf 11476942986) (lf 11476942986)) (node (lf 5436448841) (lf 8707655927592038826022) (lf 5436448841) (lf 5436448841)) (lf 16040911015)) (node (node (lf 25840603766799) (lf 3375425) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 136347495432238) (lf 16308953267) (lf 16308953267)) (lf 102762089264516544363790356) (lf 16040943787)) (node (node (lf 10671562903) (lf 3424597) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 1008918473160097856) (lf 16711622825) (lf 16711622825)) (lf 15101272277) (lf 9224480056519836713138)) (node (node (lf 104464276177038) (lf 136347495432227) (lf 104464276177038) (lf 104464276177038)) (node (lf 4899528711) (lf 1008919574550937678) (lf 4899528711) (lf 4899528711)) (lf 794719) (lf 9187586568371679461560)))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 123158389555296) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302231115) (lf 96766150443016) (lf 5302231115) (lf 5302231115)) (lf 15101264080)) (node (node (lf 110511187435657) (lf 3522833) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 1008898681950699560) (lf 26941189365801) (lf 26941189365801)) (lf 6510223377) (lf 7047274569)) (node (node (lf 10035389090457605750792) (lf 3375437) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651826838) (lf 100063880151094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2023641) (lf 68726792233005)) (node (node (lf 10330573028832560988168) (lf 3375457) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 113258019799104) (lf 35738356244511) (lf 35738356244511)) (lf 16711885001) (lf 16712114405))) (node (node (node (lf 1597575) (lf 16779231470) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 1008889885857677336) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285802504260) (lf 8707655911099364409352) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 106994141370981130044981282)) (node (node (lf 2885804043) (lf 3440927) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 136347495432236) (lf 35737416605713) (lf 35737416605713)) (lf 123709085556881) (lf 136904835899561)) (node (node (lf 14026940559) (lf 3539277) (lf 14026940559) (lf 14026940559)) (node (lf 31339772715033) (lf 136347495432250) (lf 31339772715033) (lf 31339772715033)) (lf 1777753) (lf 7449731119)) (node (node (lf 3959676955) (lf 3449251) (lf 3959676955) (lf 3959676955)) (node (lf 12819284126) (lf 1117015860944044096) (lf 12819284126) (lf 12819284126)) (lf 104576584825608356753915930) (lf 16712130743))) (node (node (node (lf 9597689991) (lf 1024121) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 1116976278794076184) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523156041) (lf 6494019616045590200356) (lf 44535523156041) (lf 44535523156041)) (lf 8929278100447367282850)) (node (node (lf 1187973) (lf 3522863) (lf 1187973) (lf 1187973)) (node (lf 1450152) (lf 136347764326444) (lf 1450152) (lf 1450152)) (lf 1990867) (lf 15906726059)) (node (node (lf 2080579607) (lf 3539279) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297257) (lf 1008916274136809536) (lf 136901614297257) (lf 136901614297257)) (lf 6510288921) (lf 909417)) (node (node (lf 86441664369572064459407374) (lf 3383707) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 1117002667073142856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6241820749) (lf 8121032761))) (node (node (node (lf 22541666230281) (lf 991297) (lf 22541666230281) (lf 22541666230281)) (node (lf 15704875170) (lf 1116979577060065310) (lf 15704875170) (lf 15704875170)) (node (lf 44535388905489) (lf 7010555475006696325162) (lf 44535388905489) (lf 44535388905489)) (lf 16577781927)) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515699) (lf 8322023470) (lf 1515699) (lf 1515699)) (lf 134154915848402) (lf 16846250155)) (node (node (lf 12282175639) (lf 3473749) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 1117004865827602496) (lf 16711622809) (lf 16711622809)) (lf 16711885013) (lf 2007157)) (node (node (lf 1351843) (lf 136347495456832) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 1117005965608026190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 778319) (lf 1121531562716496056)))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 1138821) (lf 1138821)) (node (lf 127004935774343) (lf 1116971880478670864) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893214411) (lf 107761266884616) (lf 13893214411) (lf 13893214411)) (lf 1843416)) (node (node (lf 7379382255801213173892) (lf 3424537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 92367298756648) (lf 3288719377) (lf 3288719377)) (lf 123709085573325) (lf 8121032777)) (node (node (lf 10035389090457605750792) (lf 3391821) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653868811560468630) (lf 1008906380411404342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777815) (lf 15906717924)) (node (node (lf 101165338640520) (lf 3440993) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576148511) (lf 1008922871206674496) (lf 34638576148511) (lf 34638576148511)) (lf 16711884953) (lf 16712114389))) (node (node (node (lf 7158066364012550996100) (lf 16779231422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1116976278525181976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100948774286038799349235726) (lf 101166478721066) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1892581)) (node (node (lf 1400971) (lf 3473695) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 8322023468) (lf 4362477613) (lf 4362477613)) (lf 123709085524113) (lf 136904835670185)) (node (node (lf 115460667523219) (lf 3359055) (lf 115460667523219) (lf 115460667523219)) (node (lf 35737953443865) (lf 8322023482) (lf 35737953443865) (lf 35737953443865)) (lf 6510288981) (lf 16040943823)) (node (node (lf 10551960965571011592206) (lf 3375485) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 123153624596544) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2056403) (lf 16577880247))) (node (node (node (lf 11208302727) (lf 1024097) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 86865713938462) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 6494019617145101828134) (lf 5436465225) (lf 5436465225)) (lf 15906709733)) (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 1450128) (lf 113254932676654) (lf 1450128) (lf 1450128)) (lf 1728659) (lf 16846282987)) (node (node (lf 3691192343) (lf 3375445) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 1117002666804314176) (lf 136901614297241) (lf 136901614297241)) (lf 8120901705) (lf 893009)) (node (node (lf 10671538318) (lf 123156241842240) (lf 10671538318) (lf 10671538318)) (node (lf 7822338331541218279556) (lf 1008918475039309900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389369941) (lf 1121531563521933496))) (node (node (node (lf 40133852274697) (lf 794689) (lf 40133852274697) (lf 40133852274697)) (node (lf 128654337392778) (lf 86869740617758) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 8560081977201117233194) (lf 6510223437) (lf 6510223437)) (lf 15503777959)) (node (node (lf 43433863553039) (lf 3408201) (lf 43433863553039) (lf 43433863553039)) (node (lf 2007219) (lf 123153624596526) (lf 2007219) (lf 2007219)) (lf 103367511432038938879508502) (lf 8389501005)) (node (node (lf 10671546515) (lf 3473751) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957843482) (lf 112158508154944) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15101272265) (lf 68727329415253)) (node (node (lf 1368227) (lf 10939760704) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 1117009264142909524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 778271) (lf 1121530463204868280)))) (node (node (node (node (lf 1138823) (lf 8389566573) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 79173159223312) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947140) (lf 6494019600652427411464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1843408)) (node (node (lf 7379454317793767399558) (lf 3359007) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 1008898683830009896) (lf 35737416605737) (lf 35737416605737)) (lf 123709085573265) (lf 7047028777)) (node (node (lf 1225023082331250696) (lf 3440973) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35737953558569) (lf 113254932676666) (lf 35737953558569) (lf 35737953558569)) (lf 2023575) (lf 15906717900)) (node (node (lf 118759605084310) (lf 3309923) (lf 118759605084310) (lf 118759605084310)) (node (lf 34638576082975) (lf 1117009263874179136) (lf 34638576082975) (lf 34638576082975)) (lf 761931) (lf 8121147447))) (node (node (node (lf 1122437) (lf 16779165886) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 83571205734424) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 101166881374256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1925349)) (node (node (lf 11476787339) (lf 3522847) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 1008918473160097836) (lf 3288702993) (lf 3288702993)) (lf 696403) (lf 1049465172316979368)) (node (node (lf 46730922074131) (lf 3440975) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639145) (lf 123153624596538) (lf 12416639145) (lf 12416639145)) (lf 5973385289) (lf 16040911055)) (node (node (lf 10551960982613777399830) (lf 3391869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 136347764326464) (lf 1614019) (lf 1614019)) (lf 16778936522) (lf 2023607))) (node (node (node (lf 11208351879) (lf 1024065) (lf 11208351879) (lf 11208351879)) (node (lf 58827831877675) (lf 927828389891932190) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523123217) (lf 7010528451209908797478) (lf 44535523123217) (lf 44535523123217)) (lf 15638257831)) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 11879645328) (lf 123151745286190) (lf 11879645328) (lf 11879645328)) (lf 102762974726248130400632900) (lf 16040943819)) (node (node (lf 3691241495) (lf 3391829) (lf 3691241495) (lf 3691241495)) (node (lf 12416524441) (lf 109959484866624) (lf 12416524441) (lf 12416524441)) (lf 5973286937) (lf 860209)) (node (node (lf 12751986838) (lf 123158389325888) (lf 12751986838) (lf 12751986838)) (node (lf 5302198343) (lf 1117004866096398412) (lf 5302198343) (lf 5302198343)) (lf 8389369933) (lf 1121531563521802424))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351139265060642858) (lf 1008893186271871006) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 6510223433) (lf 8707655929791062081578) (lf 6510223433) (lf 6510223433)) (lf 9076870068535266164902)) (node (node (lf 43433863667727) (lf 3424585) (lf 43433863667727) (lf 43433863667727)) (node (lf 2007205) (lf 136347764326446) (lf 2007205) (lf 2007205)) (lf 1777875) (lf 8389500973)) (node (node (lf 10671546503) (lf 3359067) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1008919572671742016) (lf 1564735) (lf 1564735)) (lf 16711950553) (lf 68727329300565)) (node (node (lf 1400995) (lf 13087244352) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 1117015861212676192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 12986944728738600517712) (lf 2056315)))))
set_option maxRecDepth 524288 in
private def p9155 : Prog := (q (ReplayFast.packedGroup 6 0x224003809c8137026c10541438136083a0a0c1cd00dd04f61428213050d024e10e80ca8123084c176400d801a01d200ac09103320052007c00f012503fe0a08143033e04f207dc2c1056e020c15140e985b20b9407882d28187030c07f82f4818706fc0de82ae801f003c07d40bb837e070416e406180c203a40f780bb018503460f580d103f104560f580d1038d031e11c80a7018d00fe08a803e818b085c14940bb81760312061c1ef01d2030a076c21705fd031e06380ec82430ca40e840ff8382034a022c20102d500ee0908157003a00ec0b681d3024203dc0fb824f04a608cc11180ff03ae0112099c09b03a104660ed8164807f00fc0994117842a0622036c11700d9042608c80f1021100be017807482d7066c0df816b04da08220c7c18f0436084c15d418f8572085c15f4183843a06420bdc21305b505de16b80f105d1054609281868143046405040d782e6035a0a7c1ef037504de0d8819481430544050403980d600e4089c0e703b1038604a80a38106028c18a40dd81c20372039c06b00e501e6074806100f101960898177025e03c40a78065048609540838207026d05b6029816c82ab00d40c7406d803a0554029818303e601b2046c0e902f501b601d8053024201b4046416d82ae00740c140d7829e03c408980f701ad00f600e80f7007a045c0228221021d034e0e2818101a500660a6816d0031034e069810c838b071408682170565034e10b821d0561018e0b181eb01a6018a012c00f004907de07b8117021d05b60b681d0839307a40e441ed81da08e401441d9849a066a065c219019505260c68148838b086c08641bb813603cc1054049809201d20cdc20101b9016602c806781b6019a0c9c1e9042102360ab83248023004418240158126024400a808c82cb05940fb409b8376026a0c8c2150575062e10a82c28133053c04c4189843a0ba20bec215051d032e10a82ee8037048c00d40a181e2032a01cc06b007101c604a80a0807300e40384167806a0b7202ec1a502060172039c11501ee00fc039414983220712039c0e7039601ca099c0f70311046e117824a80bb03dc02e410b83b204ca023c11b008d01b607b806c8033021c0448019029104260848167021505ee0f7821080cb05f403240fb81f6024a09cc0e702f503ee0cd802481bb025406e40d7831603ea032c06b00c9008606b8020813305cc09c402f805e0262037c19303da085410e827e80bf017c03740c380c2030a0f6c19304ee085c14141b3835206ca04ec191013900b60168098832f065c044417b80d608fa0a6c199011104d600a808681eb0a9410a82a2802f066400b40d5829e03d202fc14d01a900ce04a80a3062500c60198030801b017c006412b82f603dc09a40b98256061a039c0b900e503d60b980f101e904e6078813881ab089c06a41d984de08a2002c005004902e605c810e81ab05c406a41798356022a09ec329041501c6073807080c706b40fd401b8036018a07ac13702f2042a032c2010279008e01180648023004407a4021804201920e8c1e9041506ce0d58192826703940358132833b05640c2419b802a0242036c22500d904ee0b1813a821b0ab4086819a830703dc01d818300d904360c0810c830708cc07f415d82ba0612060c06103de03a406040b984a208b2040c1ed0172020209ac135030603fa0cdc2130555062e12b813680db08ac127806c82f305e412d405d81f608f4083400d80ba00320c4c1cb021d05a60af8188809b0174026412982520742000c00102d1032e0d2810080c7032c031406d82f601b20a9c15304c501fe03f81b280e305f40384137825e04da039c17d00e5043e0bd810e82ff08ec118417984d2092209ec273027905ae139823482d3099c0c5413d84be05aa09ac25d027904ce02b806f82fa01ba06ac17902fd01f606a8240802f01f400b40f380fe066a077c0ef01e5020609981d8809b04d4026407b80f60202046c07d0119026603f8098811301f4044408780fa021a07ac0ef01e9026e03f809a813b01fc04e406982ba01a209dc1e903f504c60ad8131027504361548215055901b60368169021904ee0f2813a80c701540a9817900c609940ce403180620032126c237045109160ed808a847b08f4122423f82fa014c037423384d608fa0fec0e903f904e60978138844308cc110421f83d207da000c00104c2087a111c23b044508ce139824c82df08ec1194105820a05ba138c06101d201da11bc271046d05860b0818484a309a41284325803a018a117c23b045d0996132822584d60892131c17900d605fc131827300a6039c1924227864e089a194c2050406064a191c057064506560ca81c48053014c1914027804e000c01441af832a06ba033c16500cd0c9e1398262864b089c037424182ca0902020c05f008109be138826e864705f4071806b00dd095e12b823d84e208f212cc26b04b1090602d80668473089c1398238841b07a40e3c1e502b607da0cec15302fd066e01681c6829306740cd814883fb07bc10641f5817a022a0d9c1b3013507260b181ad03f1022e0fa814303f9005e00b808a838f06e404e418f838e063c0e441b7844209cc11341b584260b5a093c127030d060e1348240825b057409681828083010403a418182be0612094c1b7036a05ba034c12903010196034814500c9) (q (ReplayFast.packedGroup 6 0x38c0358029001607b4114822d054e032411b8251001e0b1403182bd05e2037401f81ff05f2004400381d0802b09c400980010012000c06980ad059e0b1415e8095002a0a9c0598083002e01ec09a8197013a00cc183808f0639005e0168314802b004c00080090006034c16280c9015a001406c8015016a0c3a00ac00501b2004c00080090006034c16782c5057a0254064830d00fe0c4401a80c28027085c001400f81b2078c0bc400d818e0c8a005c0e3014e03340f64009843a000e001800b0002002402d800d00ce0baa006c0030012016c005821500ce0bba004c0090006002c000800f05d60bb4160829901b607a4006400f8012000c06580db0262085416182cd053a0ba402b806b01ca017c091811f050e008c16b400d8262043416482e502ea042c10081bf0019002600180590011003608c82088013002c00080cb05d5000e00680010012004c176828b0592003c15b829900060432009c01302fa0034004810d04e2001409880b3042a0a9414e82bb05d202a4029806b012a039c02f8123050e07540aa814f063d003e030808d002e01e2004c00d0002001400482c100320a6408682c901ca03ac15b80fb001e00540c9401980020024164800d0002002415182ed0582001408681bf0152007405b801f02c60adc07d80950032006c18c401f816e0a8c08680a905da06fc14582d3003e069c013830b061205240d7401d8546043405482c1008202cc15b80fb010e0c6404a801b80fe028a00ac095029a0c5a004c17d000a04c400680090026085415282c305d20a7402a8171003601ac072828700be04740b34009800a0034004400f81e604ca004c10d026200040c580930026045c0b8821500360a1c02082bb0166002404380e0801b00340678001002a001400e800f05ca0bb40ba82b7004a0a6408682c900d6039c1228044801f003400a8005003a00940be811702e2018c009800f030500960028015001a033c0fa80c0803b07940ad80d0802b00340058001003a0bac13a827705160b240d481ad0356048419482d3002a004415b82990282014c03982de803b003400080cb035206b40d581150026045c0b88015030605f4007c215053a003c16b4015811201bc0fe401183c20202007c11f02a50036008800b00020bac17682c101b208341728175001a022c0ed800f0532034c164806b01ca011415b400f8002004400582eb01b2003404580bf017a013413a80d90116078c13b81e9001d0036000801100160bac0d5827504ee06a40908329035a036410682ed05920adc069813701e606fc04a8301001a03a4077832080230044009c2150599004600280d9041a00440c58117002a04ec009817c802b06b40be818b0027015410a829d05ae0394035811f00bd00460028001002202f405f804d03c607840ed80d301b208340f481170112085413f8183012a003c13f81a1035206b40d9832902420b5c0e681b905c60c0406b800d05b9003e0fd8145001e004c00a400f81b207a40fd81450276048407f8085001e004e02480b4801f00c4007401181a6036410680010116087c0e48117011206a40d5813f042a09fc16b83290242060c0798137012a003416e80ef017603c4190400d820a04a2005c1f100090026079802f028e026a002c0010121000e035811302710006012800101a6049c0968181033a0044001800505ce0b5414d82e100260bba002c0030022061c0888127025a06040ce8161042e001417e82fb05e60b4415081730206070407880290236041a001c009030e04440c2814b024e04b40ce821b0176084c174817705ae0b8c0b9805c8003034c0128003001600040c0821305090006012800b0006070c0b0819d030e05740c281810222052c00682e705aa09e413d82cb051a042400e80f101aa02bc123824b03be07741198259044605fc08080fd0132010c04f81a301f20144027802b012e0002006c2130005002e10b800382c200240ce815d0302000c14380bb051e0ba416b82ef003a042411e80a080070604005818102ba06740b080090156086c17e829305e60074078800305420b4414982f3001a00a2009c013059500de0798142804b00240c08025042e05ea012c2f704360b72006c1b70019004e0818064802306140a280750096061a001c0030021003600e80468013058405c8181001204f40c08009042e002e10d828880130604004800b0302002410d80c4801300dc0048039002605a4092800d00760b8c012810c801b05a40928297001a0a52009c039006e00240a8801304260a6c01d82e0806f00e400e8185028a01dc06f8075006e057c0ac814b030e0494088800904e2063c052803d04260b8416580f70396043c129816f00e2043201ec2ef05c60ba416181a5025e01540f3812a807306140af800900d206d416a40098302002401c821b042e0544150803b05f500e60348038801302c403481850012057c01c801d016a0c0a01cc21b042e0bca012c2c700720ad2009c2ef05c601b414e400d814a072c01e400b851a084c147400980d2000a002c21b0525000e001800b0049000e012800500060024009800c800f02240e78140800b001c002406f840a080c037409381ea085c10e82a68123024c04880ed05d5024610d80908113022410b821d0501022613a821504f901ee0448087031a000c03d409d810e) (ReplayFast.packedGroup 2 0x4801300020014003829100fa0024009800100060b3c00280070522016414f80e301a602b4162800b054e008405a80eb057a025401b831a8017000c004801300020b3c00280070522016414f80e3001a034a003c0130002002400180d3015a0b3c0028015053e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9155 : (runProg 5 (evenMask 217) (s9155,get4 s9155 0) p9155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s9155 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3115 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u86 86),(R Z4702 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1863,(R (R Z6242 u16 16) u80 80),Z1863,Z1863⟩,(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨⟨Z184,Z3392,Z184,Z184⟩,⟨Z1172,(R Z5310 u126 126),Z1172,Z1172⟩,⟨(R u56 Z2068 56),Z7614,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2628⟩,⟨⟨Z331,Z3656,Z331,Z331⟩,⟨Z1409,(R Z5667 u96 96),Z1409,Z1409⟩,(R u107 Z2228 107),(R u56 Z2750 56)⟩,⟨⟨(R u107 Z557 107),Z3756,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1574,(R Z5771 u96 96),Z1574,Z1574⟩,(R u107 Z2275 107),(R u90 Z2976 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3183 u30 30),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),(R Z4901 u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1966 u6 6),Z6824,(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨Z193,Z3462,Z193,Z193⟩,⟨(R u56 Z1214 56),(R (R Z5468 u86 86) u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2086,Z2663⟩,⟨⟨(R u70 Z382 70),Z3675,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1419,(R (R Z5712 u93 93) u96 96),Z1419,Z1419⟩,(R (R u107 Z2241 107) u111 111),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z3830,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u127 Z1617 127),(R (R Z5777 u96 96) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u45 Z2310 45),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,(R Z5049 u126 126),Z1037,Z1037⟩,⟨Z2049,(R (R Z7358 u16 16) u80 80),Z2049,Z2049⟩,(R u113 Z2511 113)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3534,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u56 Z1221 56),(R (R Z5501 u86 86) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u109 (R u107 Z2129 107) 109),(R u113 Z2708 113)⟩,⟨⟨Z474,Z3684,Z474,Z474⟩,⟨(R u90 Z1443 90),(R (R Z5750 u93 93) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u43 Z2245 43),(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z748 u16 16),Z3875,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R Z5809 u126 126),Z1742,Z1742⟩,(R u45 Z2330 45),Z3052⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u56 Z3281 56) 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5272 u96 96),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u56 Z2061 56),Z7508,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u113 Z2614 113)⟩,⟨⟨Z308,Z3614,Z308,Z308⟩,⟨(R u90 Z1284 90),(R (R Z5548 u87 87) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2177,(R u113 Z2720 113)⟩,⟨⟨(R u107 Z545 107),Z3710,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1454 90),(R Z5763 u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u107 Z2269 107),Z2942⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4577 u96 96),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u43 Z1793 43),(R Z5845 u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u45 (R u43 Z2383 43) 45),Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u109 Z3143 109) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z4704 u126 126),Z941,Z941⟩,⟨(R u45 Z1892 45),(R (R Z6767 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨⟨Z185,Z3399,Z185,Z185⟩,⟨Z1202,(R Z5377 u96 96),Z1202,Z1202⟩,(R u56 Z2069 56),(R u56 Z2634 56)⟩,⟨⟨(R Z376 u6 6),Z3671,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1411,(R (R Z5670 u96 96) u126 126),Z1411,Z1411⟩,(R u107 Z2229 107),Z2754⟩,⟨⟨(R Z590 u16 16),Z3758,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R (R Z5772 u96 96) u126 126),Z1575,Z1575⟩,(R u107 Z2276 107),(R u90 Z2987 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),(R Z5016 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1969 u6 6),Z6825,(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u1 Z206 1),Z3463,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,(R (R Z5470 u86 86) u96 96),Z1215,Z1215⟩,Z2090,Z2669⟩,⟨⟨(R u70 Z383 70),Z3679,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1421,(R (R Z5714 u93 93) u96 96),Z1421,Z1421⟩,Z2242,(R u56 Z2797 56)⟩,⟨⟨(R u45 Z634 45),Z3861,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5780 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R u45 Z2312 45),(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z3275 56) 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,(R Z5054 u126 126),Z1041,Z1041⟩,⟨Z2050,Z7411,Z2050,Z2050⟩,(R u113 Z2521 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3543,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R Z5506 u86 86) u126 126),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩,(R u109 (R u107 Z2140 107) 109),(R u113 Z2714 113)⟩,⟨⟨(R u43 Z519 43),Z3688,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1448,(R Z5756 u96 96),Z1448,Z1448⟩,(R u43 Z2249 43),(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z750,Z3881,Z750,Z750⟩,⟨Z1778,(R Z5814 u126 126),Z1778,Z1778⟩,(R u45 Z2334 45),(R u64 Z3070 64)⟩⟩,⟨⟨⟨Z158,(R u64 (R u56 Z3282 56) 64),Z158,Z158⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5274 u96 96),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2062,Z7570,Z2062,Z2062⟩,(R u113 Z2616 113)⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R (R Z2204 u74 74) u110 110),(R u113 Z2725 113)⟩,⟨⟨(R u107 Z548 107),Z3712,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1455 90),(R Z5765 u96 96),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u107 Z2271 107),Z2946⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4579 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R Z5850 u126 126),Z1858,Z1858⟩,(R u45 (R u43 Z2393 43) 45),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u109 Z3145 109) 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R Z4865 u96 96),Z972,Z972⟩,⟨(R u109 Z1918 109),(R (R Z6772 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,⟨⟨Z189,Z3434,Z189,Z189⟩,⟨(R u56 Z1211 56),(R (R Z5380 u96 96) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2077,(R u56 Z2645 56)⟩,⟨⟨(R Z378 u16 16),Z3672,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1412,(R Z5700 u126 126),Z1412,Z1412⟩,(R u107 Z2230 107),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3760,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1584,(R Z5774 u96 96),Z1584,Z1584⟩,(R u107 Z2278 107),(R u90 Z2988 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),(R Z5018 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2018,(R (R Z7322 u16 16) u80 80),Z2018,Z2018⟩,(R u113 Z2506 113)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3464,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u56 Z1216 56),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2093,Z2674⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3680,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1430,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1430,Z1430⟩,(R u43 Z2243 43),(R u127 Z2827 127)⟩,⟨⟨(R Z746 u16 16),Z3873,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5781 u96 96) u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u109 Z2323 109),(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u56 Z3278 56) 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R (R Z5225 u87 87) u96 96),Z1044,Z1044⟩,⟨(R u56 Z2055 56),Z7489,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3589,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R Z5544 u87 87) u96 96),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2718 113)⟩,⟨⟨(R u43 Z522 43),Z3707,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1449,(R Z5758 u96 96),Z1449,Z1449⟩,(R u43 Z2250 43),(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z4570 u96 96),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1779,(R Z5830 u126 126),Z1779,Z1779⟩,(R u45 Z2335 45),(R Z3100 u128 128)⟩⟩,⟨⟨⟨Z159,(R u64 (R u56 Z3284 56) 64),Z159,Z159⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5275 u96 96) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u56 Z2063 56),Z7573,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u113 Z2617 113)⟩,⟨⟨Z310,Z3653,Z310,Z310⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z5579 u87 87) u126 126),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u43 Z2225 43),(R u56 Z2748 56)⟩,⟨⟨(R u107 Z551 107),Z3721,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1490 u30 30),(R (R Z5766 u96 96) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u107 Z2273 107),Z2952⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4582 u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z5860 u126 126),Z1859,Z1859⟩,(R u45 (R u43 Z2395 43) 45),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3169 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),(R (R Z4866 u96 96) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1964,Z6806,Z1964,Z1964⟩,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,⟨⟨Z192,Z3460,Z192,Z192⟩,⟨Z1212,(R Z5410 u126 126),Z1212,Z1212⟩,Z2084,(R u56 Z2647 56)⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3674,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1418,(R (R Z5710 u93 93) u96 96),Z1418,Z1418⟩,(R u107 Z2240 107),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z3773,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1586,(R Z5776 u96 96),Z1586,Z1586⟩,(R u45 Z2299 45),(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,(R (R Z5019 u96 96) u126 126),Z1005,Z1005⟩,⟨Z2021,(R (R Z7333 u16 16) u80 80),Z2021,Z2021⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z232 65),Z3467,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1217 56),(R Z5483 u86 86),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2677 u120 120)⟩,⟨⟨Z463,Z3683,Z463,Z463⟩,⟨(R u90 Z1441 90),(R (R Z5745 u93 93) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u43 Z2244 43),(R u127 Z2830 127)⟩,⟨⟨(R Z747 u16 16),Z3874,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5786 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u56 Z3279 56) 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1051,(R Z5270 u96 96),Z1051,Z1051⟩,⟨Z2056,Z7493,Z2056,Z2056⟩,(R u113 Z2605 113)⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R Z5546 u87 87) u96 96),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,Z2176,(R u113 Z2719 113)⟩,⟨⟨(R u43 Z531 43),Z3708,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1453 90),(R (R Z5759 u96 96) u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u43 Z2251 43),(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z4572 u96 96),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u43 Z1789 43),(R Z5835 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u45 Z2337 45),(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z161,Z3325,Z161,Z161⟩,⟨(R (R Z1119 u6 6) u30 30),(R Z5305 u126 126),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R u56 Z2066 56),Z7574,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2626⟩,⟨⟨Z320,Z3654,Z320,Z320⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z5584 u87 87) u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u107 Z2226 107),(R u56 Z2749 56)⟩,⟨⟨(R u107 Z556 107),Z3733,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z5769 u96 96),Z1572,Z1572⟩,(R u107 Z2274 107),Z2963⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4584 u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5866 u126 126),Z1862,Z1862⟩,(R Z2457 u16 16),Z3105⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9155 ok9155)
