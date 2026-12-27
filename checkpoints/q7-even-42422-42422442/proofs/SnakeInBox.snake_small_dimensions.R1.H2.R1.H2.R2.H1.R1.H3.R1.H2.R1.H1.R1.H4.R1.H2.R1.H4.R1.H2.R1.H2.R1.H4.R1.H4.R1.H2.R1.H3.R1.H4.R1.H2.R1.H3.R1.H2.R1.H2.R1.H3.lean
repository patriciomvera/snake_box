import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816699) (lf 9445669807928862441514) (lf 57349)) (node (lf 88255274378863047984037892) (lf 107215269134388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001528610995) (lf 927836086473228332) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777875) (lf 765686707470549000) (lf 1777875) (lf 1777875))) (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 8707718984583891894322) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 7379454313390888255504) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362592305) (lf 8265069186607118663734) (lf 4362592305) (lf 4362592305)) (node (lf 141302345441489) (lf 7674728318260832927758) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13892722831) (lf 3293511) (lf 8707908145663846449220) (lf 13892722831)) (node (lf 1071961176731369638) (lf 6346436649659320827928) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 99135754527527676485861384) (lf 122605479100436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 8560036937906308562980) (lf 15638257833) (lf 15638257833))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930791) (lf 900806791724957726) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405532717199) (lf 1153044111965552688) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380158383141290032) (lf 9445777891021384646692) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 7231952435987167510576) (lf 1204359)) (node (lf 11342766215) (lf 1008913531397734458) (lf 11342766215) (lf 11342766215)) (node (lf 11658630518499585720364) (lf 7600923344060025405484) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510288981) (lf 828737102253850632) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261177481) (lf 3227943) (lf 9445588750832151019576) (lf 110512261177481)) (node (lf 11611234443) (lf 819734300642934800) (lf 11611234443) (lf 11611234443)) (node (lf 140750441922744) (lf 7822320312737077985344) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 6567788569145960087572) (lf 1925351) (lf 1925351))) (node (node (lf 3288473609) (lf 3473749) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 819738698689445912) (lf 12953460909) (lf 12953460909)) (node (lf 128107668906121) (lf 1044957720103157796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 792723698397610020) (lf 16040943819) (lf 16040943819))) (node (node (lf 972861642219094152) (lf 927820693310562320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 7379562407478526738462) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750395977) (lf 127558314950716) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 855775192826740774) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 2105599) (lf 8560145030894435418160) (lf 13221568645)) (node (lf 57728185999399) (lf 954876383787122766) (lf 57728185999399) (lf 57728185999399)) (node (lf 11732696719620923932726) (lf 9371954890327439704108) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3162419) (lf 1153025966801928252) (lf 11476787339)) (node (lf 11068532865974057410596) (lf 9371783738148436525072) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 125908377215173) (lf 8265069198701746569292) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 9002803822876323872788) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3195235) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 7600959361861928157208) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162629) (lf 1004399485335765034) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735143) (lf 828752495416639524) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269909) (lf 1008913529116033048) (lf 1269909) (lf 1269909)) (node (lf 35737953558553) (lf 9371954882630858309662) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085556881) (lf 1099008066416705644) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001717) (lf 7674638261661448142890) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 9445795912016963928112) (lf 13355786375)) (node (lf 92919941079177) (lf 8264825971336519286800) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819325087) (lf 927853678659469364) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 8707628892800135020558) (lf 2056347) (lf 2056347))) (node (node (lf 918828891648376964) (lf 3162431) (lf 1071986461069115452) (lf 918828891648376964)) (node (lf 11879637135) (lf 8265069165716397735952) (lf 11879637135) (lf 11879637135)) (node (lf 15503794375) (lf 1004417075240370184) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 1044916484390223892) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268876933) (lf 3482023) (lf 10268876933) (lf 10268876933)) (node (lf 29140480991253) (lf 7527028273677414498334) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 950360688256548912) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 7674701308757696561188) (lf 7449944113) (lf 7449944113))) (node (node (lf 6509813777) (lf 878296496611885096) (lf 6509813777) (lf 6509813777)) (node (lf 106115288604825) (lf 8264979106917989695528) (lf 106115288604825) (lf 106115288604825)) (node (lf 102762089264516544363790356) (lf 7010501413119470108680) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153056760913527000) (lf 855777391849996330) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 90119) (lf 17249034477) (lf 9003074050948594499626) (lf 90119)) (node (lf 94569275629700) (lf 139651063988276) (lf 94569275629700) (lf 94569275629700)) (node (lf 138001260109995) (lf 6863008545114027376684) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777815) (lf 8707628889501600137224) (lf 1777815) (lf 1777815))) (node (node (lf 92918464454791) (lf 3359007) (lf 9003074055346641010738) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 8264898028930557345808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362575921) (lf 7600923351756606799930) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564909264) (lf 9445669792535699652622) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10671480967) (lf 3457353) (lf 8781713142954398154832) (lf 10671480967)) (node (lf 1071961176328683662) (lf 7822176175558769311768) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 128107132035271) (lf 950356289404665892) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 6494019616045590200356) (lf 15638012073) (lf 15638012073))) (node (node (lf 3825410069) (lf 711647910458277904) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 1008893184392462366) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125265038) (lf 1099000916571226162) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 9445831934216913190948) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 141304358887615) (lf 9002839867066505691184) (lf 1597587)) (node (lf 15503646887) (lf 900827140743299136) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 855758700152324104) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454313395251101828) (lf 3457321) (lf 9002947957855609290808) (lf 7379454313395251101828)) (node (lf 1053944578930204810) (lf 954842291477315600) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 581699) (lf 7822338327135587500096) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 6567806583544469602324) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605750792) (lf 3490135) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 927825091356950552) (lf 12953460881) (lf 12953460881)) (node (lf 8560262138234951729288) (lf 1153037514090479652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 8560081973902582349860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 972878684850651272) (lf 1008885487811190800) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642742935) (lf 8265006123018195828766) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436448785) (lf 134155384815676) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1062940778772791334) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 17249067201) (lf 8560172052492199690288) (lf 11074183301)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575611) (lf 864793387331960884) (lf 12953575611) (lf 12953575611)) (node (lf 1007691) (lf 9445669789237164769288) (lf 1007691) (lf 1007691))) (node (node (lf 1187979) (lf 3359031) (lf 1071964470836232252) (lf 1187979)) (node (lf 130303739125925) (lf 7822284257551779889168) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747289221) (lf 9371954912317672259668) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7674647256766074994708) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 7822338305145354944536) (lf 102266796662930) (lf 102266796662930)) (node (lf 12249124504285802504266) (lf 122606955495466) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17114718443) (lf 8707691955289546227748) (lf 17114718443) (lf 17114718443))) (node (node (lf 86441664369572064459407374) (lf 107212987334686) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339638497305) (lf 7084324435803647606824) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008921229322190992) (lf 639585917903945736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249001657) (lf 9002803834970951778346) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 8781478939281100046386) (lf 11208417415)) (node (lf 128104984289447) (lf 711647909451644944) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325175) (lf 1008919572671742004) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 9445525677347623534606) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961376916589078724614) (lf 3350935) (lf 1153052355081388092) (lf 9961376916589078724614)) (node (lf 16040468623) (lf 6198817661073102192664) (lf 16040468623) (lf 16040468623)) (node (lf 8486430125394151096454) (lf 950352989393338382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1153002877057728532) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 9371702681051725103134) (lf 33538930286613) (lf 33538930286613)) (node (lf 100948774286038799349235726) (lf 1004407182319927344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657936489) (lf 9002866882067200196644) (lf 8657936489) (lf 8657936489))) (node (node (lf 6510092313) (lf 900827139132686376) (lf 6510092313) (lf 6510092313)) (node (lf 864792845495894168) (lf 7822284270745919422504) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1098997070630109380) (lf 8707601867903835865096) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153056760108089528) (lf 1062942977796046890) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 548875) (lf 17181917428) (lf 801737494722134064) (lf 548875)) (node (lf 125355869642884) (lf 954870335600754742) (lf 125355869642884) (lf 125355869642884)) (node (lf 1126004372998013082) (lf 7600878308063751618604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827015) (lf 7231916385199915925512) (lf 1827015) (lf 1827015))) (node (node (lf 110512261111943) (lf 3178789) (lf 936849882932019256) (lf 110512261111943)) (node (lf 1400875) (lf 6862963493724590800912) (lf 1400875) (lf 1400875)) (node (lf 8657575985) (lf 8265042167208377647162) (lf 8657575985) (lf 8657575985)) (node (lf 876647) (lf 6789140490831622602772) (lf 876647) (lf 876647))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 6862963498122637312024) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035269) (lf 1004403882979688484) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 7231889378995314442276) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122774184073) (lf 107212047810576) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 7379517371482252951582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412365) (lf 1004407182856798264) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 7010555472807673069606) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 9445881521099197104318) (lf 936845484885508144) (lf 2483101701)) (node (lf 26940786663461) (lf 1008913531800387648) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211743) (lf 9371846803936382615596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777877) (lf 1062924286098374664) (lf 1777877) (lf 1777877))) (node (node (lf 1138699) (lf 3244331) (lf 8781713129760258621496) (lf 1138699)) (node (lf 59926672416811) (lf 7084369458605781860368) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8707628896098669903892) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 3375457) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 8264961083723387158552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5302231115) (lf 1004399485067329574) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 9445525689442251440164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269907) (lf 878288798956634136) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 7822320294045380313118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223377) (lf 140752454680636) (lf 6510223377) (lf 6510223377)) (node (lf 2089207) (lf 8560145025396877279270) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 8781587024572645507120) (lf 1006706695)) (node (lf 31339370061833) (lf 684626311687372816) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691372703) (lf 918839882200645684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 6272631653468280750094) (lf 1827019) (lf 1827019))) (node (node (lf 1187973) (lf 3506487) (lf 1062963868517138492) (lf 1187973)) (node (lf 15906250925) (lf 7600959357463881646096) (lf 15906250925) (lf 15906250925)) (node (lf 8412670170696942895236) (lf 950352988990685192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 828743699323617300) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322962) (lf 8265096191712208519192) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 130305886871749) (lf 950373881993625642) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718415) (lf 855774093315112996) (lf 17114718415) (lf 17114718415))) (node (node (lf 999903581552459926) (lf 878307491057238046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11511025036863824265240) (lf 900812289283096616) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 680003) (lf 666607515668217864) (lf 680003) (lf 680003)) (node (lf 17248985273) (lf 7674647268860702900266) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 22541666164743) (lf 3293449) (lf 882803388063383602) (lf 22541666164743)) (node (lf 101716705222821) (lf 7379409277394614468624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 882783596854083598) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 3522881) (lf 8560226103384309628990) (lf 87420906365067)) (node (lf 12819193999) (lf 6862900447727854010392) (lf 12819193999) (lf 12819193999)) (node (lf 57729796874309) (lf 122605076447246) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 8781713109969049321492) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864341) (lf 7084324430306089467934) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858300615) (lf 1004417077924724784) (lf 114912858300615) (lf 114912858300615)) (node (lf 8657936433) (lf 8707745998485074772004) (lf 8657936433) (lf 8657936433))) (node (node (lf 319523) (lf 878304193461829676) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 8265060171711282511912) (lf 33539064487979) (lf 33539064487979)) (node (lf 729159) (lf 6494001586253917896712) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 8707718980185845383210) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 9002812845468741419056) (lf 1138821)) (node (lf 10847144904496058220550) (lf 900827140340645946) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738222026797) (lf 8264979109117012951084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 9445525674049088651272) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370117) (lf 3309861) (lf 1098979471933276216) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 7600833256674315042832) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 141300197744817) (lf 9371873833230728282170) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 8707601874500905631764) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3457359) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288670225) (lf 7600833261072361553944) (lf 3288670225) (lf 3288670225)) (node (lf 128106595131529) (lf 1004407181514620964) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 8781415881189735350308) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307280490633) (lf 878304191582781456) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669491) (lf 7379535385880762466334) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465225) (lf 116011630624828) (lf 5436465225) (lf 5436465225)) (node (lf 13724904574675183108148) (lf 828753594928267302) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 8658083937) (lf 1098975073886765104) (lf 4630814725)) (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 7822347323339725979692) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 7674701293364533772296) (lf 15101272217) (lf 15101272217))) (node (node (lf 1269899) (lf 3457325) (lf 936853181466918972) (lf 1269899)) (node (lf 33538393350181) (lf 7084387473004291375120) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 7600977402648716738632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 6789194534027151147028) (lf 7315693637) (lf 7315693637))) (node (node (lf 14026940553) (lf 3490145) (lf 14026940553) (lf 14026940553)) (node (lf 32439284424723) (lf 7527136356769936703512) (lf 32439284424723) (lf 32439284424723)) (node (lf 15772278987) (lf 1004417077253636134) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 7674647265562168016932) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579275) (lf 878307490654584856) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558581) (lf 8265060166213724373022) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858284177) (lf 1071979320820219984) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 6789194546121779052586) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 8781695110963702595632) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 7379382255796850196496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117023) (lf 1144019866924613684) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 747675607495917582) (lf 2056403) (lf 2056403))) (node (node (lf 13758734481) (lf 3277113) (lf 1062977062656868412) (lf 13758734481)) (node (lf 12819243179) (lf 7600977371862391160848) (lf 12819243179) (lf 12819243179)) (node (lf 6912811079) (lf 122604673794056) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 9445561709443177447444) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864371) (lf 756691602306826270) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432133) (lf 1071972721200316458) (lf 14027432133) (lf 14027432133)) (node (lf 7449976913) (lf 1062939679261163556) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080579601) (lf 1008893184392323102) (lf 2080579601) (lf 2080579601)) (node (lf 12953526455) (lf 7084369471799921393704) (lf 12953526455) (lf 12953526455)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 17248887001) (lf 7010591503803715354666) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 1071954575231516722) (lf 40134926082057)) (node (lf 128105521160357) (lf 9371657637358869921808) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862583869) (lf 8265006136212335362102) (lf 70922862583869) (lf 70922862583869)) (node (lf 1826975) (lf 1071934784022216718) (lf 1826975) (lf 1826975))) (node (node (lf 9731956871) (lf 3227973) (lf 8781713133058793504830) (lf 9731956871)) (node (lf 16040583335) (lf 7600770210677578252312) (lf 16040583335) (lf 16040583335)) (node (lf 57729259970569) (lf 950352989795991572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858267791) (lf 1062972119417978928) (lf 114912858267791) (lf 114912858267791)) (node (lf 7047094321) (lf 9002947946860493013028) (lf 7047094321) (lf 7047094321))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665770) (lf 819749693805723692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919)) (node (lf 2056427) (lf 8560226092389193351210) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90117) (lf 16846315707) (lf 8707908131370195288106) (lf 90117)) (node (lf 88255274414891845003001860) (lf 113262784528436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911211163) (lf 954857684640104492) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 7231889363602151653384) (lf 1827033) (lf 1827033))) (node (node (lf 79791760605869320014209030) (lf 3293461) (lf 8707800049377184710706) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 7527028265980833103888) (lf 128105521160329) (lf 128105521160329)) (node (lf 35738222010417) (lf 9371954895824997842998) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709958062288) (lf 8560226076996030562318) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10671480971) (lf 3375433) (lf 9003074065242245660740) (lf 10671480971)) (node (lf 1071953479747289230) (lf 756688303771942936) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912455614661) (lf 1004393987374891044) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 8707610890496253411364) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6715326495144419672198) (lf 3539327) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 918821190502875166) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092566125297862) (lf 116010422599730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 8781713118765142343716) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597575) (lf 115457138711701987074490430) (lf 7674674293757002055728) (lf 1597575)) (node (lf 15503532199) (lf 1144021520219095098) (lf 15503532199) (lf 15503532199)) (node (lf 1423172670715281452) (lf 7822284272944942678060) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 7674674271766769500168) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261243017) (lf 3260711) (lf 7674728341350577111096) (lf 110512261243017)) (node (lf 15772000427) (lf 864770297587728400) (lf 15772000427) (lf 15772000427)) (node (lf 140750441922736) (lf 8265042170506912530496) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990887) (lf 747678906030800916) (lf 1990887) (lf 1990887))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 864774695634239512) (lf 11879686289) (lf 11879686289)) (node (lf 8560262142083443769540) (lf 1062965521542905892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 7010555471708161441828) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850667668) (lf 927848735286345744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841239) (lf 7527136360068471586846) (lf 105015642841239) (lf 105015642841239)) (node (lf 5436448841) (lf 129756532932668) (lf 5436448841) (lf 5436448841)) (node (lf 2007269) (lf 882796790993616934) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1220741) (lf 17249067233) (lf 8707718983484380266544) (lf 1220741)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 57727112241161) (lf 57727112241161)) (node (lf 11732696719620923932702) (lf 864791188308672564) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709))) (node (node (lf 13624270987) (lf 3195187) (lf 936856480001851452) (lf 13624270987)) (node (lf 11879686315) (lf 7379562399781945344016) (lf 11879686315) (lf 11879686315)) (node (lf 117111478853765) (lf 8265096220299510841420) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 6789203541226405904404) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 7822320290746845429784) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100344827939109294114947140) (lf 950357389318963242) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 7010591500505180471332) (lf 8523735119) (lf 8523735119))) (node (node (lf 1261716) (lf 1144021517937393688) (lf 1261716) (lf 1261716)) (node (lf 31339772715033) (lf 774711498374479912) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085524113) (lf 1153051261945249900) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896681) (lf 8560081977201117233194) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 828760191998033970) (lf 10134610055)) (node (lf 128104447402149) (lf 9371630615761105649680) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325179) (lf 954875276826345524) (lf 17114325179) (lf 17114325179)) (node (lf 1126021966727823514) (lf 792711603769704462) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 1171471) (lf 3211583) (lf 1099008059235991612) (lf 1171471)) (node (lf 16040468647) (lf 8265096187314162008080) (lf 16040468647) (lf 16040468647)) (node (lf 13490512007) (lf 1044951121154342920) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 1062930883168141332) (lf 6912794663) (lf 6912794663))) (node (node (lf 14295441557) (lf 3506545) (lf 14295441557) (lf 14295441557)) (node (lf 64324987412517) (lf 7600815249972386922526) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523106831) (lf 1004403883784994864) (lf 44535523106831) (lf 44535523106831)) (node (lf 8657952849) (lf 8560145024297365651492) (lf 8657952849) (lf 8657952849))) (node (node (lf 6510092319) (lf 92363473453096) (lf 6510092319) (lf 6510092319)) (node (lf 12953526441) (lf 9371783751342576058408) (lf 12953526441) (lf 12953526441)) (node (lf 102762974726248130400632852) (lf 7231862342004387381256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153056760913526968) (lf 882798990016872490) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 155655) (lf 16846332141) (lf 9445795908718429044778) (lf 155655)) (node (lf 125355869667493) (lf 878304194132918326) (lf 125355869667493) (lf 125355869667493)) (node (lf 855786745484361882) (lf 7084369473998944649260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728711) (lf 6789194527430081380360) (lf 1728711) (lf 1728711))) (node (node (lf 110510650499207) (lf 3440927) (lf 9445831941913494585394) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 9371702673355143708688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 70922862567473) (lf 7822284280641524072506) (lf 70922862567473) (lf 70922862567473)) (node (lf 843877) (lf 6272631656766815633428) (lf 843877) (lf 843877))) (node (node (lf 113810124955783) (lf 3539273) (lf 9445804936808404729936) (lf 113810124955783)) (node (lf 1450033) (lf 8264898033328603856920) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 1004399484933111844) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 6789167521225479897124) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 878288798419763216) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 1144001175226843166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092016033906830) (lf 1153037515030003762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 765703200144965670) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 873778601320824964) (lf 140204578824383) (lf 9445561724836340236336) (lf 873778601320824964)) (node (lf 15503515783) (lf 918841539252813888) (lf 15503515783) (lf 15503515783)) (node (lf 35738356244535) (lf 7600959372857044434988) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 882780298319200264) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793297612932) (lf 3522857) (lf 9445669815625443835960) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1008885487811067920) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 6789167512429386874900) (lf 1990851) (lf 1990851))) (node (node (lf 9731956873) (lf 3359067) (lf 9731956873) (lf 9731956873)) (node (lf 106114751766697) (lf 954846689523826712) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769480) (lf 1153044111160246308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 8707655926492527198244) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 1008913528579162128) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 9371810767442782191646) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510223433) (lf 140746078969916) (lf 6510223433) (lf 6510223433)) (node (lf 8523800691) (lf 1071947978161750054) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221666949) (lf 2105569) (lf 8707746005082144538672) (lf 13221666949)) (node (lf 31338833158153) (lf 5829855753602429288464) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691405471) (lf 927843783054671924) (lf 106115691405471) (lf 106115691405471)) (node (lf 614427) (lf 8707908112678497615880) (lf 614427) (lf 614427))) (node (node (lf 11611021451) (lf 3408183) (lf 1098986069003108412) (lf 11611021451)) (node (lf 15906218155) (lf 8265006115321614434320) (lf 15906218155) (lf 15906218155)) (node (lf 8412670172896167502018) (lf 950349690455752712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 8707664924895688933396) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3211625) (lf 12013723795) (lf 12013723795)) (node (lf 133053390700723) (lf 8265060162915189489688) (lf 133053390700723) (lf 133053390700723)) (node (lf 12249124504285802504260) (lf 950363986388828202) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943823) (lf 8781478931584518651940) (lf 16040943823) (lf 16040943823))) (node (node (lf 105014032031887) (lf 878301993499017246) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953443865) (lf 7822194198753371848744) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008921229322158224) (lf 7231763262812585050120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577798329) (lf 9445525692740786323498) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 9002839868166017318962) (lf 13356032135)) (node (lf 101716168335497) (lf 6715326490739862650896) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551833759) (lf 1144027563506122804) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 801718803024461838) (lf 794719) (lf 794719))) (node (node (lf 9961593089371192508422) (lf 3375425) (lf 1153055653616320572) (lf 9961593089371192508422)) (node (lf 12819194023) (lf 6346391613663047041048) (lf 12819194023) (lf 12819194023)) (node (lf 1646665) (lf 950356287928270862) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8707718968091217477652) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080579607) (lf 3309941) (lf 2080579607) (lf 2080579607)) (node (lf 64325524332597) (lf 774706000816341022) (lf 64325524332597) (lf 64325524332597)) (node (lf 100949364644900102929465358) (lf 950367285326413872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 9445588739837034741796) (lf 7315726417) (lf 7315726417))) (node (node (lf 6510092305) (lf 1008913530189774888) (lf 6510092305) (lf 6510092305)) (node (lf 1531963) (lf 8265006128515753967656) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 9002749773083725561864) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153055660596461752) (lf 1071950177185005610) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 548883) (lf 17181917420) (lf 7010564485504485965872) (lf 548883)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 8264961094718503436332) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023647) (lf 7674638242969750470664) (lf 2023647) (lf 2023647))) (node (node (lf 84122371432581) (lf 3195173) (lf 1044936275599523896) (lf 84122371432581)) (node (lf 58827831877675) (lf 7084324422609508073488) (lf 58827831877675) (lf 58827831877675)) (node (lf 96718788228421268288241712) (lf 7822338323837052616762) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 738671706776043540) (lf 942183) (lf 942183))) (node (node (lf 1187857) (lf 3359055) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 7084324427007554584600) (lf 3288702993) (lf 3288702993)) (node (lf 114912455598217) (lf 116009483075620) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 7674611236765148987428) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462613) (lf 819734301515366416) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 8264961087021922041886) (lf 105015777091763) (lf 105015777091763)) (node (lf 5436465229) (lf 950373882933149752) (lf 5436465229) (lf 5436465229)) (node (lf 64329148440629) (lf 7674638259462424887334) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630585349) (lf 9445881518900173848766) (lf 1044931877553012784) (lf 4630585349)) (node (lf 31338833174565) (lf 1144021520621748288) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956087) (lf 7600977387255553949740) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 1071931485487333384) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885804043) (lf 3260715) (lf 9003074058645175894072) (lf 2885804043)) (node (lf 33538124898341) (lf 7822239221555506102288) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8781415872393642328084) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059465) (lf 3408225) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7084387477402337886232) (lf 1466419) (lf 1466419)) (node (lf 5167996939) (lf 1004403883113906214) (lf 5167996939) (lf 5167996939)) (node (lf 15906726093) (lf 6789203550022498926628) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 878296495538143256) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912858317001) (lf 1071979319612260414) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 8707718977986822127654) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 9002947953457562779696) (lf 2617319431)) (node (lf 57728186064937) (lf 6715299469142098378768) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117047) (lf 927847081589604404) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 738668408241160206) (lf 2056415) (lf 2056415))) (node (node (lf 11611021445) (lf 3522871) (lf 1071971067906097212) (lf 11611021445)) (node (lf 15906218149) (lf 7822320286348798918672) (lf 15906218149) (lf 15906218149)) (node (lf 8412670172895966150788) (lf 950356287525617672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7674674278363839266836) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286643) (lf 9371900836136794882072) (lf 33538930286643) (lf 33538930286643)) (node (lf 13758980293) (lf 1004417077522071594) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712696983758) (lf 882795691481989156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 999903581552459918) (lf 918841536971112478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11511056563710617518104) (lf 927833887449972776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1745107) (lf 7674512142180183867400) (lf 1745107) (lf 1745107)) (node (lf 16443580633) (lf 8707664936990316838954) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 936846584397135922) (lf 22541666230281)) (node (lf 97318121808009) (lf 7526983229984559317008) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356260921) (lf 8264979114614571089974) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 936826793187835918) (lf 1843423) (lf 1843423))) (node (node (lf 9731956875) (lf 3547567) (lf 9002947961154144174142) (lf 9731956875)) (node (lf 16040583339) (lf 7084261376612771282968) (lf 16040583339) (lf 16040583339)) (node (lf 44535120437257) (lf 1004417075643023374) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9003074038853966594068) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 7379472335485979164702) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967755) (lf 1044951123838697520) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315529777) (lf 8560226089090658467876) (lf 7315529777) (lf 7315529777))) (node (node (lf 352291) (lf 878307491996762156) (lf 352291) (lf 352291)) (node (lf 34638576115755) (lf 8265069178910537269288) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 6789149491433807593480) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 7674728333653995716650) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204357) (lf 70927023726655) (lf 9445534703238575964208) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 918841538850160698) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 33539064504365) (lf 9371783753541599313964) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023575) (lf 801715504489578504) (lf 2023575) (lf 2023575))) (node (node (lf 110512261111941) (lf 3326245) (lf 1153022668267028536) (lf 110512261111941)) (node (lf 10994736873683535806474) (lf 7822194185559232315408) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 141300197695665) (lf 9371954898024021098554) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 8781388850795878055956) (lf 1925349) (lf 1925349))) (node (node (lf 3288473615) (lf 3490127) (lf 3288473615) (lf 3288473615)) (node (lf 4362477585) (lf 7822194189957278826520) (lf 4362477585) (lf 4362477585)) (node (lf 128107668971721) (lf 950373881590972452) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 9445498667844487168036) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007061) (lf 864770297789153296) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 7600896314765679738910) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223439) (lf 116012436029500) (lf 6510223439) (lf 6510223439)) (node (lf 1675403389523623988) (lf 7674674288259443916838) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1122437) (lf 8658083905) (lf 1153018270220517424) (lf 1122437)) (node (lf 26940786663433) (lf 927853686511222860) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705567) (lf 8265069181109560524844) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777865) (lf 8560145008904202862600) (lf 1777865) (lf 1777865))) (node (node (lf 1400971) (lf 3178801) (lf 1044939574134423612) (lf 1400971)) (node (lf 59926672416805) (lf 7379535378184181071888) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 8265060189303468556360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 792714902304587796) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202705) (lf 3514795) (lf 14027202705) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 7822284261949826400280) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893197963) (lf 1044957720237375526) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 8781451909986754379812) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550660251) (lf 918841536568459288) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813353) (lf 8265069173412979130398) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709085573265) (lf 1099000918584492112) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 792726996932493354) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 9003056039848619868208) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 7526956208386795044880) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325111) (lf 918844280247222324) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 8707610878401625505806) (lf 1728667) (lf 1728667))) (node (node (lf 1417349) (lf 3391803) (lf 1071984262045827132) (lf 1417349)) (node (lf 11879669903) (lf 7822338300747308433424) (lf 11879669903) (lf 11879669903)) (node (lf 4899528711) (lf 936823494854443016) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 855765297222090772) (lf 7449944167) (lf 7449944167))) (node (node (lf 10182981059645284720644) (lf 3375473) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661834789) (lf 6715371534432717832222) (lf 33538661834789) (lf 33538661834789)) (node (lf 15906513101) (lf 1098994318964588586) (lf 15906513101) (lf 15906513101)) (node (lf 7449976881) (lf 1071946878650122276) (lf 7449976881) (lf 7449976881))) (node (node (lf 4362330137) (lf 1008893184392585246) (lf 4362330137) (lf 4362330137)) (node (lf 101717107875993) (lf 8264961092519480180776) (lf 101717107875993) (lf 101717107875993)) (node (lf 1744981) (lf 6567779555349635563528) (lf 1744981) (lf 1744981)) (node (lf 17248886969) (lf 8560118005998136262698) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 1098976173398392882) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 6346436645261274316816) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356228145) (lf 9371810780636921724982) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 1098956382189092878) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431687) (lf 3260741) (lf 9445804926912800079934) (lf 113809185431687)) (node (lf 16040386703) (lf 7822131139562495524888) (lf 16040386703) (lf 16040386703)) (node (lf 57729796874249) (lf 950357387842568212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 747687702123823140) (lf 7047028777) (lf 7047028777))) (node (node (lf 12282159251) (lf 3408255) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 131405666967695) (lf 1071972721602969648) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657707057) (lf 9445669804630327558180) (lf 8657707057) (lf 8657707057))) (node (node (lf 55528894308389) (lf 1144021519279570988) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550665754) (lf 837764092583641132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 8560036922513145774088) (lf 581655) (lf 581655)) (node (lf 2056379) (lf 8707800044979138199594) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155653) (lf 16846250171) (lf 9445777894319919530026) (lf 155653)) (node (lf 88255274414894044026257412) (lf 116561319460916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138001528610987) (lf 1008900880973856812) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 7674611221371986198536) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869320014209028) (lf 3375385) (lf 8781587025672157134898) (lf 79791760605869320014209028)) (node (lf 6789194545579406164104) (lf 7600815242275805528080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362575929) (lf 7379562422871689527354) (lf 4362575929) (lf 4362575929)) (node (lf 140752589668568) (lf 8707800029585975410702) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 113810124955787) (lf 3408201) (lf 8707908152260916215888) (lf 113810124955787)) (node (lf 1071961176731369614) (lf 6715371531134182948888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128106595147973) (lf 950352990869733412) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 8781397866791225835556) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253401) (lf 684626312694005776) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 927828389891833886) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191291231262545068174) (lf 122607492366386) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255348851) (lf 9003074047650059616292) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 8560118009296671146032) (lf 1204363)) (node (lf 127005875314855) (lf 900825483422728227) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423171021246464044) (lf 8265006130714777223212) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 5973385241) (lf 8560117987306438590472) (lf 5973385241) (lf 5973385241))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 8707746009480191049784) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 900799095143563280) (lf 12550758539) (lf 12550758539)) (node (lf 140750441873584) (lf 9371846814931498893376) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892547) (lf 8707610881700160389140) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460905) (lf 900803493190074392) (lf 12953460905) (lf 12953460905)) (node (lf 7969930299079227113608) (lf 1062972118612672548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 7231916400593078714404) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822186296669536392) (lf 954842291477438480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505322675) (lf 7600923336363444011038) (lf 135802505322675) (lf 135802505322675)) (node (lf 44535388905489) (lf 129757338239036) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007253) (lf 936839987327369254) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1351813) (lf 17249067201) (lf 9445588746434104508464) (lf 1351813)) (node (lf 31339370061861) (lf 1144027568137027662) (lf 31339370061861) (lf 31339370061861)) (node (lf 11732696719620923899934) (lf 927841584031383604) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1007699) (lf 8781587002582412951560) (lf 1007699) (lf 1007699))) (node (node (lf 11476885643) (lf 3227955) (lf 1044942872669356092) (lf 11476885643)) (node (lf 130304007577771) (lf 7527136352371890192400) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907571875973) (lf 9371900864724097204300) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 801722101559345172) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249052440094493458500) (lf 950360687853895722) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826438324303) (lf 7674674287159932289060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302559) (lf 878294296917508126) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 6715389554328785485864) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008921229322191048) (lf 1153052361456877678) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896633) (lf 8707655929791062081578) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7674674294856513683506) (lf 11208351879)) (node (lf 101716705222823) (lf 6198817656675055681552) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866527) (lf 1008918473160097844) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 8560081961807954444302) (lf 6510321749) (lf 6510321749))) (node (node (lf 43431850270731) (lf 3244351) (lf 1153051255569743932) (lf 43431850270731)) (node (lf 12819243151) (lf 9371900831738748370960) (lf 12819243151) (lf 12819243151)) (node (lf 15503843527) (lf 1044957718224109576) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1071938082557100052) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408773) (lf 3178869) (lf 14295408773) (lf 14295408773)) (node (lf 64324987412501) (lf 7822176178857304195102) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 116010288382000) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657952817) (lf 8707718976887310499876) (lf 8657952817) (lf 8657952817))) (node (node (lf 4362280977) (lf 878304193193394216) (lf 4362280977) (lf 4362280977)) (node (lf 12953526425) (lf 7379562412976084877352) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771141) (lf 7674584199774221926408) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153056760913395896) (lf 936842186350624810) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 548871) (lf 17248985325) (lf 9445804915917683802154) (lf 548871)) (node (lf 1026915284316102788) (lf 878307492667850806) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1126004372998078634) (lf 7379517379178834346028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023635) (lf 792708305234821128) (lf 2023635) (lf 2023635))) (node (node (lf 92919001325703) (lf 3490079) (lf 855785088431390776) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 774698304234946576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8657575997) (lf 8265006138411358617658) (lf 8657575997) (lf 8657575997)) (node (lf 876645) (lf 6493992585651732906004) (lf 876645) (lf 876645))) (node (node (lf 13892706439) (lf 3375437) (lf 8781713156148537688168) (lf 13892706439)) (node (lf 35737416605737) (lf 774702702281457688) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595147913) (lf 950357388916310052) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 765702100633337892) (lf 1925227) (lf 1925227))) (node (node (lf 3825410057) (lf 878296495001272336) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 6863008537417445982238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 1153044112099770418) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 8560054953404329705510) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 855780690384879664) (lf 1089541)) (node (lf 1035927981128999046) (lf 927848738507571264) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356244511) (lf 7822320301741961707564) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 936823494652952584) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454317793767399558) (lf 3162411) (lf 8707908139066776682552) (lf 7379454317793767399558)) (node (lf 26941055131685) (lf 1143993478645448720) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 9371864829330008408128) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 765693304540315668) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11879456911) (lf 3391835) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766673) (lf 1008889885857579032) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443753096) (lf 950352991003951142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693645) (lf 8781442902787499622436) (lf 7315693645) (lf 7315693645))) (node (node (lf 3959676955) (lf 1143993478645571600) (lf 3959676955) (lf 3959676955)) (node (lf 7010591510958326464662) (lf 7527172388865490616350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750363153) (lf 140751649374268) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 1098969576328626214) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 2105537) (lf 8560226095687728234544) (lf 13221798021)) (node (lf 57728185999397) (lf 6198790635077291409424) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117051) (lf 1008908577555300404) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007643) (lf 9445777875628221857800) (lf 1007643) (lf 1007643))) (node (node (lf 1417355) (lf 3424567) (lf 1153029265336860732) (lf 1417355)) (node (lf 11879686309) (lf 9371810759746200797200) (lf 11879686309) (lf 11879686309)) (node (lf 7822338331541218279556) (lf 1004392885984198664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9002812830075578630164) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013756563) (lf 3260777) (lf 12013756563) (lf 12013756563)) (node (lf 133053122240658) (lf 7822347312344609701912) (lf 133053122240658) (lf 133053122240658)) (node (lf 130306155323595) (lf 1004407181917274154) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 9002839860469435924516) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014031999119) (lf 878304192522305566) (lf 105014031999119) (lf 105014031999119)) (node (lf 94298575369917379513745432) (lf 8264916056523206393896) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1008921229187940496) (lf 7674485120582419595272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248985321) (lf 6789203553321033809962) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 9445561725935851864114) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 6862900443329807499280) (lf 128105521160359) (lf 128105521160359)) (node (lf 17114325151) (lf 1008922871206674484) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 7674647253467540111374) (lf 778319) (lf 778319))) (node (node (lf 9961593097067841052682) (lf 3473729) (lf 7674728344649111994430) (lf 9961593097067841052682)) (node (lf 11476983951) (lf 711652307498156056) (lf 11476983951) (lf 11476983951)) (node (lf 57729259987013) (lf 1004399483456716814) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 9445588731040941719572) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691192343) (lf 3252619) (lf 3691192343) (lf 3691192343)) (node (lf 31339638464533) (lf 6715389548831227346974) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 1004410480854859824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726385) (lf 7674728330355460833316) (lf 7315726385) (lf 7315726385))) (node (node (lf 1297071879068254224) (lf 1144021519011135528) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 34638710399027) (lf 9371810772940340330536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1098997070630109332) (lf 9445471630853560107016) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 1098971775351881770) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16779215084) (lf 7674647272159237783600) (lf 77978150488493595035746308)) (node (lf 10846928731713944436742) (lf 1144021519950659638) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9224227823600260169882) (lf 9371765739143089799212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826967) (lf 8560081958509419560968) (lf 1826967) (lf 1826967))) (node (node (lf 92918464454789) (lf 3227941) (lf 1062950674377441336) (lf 92918464454789)) (node (lf 58827831861259) (lf 7379472327789397770256) (lf 58827831861259) (lf 58827831861259)) (node (lf 106115691389105) (lf 8265060181606887161914) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 7010501419716539875348) (lf 942187) (lf 942187))) (node (node (lf 1140973577) (lf 3408207) (lf 1140973577) (lf 1140973577)) (node (lf 35737416572945) (lf 7379472332187444281368) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107668906181) (lf 122606552842276) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 8560054952304818077732) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094462601) (lf 878301992559493136) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 9371765731446508404766) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535523155985) (lf 1153044112502423608) (lf 44535523155985) (lf 44535523155985)) (node (lf 64328208916533) (lf 8560081975002093977638) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 1062946276330930224) (lf 2483200005)) (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956063) (lf 8265060173910305767468) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 1098953083654209544) (lf 15101272265) (lf 15101272265))) (node (node (lf 5033287691) (lf 3309867) (lf 9445831945212029468728) (lf 5033287691)) (node (lf 59926403964965) (lf 8264961079325340647440) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 9002776801278559600660) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559503) (lf 3440993) (lf 114910844559503) (lf 114910844559503)) (node (lf 32439284441139) (lf 8264979098121896673304) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 116009617293350) (lf 13893214411) (lf 13893214411)) (node (lf 15906726061) (lf 801730897652367396) (lf 15906726061) (lf 15906726061))) (node (node (lf 1532059) (lf 878301993096364056) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651826838) (lf 9371846796239801221150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573325) (lf 1004417079266902084) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023607) (lf 8560226090190170095654) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 9445669811227397324848) (lf 2617368583)) (node (lf 57727649128457) (lf 6862873421732043227152) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575583) (lf 954868679756480564) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 7674584203072756809742) (lf 1826971) (lf 1826971))) (node (node (lf 1417361) (lf 3178809) (lf 1098992666072973372) (lf 1417361)) (node (lf 1062946280693907620) (lf 8265042144118633463824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1630279) (lf 1004399483054063624) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8707691946493453205524) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 9371954879332323426328) (lf 31339638579237) (lf 31339638579237)) (node (lf 15906480331) (lf 1044951123436044330) (lf 15906480331) (lf 15906480331)) (node (lf 7449976937) (lf 936838887815741476) (lf 7449976937) (lf 7449976937))) (node (node (lf 999903581552427150) (lf 927848736225869854) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115288719529) (lf 1008898681950601256) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (node (lf 16443580601) (lf 9002812842170206535722) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 40133852274697) (lf 3162383) (lf 1044932977064640562) (lf 40133852274697)) (node (lf 128104984289445) (lf 7822131135164449013776) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356260913) (lf 9371783759039157452854) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 1044913185855340558) (lf 1827023) (lf 1827023))) (node (node (lf 113809185431691) (lf 3178821) (lf 9445669818923978719294) (lf 113809185431691)) (node (lf 16040419471) (lf 7379409281792660979736) (lf 16040419471) (lf 16040419471)) (node (lf 57730333745221) (lf 950349691261059092) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299813) (lf 7527046288075924013086) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300559) (lf 1044957720908464176) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657903697) (lf 8707800041680603316260) (lf 8657903697) (lf 8657903697))) (node (node (lf 417827) (lf 927848737165393964) (lf 417827) (lf 417827)) (node (lf 67624193450027) (lf 9371873823335123632168) (lf 67624193450027) (lf 67624193450027)) (node (lf 729111) (lf 747672308961034248) (lf 729111) (lf 729111)) (node (lf 2089211) (lf 8560172049193664806954) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747998) (lf 828759092486406192) (lf 1597573)) (node (lf 10847144912192639614982) (lf 927848738104918074) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738221977645) (lf 7379562415175108132908) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076798002143725928598) (lf 7674647250169005228040) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001391241) (lf 3162407) (lf 7674701319752812838968) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 8264916043329066860560) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 106115624272048) (lf 7527172407557188288576) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885))) (node (node (lf 5435957263) (lf 3375445) (lf 5435957263) (lf 5435957263)) (node (lf 11215908654132547092496) (lf 8264916047727113371672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311039013001) (lf 1004417077119418404) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 6567833613938326896676) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007049) (lf 878307490117713936) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505339063) (lf 8264979101420431556638) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412305) (lf 122609505796156) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007283) (lf 8560118003799113007142) (lf 2007283) (lf 2007283)))) (node (node (node (lf 10000343173) (lf 70927023611969) (lf 7231979457584931782704) (lf 10000343173)) (node (lf 57727649128487) (lf 954875284275494988) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216672799) (lf 9371873825534146887724) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564270233) (lf 7674728314962298044424) (lf 14564270233) (lf 14564270233))) (node (node (lf 1663115) (lf 3211569) (lf 1062953972912341052) (lf 1663115)) (node (lf 59927477755949) (lf 7822257235954015617040) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 7674638249566820237332) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3539297) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031319406406334308386) (lf 8265006119719660945432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 1153044111294464038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 9002812838871671652388) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 9371873817837565493278) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709085556937) (lf 1153037517043269712) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 7010555475006696325162) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 8781713125362212110384) (lf 10134560903)) (node (lf 97318121824421) (lf 7600743184681767469072) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 927851479636181044) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 6494019603950962294798) (lf 2056395) (lf 2056395))) (node (node (lf 1679493) (lf 3178813) (lf 1099005860212703292) (lf 1679493)) (node (lf 16040468651) (lf 8265060158517142978576) (lf 16040468651) (lf 16040468651)) (node (lf 98531217785703672605851654) (lf 950373879711924232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 882786895388966932) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 3408241) (lf 10268876947) (lf 10268876947)) (node (lf 33538661834773) (lf 6862945487022662680606) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906480325) (lf 1153037514493132842) (lf 15906480325) (lf 15906480325)) (node (lf 8657952873) (lf 1098968476816998436) (lf 8657952873) (lf 8657952873))) (node (node (lf 6509813785) (lf 1008913529518686238) (lf 6509813785) (lf 6509813785)) (node (lf 12416639145) (lf 9371765736944066543656) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 6789140484234552836104) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248755897) (lf 8707691958588081111082) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 1153019369732145202) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 6715371526736136437776) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362592313) (lf 8265042165009354391606) (lf 4362592313) (lf 4362592313)) (node (lf 8657838161) (lf 1152999578522845198) (lf 8657838161) (lf 8657838161))) (node (node (lf 10671497359) (lf 3293509) (lf 8707800059272789360708) (lf 10671497359)) (node (lf 16040583311) (lf 8264852997332330070040) (lf 16040583311) (lf 16040583311)) (node (lf 99135754527527676485877828) (lf 1004403881905946644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 7010510435711887654948) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930803) (lf 9371720695450234617886) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405532717255) (lf 1071979318672736304) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380159482921353264) (lf 8707908128071660404772) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 88253503491431971867082756) (lf 107214597963828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124557991190806554) (lf 864785690750517292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 974871) (lf 9445480638052814864392) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 8781587021274110623786) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 548869) (lf 17249034485) (lf 8781713122063677227050) (lf 548869)) (node (lf 95119098552453) (lf 123158389325876) (lf 95119098552453) (lf 95119098552453)) (node (lf 102816351084699) (lf 1144008871808237612) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 8560054936911655288840) (lf 2023641) (lf 2023641))) (node (node (lf 84122371432583) (lf 3408153) (lf 9445669812326908952626) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 7822176171160722800656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 70922862567481) (lf 7527136375461634375738) (lf 70922862567481) (lf 70922862567481)) (node (lf 140752589668560) (lf 8781587005880947834894) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13892706443) (lf 3424585) (lf 8781695128555888640080) (lf 13892706443)) (node (lf 1071961176731336846) (lf 7084306412609045069848) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 110514274869385) (lf 1004396186398179364) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241449) (lf 9445480653445977653284) (lf 15638241449) (lf 15638241449))) (node (node (lf 1677893641) (lf 878285499884830736) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 954849988058710046) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297806) (lf 1004407182454145074) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 9445795905419894161444) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597579) (lf 141304358953151) (lf 8707691961886615994416) (lf 1597579)) (node (lf 12282290311) (lf 900825483422752832) (lf 12282290311) (lf 12282290311)) (node (lf 1423172670715232300) (lf 9371810775139363586092) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 6510288969) (lf 9445561702846107680776) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 8560226100085774745656) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 927820693310439440) (lf 15772115115) (lf 15772115115)) (node (lf 565315) (lf 7600977398250670227520) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 6494019607249497178132) (lf 1990891) (lf 1990891))) (node (node (lf 5436219409) (lf 3473751) (lf 5436219409) (lf 5436219409)) (node (lf 11879653521) (lf 918817891967991832) (lf 11879653521) (lf 11879653521)) (node (lf 8560226109437932765320) (lf 1099000915631702052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 7674638258362913259556) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878684850667656) (lf 954870333050617872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100617327796375) (lf 7822284265248361283614) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223437) (lf 130856849883196) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 1044926379994873894) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1613957) (lf 17249067233) (lf 7674728336952530599984) (lf 1613957)) (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405495) (lf 1008906378532012084) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 9002947931467330224136) (lf 679963) (lf 679963))) (node (node (lf 13624500363) (lf 3277107) (lf 1062957271447273532) (lf 13624500363)) (node (lf 11611234469) (lf 7600923328666862616592) (lf 11611234469) (lf 11611234469)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 7010564470111323176980) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403094675) (lf 3342691) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 9371846792941266337816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249124497688531386436) (lf 116009885728810) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503584176538450182222) (lf 8560118002699601379364) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 4228112399) (lf 878296495940796446) (lf 4228112399) (lf 4228112399)) (node (lf 35737953542169) (lf 6862963506918730334248) (lf 35737953542169) (lf 35737953542169)) (node (lf 941365585509941392) (lf 6272532570977943535624) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249001705) (lf 8781442906086034505770) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 8707691962986127622194) (lf 13355835527)) (node (lf 97318121824393) (lf 6346391609265000529936) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819292319) (lf 954876376337989684) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 8707655914397899292686) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3277119) (lf 1099009158747635772) (lf 43432789811215)) (node (lf 16040583345) (lf 9371954874934276915216) (lf 16040583345) (lf 16040583345)) (node (lf 13893165191) (lf 950349690858405902) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1098959680723976212) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 3195253) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286629) (lf 8264898036627138740254) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929465414) (lf 122607358148656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449747505) (lf 8781505953182282924068) (lf 7449747505) (lf 7449747505))) (node (node (lf 6509764625) (lf 878307491728326696) (lf 6509764625) (lf 6509764625)) (node (lf 12416524441) (lf 7527136365566029725736) (lf 12416524441) (lf 12416524441)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019664322756792) (lf 1044928579018129450) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 155659) (lf 140754267570412) (lf 6789203556619568693296) (lf 155659)) (node (lf 125355601207428) (lf 927848737836482614) (lf 125355601207428) (lf 125355601207428)) (node (lf 1126004372998078618) (lf 7527091331768779194412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728663) (lf 7010555456314998652936) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370119) (lf 3277089) (lf 882806686598266936) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 6715389541134645952528) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362543153) (lf 9371810782835944980538) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 6567779561946705330196) (lf 942181) (lf 942181))) (node (node (lf 13892837519) (lf 3391821) (lf 13892837519) (lf 13892837519)) (node (lf 3288703017) (lf 6715389545532692463640) (lf 3288703017) (lf 3288703017)) (node (lf 119311039013061) (lf 1004400584444756004) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 7010528450110397169700) (lf 7449976939) (lf 7449976939))) (node (node (lf 84628054252196339615170568) (lf 79169333919760) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523156041) (lf 122607895019576) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 792724797909237798) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 9445881521099733975230) (lf 882802288551755824) (lf 1409359877)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 69823350956091) (lf 8265042159511796252716) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 1044909887320457224) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793767399556) (lf 3195179) (lf 9445777902016500924472) (lf 7379454317793767399556)) (node (lf 33538393350187) (lf 6863008529720864587792) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 7674611227969055965204) (lf 1876069) (lf 1876069))) (node (node (lf 14026940559) (lf 3318163) (lf 14026940559) (lf 14026940559)) (node (lf 106114751733905) (lf 7084369463003828371480) (lf 106114751733905) (lf 106114751733905)) (node (lf 1663051) (lf 950356289538883622) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 9002803831672416895012) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302683) (lf 1144021517400522768) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 7600959365160463040542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5436416017) (lf 140746079068220) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 1153012772662378534) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1105927) (lf 17248821441) (lf 8707800048277673082928) (lf 1105927)) (node (lf 57727112224777) (lf 6346364587667236257808) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 900825483422728244) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 666610814203101198) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1679499) (lf 3473719) (lf 1044949469739221052) (lf 1679499)) (node (lf 130304007577765) (lf 7527172381168909221904) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 1004393985495842824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9445534687845413175316) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053390676114) (lf 8265069170114444247064) (lf 133053390676114) (lf 133053390676114)) (node (lf 14027432139) (lf 950367284923760682) (lf 14027432139) (lf 14027432139)) (node (lf 16040911055) (lf 9445561718239270469668) (lf 16040911055) (lf 16040911055))) (node (node (lf 999886538786652302) (lf 864777994370547742) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11511056563710617616424) (lf 9371720700947792756776) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 696403) (lf 9445372551661757775880) (lf 696403) (lf 696403)) (node (lf 17248985305) (lf 801734196187250730) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1122313) (lf 3227913) (lf 855781789896507442) (lf 1122313)) (node (lf 128104447402121) (lf 7084261372214724771856) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588751548574) (lf 1144037459110920244) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 828740400788733966) (lf 1040479) (lf 1040479))) (node (node (lf 9961593097067841052678) (lf 3506497) (lf 8707746012778725933118) (lf 9961593097067841052678)) (node (lf 16040419495) (lf 6715326495137909162008) (lf 16040419495) (lf 16040419495)) (node (lf 40136939708425) (lf 116008006680590) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9002947938064399990804) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691241495) (lf 3449251) (lf 3691241495) (lf 3691241495)) (node (lf 64325255864357) (lf 6862963501421172195358) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 950373882396278832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8657936465) (lf 8560172045895129923620) (lf 8657936465) (lf 8657936465))) (node (node (lf 303139) (lf 107213926858796) (lf 303139) (lf 303139)) (node (lf 34638710399019) (lf 8265042157312772997160) (lf 34638710399019) (lf 34638710399019)) (node (lf 1098995421161226388) (lf 6272640657369000624136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833459) (lf 1153014971685634090) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1106053) (lf 17181868268) (lf 8781451916583824146480) (lf 1106053)) (node (lf 10847144912192706764834) (lf 878307492936286266) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738222026805) (lf 7084387488397454164012) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023623) (lf 8707655911099364409352) (lf 2023623) (lf 2023623))) (node (node (lf 92919001325701) (lf 3260709) (lf 1071957873766400056) (lf 92919001325701)) (node (lf 10994520700901422022666) (lf 7527046280379342618640) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 141300197744825) (lf 8265069188806141919290) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 7674584206371291693076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3440975) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477609) (lf 7527046284777389129752) (lf 4362477609) (lf 4362477609)) (node (lf 119310502109321) (lf 950363985986175012) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 8707628904894762926116) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 837748700024881168) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 7084387480700872769566) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 122608297689148) (lf 53331750412361) (lf 53331750412361)) (node (lf 1675403390463279156) (lf 9445525690541763067942) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630683653) (lf 2105473) (lf 1071953475719888944) (lf 4630683653)) (node (lf 57727112241189) (lf 927851487487967304) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 9371864818334892130348) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843417) (lf 1152996279987961864) (lf 1843417) (lf 1843417))) (node (node (lf 1171595) (lf 3326251) (lf 882809985133166652) (lf 1171595)) (node (lf 59927477723179) (lf 9371765723749927010320) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 6567833605142233874452) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 3473761) (lf 11879456905) (lf 11879456905)) (node (lf 63225610018867) (lf 7379562404179991855128) (lf 63225610018867) (lf 63225610018867)) (node (lf 15772262603) (lf 122606687060006) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 7010564478907416199204) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671579283) (lf 878304192119652376) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 7822338308443889827870) (lf 1515577) (lf 1515577)) (node (lf 123709085573321) (lf 1099000917779185732) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 9445777892120896274470) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 8707908134668730171440) (lf 4764852231)) (node (lf 57728185999369) (lf 7084234350616960499728) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114341567) (lf 1008911876090232884) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 8707601871202370748430) (lf 1728715) (lf 1728715))) (node (node (lf 1679505) (lf 3211577) (lf 1153035862406725692) (lf 1679505)) (node (lf 11879669927) (lf 9371846788543219826704) (lf 11879669927) (lf 11879669927)) (node (lf 5302198343) (lf 116007604027400) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 9002839851673342902292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10182836929063844724740) (lf 3162479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 6346436652957855711262) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 1062965521945559082) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657952877) (lf 1044925280483246116) (lf 8657952877) (lf 8657952877))) (node (node (lf 8191210140077751713934) (lf 954870333990141982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 1144006672784982056) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990867) (lf 6272631650169745866760) (lf 1990867) (lf 1990867)) (node (lf 16443449529) (lf 828755793951522858) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 40134926016521) (lf 3211535) (lf 1062947375842558002) (lf 40134926016521)) (node (lf 101716168319113) (lf 8264852992934283558928) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362592317) (lf 7379562420672666271798) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 1062927584633257998) (lf 2089183) (lf 2089183))) (node (node (lf 87420906365063) (lf 3195205) (lf 9445777905315035807806) (lf 87420906365063)) (node (lf 12819161231) (lf 7526983234382605828120) (lf 12819161231) (lf 12819161231)) (node (lf 48933166948361) (lf 1004392886789505044) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282175639) (lf 3359103) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299797) (lf 7600833264370896437278) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967751) (lf 1062965522348212272) (lf 131405666967751) (lf 131405666967751)) (node (lf 8657903665) (lf 8781587017975575740452) (lf 8657903665) (lf 8657903665))) (node (node (lf 1351717) (lf 954870334929666092) (lf 1351717) (lf 1351717)) (node (lf 94902964506261946789871642) (lf 9371954888128416448552) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778263) (lf 7010510420318724866056) (lf 778263) (lf 778263)) (node (lf 2056435) (lf 8707746001783609655338) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 7010591507102250238000) (lf 1138823)) (node (lf 12282306727) (lf 954870335869190202) (lf 12282306727) (lf 12282306727)) (node (lf 11658630518499585720364) (lf 7527136367765052981292) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777753) (lf 9002812823478508863496) (lf 1777753) (lf 1777753))) (node (node (lf 110511187435657) (lf 3211559) (lf 9002866893062316474424) (lf 110511187435657)) (node (lf 12550774955) (lf 9371720687753653223440) (lf 12550774955) (lf 12550774955)) (node (lf 1153027620231119024) (lf 7600959383852160712768) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 9445471637450629873684) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398543) (lf 3391829) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879686313) (lf 9371720692151699734552) (lf 11879686313) (lf 11879686313)) (node (lf 128107132035209) (lf 1044951123033391140) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 6789194542823244169252) (lf 16846282987) (lf 16846282987))) (node (node (lf 828746454143238280) (lf 918841536031588368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 9371783745845017919518) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465169) (lf 127557509644348) (lf 5436465169) (lf 5436465169)) (node (lf 16443662549) (lf 8707691956389057855526) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 8657838145) (lf 7674701315354766327856) (lf 11074084997)) (node (lf 31338833174537) (lf 1008918479804039244) (lf 31338833174537) (lf 31338833174537)) (node (lf 11732417495893935570974) (lf 8265096202707324796972) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1777817) (lf 8707745983091911983112) (lf 1777817) (lf 1777817))) (node (node (lf 10403045515) (lf 3244337) (lf 1098982770468175932) (lf 10403045515)) (node (lf 59927477723173) (lf 8264979093723850162192) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713432342661) (lf 9371954905720602493000) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 8707655917696434176020) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489248256136) (lf 3162467) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92487031301390908245950482) (lf 9371810764144247308312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 950356289807319082) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9445534696641506197540) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 954870333587488792) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558569) (lf 8265096195010743402526) (lf 35737953558569) (lf 35737953558569)) (node (lf 114912724066449) (lf 1153044114113036368) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 7231916403891613597738) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 9003074054247129382960) (lf 11208302727)) (node (lf 101716168335525) (lf 7822104113566684741648) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866551) (lf 1008916274136809524) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 765690006005432334) (lf 1663131) (lf 1663131))) (node (node (lf 1679533) (lf 3244349) (lf 1153049056546455612) (lf 1679533)) (node (lf 12819243175) (lf 7822347307946563190800) (lf 12819243175) (lf 12819243175)) (node (lf 13893181639) (lf 936823495659749384) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 936830091722719252) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295408787) (lf 3457393) (lf 14295408787) (lf 14295408787)) (node (lf 64325524299827) (lf 7084306415907579953182) (lf 64325524299827) (lf 64325524299827)) (node (lf 1062963875027697860) (lf 1153044111562899498) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449944145) (lf 1153011673150750756) (lf 7449944145) (lf 7449944145))) (node (node (lf 4362330129) (lf 1144021518340046878) (lf 4362330129) (lf 4362330129)) (node (lf 12416639129) (lf 7084387486198430908456) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 738665109706276872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15638143161) (lf 9002839863767970807850) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 79791760605864921497911300) (lf 3522833) (lf 7674701316454277955634) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 7084306408210998558736) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862583865) (lf 7822338321638029361206) (lf 70922862583865) (lf 70922862583865)) (node (lf 106390194929471084095537232) (lf 8707718964792682594318) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 113810124972175) (lf 3342661) (lf 9445669822222513602628) (lf 113810124972175)) (node (lf 855780697633505422) (lf 9371657641756916432920) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 99135754527527676485877768) (lf 116008409333780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 7674593222366639472676) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282224791) (lf 3473791) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 864777994169122846) (lf 31339772796967) (lf 31339772796967)) (node (lf 113813078204559) (lf 1153037514895786032) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380159482652917808) (lf 8781695104366632828964) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88255274414894044227608610) (lf 107214866432052) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015911276715) (lf 918828887084269612) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038938879508502) (lf 6494019600652427411464) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816747) (lf 9002947950159027896362) (lf 17114816747) (lf 17114816747)))))))
set_option maxRecDepth 524288 in
private def p38491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46028c6c1f11bf2469412f8e23233e374c02482110da646328d2c1f31c0a4626163893e801b00348c49191855624fa8c4c00d0706384c8c486cf0416083c16480491c5a38146e983771c8e464466f5189801a0cdc72183831c261b248d2517f809a1b54107448b8da60cde022820e801b122c70e91ad23720b1c8dc91b504f2390412f8df90dba122c70e822f1c0a45fc66f8337115e216444f8219001a462472186b1236d46268dc8e0519be22b442a848b1c3a46d41c18e131c5a0d7c8c48e46a37301142458e1d04221b4c723835f1c59217642e88a0a36f46a438888b7128f1a5c4328946a36b0aac8ce51719c820e0c8b88e12a3670d5c1ac8dd322de391a8d6d1ab1c45223e4ac888ea3570d4c716516f8092219e369821089170e0c70988671ba6012424582110d921b3c8b78e40a3531c4414c448b90ce374c0a48049045e46a470291ab0916388c12f827922fe37e4720837b19be1b7488888af11621aac3c187891006216442e8e47113e250c359821922ce00340278dcd0d2e00ac38981bf1c8a0bf4208518da31a391a245d1a91c0a0aac66f88ad10aa23748d68e2d06d6122c72351b18e3246be38d866289170e0c2458e12a35b38b472183831c260dac723876d0ee239043e68e4899bf0aac66f51aba352219c6e9814923020d24723837b22fe4634711517f9c0a0aac117917ea353219c6e9814905920a7c8c0834f234f1e3440a51a58eda39028d1c89d12e222ea8d0c4b10cc5219e4338e05058e467e27686d31c8e0ddc7164c039c8601148c7486790ce0dec601919b1c8e0dc4711919d84f239041c18e1322e213b28cdc6d30f12084400d834c98070e0c7098c031c4609e48cbce4105a645ba8c8c8ad10aa462646e848b901a108c2458e4890cf08bc43382ab1806388c8bfc25f04f237e472086dd042e227c42c88af19bf0a6466dc71105a6390a601c3691c59219e60188671c45300e11783831c26097c13c8df91c821b7410b889f10b222bc02282110d9e390c38882b105310e0e166917f1c4646246e9838310cf0dc44334965913e255e4b988ae87070e0c4a6c25d059a24fe0228208922f050c19d4883836a103a433ce4710bf1b4c2764747883e0a5c8c988dc87070e0c72384f58da60b34276c04504210e0e6fc82cd11060e0c720838584ea46521c1c2cd22fe388c12086dd0d6646246e9894d0dfa13ac8c8879b12ca215444e82cd22fe388c35991891ba6090436e894d0dfa13ac8c8879b12d2217c47d838507060e043c88cdf19b633748cb87851c7a129c01b84f509da12ec2ff892510ce245c4be85ef0e8e300c3978e428f0b12b402686d5099d1d1e4ab893f0dba1acc0f88cdf0d9e1cf438687170e3a1a5c7228e050f0a1d748b3881f0e8e14c42b45197a312374c29f91971c7a129c01b84baa32f462466e84ad009a1b5426886310bd946462ed85dd1c7a259e256804d0daa13424a6c2cd0d6646246e9894b10b2259c3cd85dd232d235e38e82a8910737e48c48dd3059a45fc441822f04ea390435986dd11ae176c2ee8e3d095a013436a84d109d61bf44a6885f11b2464246bc8d71bf1465e71e914f809a453a46bd189110609d472082cd22fe1acc117919111ae21644b3879aa32346447114883a312374c166917f1c4645f471e86bd0bba465c720919b0f35218e4318882a337090436e81f112ca466642a889d042d465e16691958d92082a8c9c9711159464688c83d0a3130b3402491891c86463e3678210a317227c4b988c2a3130124166917f1c4608443698e47231238148c5918d86d638b28c5c72b2316213440b518b9c5a121415b8bfca3130b3402482110d92390416e87551c89461e30483b4a30b18bc2f6518392da23e28c0c789069d45fe0228271041145f602686d50419100e2018662a2f725b444a51798e4e031c15451778da61e241a7801b042145d60a4834ea2e721744a18696a2e31b3c8b7c76d1c8545b61a4834b00361a74108516b8c5a1a0a8b3c1f300aa0862444c9791111222e2ff888b12de249287acde51c5a0dcc6e94487890e16bc2d19166890f121c8b3859315a1121e2d4859f197111e6243909d212211e48554487890e435c23990f4890f11fc24390b8a2d306c40da834ea2cf2b642cc8acea2cb014c36e82189213258448451638ce618d42e18682a2c303dc8ae515f847a08c46f3515d835e073a89cc6752271456e0f881ef03e63bd28acc5150a0a18728abd14d0ea5455640288030d59454e89981d70a5b06e401545278a5a18142935151895a179c36884d2a29f1b54108514d8e421c7c331514b8a72198c38f858aa29318f40d25147836206cc01551458c7a069a8a1c933228325d448f491b8a621512434c53b0b1517de326864b0bfa17ec2fb881f0e8626042b38869123544fe33a84df0a6a16cc2c2513d8ff644ee14f8410a273137c2c451378ff6205289ac3df081b18fc0d341a9911a24ec4c0419f835218240cf440b881a1984205513382f206dc0eb51318d421a64897c0d7225b035439e512b8e661cdc35651298e6a1ce4356512783760742892c3b908560cd41c7512382da05540c75121814614a288fc4a70b56169c25b511d8ebe1d6486c511b835e074288ccdd30312388a88bce451c861d6c7095115817202f4331511383e60fbc14c511182920d32887c1ef0401) (ReplayFast.packedGroup 6 0xa6c66f871307de471c7224bfb9c262fec4b888911c5a23560068de503de0ae46018e470f1223548e68e430d7607fc10090f5005a00e488881491c7a179c89a8166a39b1e2446a800d1bca07bc66e8ce10d96470c0fe820121ea1b0435b91111c7a39041cc84ad0096179c8ac84d0a3871b2c0068de5005a00e401a8e3d1ba612b42f391cc980707bc35f837503fd2fee6fc8e13180622b444e800d1bca07bc1bd8bfb042a1a4436f800900aa39146e691bb05360bd470251bb801a47746f24c039bf2384c0068de518060d241a687891c8e47740068de50d7e0fac0f791bb1c0a0ffc71c8e2d08ea0dd48df81fea37722b444e8299052e1a440048218980722b4709800d1bca07bc012801b005205040a681491ba600d460191c306961a7435387830f1a1e2472386bf06f2080c44a889712da25644a9888112d2478c0068de506f21afc8f28e4323761cc28f2c00d1bca0de401a8cdd19c205642ed85dd1c7a154426951e3801a379415582ad055238128e1c00d1bca470c8eec2b91c59470e1f5800d1bca374c01a81ef053238141ff8e391c5a43d423a91bf03f9300e0068de50292374c01a88ad113a37e470981ef0d1a1a4410c800900aa373460183eb19be38141ff8e391c5a43d415c8475040646fe44a919792da45c646f841e99bf07bc1568296980705246e980251c260d2c3c48e47001a37941bc8c0299b71f7c30e4c03801a379401a81ef0d1a080c44a896d11be1c346018e050e260ab4722829705fa47f471c4c0385e20aa471c82ab1c5a11d42134bfb801a37940f7837b072a37e4118821691ab0e5c0a5834c90b318bc30e48558d8a1c2a3f5c06b04591f8e0259150870700346f28e2d21ea0d6c1ba8e1d1c8e0e54007c789222100361c18e1322e2003c0068263232d0f563c4834a801b46fc70288d500190a563f186070fd500360068e2c837f06fc0de802a801b0e0c7099171001e097c7118483237e38148ee800d17fa0a5470e83f117f6112420542958706384c8b8800f04be388c24191bf1c0a07cc8ee800d052a38e41f791c305310a568ee800d23e1003e1c18e131c5a12248b88383052a09e47208e130eda390c1699171052a09e4720822f23ba46fc7028df90dba21648fd885511ba003c0068bfd07aa47948b64859a37e38143888e430d9e13b48df8cdb1c09003e70e8df922e208bc8df8e0503e60e0c14a82791c821b7400788af10b2227c10b83871c72459c6e68e1305fa478a007cdf922e20a5413c8e410dba46fc70291dd045e00344aa800e91ab1c44601400f83e60a6414b86950012003c10c918b06810a5646a8e23237e37e470281f322e208bc14a8e390702085c44f8859115e47d466f91fd87de38b28f8d1f117f90a5614a91f4a3f707cc44e88ad043247e6004829aa3e3113c224916c852b0a541c182d3222d0a568df8e0503e647c466f91f9052a47ea8fcd1bf1c0a07cc8f891dd19b60a6a8f8d17111aa46fc6fc8e05045e22bc42c889f22ce47c246ac3831c4637e470986910dbe391446a83811c7247ec4568855117647e42418e2ca3f746fc70281f323ba0a6c05991f0a3f3388c6fc88d5070238e48b886df1c8a0e0c8ee822f1c260c7417e91d291ab45c48fa8df90dbe39148df8e0503e608bc46a8009016608546e6889f10b238b44578cdf07de0bf471c48d5a2e237e436f8e450d22388c8df83831c0a07cc8ee822f001a384c14d88ad115e215442c88d5113e085402a8dcd05fa38e423d83cea3eb01148fa51f786f60d328fac38322e20a343648210a3e739148f8c2fd1b9947be458885d22cd47b63fd8412a3d71c4c722485390a600528dfc2c7237e47a636484eca3cb477400683eb084238b28dfd1bf22e20e0c7098e41051a0bbc8f151dba3b2015471c91db043146fe16391bea3c322744b888bb063946fe8f28723237e478242bc857002947968f29170a3cf1e2472351e1a2e247848f2c2791c820e0c70991e38ec239128f0d17104f2390412f8df90dba07c48ee822f001a0e0c70982f51b9a015410c889d10aa23741798e391c5a11d421051df83e2085c10c838700aa38e41788dcca3bb0e0c70991d50d9e390c15e8e2ca3b71b7c1798e44a3b307c41c08217042a1b7c02a8e4505ea3732392c7250cc5475e4b68952a3ab0aac27651d3823637328e8c5db0bba38f48e7c4ad239b157426951cb894e1af42ee84ba8aa315443315171808a45c24b5c97111811e663cc815910c625aa8ddc7990a7e46ea8e4c6c9041d45c610786c922e1471e17c8e38a38b1b3c10751c3915a215446e841ea3831bac116806900d61f643e3861ca377176c2ee84d31c7946e625684d2a36701ac30e51a58dca1c2a47dc8fb233b25644b4518d92e622f219bc6d3041500368ce8337233a463400686d32312391c7028e2d07e20dac70e91bb1c4546768c6800d07d646948ce8e23236638748bb8e4706e246e28dfc3eb237b02ec15451b99ba601240a482110d3a0d3a8ced19d234b463400682c71c0a469470e91b91c4638b48ddc3eb07de38e41c9834b06921e240a48e4706ee374a8dcd1a51c3a463400683eb236b38b41b4836b1ba6391c8d6c149230146968c682c7001a38144aac3f11c5921964328954a33f25c444e518d83e207cc0fa8df91c0a38748d2825f1c464634716836906d6374c7238149053e)) (q (ReplayFast.packedGroup 6 0x227491352298732388c3a3922923eb00348fa8de4a45311cc0068de51792305c11983ef1bf20b5c70252278732109471151b5873246d471151d18e264742912ce451b9a488e38991fa8e8f488c6fc82e11b9a0b0c70280b30e8d300e0068de503de300a3a3c3991c4600346f28e2d06ce488c6fc82c31c0a0aac0f782df1c7211cc1f78746a4470b0c70282ab0732388c0068de50466488c1728dcd2442484e02a81ef244a0864345869103fe484c8fd522583de227444f897112e6224445781ff0d1a47ea911c00d1bca08cc15581ef1c720e0471683670e4a25c44488c0383fe300c0fe86bb1c8e470c721522186ce38b290cc00f1c8d48160a48348a3f702cc14d51e78732388c242800d1bca0d9c20f51d18dbe47ea46ac7b50c761c243f344d383de08cc10b4425801a379416b82d91bf238e411991d887332354212839923a2479c1c984d308e238b41ca8df906f60fac90282c31c09481671c800d1bca07bc392897111ba108a1ccd1e70726134c46a8425093639242388e2d1c720dec1f583991c0a487c457897311c610fc22081c7103637341748e448733479c1c98e3923a23384269839711aa1094893849b1c920e64204882f240a071c16d8dcca40b2df416e881b1c89474646a8425093638b4269800d1bca337467082ab057e0acc7218e050e3a101c20491990e7a43d63658810884b38b48f383951bf20e4c71c84d306f623540068de503de337467091d11ba643d401a92051c0a101c2049219084a0aac15f8e4323321c7416e82db1c8a373436f873d00aa1b0c10e8e41113a08dc900c9711122080a212c00d21ea38b41f58425240148660068de50d7e1adc9105201801a37946e9803521ea07bc9005205801a37946e9803521ea38b40f782b30e4a25c44489201a40208128e8c8d524320b4490c8e2d09a600346f28cdd19c2474471e92251c0a0acc6708cdd11aa134c90c91d11c7a489470291e7072a37e41c98e391c5a0dec1f5800d1bca07bc3928971112248149119201a4021afc9105205801a37940f78003052e22bc2ae897311c64812912c6cd080e102438e85510e79474671691e7072a37e41c98e3906f600346f281ef0d8200e48e88e050566488c44889710e4b22744568724a44738b40068de503de081490083752443482c720521f801a379415981ef22260a5c72280b305d237328e8d1e7072a37e41c98e39243238b4269837b07d623540068de503de337467084070812466402180bb240a0384472812d05ba25b46e68e451142474290cd2191c854876348821ca433479c2698393072e2354716837b24320b0c90dc1b50ff6104290cc00d1bca0afc90c8e3919c2035c893847715262dc40ec81e1162630940cd8682a433010c0068de5057e38e41f581ef19c248144738959116646a470280bb01c204b48938dcd08ee071c5b852058086485c07080b72409485e09692059b9a11dc901c1c7087d479e0068de52406390c8f382bf1c59479e9019205242a00346f291e7006a374c8d39110a3cf481490b91e71c59485e0068de5240a485472386bf09a60fac0f78205112a25b446f92171c0a0ffc7168e3908ee108290bc89112e222b49018e43001a379426983eb03de46a2909d1931121480e2699213036a480a90ac7890699484e90292118f1a0d32901ccdd19c2466490148fd925e23f2901c8d505a2480a8f3c00d1bca0dd48f3834ca41f467c448520d801a37940f782e723d60a62904c69d0d4e1cf2900c00d1bca1adc0f79200a4073374670866303861c6c888869d0e7948061028201070645628ccc5550cc5109644a896d11be10928acc2371bf125a6132822c89a7480446a896907b238b40068de506960d243c18789028205340a48e471ba643d435f803509a61e624b4d201001a37940f7920306f60e546fc896922b2482472086b70dba08dc100919911214826904920b8faa391a904c969001a37941ba8e2ca2b300346f280351ba605248c08e2d06ea391a4b4d203072a37e41cc8397240200346f281ef19ba3384902834f23021a74355878d1c8e1afc4b4820503fe00b401c8035046e38f46e98e4122b2070426792078aa6198a4b4c89712b225a40068de50d7e1e0c3cb5205829a05240e15203a40223540068de503de0d2c1a4869d0d561e2400d81410292391c6e986bf006a0de41028893112e25cc4ac894b110205640ab85db0bba061471e83e909a208bc13f826509d639046fc86dd0df9480646a91ff801a37948f88e0523fb0acc71651f19c5a00346f282bf23e147d615982bf1c0a47c672180bb0e3a478a8e8c6df12a7015410e472587de0a6414b869100120872269c02519ba338439284d31c091c9616191e322f21c92269c5dd1c7a00346f281ef0d7e00d4102889512da237c4a984d30d8e1b347208e43084a1d541f78e4505ce38e2269c5dd1c7a176c014801b001a379435f84d323a214fc72191e58e221cc28f1c2c305514706271802a97f7129c2ee84b891ab384c0068de511aa08c46fc822f072a092472086eb045a01a4035802119ba33841a6878b19b523567098bfb11aa384c5fd839519ba33841778e450ec21d947208e4904da47028e6c0210699471e0598cde91ab3814716800d1bca0ab446a889112e222b48e380b31b9a0bec17b8e451c72444e3899112a38f00346f282b903de) (q (ReplayFast.packedGroup 6 0xb470e80071c720e1c3898e0505b6373402a821d113e25cc461869507320cf220fc2d705c647ac70243c3800e38e40168e1d0786107c1c3837d1bf2388c1718e450db611063ea8e40883f001c71c802d1c3a00346f281ef0882391416e82e305d238146fc8dcd07e61b7402a80b31c820a74458896d11420854119841e88831a4c0038e39005a38740068de503de1b7c36d8df91c820b5c1708e051b9a0fcc059829d116225b4462833d06aa107e3ea8e2287870f0c7218441083e3912220c0071c7200b470e800d1bca07bc16e82e305d238146fc8dcd08820e1c02a88b110ba0872392c3ed1c5911060f783f3056a46a2212c0071c7200b470e837d084a11fc70283f30881107e1e18e43083e1d5c724441f883e1f34720441f87861d5472143c3a386001c71c802d1c3a00346f281ef1c5a0fb41ad83c30566381416d82d71b9a37e402a8387043a2274450897112da224447282ab0406485c392822f06610f0e0168e1d001a37941ad80071c720fb40f78205112225c444e88ad0532107c7028df905b60e1c4a98dcc874f0874004829c800f00346f283a71c0a47f400343a7874e00346f282d905d6384c1188df8800f0e9c0068de503de001c4b688b10786384c1188df905f20bdc9124007874e00b470e800d1bca22544a1874712aa0b7c1738df91c8a08cc11b87130dbe388c720920b03de0d8c3c38007040925563a388c5112a0e9c0068de51c2609141188e231bf20be488b802d1c3a00346f281ef1ba6391c1b18787040a00144aa4dd3801a37940f791c3070608123a3c8c5074e00b470e800d1bca07bc34781fb0e8e374c0a1895592aa0d023a3c00d1bca1afc72386bb1c861b0471e804b0aba45421d3c02d1c3a00346f281ef0e8e37e416f82eb05f20bdc7098e051c8a37341569223116225b444a83a68e8f1d1c71648df83de22544508201000208523a3c7471c0a00b470e800d1bca0d6c15987471c0a00346f289e3242622446e6897105fa47447224007800e1a5a3a3c02d1c3a00346f282d905e6384c72286df23be22744b8889123ba00b470e800d1bca0e9e4f1839986b638b2016c00d1bca07bc1cc8e23005a384c12283a7236a444c3a3889112e2227446f8df9223238e48b88e0505e2476c6e65171a23238e446f8df9074e46d48898747112225c41cc8e23001a37940168e13048a474490991f2a233237c6fc83a7236a444c3a3889112e222b444e83991c4600346f2802d1c2609140f7838123b2085c10a8e050d2247e246fc8df1c720e9c8da91130e8e22444b888ad001a37940f782eb05f20bdc9128e04a22700b48dd8e1291bf00b41d388df1c0a0bbc88b8c038e3a02ec16582a891bf0e64711802d1c2611ec1d391b5001a379412282ad0e8e2244449897112e622b445e831d11be0bec8e948df9c2600346f282ad1c8a444c7164745a31a224a1d3c3991c4600346f2802d1c260fac1d38e3908f638b41b382b9237e1d12269c3810dbe134a3a3c3991c4600346f2802d1c2609144f147458732388c0068de5005a384c122836718050e9e1f583ff0732388c0068de51c5a0d9c0168e131c0a0ab42418245237e300a062c0c50cc500b601691ff074e38b21e1c2e723d60f0a213c78d0f1220421e1c00d1bca07bc172829b016637321d3c399074e00b48da8c03112a25b446f8e23090a109a016c3a7005a0e64711800d1bca0fac1ff8e051c5a0d9c1598c03112225c4456920c874f00b41cc8e23001a379411982df1bf100b61e183a707d638e41cc8e23001a379466e8ce1036a38b415f82b31c863814204919905ae10940168df911420e044b688e5242d00b63a383991c4600346f281ef017638b40708367005a011c71e86c105ae10946fc889d046648021d3c3991c4600346f29221074d1c962389202883f0b5c90f8e04874f0f0c3a2872508e20fac71c87470732388c0068de519c206d4716841f11be25b444a89e3046637e41d382e11b9a075c0e38b6a8e8b1c941e19119045e11c41f5874513c622544b691711c591d161cc8e23001a1d146f251198e8e44641cc8e23001a37943a28bc2a2330e64711800d1bca33746708233049a37e472086eb045a00840358069069a1a743c5870b17a718ec30e49e3980638b23a2c36d06de48646e94725801a379471c87470732388c23e922117f90f0e71c83c31c5a46d411791f5180622544b688df0e4a38141f791e68e4b0e64006872505ae0a2a392c22f04d237e471683991c460e048da800d1bca07bc8fa8c03112225c444e872523b238121e1d2271c721d1c1cc8e23001a37940f78745046648b46fc8e0505c237340598e2d08e647d41f78b11052e0f0c457897311c6480a3a2ce390e8e1d147028e2d23ea0fbc5e347458732388c212874722f2489c8da8399001a379444f897312822c0c88c8149235a0d3c72387830f1a1e2c35f89e3001a37940f78ce105ae0b6c16e8df91c8a161c36f8bd3106a1a5c3a28bd6a44f46d471c8e2d23ea48a49158e05244e48b61cc8e23001a379411982d71bf148ae8fa83991c4611cc3a3800d1bca07bc66e8ce107de2f1c119824d1bf2390437582e11b9a02cc14b88af12e6238c915837b240548ae116802100d601a41a8863f0f161872914c3251c5a47d41cc8e231c7211cc8da8747182e0fbc7029229045e489e601889112e2) (ReplayFast.packedGroup 6 0x25e472343c3878625da723c8eb092539165e48e4503d22c02722cbc913c203c40f58a7a81e306bc33c8173039e241407840af911a1ec40578bc91092391c3f286090c7e18dc5808bcd1c8a19dc22c882f0cc20742723c0af17920f9458088df1c8e39145e64e47815e2f2c5e44e4583ba2d5a71ec7ff0ffa1ab271cc5d70ffa1e3a709c5d30bd937e62e985e8927324ec49c4dd38e2e0cfa057c0af128718fc31b8b0103d22f32057c0af0cee27844aa8bcd03c607a45ab89431601255633b841e815f19dc53d81eb12a902b60568017015d33863728cdf8d861c2a66ec33520f9336e3a4874d0d5922ce0aa85e2911b22345e78677116625565e68637108f211c34248b391662d5c66d89551791336e4468bcf17971ec433b884908b2278e3fa882e92cb0cd48374955911a2f3c33b89e103d207ac5808a7b0c7e250e0b9890522ba03c6078889502560682459c88d179e078c5e488490f6219dc4f087f5105a0774580863f07ca1fa437284250e2e204a457c63f034522364468b5711de22345ab8bc911be21345e681dd16020f942528bc90652078453d488d8f4a2f2c3c888af178e2f0c44685cf13c219e40d7841f03862f340a886210bc6247c4ba88cb11662f242288bc5066a1eb421c8943160205b44a9c3bd071d250e33c863f07ca05cc8ae81a7016e016c44a44518cf211440bf81d0888318fc220490582fa4582471c1b901e2073a457c8af16ae238c5e488ef83c6221a469c8f311a5239649c893b11dd238e4578b5711be2f340ee8b0107ca078453d81b50ff61e743d1884d0942070c40984472222035c39e871d0825237e33986370e8d231e49888c392f225da460c66f0f5a10cc40f48af837619e43fd879d083e2f34457844b179222ce0f48b010cf205cc0e789e103d6070c53d80b722c22252457c1bb0cf2449c207817902fe0d32456c1630385228633787ad087a207a44ec2a70d5922560b0815d005522363328887979a2146339841e8fd7137c295474790a21a123a2c5010e4b247c4ba89048db318fc1f2868c8d2b11740bf91268d1f247c4ba8886889b20043d8867710921134417441f8c6e107a346c173034511d6372882c888305dc0d144258f3a1e8c35644219276223220fc84b0d090f0e4bc88ea874f05cc89343998ce645aa100c03904010e1e31785ea870701fc19ec89d12e221aa19dc6f50de618720fdc801029b1ef4417406b8dea1faa003c6a7029a0d3a002c00d1bca01ac70991dd00d6384c0fd8341070e001c71c8e2d08ea0cec6fc833d005a38740068de503de0e64002842111ba25c44568299070500160f7868d0d2a00121ccc06b1c260d040038e391c5a11d419e919711890e1e1a080071c7201ac7098e2d08ea0cf48df43839c0a0bb48e94341805a387400683991bc907ee0358e13000e38e424081fa867701ac709800d1bca08c40168e1d000e38e41c3833d03de278c4488971113a230410a800b067507ee19e806b1c26001c71c802d1c3a00346f281ef074e388c1a08dcd03f637e417d82ed1c8a38143898299115e25cc45e831d04921d9472087db1c9107ee1c38231063a22fc4b681fb11bd0d060358e13000e38e40168e1d001a37940f783411bf20e1c1188055063a468c10a4341874e388c1a08e49078625b41c1841e87870e9c71183411c9201ac709800d1bca22fc1e1831c883f01ac709800d1bca22544f183c384921f6c72043a780d6384c0168e1d001a37941aa8245063a1d144f14341867a01ac70980071c7200b470e800d1bca0d041b18e47074e22ec4b888ad11c2471c70282ef1c8a206c0e3844286830cf40358e13005a38740068de503de1d9472282ef1c0a02cc66f88b1115e25b44b98895118a22f41d38e470d7e1e1c002c205000a0d021d3c06b1c2600346f2831d0492110219fc6c30e790cf60168e1d000e1c9471c406b800e38e40168e1d001a37940f783c31c8e0d8c35f878700d60fac1f98e0505b60b5c16e8dcd1bf2391402a83870dbe087444e889f12e225cc44888c3067e00148f8820480d700b470e83c31c8e1e1c0068de50d7e0d8c0038e3903de337467084251c0a0e9c6fc82e305c2107c7228dcd01660a74458896d118a250c19e834106f60df40098e230d2e1b6436d89691c8201ac03487cb19b50e9e2128e05005a38741e18e470f0e00346f28363000e38e40f78387067a231c4ac88a311661a3c6e682e91c8a1c4c36f83a68d1f02cc02a921d053910960168e1d0786391c3c3800d1bca0d8c0038e3903de0b6c16b82dd1b9a37e4722838700aa1b7c19e918b04390f0e0068de50e8e0f0c35786c10d7638f47218425058a1c742ae873c884b1d1c1e180071c7200b470e800d1bca38141f984251b9a0b846fc868f070e22c44b681fa8d1f001c71c802d1c3a0fcc47241fb8d1e1a2c0f788a1118a085c0fd833c884b001c71c802d1c3a38141f989531c8a00346f2874707861adc72081ef01660a7445888af0faa1f344b689731c46392445088e3103610924a9c74707861a2c0038e39005a38740068de503de0b7417182e91c0a37e46e683f3070e0154059821d12ca0a723a3c0071c7200b470e800d1bca07bc348841f1bf20e1c3a38e4505ba0ba47028dcd07e6015410e889f12e622bc472d21f1c591d1e0168e1d000e38e4392800d1bca07bc20f8df90d22)))) (q (q (ReplayFast.packedGroup 6 0x159a2b5c66d0ad5080e0f7820283fb07bc0fe48ab91e622aa42dc93b10b500564b6801490df25b4437492792e6249a42bc97310ad23de4b988f6912725cc449491192c2244245cc961117122a64b088a8920325bc480492592ea2492487c975121d193e4bc864e91d323a44a848ff91d223fa26ec92f09b921f6497887c90e324bc43848e792b2239a46cc95911b122064ac888090a725c442948e192e2238243ac97110e91a5e4a28696924f250434b464f9256193a492c92d0c9d17fe49385fe920324942ff485b925217fa26ec90109b9005642d8014a44b1b7410dc1f104352f363358bcca44706bc906c17303a1208e337882288eb19dc23a4bc58ce62f128ebc63f2419474e31e922488830f7c22043878ba60e1a423c677108d1d1e3398746a39700dc8e5515d83e6488a46ac3dd11a9241633c89049c3b19e48ae48698cea21a2265c4ad0995134625684d08f1f175c3c7414f8bb2053a343c6730d0d1a0e33986828bdf174c2f745eb8ba617aa29ec4b10a79133625684cc899f12b426745858cea1612344c6730d1113a625784e88b0f19d42c345838cea160a2c4c6750b11162e33a858a906b19dc41a482d8cee20b2418c677106137960068de4805b00b470e513582ee44d20eac67903a9073e33c81ce83a319e40e8482f8cee20ba419c677106546ee31a91d688bb11748dd49e38fea474a229c45313c538e63db8e38a26719e4899511b813e18fc88d923f81a20324855511b8c7e05d427191450fb614aa855c02b112a05c40d050a78c7e1be412b8243049e0954293852b22fa186427184e11e8a3c9c77f913512d104ce42881328d0b19cc31a868492ef20dc53d491f81ae307a099d24b184a2c4c0ee8b71026622ce41c81d3984e063e3fa846d23a504ce58980af02660f245fe4133984a2c4c0f38a9303ba2dc433c8905015e17b460581d3183a01e437d8133247e389a099cc2503ce2a4c0ee8b7123e219e40c786090fb245747128133214d074e61281dd16e2079c54985ed181647c40d786290cd618ec92a90ab0b7e307c333867f126224cc4bc897512ee247c0e98c270f621f944598bfc8bdb19e40bf84672235063e61281dd16e206bc0f38a930c5205b44208c2717fa17b40c7888512f225dc0e95255984a079c54981dd16e247c40d786790c5219ac06b8c1f0cce19fc498897912ee2104613925503a719e490b8c1701fa11840e95259835e05fc23381d78cf2075a92bc67922354956605817f0d2a457488d8c1701fe10a43f98c210e862082925d24b1849494e270861ca4a319e448280c9025600ac0bc915ca417137c2dc852aa3e3166c90591f0a49f00840b3524d83ba2dc22f6c15102aa17b2925cb1303ba079c5b88a9307d2492633c81af02fe03f40e748b38c521e443d28c230b9e1994459524791c600aa922c0fd03761184921c67903a5490601d80a4a47f0344055523d82aa2ff22f4c5d30f4e17a223ac7bb08e948ee33c81af120a48e60e1816502be48de064802aa46b186c0d152338cea137c30e523186e20de47a0522f84863bea471c67911c548ae286861ca3af19cc91548f9a3ae23e2916c177034913f639284fca45716f434152298ff21fdc35652278cc22052483c96f120d48960b9809f034148862c78c34a43f25e43378977103d23164b688c4a43b203c67087e0a43335bc7c9806b0c39485e3f9866f08721eb440f520d8f6a0f7c3f445ed8bda308a905c0ff1841053633c846b029917862e785e0a40719cc34252018cae18728ffc4d709fd47f631885eca3f31fa4374861ca3eb21048f9c7b10fc907ee33b884103f547c62d385ab0b36307c60e913f1841218600a892f10c147ae1ba8f44a3cf095c6f651df8c3206828eec6730c721a1243fc8f310fd244e4bc8912a3b7230c4ad45ed8ba617b24afc96112bd4766304861b0fc917a626085e8a3a719dc42087b1105d0e9e2328677074d17b63d285ec9f23383c7c882351e45474633c83a6a24f19e489351c78e861dfa8e1c331207546fe3c88810a37719e40bf81bb03ad46d630c861707610ebe29a8662875b0eb430d83ae93c71ef433b884513c51a5633c869483f7117c0fd51a3813e45128cbc093010e00aa8c6c1ad231546162e99184a3170e3c1fd88cb11b725d446d517180760382464c979119145ae3a49160924725e449185fea2c31edc3dd86ac93c31b2c39e48f191e623c248cc97f110f258448c40af815e221a44ed155113902be057884d13c145460d78450979b189c2d5867e9793175c331489d88b6103c208834711392f0e375870a96af44540154b01810e22360648894883f040c01540afa2a22d5c0578bc911be2f3420f888d03ba2c0431f87e50f6a2f0a8a8cbc9035e1144057888d178502be0578bc8a2331fdc4084bc993c22f3453dc6730c6e1a124f0cbc913c2078c0f481eb16ae2c0453d80f18c7e03c288bc7b50fc9392633c8e48a227016c0544e498896449a5e7c101227d2f162e08682883f107c4268bc497872f0c5e3c66110212f16446841f07b22f3c46f8bcd07ca2c040ee8b57035e2f0e5e28bc311de070c5e3920500860cd483e908b041239161ba8f3e979f107c057c8df179a02bc41c8bce919b25bc46649438f661ebc35648ef8ff6204220fcbc9083e23bc5ab441f8cf22f244a18e45083e2f32723c9770636) (q (ReplayFast.packedGroup 6 0xd1401552c3908a4b063fa8810a57f1c5c35651f3909247ca95ec7090fd14aee1538410a5731bac00b822ca56f4adc58d8629187d4ade312862116394ad647f889aa5671b3426741b9837204140e752b189d21872957c03b25194ab62ef92630a9504ce4288132a5571eb4480897c89971b4426552a7900220d20e9c6170a5504ce09981d302c64a9a954c4df0b054a9e8fe81d2a53302340ba81a0a43b19242a4511b811a05d488d51f18c0e186c0d04c27808e1332612c0470da21342611c4d722c9307633286210b4212d492f4c0b81f600aa549c1d713e7040c084802a923f451c0e141d3984a247c41c8c27106e074c09989f315252dc61f3809d033d2a4e3fa87b1105a18fc8e891f507ce487248fcc2503a630746118c0b123e2a4c3328bcd1262230c5b88132923f054448f48e382e6238c4828894923f308c3108665179a24cc8a085e1096a247a60fc8410fea305e3d8882c9817308c3328bcd1262230c0998c0b15262dc60f08b7123e2488a605c1330882302c6118665179a24cc8a08931118618fc31088b301ae305c60f9217096a309c2ef879125314a9604e81a6a5470d1c3c752a18e0e1ab294fc5350b15446e31f83e70349429e36a91b8a0a705cc70e4c218c36069a5fec887126d25460b981a6896716448b241d39846309488d8a930b6204cc4f981d312a20264051808f228e02bc198831917fa2dc40b981cf0966172408280e0896727cc09984b3016e22525fed11b253d254661281d322362a4c2d881330c7a27cc0f08b71035e05cc0e7914503420f9c0b0820912a21724082810b1129074e88d8a930b6204cc31e89f3253e2dc433c81af02e6073c0e9805b0132028c0578331063230842858bfd088222cc067802b0bb2053c30e87af0695308609989f309662ff60678894896704cc22088b31d7a302c60b8bfd04120cd4793901506f20d2c3ce905283a704cc88d929f16e205cc0d781cf01c6488c54985b10c7a45140d083e702a205840578209063225442d98c2103a612cc41c846d184d12ce33286210cfe24c44998937122645044af856d0bc21dfc26a84b292a32a4c099914507ce02bc18c8331226a18f40028f27214e08d482687cb12a14a7e0f08a92a53b05d4855529589be172288dc1330c7a27cc06b911b106e20e461387f50f624a6441691d18e9a1d24212511b81ae04cc04f913518164a5431e86650c4227cc33f89311266230c8a0929d02a2178c3c89299184e485c8e88c17184223bc2dc911aa53b04cc04f863d13e64a6e0d08175247d4a6642087f50f62203c3f08dd310594a5e38b873ca3a304cc3a187ad242e208c60b8429087a47445b852958b4e247a235c46b03a14a4e32e8814826721440994b13910e25fc4114745896a19a43a285e0826704cc5498b1303ce3092948c047099d4a3e3c691109233159c48c881ca51b02dc070528b8c6a1a0a944c7b50fd14a1e02080a6a50b06d43fd927ca507016c0535281900220ba93fd2290cc549f640988110cc61b2c38d873ca4f7156c07052798c2e1fa2259c4b30df214a28dbc467236d49de324881ca4eb0a942085273a22a0382484c5ff121213fa938c4090cc549be0dd81d6a4db00f405347258a021c942ef526b8076038400f80a68b0345342c0853ca4d3137c2c25267a4522042932c4d70ad1493602084cca3e311b42338461184e302c90b8c16978b14dc3314133826647c45e28c1f22c6168c60e4959830225625e2d1f10c6e2f128a1d1430bbd47c65898c25026647c4926520b814218ec384920a826721440994543896a17842a1926392222482930c82d0ae6198a0e9c74303a5497e92e85e082672c4c61281dd16e204cc4f99254a4bb450492dc9330cfd4956482925489fb19a425a84fd0bc14956068812f01923874925c179005546ae31d870922bf457c2944133a46204ca347c6d1099d04ce6128b130d1e04cc4f9925503ba2dc45fe924b005b46ac016525596260634347d2310d1d494629a8582a46318dc34151238d6e443a459c1b503851a3e6128b1313e622cc0ee8b71035e24148918b1317fa07745b88629026627cc33292310d1e492e04a92508d1f04cc5898e23005a37941ee83631816178c347892ea47b05e40a75231a47a2c4a459cb13184a27cc0ee8b71035e24144599123a472308a459cb130c521994099806f030e07745b89123116619fa891c93322821784891891ea4331fd44184697a282178226ec4dd0d2d47ee36384cea36f087c1da51a98fea20b28b2c5310acd457e30b87e6a2a7012c267514b843e0eb2891c4b3096a25cc60e49798a9a198a4bac7430acd25ce38485269293252437e4971830225be030861c92db1f2430e49618d961b343f086170a4525660bd802a92a335c490c494583e646da4a0c67922a524ee33a914a925f1894891492d86ee48c2100c6c1040124ae0f891fa922f08ec8af41f583ea245a494c24322c923ce0f991a8842b07c410a434383ea0d0a10cc1f1043108760f8821c842f07c410b429b83e60a6a14bc1f3052d0a660f98298853b07cc14e44b7894e12da25cc4a7097112ee25384ba83ff07bc0ff420583de08122b4c66d0ad1178e2e785e28bbf173c2ef467f8cd619fa40fc66f103d072633881c8904319bc410481d8cde2072412c66f104915be336856e8adb19b42b645678cda) (ReplayFast.packedGroup 6 0x1abc36086bf0d7636dc6e08047239d502e0f48aeaa813076c5bd540783b6078c58e54058e260a62a01c6c904f600fc10653ed84de4fb2a00c87111314ffe350873ca7fb0a041984cd999b2091c68a53e7a7ce33941238d20a7cf09249f353fb85fe1bc43a953f98de208b29fbc51f01514dfe9bf92e6a7eb342c66a824f1ae94fce375822ca7834fcc24493c0a7e7359c2478d8ea7e3017c02d8302a7df2e9c25a8ba0a7b729e42168ac09a6719dc33c93db1a664f4c9e7d3cf175534ce9ed86770cf22e3c63d8c71887631c2698c89123264572688cd111ac6342c1198d309a23344468182451a65344611c82311a214fb637593eb80be08b29f4c71105354f9e12a8ccc9a6f34546b382311a6d4f9601e80a8a7c74f8c9f28d03049234ea9f2c23d046234829f1cd0b1aea08dc69853e180a201fa9efd20f27894f763138ca0a7b719e49ed8b8d886a10cc2178b8ca7b719dc33c93db18ea10b45ca53db8cee19e42158431173d4f6614f8412a7af10ec5f653d5885e2da29e9c43d08722e5a9e8c05327714f3e21b8c8ea79b0e0410b53c78cea19e49e353cb8ab604bc99053c7816e4f1a9e4c71305354f1e09593b2a78b01549dc53c380be00aa9e0c4851ac54efe21a8be2a77b1b9433a86770e2e1d4a9ddc18d00f54ee636f8218a76f02dc08853b580aa1b7410c53b380b60442526ca4d16ce2ba40f38a64949b4ecc0ee81e114994ece58581d915114ec631f87e8871b0da41b68f5c87170e342fe838aa75f09241278e0aa75b18ec31f80aaa7570ab49d4c031221d4e9e03f88ff10e53b0e9d38ec306e63cca9d3c35d06b63a429d2c455263d4e8e26b85970ad14e860ee81e316754e7e194849ca73b186c41682f9105d4e6e0a583a3069932e62d38cb8a733164c2cc8cba9973166c2d58cb8a6eb01740c89374a72f18c43d28df8a72b1464363804109a1457e31d915ea727186428681a0a55b188c95653918d861b2c3f0538f8c4e165c33f4147828e02fc015538d8b361d0c9c5881d0be617e433f8bfd0acd4e2e4bf8981110e24e42b385f10cfd25d63a189750f5a2c4a9c4c1630c6617ac70986d101a2035c06484cf013e4e1e94e81a0a70b189c2d5921e8e0f1c1c3f3538380821b1c28c84cea7031c7436782c90e794dfe52981e115dd4df60b185ea9f3b3e747a38f01047e379a7cecf9d0466092c6fd4f9d9c4a08d47ce537b92be24da77bc6cd0da2205a6f8cdf1049208f412a8dd49be33bdc12782371be13bde77b8dd8a6f34de47f38f57055a40ca9bcd379055e0ae478a53799e520acc7e153778e6e204a9bac03d01554dce0c38080a6e304b409d8584a6df08dc11e8f20a6db1fd440953318ab61722791cf2326623d9415e8f50a6630ae415d90bc9e473c8c82182bf205928d699885ab0b4e28d2998ca390b32290a972d2e52662079c0ee8a6c9def090c77b536b84e608229b4d36926d63cf41b88e8ea6d70dbc1b68ecca6d341ac76183791e654d9e367820aa6cb18b490153638b62169c52d5361809600aa9afc6670cfd4d7633385a70cfd4d6e085810500554d66024804d0bd5107e994841ea6af19242b3535583aa197c30c858aa6a744a44094095a652025420fd257035e490c0b2817d083d4d4611186f6a69f44cc9a781d71282197c2738584a69f18640be8585269b14ec015534b8e3614f29a4c62f0a554d1e02180470bd54d16021930aa68748a440953419bfe061c753528f88224a3c205533fa5c61b0c1445239a28e48e2296d32903aa490c0be852ca67b458441940f381e603e40154095a4ae4ca40d7860902fa490c2f580b7008e00aa044c1b303620254044802aa5c70114971516b9c7a20c6417916b10614cee2cd921ea6731fcc90f5337a5b2204299ac65d0abd4cce30486190a514cc657881e114a94cbe20d907ca65b106c839532b81ae1cf2994c1b702f2074291bc0d1246d4c9e95a84b6a64b0354609523d836e48f2991c871129d4c862bd85c8a49705f492549758b4614c426b8974a63f03f4921531d86b63b1a98dc459105d4c6639f882ca62f11540ea53158c6a170c34449098cda135c48453138b821a1a988c10f24854c3e0d8853d0cc5213e4278686a61b06c40e1530b835e070a956c669096a4ab2984c2ad05760ae47f4530785660ad481a524f802e493a982cb55178207645735303803200940b35301809646e297fc101027d4bf6466897d242d231e41188c70cfd4bee33485e2a5f31ba4373861ca5e74bcc2c252f78cca178a97ac5a30e894bce17e8582a5e319a42a492630bc54b4636292d0a5df0cd455a52ed83c2077452852eb83e60ab410052df85660ae47e54e45a5be4bac722907ca5d70d7c1b18f5ea5bf3e2496f90eaa5d31eb490fd21f0cfd4b8e36792e2a5cf2cc45c981d915694b965ce8b3503b22afa971c2d304214b865558b8903b22cb26d4c7fb081d362625a85e09b0b1e2c8884d279a1e36a468a83631b09343e6938d8906ea343a693c35f06b6349a96fc35b21154b76224913aa5b7010c0b348d391a6260a96cc66103854b5e05183db02ee45121c3c4c302ca0e1a90fd21f12614b5600c80a6a5a7113c24f511787b2445a2a1c6230a850306060802aa5a31b0c40b52cf8a6a043c2c552cd8e121732442c8c911094b2e02f9240a5930d34012801b01c14b1e25a90c2a58b))) (q (ReplayFast.packedGroup 6 0x11b441754958b7249a2a49c4190622124aa47c8b30086523aa48c6350b6e1a0aa47c7fb227a104415280e0a91b18243415489a9122b042198aae9b1319a46c4548b82fa05140155489885610bc55b5487885610bc5ca5485a90a077c0f18a60a90b2bf40f58a4aa71b20e49c652f58c464bd23a2c6230e8913f631184fc92c31b0c4b04ec78e3a3b1a9fec13d27f94f4e21993d2a733166c9cc53af849a4ebaa41c179039d4eae12393aa871b0dc41c653938c0a4e4a983c2ad260d24be1de892ea8fb19dca3e54358cca50d2a18c6d128614b2e13392caa6d700fc9b5446b82fe11aa100c1ef040139260b98e488c5b18b42f554818c721d1a2f4c62f0bd14d5e3a1935710414d362c4858709ce4d3242ccbcd0b5624dc4af87808b03174c42c40c38cc6030c2c05451837619e4a28547f8376073aa3ec5d5095e18fc3d8861ca8f71fcc9c6531f835e4c7a9d2c1af274951e635486ab0d4a51de34f8490a8eb21342525473a5b22052a38cffb209e0abc868546f8c521894523546d909a204aa35c84d06521292a34d46928d60dac1ba8f48a8d74254871836f1eb151a68598f8506ce438aa33c09d0e1551963188df8a8c718b46fc49f593ea1d0c4fd546187ca1ec442493b08b7f16fc9ce51f387ca18fc8f9545f8cea5152a23c0a32821441e882904d0eb6441aa1fc38d06ba4262897d3691dae0d5474e420d84e60832750c6a90d3e44ba6fdc6611025245e6f88ea1122e3c041238dfaa82312b4257863d0a514cbe2ea84af265d4cae42684ad272e00742ea8029095e008c0e2932b094a0f641f2818302ce070c32a866110224cbe3eb87c50c394cae428884d095a4e5c00e84b10d5600a4257869f06564cac40986530cc21fec3fa81c3069e059c1f2944309424cbc0f082e505ce0ca4a2389911e76162c3a189a2a65f1aac014834f287e281a995c69f003a0cac428884d0d521aac01486a505a24cac248932f13f226ac50381d913820f94250941328225154a21834f287f50fc509532f8d521aac352869f10a21244426802903ba07844c8898d130e0f94250941328225154a21834f1332265419a932ea6570b44354869f2655517619684a4a8b7504c25154598ff6204aa2bc3e3094951063de9440a8ab12c42ea9453836a51463fd8662a6fb18cc9be544f8fea19dca24c4b10baa06bc331539d895a12bc04f863d0a494b1e2c792c69d4337c470a8f29046a3e52248c491107220fc35688371d424e74a259448a89b18c42f5544b88ae278aa24d30b0386277c330881303c244bc4d7539d8d5a20e441b84ad003a00a49ce939702ce0f9425084a5288f0ca422a89af288b07844ef54438c7e175425787b5288305dc30e539d8962175433b87f5287541e61f288ae9d4317542578a330cee1ec43fa89e3182e41e431f861d27364e7433b85d50f6212bc31f861d02e627440bb8a0d13c6280400e8ea102a222cc50b833505ce07844ce8b7113ce083c06a8133061e07e478e4ea18cee17543fa84b11d4250ee0e086629d4319dc2ea87b1095e18fc30e817313a205dc50689e3140200740f0899d11662dc450b89e7041e0cd41738ea0a0f326e43fa86770962175433181dd035e2742763c2c50e7934062078cfda826104a67bccf71a020d9c67e44918d5a20dc7638a311076292433b87b10fea278c60b8a31096217542578a070cc645a40da81af1442277420b81db138218fc30e817714260cd4173849120213b1e3568a0728761ab483c8029069e28847638495287e113c5094f3b9e7651047a5835b212d51061aa83531eb550fe5108335064227e420d906307760c944f54ec7803a0cac41b84a107b20f945098ec713c62922763c335095a0074014843920de3cdc9cb837302ce3b1a83cc83700521fec22484a107b241a61a688829e773cec834836720f10cae108832b041d50ee356801d0052008ca1d83e307b20f941a6820f13d608b450988371382281c256801d00524e5c523816702aa3a8419a8a21287b11242514ea19d6e3a3c1188ea0a87720dc2525439945612d451751e38176478aa1bc53b0b0950d6310867ea867087c22d83b4a863179c268528188c64a021fcc7a511dd0fde1fc864d07ed4a8638092a0908f18e4423542f83b22a72a0bc1dd03c2293a6a4c1e714cd3506268855e9a1710f421d8c089a0f342c6a08d490572341a6a0c2af282d342e6b38d0b05663502a09c44918054cc633a867302724cc266cccd91acd35e600b801f01c13496a098d2505720afc6bc4d259a160af469251cf808e1b348e7542d83c2295a6c0cd2b1b620ae46c04d699a32365c15c8d68a83b507468e542b843e0ecaa14cd1d284f354c1598d9c9abf357c1598db0a843508453c542581ce2da2a11cac1086e2adaa10c1e715fd50360f08a909b8719d433993309b8319d43398dbf2662370a69dcb5f17d607745834d039b825032394c7290d5924a60f8892899cb08840364ccfa41e080a666cccf1a0634841218ccc999f34ec667823719c934ee11a824f1a754b2e09b92caa83f017c05253f58c2a180c0d053e7a7ce4fd2a0ecd7105723672a0dc1db1615506615486a90055505e1568d14a82b5054244848d1b0150566b384911b61504e6d28d6705763452a08cdb11abe0acc695540f8c26180c40687e6a81b365c23e8d8e9b8311dc2428d909b6f) (q (ReplayFast.packedGroup 6 0x48caaf0c6ff0fc1577e318884d0f4a445a93cc60524f14b4e1ec92d2abbb20fc41c8accabb706d43fd860d0c261ecc3d7866328aa44ac29b8425102957661e2901cabaf103c1788412a58b116c96255d582c647f2711c74f0b1500b60168e22aba70f743f355d18f661fa2ae7c029003a059aae6c01d0d590a36111828cab971bfc3f45523a2de548c40a55c98bb2175c1a655c7904617e49ab55c5a27e0ba4ace55c38a6a53d2ae0c6311c254b1606780dd12b20ed41d88227258956ee31095ba9ad735ac331559f88b6567c44e55bf808a4a9aadec63d246546862ea91a0ab771e4497b552baa5624c2adcd1470cc556de2d585b1158556d66cd82b31aa156ce8718fed056240e2ad8c17707b650aa6e0c72b0aaa156c6e08dbd0cc556be1ed9432ab5b0d140a755ab8a6a161a890c63d2241508e29a94230b1556a611094b6875f19d41d755a784460a1aa77c55b0aaa160a083c10729dd569617f830504521d2c35655a38c2e01b2ad0d3a7096d567e1148306929723dc4a5559d8a6a16cc954559b88c620c25e4c6ad22aa2f22acccbfd271d39067208f73046a3ed2acbc227296d55563fa955496af183c0ba8b56a9e70c8ca79559589ca1872589c743162645920d4c1a90391564e0b1819e9843181c6105275837e49d401555918b56169c64e52998d9a46e22f5c1dd166d132631992990bd61324015558f80621aec101558d896a2d42a18c04b2861535e0a494d6a77f10b49df54f388b653caac5c0490411562606b8c6498eb10d463a5587a6f61dfaac2c23b27a1560ea679184a97b022c0c094bcab033bdc8dc557f809253e2abec1db168955ee032822caaf31b343658df8aaef1cfc94f557583ba2ce2a6cd1c129b155ce02d802aaae300c4101556f8ab2309aab6c69f005555ae88a853c9847163c6115569836a22b2936d24f24d9508e30586628b6b16d434146398c721a0a52cca590b3e16bc5a04a5994b2166452e45c18b82508a638c43d18e1523e0da948eaacf175c3dc861ca54f0b1c60547bd855649ca22fc7bd08be4a9aab2c4df0b7252baab1c3c32925398622d8e60aac34df42569388aabf11d4356555d8a5e2492a61c3112985556e31a85b70d1123b6393853c8b2b165448d48b9917223b2aacc63509be16dc29251c1895e4702aabc6cd0d86148aaaac7bd08d220d2aa9c0cd12b155463978548aa9f0ab47af554d8a62020aaa5c4350862320aaa4c87100fd551e06480d112b155161108288aa871e9c39c8814aa8316e489c553faa7e323421a8c9aaa7f10b421d8cb6aa7b42641b98f4c9d873b0c7a0906306c23b42a9dc33b045954e6258853b112925c60d9865b02ee53144b88894aa6f0b44409549ba6fa18cc0b188ad293612b41c3949d228d54d631e80a8aa6705dc1da553182e200aaa97c2cd26d554b61da83ad0f720d3aa95c8c31045429e02690a6aa5304ec34355278092083aa92c5b925fd548e024918eaa431efc3dc9128aa3f1fe4154551d89ce1872a8dc10d00d95466871905f05723e122a5c2b91f0d151e2a386410a95545ea8b843b086e320aa8bcc9b087a31caa8ac84526d9544e1ae906caa23181c30483b2a3f714448fd449d864a1272a87c5750cc5508e2dd853c955f508c21d843d155d543602d80a4aa170624771417b875a0ed40bd834eaa13089c1da55078586302aa82c6d12a07011c8dc43a3874a0e8c30e48338f7a20caa80c6030cc553fe36586cd0bdd53f6271852aa9f716449af4c0b8176038207ac0f5181553e6369820ea9ef3fbc7e582b91e3553d6273858aa9e70a7c18254f1a5b2204aa77c10d005553b60f38a68a9d7138437b54e98c0e461aa73c0e32929474e47191d2a91706bca459256a9cb03fc70e548ba48602dca4552958a524a5429354e384ce538602f80a8a287168425a91430cfd537e2c3858b09be1732a6ec09f0c7a527491f54998c665262a6dc4e3295d5366045852aa9af444490a869d0d4e1cf440a54d588764ce2a69c6070c1250caa43d29d034d31d6218842d18e92e365c69487173d4c663d49318a9a30c5c18880aea7b306d43fd93d892bb256c4ae88c3121e207c90ec6432439533e0af8165005553360da845b2279532e5be8c3d01ce2a7aa64c6830c0a162289dd2db03853f1679593071f89420623188011cc306d489d4e579cee395c1598e609fa73f4c7f8908107e242f27e9d4c91fd20fb47e954c987e60fbc83b54c785521a6c10854c5895e175430e530f804a176498754c38e5e1df2069c6671799032e06580d30055530617182df106952fe9be86330d1e526294ec609253952f607c8227296152ee16c82d70769053e0b8814ea97340bc79282bf209548d63039234a96f05d40364ce589c63392a5ad36704161b4c40754b3a05e40e42ee8ebaa3bf18148ef502ba0561214247903aa05740ac244909aa03f407c242847d091e40b280fd4b3203e122484654b3890211dc80e54b189c601b2a43c42d290d52be2958525295b1b1c8dc54ab80b652a601d80a8a94b52940ef94a783d62efaa52ca7503c62b8aa51d49f2943077c0f58b88a93f2aac0f18a6895c316a42d3859315c102164bd88db07f5020e2e786691249000604180010109272e4e5802aa93b05d404781a0a9374df4a4c87a7252152660b18e12a92f480c3039496a24f118489354978fea) (ReplayFast.packedGroup 6 0x16ac42c87810c86256c46188c1156652940bf8441226a38740b091128dcf204414a87e50dce48a26e0c9a72c12370442683e52b5a205c3d787b322553706b0489a701ba370432a8661036207045ab90789b8303746e08abd18ea2b94b04948115c620e406f8a9b03862aa443391ad0836584e426907d1ebe0d541f2909a9b8321346e0561182ea023c8a24dc1ac1222cc0ae80dd019e06d43fd8c7515ca52045718839134e51642ae8dc10ab616aca518ad2ac13297cb04960f94ea58360ee960b91be2b8ab04c9a72616037422a948a868b0d1489d5607a33251621e1c3c3242d58168728f5f2c070ad47f7560190a22b8a63acc7528962b2263ad60114ea11b49118a5f18ea07a4571560183c62b8c42191dd03b6297aaffc6c3052957f60bf81d0a9ff112415451efa3de24aa2f7d4ff0bde384c2ae862f25211ca62ea85d70cae1964394479b8d7a1e6aafdc54109e612da47dc2ab0e791e6e2ee8bfb11f61e6aafcc609073e01a2a81c6a10e154f7e363950280d301ac11680690c393cf69ef82029d9b3cf483d95f906ea0d6c7664f3dabf63cf47ae83651e693cf61ae83771e7957ee7478e9306be3a72afcd07b1d8a0d8c773507b86f20dcc1b0907aabef007c00c80a4abeb57d401a80391db957d674980371ea557cea86805b24460442af8c197038557be0ce8521015957b635f8379006a080a64bc033192e01faaf4c0b322ba5736075887d116956e635b8202aadb08cc10154cb914e22dca55c21900120a6aa51c63d238200ac0478524a623115498852599186244c3a1856b038e571a8f2c10f24b11516487854481ef05d407b81ce905b0ad48f240c38fea030c416548587260d22a24c14302ad3e5e11a82471f2d50b6a518b7f1546078462b5401965a29440f58b22a79b04cc0f281e915394e3673692950b994bbe55f92ef15554cb6a428af3285a2cf274fd32d271a3a7c1ae8f3ea71b0dcc1ad8ecea65b3d7c774836120f949f671b84f921994266013801d01c141ae38c88109e9b1b449484e6d8c7618dc2e64cfd8072224c47b82010e5e12da29cc5390b152c4e2c98b12993714c49c64c97a8020802644d17f041e1b2429441478c7e0f940d381a300b600f40a349fd93fa27ca641d56d041d320601f91c88a8b12d42a24bdd835a05bc21b81c8883f488c0d7930b2652107a5cac6b512522e2e25b8ac191ee227a55bc239279924264848f3d20f60d9c835490992123d741aa909892130d4c1ad8f4c88eb20dc1f284a50c7e2f7439594490f22202c23a86a90e6a1ccc38b871b182e49f409b8ab712122e2c1f284a509420b9431f927d026e2adc60b95d523ba31b45c48aab18ca31bc2d492ad18be322464c851f0a1a4bcc634874301ce3a1a55bd30b02e60584af24909906e0f94250844f17ba11d4399873507ca18fca24880b0d521c6c93e803b01c202e40e180b7003e20dc25287a329561c5c60b84a123ba535c67e8f3b0ec60c940548c891932147c28692f3156d11d65ee944910161e8c3ce883707ca1284252863f2baa477424886a50f66326437c86e50e0211d437486ff05a24b8c898873d0ab61554172844f08aa1124979927d069601bc4848f3b0ec62ade64088391582320c5ca81e1156d320e19a8c83299639b2641c3352659320664087431882320c64d95b917ed320661d8c97190256e45f94909971631b45c48c47155631bc62f8c690b9e05bc3d686230b5e24225c5c839171556e620d83350776418aa24c83707ca18fc8ee88110fca0a543fb87f90f664b44248527d833e069c0b0860f0c2a05d4adc4c898c1a184c91a8c2124fa05846444cfd836a33f2195d5cd065531ce33c944897bb20dc1f284a5064220dc1f284a5102e1e8c40986610386058419584a128b246b43fc87f50cba1e74aea91dd2bd2115441b83e50942129417382e5089e0ca416f832518e657bc5c58bdd15832e7c0f08ac097bb3cec3ab841b2bda3ea45ee909506fe41da5c5caad03c22e2aaf7cc9b17ee57b46374c7387ca20e4af78c4d18e62f8479d81f907761d5c7a455ef87ca57bc5ed8bd5066a3cec20d875720ed57be1f288372bda31b46238b89155612442e7816f0f5a1ecc64c86f90dd21bfc2c58c5f18d2188c2d78077121157b679d841b03f21d5c7ac55eb88360cd40fc8f34abd320dc1f284a5102e1e8c4098661038605841959459235a1fd425091dd08aa0b9c2278329064a02bcaf48839153e07845be55e9980a30646098f3b066a0eec3ab9066abcf1ecc2484d8bab92362aa19c7b507ba50ca2b5c913118615aaaf2c1af251a073aad6c63f0fc952ae01f832aa92f015410c4e919d220d947a652b1835e490a93bc33b2561222e3fa8843102119363d683908c8f1eb441e921e883f107c89d456b8ada15ac2fc92768c8b191440f897d1302240421086470391191632686451116072297bc4f9096d0a5e05982969daf018c033861d033618c49274ed1822656dc2d78ca299673b4476b83751d2132661f293b09913023c8a3442d991210ec2168cb29913322421a8c9899cb02446724c759086525a5c6cc751719258631d8960a547188497b41bd837a56b23dcc7b9254536263118d88a93b04aca5554838c7a52720dbc1b729054e1641c9384a473034491c47258c461c92a3cc67b28f151ee41c947aa30f461c3f455e38f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x28244718aac8b5b4c2c0ae816102e638742d68a9b18b5192639694348c831fcc97445ad8c8216b4324858d0b3a2a944fe939d132127f6985815d02c205cc4f98e1c8c934c2c0ae816102e6387491181eb0c924c2c0b18a0511c60e9a324c83d286a24c446185ed08c227f44f9921713fd1906985960f1406238c55396151896583c3208c6b2616058c63386650c42488c21486489897583c9858a0311c616c45534641ac1e4c2c50188e3154e312c91145ada616583c91186411406238c55385ad18d6312e22c9614988b0f9c0d345adac1e19049858a0311c62a9c2d6816318ce19943139223085207ac6298649a2a239246228c4b0f5a1fcc23a921e8c834c2c0ae816102e638743208649107a11d462d46498c82444c9858a0911c62ab423a960c8c83165c985816302ba05840b98e1d0c8250d450289f28c83488c0b98e1d261605840ae91132c2e038c49889132746190432485970c4e10a42f689f313fa191c504561788aa316e50089f2954b16442ce8c5b01ae2a92b0ac1eb18a5583e0b9810f1c3958360f58c58ac1706bc4565319811648da259c66b09664c644804c23923a244c61156098376198a938c40724e155c63849570a62f05cc98b5607a5f21c2ab00d1d1183d46be0da91af28b11c86390853c94eb18ec919444b835e112c53a55e387ca576631f80c901a2521c0439197112a05c445755718c7614aa97bc6b525ed52ae36f8713295555ae8cf919322ce1a444954e838c22181430c860b25f20a04286870a9d033a0477f82431c813a060fb824f1c8137367418dcd09f23a02702cff309f23812ab1c4f91ed9119623289e2a84719d4a11483588da043c41a865d0cc2162c30c81d6aa7b5724888878d0cc5549eae48662a917028c8a2544193e60bc499453e5a8fa28ca062d1790e3a03141545307970212d45c352c58bae0d3a90ec177076a069c0d1805f27c9470ea688133061e0c4c53f511388da488a850c8ff10e601f283cc67728813f6e0ba896e9ed755ac33140bf817e06bc0884f338b6e044219dc22d032a0cea786c6bf2ae12d5e0b88b5697a71c2c3da8bd29b833704776d11d219e1d548684dc1a1a6436c3b590e09b1704b40e74d019a024c249838fba9a033c847ac82b11e1932ce31886e695532aa44594c75a1363d7c1198fae978b092c11f8efa96271b9438b8490925b32cc496953c95cb0dd47994ae386be242256fcadf06b20dbc79a4adf9e820d8c831472582924444223834e8b4b169425a872495b7326436291f2929700bc35984f90bba12e44a586fc8263065c01e827d02625432569c913118645942fc881c95930f643da83b094eb070c52fc0432915269e0bb83b08beb4284860836706d23daca938eec874f17d445983a71592269c52f85f507ca29d455ec447156721342504a75874e2b2455485f4934f0e9c56485f5134e29d4554c1b5109a1feca2c88ef0f3a44446804a75916617d24d3c5f5134e1a5453a45f5874e2b2442685f4828f051c0ea45f5874e2b242fa846b02ee1ed41ec95ad089e0ec48d684408beb11ac1d38ac914be4544b07446b8bea11ac53a83a715922a6e22a922288d717d45598aa9157a10dc0d68abd074e2b242358ae50fe62a6c23a808495370e9c56483e5157a106c54d884d150f0c8425245f58bea29d452f89a7874e583456445f59566297c0b68aa9077a2af419a83a7159217d457284390f5a0e3c466897d242e20e4b0545f5874e2f2c5644085866a021490b43a790a2529457181e914be488c21483a715ca17b42fa4577837615da4d2cbc50d5915de230913c88d747cc42489a70f6247448d443a7908e2b8c3d88677294a06bc0b983a71c3a11ac55e8ab315520cd42bb8841018620fc6c5494588d2278a396c56b126117d6559911315662b8c2bb8adb0f5a20f4396861f0bea17c431486271626297c5698adf128a2af490b897d119a449455449458cea269c3fd88b3128a010c0ae95c922222d5caf149458ff606d4207846129491cb62bb8adb0b4e1eb441e8667134a191c33f87ed0fe61fbc4988933157a230c48788230e824874395872f0e5a1d5489b8813153625143e687d1053e3f6a475c7fb036a581a2bbcdc1159215dc52f81e92c01207e230840e8c8710bc41d83b92ac6485a2bbc0df15363704564831118ea2b9441d86431552107440f857711d62acc21983b9213642343e6880d05ce424c84a8755212d23ae06f8dc10c862aa463a8ae5159220ec54d8311083a207c475879d10a2269c3da92c5043e05ec23394a48aef037c6e08643155231d45728ac910762a6c188841d103e23ac428863f203a40ec6b28d6707721f043e6880d156640cc81a81770eaa1dac30e9037206215dc96b85ca91d72a6c564841d06222a1c19895d8903f1f441f391c28c87037c54d8dc115920c4463a8ae51076190c1db83df07ce2aa45598a87066210740fc843309263c844759367118644dc90b8abc8c8718fc63a8ae51b822b2441d80df1536190c89b8815157a1fb43fc87f7085e106483c87e70f521ed440f8ab3130623c4a49911387722aa283cca9b15920c444d392a1150e0cc480e83c51551190e428863f01be2a6c6e08ac9062231d457289a70e561cdc37388090c8644ac2eb88511b822b24a52867910b306bc8cc464395c618fc41d87b30fce1be438086ff15a6) (ReplayFast.packedGroup 6 0x4df452086650c4228dc51689a32cbe2914b3089d50cf2488c639944308521fb43238a0eacc328dc0f18a2cacbf28dc516944f03c62752a1fc67903764682897d369287e44ba640c6730c6e531251dc27b190128de6008029003a28dc0b3932b2616275251bc3e511be290cb2f8a9b13a9268e2d385ab0b6228ec51b85bf1345597e0f0946b134559663da96578cf205fca62563987ca51aab18c6590ca61872addc21f06613c361b78f0ca70b1acc27c8bfaa04715649744ebda04640c41a98369202a45d475e52b78e7e537a843c33507760e3a832c2cf0709326e0a895ba98b70f942524c1b9c1a305608d8dc8981f3cfc1b3906c980312b49cb4bff87c651d258cc1f10dbe251a569cddf04763bea24bc85115a631044fd8497026603c4b18449793f6301c9228c1b00e2454498580f1083e305406b9205163e0cd461b9255077a169c8328497210d2b4e5698b15a74a04ca569d65715a52c3e3f9841701092b4e482924501ae5964b2e924901fa2b4c58c87f317fe199c2d38b1503d22c3a58ac8510f5a191c9c28629256e2c544d987a518b6560a58cc1e916212b4eb1c87f317fe199c5698c9b16312b4e2d387f300e218a4600935f182224c43a18ad297ff01c45ff8b1711a6303ab2ec1732cb703f470e5659a48a21444fc8c19180a59640788b1cacb301c44699249182553ee2cd87430c912c3621c88d38f5a234c90b45ad8b5a2c32600c071242e260449c897d119a10e43d6862912a63004a7d8bfeac7349144288c1913e203c4b1c8b10acaf10a498f5655896248dab1cd3a52c71594e3d28810897f14ac29384bf238127d64f789f51e755946331854f24e5234e469895382da0cd44a955c79186244c3a1859f2b8d593e0518a04ac7705cc07e81cea24f05cc893563588da4c7ab08c2e905ce4ac29acd20f125146de0bf87b5236d49de0ef813296274d64433407192ee01c2467d1b324ed01c64679611162601c4b1a8475026620f44fd95d8ac6b233cb088b1308ea04cc41e81eb153d58b628f85ccac232c4c620963508ea233aa0bc175034d5026a0490231f3608c47a25409a8123c9c11c8efea81308cc1228f92919f50244678133162658eaa04c8cf02662c4c41e9630919f01c441b84a128122c4c4678455107258b2a04c071106e12842528b1d08aa0ca4a178b7aa6c30d3c1d84d49a82e352457551d189ce52da8d1c09f234658440cf817126c12c4e5899063a89604ca589c83f0fea20dc8e8814d18262f2c0998b13183201c4602841707720cd483183d5102147464fc8c1f23a2502297bc03325ed50263d88071106e56b458e9409258604ca589d64f163a01c441b945911de1b2c3d88c1f0f3a2c4c9d8564f889a04cc2329408ac8f008c0148183298945ce0ec8b7a908f2f146fa4749980a591c58644638bb2174c32d913a80e345cc41b8071108e18fc1ef8c1f0fea278c3d8867708c61d343a4964b0fc2203c36192972c9a336c2eb8e39069206c48cc564d8d561242b25c7a32c931e742485173a2e601c44f1846908ae0fa2b23c1dd16d558f601e816680e320dc53d8071026620fc038963cac8b13844599643832e1f8c294563983d204ca454c1dd161d01c603883e51152233e41c8b1e915301c4454962d107201c2454c071107211541f28b1f263e58e2038cc4100e22dec4fc825988aa107a04ac455012901c61ec807115523062038c3d9182610f41f28b1d02da1eb46029173015e0edc3f98335035a0e3c46588d1119e233446d8421115225f41fe8bdd104a0a4405980e303b21cfc8ae8a9d116a0ca443e830304261d743b2874304b201c407556418336064c30e531b83aa490c30d86612635169603b85a4abcb06bcaf2963f8086070a2d2c6690b4958de9b38337102d25962158964a2e725dc8b9518d8f5a05bc21884170fe60cd48c65173a2e6278c1f1813307ce58dc0f4963d826658ee41d8c40ac73079c54f5637826620fc58e553daa7a104ab19c15515594886b198597244158ce6178591185145ce42883e302660f9cb19917307c658d641d8132ac6720fc099563183d22c7ab17cb1f2c5b07745be517398822c742369408918b01548b380e9068721f4452401383e60a7445888c522e6004c1a151fb8ab247eab15c6630fea455ab14c6c72521573605985652b9a0a721e8c37b07a1589e30e83a12a75481e023920724e5589609d8330a143014401986b909e657ec08c90a090a707cc059805110a557ce01d8137016e527417495f32b3a0382b11c8e90df958864a786fcac3f13e4019872f17292fee01b8bfaac3b01740ca80a4abe70b94af9561b84fa00ec02f92cb032a0674a9d83950742053ca62802aac33144c97480a6a33b09a45e1479791fe21cc04046938d7e13e41278f0d112e226c8ce88e90f2e1a4c37e51858d8e011c26791852371585e8ee85cc841b00fc106561580824acab06c6170fc14c8e37e9323010156be1389366a97f1cf43fc91148f33177401b81430f0e0d943cc409d813a2812a4ac905246d4e8e0bb95aea5d352fc2664c6b8d8212e4633d2b50401316e29d949498971e9489d4c458076029a611d4cf23f92ab66118d88954f07944ff8b2c954b492c30e4a058c7e31124ffc1731c3a2144985816102ba16b450389f293fb20ec637472d8fe620822d6d113153616b462c81eb2616)) (q (ReplayFast.packedGroup 6 0x115e39f87431446115c41e4a35ac72285a514c43326ad287637d91fe942b1eb44e885bf08661d0ca95943494231ec494049a3900219dc4d14a0f836a00a489d4a0d8fe610e490f4a099fd63f1c15c8f1893eb3f947e082b91e2527b64ff89c893af035494b49c383c607ac4c549959fde40ec15890e492ab12b4a1a937d145d246e316916f28c512ce0f38a3088d718848a1432b91a61aa435586a50d3e12443a187530b92442a164c02910a20b2400e832b1406176c0b3885108d628c49858453a6562772195c32b059212b400e8029272e059c22981e1261626c2229c1e7065712cc19582c910a2114c4c389ab135e2f2c0ee898a88a712cc195845328d60fac00e86ab00521a7c1ec83e306a228544f6820f14120354af589fa88a70b2433b80290046114c961946b289e060c99745f7a25e4da41ac83631d2112ce195846b133a28cc06b846b096628a416489b911a612b45159397183e28bc500873f2c6512ce164863b0f6219dc4f1944f08d2591a195c2c910a211ac3f9832b146226e44ce8629096627449248a0d0f5a10e451888d30d521aac352869f01ae28ac33385f689670b24235832b137221440ee8a3086570074014802700464cac19584b3274a272c346c3d928d512ce4ca915113150cae995832b09661a344c584552562038c42888d30d521aac352869f0922166c3a1864918020e9a346c4390f5a18a43f9885111a64e9435486ab0d4a1a7c2fb86650b7d17de248933a89674cac42889ab274a2772195c2c9130e0b2499593a513610b2648d8851096617dc4aa868d07ca0fac01486ab06f60d441648a3b153626d419a89bc85931aa4352891b10a212cc2fb89550d1a47cc3a983e507d600a4355837b06a218fc34f8951136a0cd44de832b059126f648489c315ca2b7a164c9b50046009c088801d0d561a7c108820f04c61fb418185cb059226f451a8ebd210a1d6c84149c392120dac56f468d8d1a0f941f580290d560dec1a8863f0d521a9434f87cd0f86129423a832b138625444da89d5866a303cb0949c386f64fb40c894c51b2a36341bf8d3c8d1b0f941f580290d560dec1a8863f0d1a067c51d89c30f9a11d474f89b493870fac01486ab06f60d4476689b5940e26440f089c892ab246c4aa861b109a32624aac91b153618fc1f281a70d52518435285f70ea60fac01486ab06f60d4434f884d094a0c84192820d13ea4cac1f580290d560dec1a889c52bd6272248dc5f70966214423588d3095a1aa435586a50d3e28c44ce859d123627440b993e50fe61eb421c937d145e18843328491243d246e0f08a308bef12cc31f885108d617dc518899d141a5964464c1e113a11fb60518709282117de42883eb0bee284c22787ec8bef12cc1f5801d0052009c01185f70fda26540f09223139520f642492188fdb0f94355802902ee1ed49b045f7803a00a40138023089e26540f08455139512ce428846b11a658e425945bf895a4e5c4eb44b3895a1aa435586a50d3e28c49cb8a2f0b9e188433285f714524e7404f85bf0b1a504451587090a6212444f3947b286a4f945198931126a05a40bb89e30fea21044648913096628342148a010bf2421a2fbca310d521aac352869f0922165c2569397145e19949c78933121e035c5159439123511ae42885f70fda11ac4aa88d3138226d441e8a49095e175431f907914260fac01486ab06a21aa4352869f13c6210460f82e7140e12441dc833520da406c1f3831713d520f629881ad0cda12b435486ab0d4a1a7c3f9937d148e020c4bd8491107926d62358a3f08d617dc3f681df01ae26aa2fbc46b12aa17dc217842b141e1ec44bb89c12cae26d22fbc46b12aa17dc42889c08bef11ac46988510bed26fe1df8317092517de355869f0d521a9424886792886284c4bb8a49242e25f4466863f02e653143d48e1d140e03f458791251356167c2fb47ed88d621444ee446b91a611ac3f681e3095a4e5c4eb83eb107e18fc00e86ab0baa00a425780270046166ca1a8931118620f44ef907910820d444e589c9082e337241ec42f14391fb6235895503c626c2235d44f08d5191e0f583a688d720f44aa88d3095a4e5c23589c3137e10bc32394351262230c50e46478b36234a235c4ad272e20f433c83eb11a618fca218173298a1ea49118e1d18e610a43f680fd13aa191c0f5846a8c8f234c310866503d626bc2cd864693ab285450889950c4219942ce921e907b513c41e497782e651f241ec83d12aa270c0b98e1d01fa07ac4d749558d561a7c4aa86a90d4a25dc248495583b6255442889d492ab25544288a391306485c0f48a44947312b49cb88d310a251bc4aa842f0cda23c40f281e91356280c06a85cf13f2290c51c84d7146e29162f68a12948718ecb2c8a130782524a51bc16d2556485a4aac95510a207a45244a2d87ba46da50ec7f30e862082501c4ad1405283e5248c811429280e9cb8a4692ab076ca2781e912aa27724eac1e913b926f625684b10abd234e469965f1489268e0da91a091a7268c4de8a37145a2754b3089a3137a28dc516943f143a10bc5218a0f11a6280a521ca43190305fc3da8c80acaf18dcb2b543f8ff650fa521c9a3137a28dc51681e91485598651b8a2d2cbe20ec522565f934626f451b8a2d289e27560ed89d4948306d423749a39346214452149a3895a) (q (ReplayFast.packedGroup 6 0x11cc69f8d470572174c52384f915c7473c6a74adf822a01fa239c4591a5a196c32c86570c16183430782e329820b8416f858b19d2352c0eb841108e6071c5cd8adf173d11ce22c8d2d05be0b846a58ce9038e116469685d70cb6196416f84110bb2351c6a583ed1a860d4411384730c1e0b840eb860b0cae0b8c2c58d590c1a53045718bbd103621346ae4ae388e60ca4192860f08b234b4170865b05be075c67482e31ab2183432c94c10aca354456f8b69049a092c6aa8cd10a3e52a256fc4591a5a0b8c3a18d5888e7351c22c8d2d05be352c239865b0cb2183c17081d719d2182c32b82e30b16356430694c1038e2b6e5d2874317552af627584f909f6353cab78d50948f00c451a824503fa226443884591a5a1d845228d5905f633a2522c051022e01fa2d6c1e903c616b45b5445988b228d61b38d4688b311641bf8d430bae0dec51a445988b2351a51fca3319d1116651f889711b208cc2e985d9090a11641e68cf9030a4b6a22cc48508b1290e0c68080947f08cc2e98a3f0ba61b0435d8d4f239e355a51fd56d03fe00e46a791cf145728ac6a34a3980aa085251ac5d9069928ce01d85d50bb202dcab94a2f9456348c15b8d0494570afc1598d5694531804a804a2383b601ea50fc56514374f14452887d01d526f62e98662925b24b42d485a715a924b656785b119750e364968a1b071a3a4c1b78ee6921326f456f8908937b2b8c4de4a1b925a0e341b3836b1d39286604085af00f5100e2028402942f1f3440a4a1587ba0d2a509c8430d0d1e6e27c8e42897313e425c4037806e1e6a507c61b2bf1282e400959a940700cc5ca49558d8233f23ccc03912a91af635e879893db0ee48c649e5811a56a24efc03918d5277635c95fa93a71ec456d482d8d7620b2235c66708d526c636089b08e4b0ac439249d184963c324e6c2832bdd272e35e8bfa938721341fc49bb859a0e12476c2d326cd031e06388ec92e319544b845438cd2150a4dbc43518e126c601c84ba935f113c9f649a38f661bac9d8497784520ed23dcc8030f71257e0c5808092ab1b04993820091a7011c8e7855d26924aca41ac6bb221d1c9605993e88d173d1c1218ef88c9319243458f27047a3dca345c23704624132324cfb51f26092477f45f98cf2198c30781d08be74d8c53085a91695164635d93a88aef18f404c81a088bf08c408d831d117e45ec42e910f0d16525a22cc1890799114e3a88834889b0f9431f895087c3181c8d4432b87c24a92164c7431076208a073c85101ce0b24510832b13462922195c0e7089a28c41958452889b039c19589dd0592288421a8459140611342ed8a0e88b327740ef89ab01aa284c50383b900521aac1a681b5003a1a7c4fc8211083a1feca2a840f0826363c69382d90fa25052226c7b508b6510c9d183df1b2227ac1e28a0686570b240738851287e2882073c0e706561134a1f82c91446117c50b8459109203f498d445f92ee07a44db444d8e4a0cac226857711a60b24a3c85910cce14c425687432716117c4118429272e287c32480e3256115dea1f832a88bf164433385f30bf219fc5fe9164889b0b24a1f8a1a8657039c392844d065607740f1857686571c94073844d05920cac39280e712aa1aa435288d30b22113433d84ad0d561a7c248845f03ba078c4dc8a3326fa49645178937926250d222fd32b089b19ec16488d30d521aac352869f139a124422f844d0ea6277c3a1884d1b8a515222fc029003a008c013845f1396274c469895f126e277a4afc6ab0d3e19ec35486a50922164450a4937859225544e6445f8d521a9446989d3059227344d789d108be1d4c33b89b088bf1aac34f867b0d521a94248859108be277c3a185bf0c9250d4071893712be530ca7989c69363510c0f489b0935f0b244e6899f87b22af22bbca2b2c7226ea22bc253049a3762195c1dd03c628d44db40e78e4a115c46985770656039c33d85c90046009c08888d30aee167435486ab0d4a1a7c2488e8910821d4c74387432889039e07381eb13a10cae33d85c90046009c08888d30aee167416486a90d561a9434f884d0656273407384911d110cae426867b0b92008c013811111a615dc2ce844d133e039c19589de933f1674679945488af1c94a1f84568adb18ec291445791a615dc2ce867b059212b400e86a90d5612bc352869f0046172422b84910ada286449b863b0a4a148c4af86f90e1202944f289770632471c511498b8c7614a22bbc8d3133e164416489990cf612b49cb83a712aa26bc1958577109a26722bbc6ab0d3e19ec35486a509221644a1a8743126e257ca6181e3131a15dc4c549558f622104940472581ae1c944aa89c301ae2554995898a9387270c4ce4955a87e28fa392ca3f096217540f081e703d61c94a2889b08e4b28fc392912713a11c9634f801d147e037c10889ed134639241f288b313be234c35486ab0d4a1d4c3a18f3b0e4a2aca2b6c6ab0d3e19ec35486a5092212b40f39435136e4df450f44578d561a7c33d86a90d4a0b2424888d31332167452189b708ae24c40f58a3912a9115e26b86ab0d3e19ec35486a5092216744898a0b0ada115c0f58a169417230c489863f01c6039c4e689772cb24c5c5118a0b1452285a521c1e7133128fe06b82c9133207ac50b8a3903ce26da51cc2c913322a6c41ec1e11399) (ReplayFast.packedGroup 6 0x196c2ea85d90c1e00d40ac8ce9039e002c69f82490236303c448919f276a34b4135805f019629940e387611a960be46ac400b8cb6183c0ac81cf19d2002c6ad8a2b0cb2195c2ec860b0c1a134469682e31ab2162c16f83212982352c0e381f5242a10545c68ada83eb352c01a832d1aaa1adc51582ab08b235141bd83951a860d84102889112d607d41f68d4689a305646748035065a355411b86dd00aa303c448919f0431056651981d08287010494c400b801628ac1558035065a355435b8379040a074451585d50bb20564696805f0195002e51582ab006a0cb46aa86b706f208140058d4f028634b40acc32d1aaa1b7411b81d11122467ca4b8a3e828717542ec81d10082017c01580cd1455002e51582ab006a0cb46aa86b706f2081444c88fd112e2204448919f03a211646a285d70bb217744e584eb0b2e08bc1358d2d02b2002c0a1922523ee350a196c1d114560aac22c8d450ba60a0c9ca8d4f00721b0419684d119f21f546ad85dd06f2081444c88fd10c6272c2758597815a06140ad44d183a2174c22c8b9f1a8911ce32d81c2865b035451541d1946a288c1968d5119a220bc674811900a2182c32b858508e634fc22c8d4509a209fc0e88031181e2a1454488990b2e5522511ca2b08e60c8c69f482f99a211cc69f82e11a5a08d4018882e865b11cc69f8cd100620cb41708d2d046a20be6078891233e2ff2196c4731a7e07446688a2b08b2351432d86590c1a183c6748a23092a126c19681cf1a9635744178115038e29e441c8a769447334426884731a7e11646a2827f148e28d45114a4788e604ec69f4a3599a211cc69f84591a8a13445718a8089a333446aa8abd1aaa11cc69f8a2b146a35442688d590eaa291a51ac4731a7e300451544d19aaa13446688a35022a33a251acd5509a2044c668824f03a228d499044d199a200c41278c0f113221c42398d3f09a201fc028805319d20b8469644d1957a3342239c4731aa213443b38d5889a311cc6a884d10ef23552268c6e5161e33442398d510062091c607889911fa28ac2e9860b0c02355c4ee8d4f0d8e011c26880df295d11ce6688473157a2b946aa84591a8a2ef46ab877115012ef65ca8d5495cb33442398abd1aaa13ac5de8d5888e733441238031181e22644388a4519d2074422c8d45025e11cc6aa8a35264235643b28a818fb6357251aca2b055631ca239c2470062303c44c8871148a33a4448919f0ec2356417d89291a590746668803103ee28d469f8247181e226443881d11aaa2af4522847319d20a2417d87611ab111ce6688a351a7e11cc0188247181e22644388a4519d22b94097812115012b9651a8d3f19a207446aa85d30c16180429491cf15c9074669f847318e232046ac8cdd0b6e170c0188247181e22448cf8c811ab2561469684591a8a09b4375889910e229146748065045a0e6c32d860f016e07440884cdd977a34fa640c2470062303c44c8871148a33a417d8d2d00a6048403f4c738a7e15643cc8d4e98e313ac69f8bbd1ab21b945878a2b03ee0b525dec031048e303c448919f08b23514ac28d2d04da1bac66f875b1aad11ce3008d510d121de42398d54946b28ac22c8d45177a0c7c51a4c018ed6291a5dec6010936480a51accd108b235146008bbd146a288e018865b0c1e303c4488899233e21c45fe8ce9039e014408a8a65144629fa607ca2b055611646a2910f0d7e1adc6ad87d51aa92ff617482e11ab24f446964bbd94561964a9b4b958dca2c3a571ca2b046a34b41718d590eae291e1688d56945711646a28ae314562ff46688a35849e1f6c6aa4a2b88b235145158031006a33445de8cf894572e545238a3508b23514600833104fa334413f8a2b1aa93006300813b0d0528ae5238a2b0d7e28d422c8d45066209946078c711a592af62e98abc972b11646a28a3518020994696827f1aaa2ff46688a2b0d7e00c45ca8c0f18e34d641014c6ba33e24a2607c3751a8d30065fe8cd100622e545238a2b0d7e1e4451a86590ba6351c40a8375239e080c1988d4f1132044c09d812d10e2354467484f327c12ff65238a3508b2351413e8bfb826e0cc25cacb9508e62b8a5cacd55046e093c6968cd1145611646a28bbd19f20de45238a350cb6183c5ca4bbd8ba62e7e2ec8b9b832e58f25cac2e1026e073ca164b69846a3cf2501c4f914052b8e51587910cb22042523ca2b0f2228d422c8d450cb2126c4084a2b90a211646a285d30cb6176451583e5227528ae51a8a2b08b235146ad87d51aaa174c3e88d5d00e2473c5718a4704fa0cc2523cd4f1aaa182c3008cd10a5213e45238c5f107e313a523cd470cb6196420e841b148e10446424ae382761dd46a84a2b9456356c22c8d4500e21f446ae4a359a7e28d46aa82491a8e0ae422c8d45015e0f8c2448132948f11646a285d906b60dd46a18d5b0726485251acd47057201c46ae847388b21f6c6a2445988b234b46a384731a7e120c15c8245148e28d444988bd15c60c72587c5d70baa1b0c95f4ae39a7e2b8c674812114663342571c113022e047c6688d510076017c13793f6946b11cc69f82451a8e0ae451a81fd03fe2b8c35d8d56948f11cc69f8d55148e2b963b68d56948f11cc69f8245146a351c15c8d550d6e07fc44988bd0906291c6688a3319d2046c18e4ae38ba600e45714a479aaa)))) (q (q (ReplayFast.packedGroup 6 0x56b251ec32114792d2604f9466947b213496948458d921b4c3f3456b8b16039a24ec59b0ad511361f1849c81e303c46548d8d176e21446618a3d03d237145a440f19b2a2edc4228b4920a605cc51e930b01e25794066889500b61132422cd95176e454463f8c63108a33146f98c9310a2330c41c8b0c9b2b21446618d9503c20e9a6f9c851198637cc654864710a2330c6c68bb7147a03c40f48b489be721446618df3074e390c5db8e4903ce2d22721cdf3074e21440f08cc29be728f46ca844b176d36564288cc31b2a28f4af14d9583ba2d22422cd95176e3634654885119861fd442281dd03c22d241d392c310261b2c4228c1f07ca517494b4d959b2a2d245e58ca910a2330c51e8dc583d603c41d34d959796214466181e91951363e0bb83df2975363642881e31985357611b8df2919f0ea41d588ce98cf319c4d8478d8cf20d341a495c90f1a58226adc03f238935669178dde9aaf01148e44d559c6e3d7c12790de9aa3109440b4b059aa20f1c1dc8b049aa32f641de8b069a9f3ae48148365201d34166969039055a3fb2680ce8d06ee3cba4fac9f51a0a0acc6804d059a0a3d5256dcadb20da3cfc1b7908a9a97034404f863d247e5584a6d44d19a960d4c2684d4ba0fa0da47674adb95b63d3c1b190b49a8f01146a2d18f10ce205a6a1c2b31f7d34fe70682b31bfd34f675d82ad1d5934b615982b906e63a9a682c9f5055e3c9a680cfe5055a40c267ed4f719fa553c81d4cfda5be0abc7984cf9895e12c42c180e699d334046748cf9055e0af478b4cf99e560adc7844ce99a024c2415f8fc499c709e48ca4cdd81763346601951f10253206302960c98e7303c3564c71817653fa621c6c11e7930ae6158f411fae0ab480e4c2b98563ee415c8f0a98570acc1578f1e981f1fdc3d088108b43488461d8c330b4230aa5acc7132b9919b6336954c96072c0c5ea81dd16b126be4d783b2959318fc88b8177088246b45644c01817650625fec9f30a590ed60bb914b043e54b41da81492469151e2d184b50a8d1d1e51487469627453c5894bf997f23aac7ef83651f992fe65fc8eb506ae3f525fcc37106b23aa2589cb131bf12f460518709051d2ef61319194973f2c3c31f911696a714c42a143e187c2480a5a6c6850b8d102e205921108212a0e2d885a715052d0e8468f5116860dbc1b690bf235a3b6a5a1d08d1ea20d54837482b8cba20ac2c54b219642092c1288f28964340941238f46828f05cc0a3920c8353160c2c2873f01c606a44124b0f86960f543c595ac96131fd4420881295cb05cc0d04ae388aa483247cc8f90e612b6e1aa83591f11120e2418bd4957b4cb455e8adb03ce07645d44adba65a079455ed32d157a07a40ed8a76957b2b2c0ee8a6e954315ec2e3447f903611fc63d4a9380f60cf49e84a818d6e093c8874a478d324ffa3c7c79d0f1d28fe318861c946b10944084a2b8c761492511c0e722d61d4a4b5c2d51a0201c23ffce291c020fcc70d47fd8ffa1ffc66d933c92bf1b748f7494b871a45d44844863a18241f41f98fee888f111c6fa482f844a0ed207bc17301ee491a2eec0210036068ca9a819e8b2f10ac86044d186ae3ba2241cbdb066a2f82223c4471f4d11663f38a3b0719012602491c8888f093c77d44158bb24b121f6d45f01cd0dfe2dd92fe865b1184549432b8a26493210dc21b0492091c671421b9996095468f4217847a4ed2103c8d91145056636f82168197561411d91e08017351c32d86590bae17640ac841108260d341c98447019634fc0058d0525c6355c195800b1a0a01140658d3f1a8a120c2e985d919a207440b38cf903160da459141d18c1e18040d341598bae17641a7815900163414306860f008a07441d983ed04c647220e8c00b1a0a4b8c6ab80450196086c69f41598bae17641a78d431a8e002c68285d3008a07441a9835d02b235141038cf883a3175c2ec834f1a86002c68292e31aae01140658d3f03a2351410dc21b03eb09e48e441d1865a33440058d05008a032c69f825103a247240fa41d19a8e032c69f832d19a2002c68292e31aae0af41f682631a5a0dfc09081d087db032c69f800b1a0a4b8c10d8d56865b032c69f800b1a0a4b8c6ab832b9476086e3b68d54840f0f9c0b341f59aaa01bc0058d050c1618048bf8d4f0a5213e45e841d1819634fc0058d050ba61764307860109060d4c5fc8aa11886081c19581671642062c67c40cb8016341416680ca82b3002c682835d06be33e4abf8d5a8197002c6828159066e032c668800b1a0a05648b78cf9005e08bc12e827104ea34b46a28d5500a61b740e88d4f09f2257c435919f04360dec1bf919b1a850746005914f1a0905660058d050c1a18046ad815903a209c413a87e683a3002cac58d0482b3002c68281591a8a09c40e891951aa9074667c800b1a0a05646a2827122fa353c2ee80cb0c1e18040d0860b0c02032c37c852919a2353c27c85d3030e2d0a0acc0cb19a233e4017800b1a0a174c3078601076e062c0d28159045e097413a8d2d1aaa014c36e86b31296353c4b384eb264505660658cd10316002c68286590cae174c305860d22fa353c2ee8b09047e34b417082e3298235642c58b530e862d32065c00b1a0a4dac00582cd1a09002e2e985d908b235140e8800b173633e2005c32d1aaa074451584591a8a) (q (ReplayFast.packedGroup 6 0x552c65b843d18f1171e26d829f1fde33242b082ab036a0b9417382df1cfa43a4a6f8faf00aa57a466481c3022a54e471b808f0b8d18ae86b8e37014617322e3c5cd1c8e435a26dcdad1b624a1226cc2ab01c1132e01d950c89070aac19843c7a4fa437a0b4c3c7035e05a490186870c1218d40e7812f021e171a0b4c3c702d2039c6648453920a596c0bc923686874e6465e85a3198105a61e38453120a539407f861902f259542c283c708a603fc0d79243085239f4a72817f02e605a448281130ac2331c0e28dab1b5e16e44158eff0906132c524862b1be604ec81d8311062e4c9458787ad242e25f446689010c9a136426d9497068603ba6f9c3b71be60c9c8154a4998fa32445868c5e8997270491c8c2709964332241ca4909053bfe6558a31194648e46138efe9057186c30c8dad1b6220ac9304453a3ca114a723d16122ad114e2298cc71e56435c84581af021e414c73e81cf023a182456e8e4722c3168c496512d8b462b72845ccab203716a45654f2b88a6331c0d785cd021e414c8f2901b1cda391e92181cf0852186c8458e4703ca3caa845c3b7257a37ca723cb35166229845aa8e47242d406e087905323ca323463c8b3d196e2c3462b4cc7a74a406a241ccc72472309c24190cca03733240d793109e572afc5738ab5161a2aaa664c5c921ae2b848b0482194ae2cdc03b8b0689972d2cac68b448907332425a8cbe80f301e456a43fb94c201dc5a243c789060fec4288abd20360f1ca9f90c108de0dec845953f2182044c0ed8a31191a32dc3f98f2b2076208487487430ec21d6c65890df21ca0404aa092d10996204406a8a472451132e6518cab0f4a132c77fceff19692086655873f05e620844bd9141225a205c06a8133252e1b3c67e512d8f221e9462b8cb502aa189497d508b878e54fc860846f06f62af40898b3d16aa422c795c2e705b20b9416f90e91fde39f47d787410e8601540598f2b01d5422e81d902b062e0f7458543c7957a044c57e8ba9173a2f0421790c108de0dec845903b062e2d9c1ee8b89078e426a845c2e705b20b9416f90e91fde39f47d787410e8601540598f2b01d9406e55e87f5183e2c2440887170f4644b21fdc8512896120c1fd92e5065240ec25283e317c20c3c587c0d518310fee8b28b0f2a2e06b48c683fb065240ec25283e321162f6c187901aa11706b40428bd52116406e06a901a87f71fcc0d692e7242e02144bd88db07f62cb40ec92eea31b4c14194903b094a0f8c5fb830f01aa3102587cafd173a2f045878b92a2cb113c1ec84a0961f2c345c44483a3ba120a003c0070cc5120e58784831b5a36c431f91652a7e4304237817728861ed45db91d707be18743ce87a325f210949148813236206cc8b495b107661c2c113850d112a45228b2c63f1b5a36c45d48b9d178210bc860846f02ee1ed45db91d722ca1e8c97c8b49226945965dc8dad14ee16a486b85cd2b7a1722587c63f183e1ec43fa881310224e443ce8cda89070f94a409165135e1284252832505be2c3cb1b907d18ea120a8b5c03b24e545961f28a86a2c32b742e48cc10b3e435a8abcadd0b9a32ec2d790d68b8f121c2e390d6a29710bc536514385c631d2897ce7d264243a288bd3ef1745442e155945921ca3374b0150bf855644dc40a951f19d12e7e3668551173d42d611d8f06a1170c3c426903a92ef4b5c2e647bf8f7e25da843cf59210b0d5483b508398a212d46274b9fa3621cf256dc84d07ca18fc4e187a516262e7c56d4be597ca29fc03c8ac297cb01d40398be4a0f344448f6506d981e0d2c83e502388aa4c4408793548253038c094482f8f7e20ba80dcc13180a021460c449d8e861272164c43305913f7e0239022810b1fcc0424fd599f24d3278bc6091e2d363e3da8d8e89731ad425c4135826a4c82507c60f141d0f8642183e0950300c4540478f8f5e1e3a7e6c2cf2b5d277601989dc93a721244e94fc7808e47ea7e2c63d2c89151633485449f730334a5f4cb38f4a32ca061c6770185191633786448337066cb214b57895a468a4b8c61516ad021621c8084833306644b848c581662312740c06f1d013e2640291ae9e7f087c19382889e135664418c5311e1115ae25784b10ad51ff63fe88309e13163c9324df39e1237ca795c34304390cb60dd832c9c7338e466d49a5a2aa26924bac43312e93c5e30d91d904da1f82630c59b18c13c362c280e69e130f041e58bda81e7039c0794eff896a43326cacd9517b60f1462349a78f6a269a377c6ef22ad3be69838b829d9f1ed49d14ebd821e56aa6c2cd850c3926fe1e189be9d731b1c3854eb588ce57f242ac7e510aa1fa2755c6fb0a01135e26b858f09f911ee860847b21353aa636685269d3b44cc1a64e9188da114c99480e717f9114e2368453021e186c0ea4e87a3521cd48b04e438a9e198a71ecd5705a9122e24582d49be737cc59849ab935607a44c34df3877e2c2a66dc75101ce336a60bce3d182d37161258f209b2b0efc1dc8bd49b1b0c6c18b8a88837306e4085802a998b08c47aa409f8c7a027cab24cc381c64ada654c03b0a513266a6f85c899271974408414788aa051a0d4c1ad0fe610ec0d44c7fa12a0aec7a04c638ebe40ca564d09b1dd213441b8918121d526be0bb83d70c7e44d43da8441109a32643f291ad135e2b225dbc3df0f6a) (ReplayFast.packedGroup 6 0x2cc65c80eb09d621e4437807c8a6719ec28480e10be6011c31e93930a490cf671b8f5f0062102c168830b0e5619ec2c6813b231a17342e484eb09be0cf486f85330e7e4a5c77b90cd0a52187c1718faf14061df49bd935c8a6738dc01884eb09be0cf486f82d10a661b2c77b90eb1022433432e94df016e03840218ee9129b57b495a93848a670b446d68db11f721cf407091b10086011c0d793330aee29341928abc867b0b446d68db10d864a5c19f90e9236214e40e082e11dd23ebc0c3805327a20cf4040440ba5c6253486f840b01aa14cc86b895f8ef240ea4a6c40b01aa14cc81d86c321ae4a5c4f04533822638dc81d812f1cfa14cc86f894d0d9a4a5c767494d9ebe38dc028903b048e00c4866927d148a325c4358cfd233e085c3b08faf05de43a2299cf5f20761b0c7e3873d252e433438e90e90d823fbc67e8d312755102e71b8dad1b6214cc205894d0a4e12b402391cf0d9a234c27084e3228e46c4639440ba0763d7c361894d12be13ac36190d7048e2a0c381840b252e036c51c90cd095a46e460791289473169c3cc49e18ece43a2299ce3720763d7c123867b0a66437c2e684eb14722a041558cfd18161c740218ee92bda27848754a39848e00c444c8871148a1d8489745339ebe40ec361853312bf0aac66345339f8e4334360867b0b9a13ac2c6824700621cac9d489df0f32224444c8665286a467c8c98871126629144878e7d0a924c8429990e9279256147f788f985da3eba09ac169026a257ca9790e50cf63d7c51c8acf21ae463c33d8f5f159e435c01d81372a0e3fbc15a86bb0e224e0c86680390a82453c27588f9096d2b3e1178137007636b46d8902b21be093411b909b1f5e5874965805f033a02a4a9d850b07430e8430e4a39a1ca04dc33d908121ae4684541908121ae00ec09b95071fde0ad42758acf147243328d0d0d7229f04dc2845081807604dca838fef056a40ac86f813d0a2643348409160a057147c09e4adfac3a02a4285851d2c4d265601d813927ed257e872903b026a257c09c86c692bf439481d813502d2257c4ca86c6959f15043cc49958a3e25524afd1a1129b435c284c5b1159d04d60b48135008a1424166894d045e08224a6c9bb1c6e439433d8995129a04ec29384ad214e18bca7e9238929b43944dd90df059a0114a8380e11fde02dc3888e7d12be25347d7961f229e43324afc0af04ba257c7d74995932a044c09d812d21ae39f40288ade932b0b3402280e1016e39f402885cd21ae046456f4509826a011471b81692076142411782552392437a284c50905562c3c4ca4cc9855647a2587d45919b92b7e3c28cc9219a00cc9d389dc8a1340ec872850912ab1db486f451ba1ca437c3b6903a8a1343944aa903b008a38dc33d8fc7219a00cc58785cd09d6142473e8a4510d6464c3928ade8a1319ec71b85cd0a3614242758fc7219a00cc022932121d240ac7d78263191140ae0299585114a21c404081e700fd2c3e06a8ce3094a40ac0994adfa54e3fba09ace3721ca05a47af813520762b7c36380310576091c2c8889910e213ac5228e7d0cf604bc990875b21d12b7e71b8169026a3d7c872895520760aec1238591112622f444c8871006205a456f8113025e39f4028807b03d20c7256fd1a102d1255681d90e50d8f1dcc86b41359ebe38dc8728135056a3fbc363823515bd1b1e8728f5f026a0ad47f78e370d8e2c3c4aa90d6a3471d5486f49558276541c02390cd09d60b7487482db05ae39f47d793c512aa227a587c4eb056a3fbc16e90e900620b6c73e8051023201fc435919f278a2b7e16b8fae8d8f19ec36390d702761732363c2dd21d21d6487241359ebe38dc018867b0d8e435c09d918d0b222c3c44c8fc710e2437c8d184eb0eaa43a409a8e7d00a22b7a8d1d0d7234319ec2e6518d9ebe38dc6d68db1045e355411a824b1f5e426c2e485cd0dd61f7c50784df0f961872587d0cd21ae04ec33d8e370b9a13ac58751618eaa43a2587c201113221c40189161161e325a8b0d1611f5e0b8408a8e7ca2c3014c0f380808d8f3d7c71b8db10b1a458486680470d8e08bc6aa8235049658a428a85051f5e426ca5786eb141e1f2c2c046c79c6e00c42c8889910e216c48c686c7231f1dac86f518d9c6e4a44275807f161f01440298b0ea2c33d7c71b84f30a821e6411a8faf0eb20b8c87451578556453a106c6cf059e0832845c2ab26d5420609a82e31cfa3ebc795c2371dff55ac44882009d9f1d848744e478556463a6f9c4f1096d2b3e2d38ace827b04f42e64acf8b562b3a6c6c6cd2521332627d84f321be58a48664cc78e7a1c7467e4b0f9cfa0b847d74a498f9601a251cc2810a26437c371c76b21ad171e1c08a3889b70e04912440ba1d21d9c86b416994f605a21e3c27304ea0f1a0b4c5c702d21a540b484db0b8e035426d8cc9036a1184087829f2266102a315d1511551016637180590431171e0b4862b0b8d20ae6558cb5096a328a315c0d509b5171e0b484db2102171c81d882b157a2414524862b21823b3c326462ba07624140b484db053e3fbc15583eb161e39f417e82f721d23ebca0288b110ba56143b3862a961f40ec4828b0f15960f9c8154b0f823e045c3154a4994ee0c6c5d44905920a0c6c18c8bea920b3634565482ba87a171e26d81b506422af42e3913c8c9b))) (q (ReplayFast.packedGroup 6 0x587214ccf5f046a08161718fae82d3054c058805900fa0a6471b8169040a3fbc1718faf1ebe1554168813705d239f42c890df0dba13dc56091668b231c5c36186e505020cc4741944b0b0a1d4a14ccf5f02a601f414c8faf02d2435c02980310a7e157486686c109e612dc47f8873024601fa102c20502a505a60b481538162016403e90e502a6437c2c88f5f059a165c9b58e368b2f0b8c7d786e30a7e156450190cc8b230b8c7d7823705c63ebc36e82dd1fde0ad438891ef05d239f20a9c0b100b201f414c8faf0dca439429f89bb1ebe0b747f78711056a16441179143046a38dc1748e7d00aa02cc49588b102a6165c86641538072054a1c4c9cd071116464dd8f5f05ba3fbc15a86e505d239f4ab588910b22080471b90cd0502165e28c8eb88a3700c49d4889910e2014c23dc12327750a6605882e300b102c603e90e9016211ec02c80b120ca0a6223dc47b21bd13de35b853f0ab6157486b90cd007237ca14cd0e90532437c058807d08f7156c3af90d685333d7c14c80b121d2016403e853f0d86146c7d7847b0ab6157486b90cd0ace38dc741828124a213bc63a95f31cfa159434384f68acf1b0401c823500a613cc5c593b88a93300c299c7fb036a466228dc6c321d214fc6d68db105c209a4375919d1cfa13ac16b8fef0166156c2ae90d7219a159401c86c1096e23d443a851b1c6e3a0c9f692cb02ee2f4a28dc051023203aa27bcbf30b62035c54244ef826e0cc4af98495061111ee058820580fa36b46d8847a82a7460c8bd81ef094e1b044d88015040a176c0a0815317363ba223dc8eb18050a6605882d100b104f61558b0e816343a48728059016226ec8d140b19ebe442c87490e50162468a09ac2cd22f902c605889bb00b102c687290e900b202c471b82810e1e36b46d88137026a3fbc14c8faf0dbe04f473e91ef18ea27343ac90d70713147c4ca80ad0f963f6a09ec05b132a04f214cc0b5027904d614082c3015e0b5c63a8135027b1d6486b4135826e0a0428f962507ca02b2058cf5f0d7643a402c807d01623fbc09a853f05c239f48ae88b710ca20b2058c6bb016204d67d78235275222448cf93d081630b5c02cc38921ae01644af90de80b304d41c490d7207614cc7af805909de1c5c1c4807d1b5a36c436186e5016233f417a85551806100c3fd8a23102216142578424816301f4058805909de0e2409e8fef20760a647d7823121ae14fc2ae803b219a08043cc8891112613acab588bd19c239f4141812b250618fc34482fd093e11ec768831c85331b94361871704de338417d913f053104f62778059016201f437286c30e2e36b46d8855518060b2c20182f5144604f489f828319c106fe2aa8c03080600ec218830700b606fc3fd919888631b0c02f93ed05da10c2277c3890a9110c601d8c03037e567a1c4c16900b3016428d433d8556082202cc059026b28ec0584059a1ca40ec36390e5207602c403e853f0ab243344aa8f5f0072439481d82bb0df202d47d78231106a1e6463388910c46467c3ad90e900b204d47f740598b1a01bc6d58daf05ea39f402a949700b2085437084ff1206248c1c482f3218102d602f826f132902c605892e301690a6617c8a2282d3156c03e40b1a1ca02d481d80b123d2255209ed03b08f6127c09941358e221ae444d88650e6102d671b807d016a40ec7af8247006214fc2ad855d21ae433409286c109e61e6425b8cfd11fe21cc522807f1cfa014c47c40b5a0764394363807d0a7e40ec8728f5f0d760aec71b8031048e20d43ad90e9112622f444c88fd112221d48c9919f1b5636bc2c68559219a12dc27b84ef016204d473e811700a21c947f782ef1f5e0bcca4b8215063a43043708389086217fc07480ef110e02d42b341359ebe40ec15d8e37048e02bc01888351122464c8cf82f505f63fbc7d782850e22014c1f18299042a04cc17e85968163037c03ec169026a01f4058813d041a3d7a09ecdb11b5a02c4168807d007604dc070833d21be02f405b81b3027a435c30f8509148e49a4b15461f8c3e435a19ec6c31f7104f605882d100fa00ec09b80e1016e39f405e95071fde19ec6d68db120562b3c19e813d0b92437c35784eb29be0b8c7d786dd22ce102eb1188a681634b8c03e840b01aa02c486b903b0a92374c2994549a1ae278481d440b80fa02c486b903b0076102c60580e119fa02dc73e811f0b4e2a5a205c07d0162435c7af903b081614ce3bc90de88170aac01d8dad1b62142428685210a6608bc122909b0f96102a299c50909d64e0c51c90cc8817587430e40b19ebe40ec01d872b0cf6163409c962d21be09242a48c0b01c23fbc67e80b1081643a494b85cd1dee13ac29945498cf604e4b1690df0492163439582ab05963fbc20590e92642173473e84eb0a2602cc299d0cd25d6277c3cc88910cca50d48c989330536243c38a8548881758b43b090de80fb4b8c03e433d85a204ec7dc80e080fb102c1688e371ebe00c419e90d700fa437c6aa84fb0d6e14cc089812d1cfa014403f886d11ee447c86686cd252e187e3af90e88a6701f419e90d708160b446d68db12132142429380470d9a234c93984e1245101f619e90d71c6e3d7c018840b05a236b46d886c3252e0cfc7638fb921d233e438d91b11fde06c40e08ee90246061c299812d246e39f42c3804f0aca) (q (ReplayFast.packedGroup 6 0x8cc118901c8a8317fc5698f20878f307c17389e285332fac41c8bec8413172cae185cc82a71b248d2406380c6037c0a988171bf60f1a0a9c15304120b8c02c8153041213b4170856b053113b62c890d90eae436a104c05900c6037c0388b0f12d6204c40b8209019e035c06e853f02a60c9423a87a309da150473e8bc51a62280c34785591d8d2f16104881709da215e3ea84a08a8357cc92080ad0612008c030863b1f1648a2276c20902a61254104805908ea054c192806301ae11545e288471499082602c806301be01c40a980d70a8225ac8ad8331045e14fca2c88170412156476384a709da34c475c86dd0eba1da45018f591fd2438473e803905d209f464b876f00aa459c059889f10ae224c0a0820323024212276c06310261fe402c88170f461fdc0a980df01ae0cc438084908413204c32e88170f4a016406f80d70662157c61287090d1d018e0318153137608241388dab09da0a526d5c15300c60b3402290991af2451c1e388168413018c022820902a516463ae876921c1018e03181531b5604ec17182e10b2232626d5c05900c6054c1718daa9dd304dc01d94e0978b205c6fd84750f4a070c5cdd24f24811dbe7eb9095056a3d02031c15300c60ca41908d79213201640388325102e204c3fc84750f4a2c3c212950524822e6c5d2876f0dca36aa5cdc5cd0dfe4e32496cee91c59102e1b790d4816316bc496406380b2054c2a08063027617342758b9b045e0c7c038896b01621c246988eb90dba102c10c4b9b82a6018c09d85cd0b922f14736833101b619d402c881710261fe43fb87a50f46196432e9505271a3fac5cd8c989fd754347f595e727613fae0ca87c524652f162e686ff0e0a016440987f90fee1242423cbc5108e3e625e2cfeb046a2f147a04feb9bbe08cc7104faf9f563d6c11a8e3280c7054c02c8063064e0c7c84c868f10261fe43fb92a08163014c02a8e7d255e325a031c1530a82018c0588fae8d1f1a3c3b7c76f0eea43627d7c8171bf618ec3d295050a4e148c09b803b00c249e4af880a48163054c2a080b100c536ae6d590d30eae4342058c15326da204c3fc865d0dfe02c417492690ea502c637f8cf9016136ae3b1876f21c115061618b0e80c7018c2a080d5102e204c32c86530f46370402c8dab17371d3c5cd4dab890e1a3e8688769219d19f6829867c80c7150406d80cd01aa51649b6881710264b443ea87c30fa61964329865d0e1646948fc86a50dd2492c4ac858300c619f623783088a8301640a98071066225ac5d280d1026e39f433e85411d8e1a3c40b454189e632ec5f785411b553e2e376963100ba54c40524f35a4f255c2639c6791579319e6338c73212608cc7ab4ee99eaa08d47d24ecf9eb60ad47f54ec797a6431a762cec5218a13ec7154ec589e213cc7174eb98d621adc7ac4d319a624362741d0cf1eaa093c7164e7d9bbe38c415a8e009c6f37cc79a83571d2537ce1aa836d1d8936c60a2819302cd31ce6398c66974b2e948684daf9b5e3d5c6ef82571e8136be6d7824b049a38ba6d7d093049e38826d5c2351eb1365e08a811d000935567f08f51056a42f2639c241046e3d02104c2cd0411111e639844692d725ac7d44d319eae0ad47f34c7398e608dc1218dde998f0f945264c979cee31d672982b51cbd31ce7ab8e2f046a3e9a51fc5d3147d319e7d38efb049a3e6260acfa51bea046472c4bd39ea60ad47f14ba59fca0ad47aa496b9df60ad47c543c7a2de070a0a9c059078e054c81987692069054e02c8153078e25ac6b28d670dca1b245cdcdfb102e1e748a68490971713e401b4adf806e3aea4b5d03512d61c8c3b490330dca592c40b4ad3846a38323b8c1231c191c7e08c8e62878f054c02c83c70ee2205c36988130fee1c7c3728a7b09210f1e40b87a310261fdc9b683c70ee21c7c37291a50ea6556c24843c7a8b225ac66e80db01be204c38f82ef05ea2b4c3fb865d26da205c3b886e525421c243ea8753004612bc14283c70b0913b636984ec95a751644b580d519b92b3e5678231047a3d5a567cefb04923e9a560c3e715792a968398f5506c23b7a3b8c7710eee4362216c42d17492a1633c8aa49493492c70e4a399a66365a4f0d24b03ad277e5f581e116bd273606a9194824b0bf4251411f824a38b408f8dc892bf0f749444955807e507a481c2ab1a8923e64ac83b29067011406f820888d311a441948b78c0a162a432d1dd0d0a02b241ac42512861fa430286f6905b02a4056863f1fb513b606a84ec8f3308ec7d3406380c60442398d19329551c960908c148e2b0114a7c88168e1f1bac3ef8a488dc7225448f46e185764362363c05f007604e456f461f8c3e377c12a8f568c3f09241238e2e8bff2b4c12382311be9165e09390d08b23197440944f78db61b7c7d343c7ac2e029a1c2c4eb099d049609281171ce50a6637580b082af05040ab420da2aa547a0b4d07706c23b8a0a9c05902a605a2102c18b289105a681a8757206d054e3b8876521c102c6968934280fb0804863405980b202c40a98169041a0b3c71b838521be01f4121820480fb01640a9816900fa083471b853f0aba26ec47690cd21be09741e386b525ee3ebc47e86dd2c4105a6058805902a636b46d88f5f02d208bc8a182991c6e0b8c7d7823721be1b0c7418ce10a421f2c30e803b026e) (ReplayFast.packedGroup 6 0xf94afb82d1007603842ae855b0f6d3a1e69b806319523f5c83282989a6f018c0df87170d861b9467087532b8a0b4494b4bf591da17fa520cf570402431240dc03f041d1eee62d87b7815a490431d80610a4514e60e78abc893f06bc52042c5895e12c478641cb9016198a0dfc1bf0396486417881bf00c6072c2b591a91d0e1edc3dd912b18061c745fa41bf837e1b241628329058a072c03181bf093e41941938298893f1c7416d856b1f9a127a162c4670a720c9403181cb058a14e416d856b037e1c746018bf50e6e156c477881b12861094a7590ea8a73072c03182db0ad60b140df871d0662127c1388538893f215c24f453980c6072c162833105b615ac0df871d180614e45fa827d0e6e127a5fdd5dd159620ec573453980c6072c1628331037e0a2c1f382d905b615ac38e8c0317ea1cdc4a1853924de2af25fac73d0d9623ba41ac01f25a914e630486190a721f8224fc835052906fe03192e300c6072c24f945b037d127e0df849f03960b6c2b580630e3a1b0c1408c03282604dc3fd88ef036a103c3c486ad0dfe43aa0dfc063037e0b2c0e541bf893e018c36181cb0e3a1cf45fa86a50e020a645fd8d3701ae1b0c38e873d238635940df4bfb80c6072c3618bf50e022fec24f4da79b4e1d8c6ce454d817645c224fd02b0a9a018c24f81ca97af2f5c41c8bd4893f300ca0987fb1fde127a815c54d0a82018c36181cb0e3a0a64380964d00c61b0c2a6854105321c0414287d524cd2fd638e8ac1a21612422a6c0630d86072c38e82c505b60cfc2b5910b0d5a4a8437f86e915822fd42a6858b0652172a5fac06303960ca440dc2db2b56421416c8bf31846366c8698e732172206c601855517ea5144a124ac18396018c38e910b05b615ac9508299108e1f5440887fb23c51b263648ac09f170b4c05b927a99530b3c9b34ac1a06e1d7481946c98eca1ddc86d44ef8d9237d47cc82511f1d119e97180628397018c971806309de119c0e5830302560a24142933f0faa035c06a90e900c5160e09387708397119c2779457039513a67c58ac08397072c233830309de018c2ad87330e6e442c67c89430d5a4a8437b82870512138403383e71889072e2338301060602dc27780630af21cd439c858307ce13a414193f100764f1c05384630c762af4031810f0396039c29e86631016250c3f04ac1a0621d9486944e987ce0a243ef87090e021f2c2e68abd0cf2043c08481cd090e13a46cd861c8b07018c2778467060602dc2bc87390e6a0a1414393f1007658b4384870119f2029c31f86e68af3038484c910b00760a2414287d520d64a82233c4ef064e13bc233831f00c602dc2c1855b0b92173473680e10af21c240238ca88d1f1dd43b190da8b07119c05b84ef064a0b9418f80630d1e40ac83c855515820a2c93c805b0b06044283cc0e100762b04145502b99f2107a625ca03219d1a3e67c80b7063e0c9488582e500c60a0413f870122561a3c0708043033e2af2347c1af2652495c911902a8cfb326433e868e88cf0f1c233467d8cba43d2233c4ef063e0c948858467157a312c1f391d7276219f430686132bb64a12625c325050209fc89a819f0cfa070483c446789de0c94866830908c2119c33e8e1d035e182430d817918961f82866c32504fe4332885c79d22314336184846108ce19f470e81af02f240ae62591d88d1f1cf438d8c988a731bdc21244ef8a72044c277868f205611c4181812f0256442c866831d117e21743bd80051f4a561486950cda19a40c2885cf8b13e943363b190369f5f344c6b282ad0015308e7d78a888a7340ac34784ef0602115429c48578d9657fa29cccc7094913be81583290d1e40ac29c806305a213bc4964539a056018c168853910ae0a5424a8309016e43342ad8d7921324e3461191ce90af14e403187a5219a473c2ad938c8a7340ac03182d10d8643342ad873d0b92173438c84df0a7220441728856a19b1a3c8158cf9219a12541f28309149a02dc994810f021202fc611913aa19b40ac347892c97e74334544859f0b5216bc5f98bf12b8a2fba866c5b11f5f20e4545492d8942115423a8a4c8d1f24b42a0868f02722b3c7c5c7630ef640da347c92d0a8200ec2ff8d371f161a3c5698d350462344a7c5d02b094a24b67c5806305a24334361902b125a13bcaf9856b1f5e1ccc875863b0dfe1b9e21286e6a1d711d40564faf85a235e423a9240925b018c36182d1108e3ebc3ea8763125a156c874d06b0e79433622384ef18cd1b8e06786e2a10b24b43b18faea05740ac60f8298a05740ac181854127e204ac840c5ff0a8200ec4ca8acf198b1dec347c5ff0a8234dc6b28f8f1e422b4c3474acfa06233147d245ff959e3e3c9b790328a8315042ff8f8e9d0f1ce47435077884a499a815d02b17ef0f1c14cc299107e20ec5fb5065826e111a815cfeb1f1704dc7d787631f153fbe3ea88109fd7018c7ebc2d106613e2e09d813712593b1e02f819507ae0674a9d461f8c3e3c84706824f20653ae617c84a28e3f09b4252411f823e1c7c7064dab84c6147c01f94e0992f1d5c5db4c1b8c36568a392c72518351c7e38f90308e4b1c9408a8e6297db13ac2e64bc5aad622424b7c05d12dd2c3e01f94f88eaf1f0c3e9875695a71f2c3ef961d0eaf48ac41646c98d9208ec11c8e208d93383411f901c8d1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c64c443180be4fe48eb9240837f018c08f83a9044223b430f89731951047e1d48125023e09ac14a806310ae09841118221037e15ac39d92290f3a44a4895871d00e219f46d38faf22d506fe42b81be823f515c09282230442018c2188c1f17f61c7c08f4431824a0be4a2b822113c61c945fd43a98d26018c36181250dd608841d482e30ad610c4198873520ed10c609283a905c61bac3498063064208842b5910b225635e48b293f28753018c34981250dd61b0c11085e90dce15ac60b8bfb0e3e047c02f843100764fb49208da7060a0ea45db89610eae470c6b2471f8ad6156c33e8c990e6a275a373c6eb0d861c2c31d8717172a4ef417c8a232c9a250c9198a0f0dcd17a60318693024a1bac361870b25a601ac9f993ed00461c7c51592290bd11c7e09280630d26088496993f30046156c4b08d788d271c7c349856b024a09bc13480630d861bac1108709182e24b45fd4693824a018c36186eb0d2525262c18e0c8e3f0494134871e925b047c3e1c55b0b9908864a4813b026e018c11088ed024a0b8c1948bf70f861a3e3478e828f87018c4a4812505c6442c09d82c5026e088437586c30e1648a43568da70e361f0c113913508c624b23e1c63b00d61f0c51585d3239d275e2128c92929325244b9cc1f024a0be44f140ab8a4602aa4a4c0d500e2088409289490d92049437880630e2e1d4c17c80d505de0884038894911da442c75c82990c3e017c01d813927f24eb416287b5272256924a4c06311da1bac361870b0c76442c4a4856b0d5a48a438e871b1f5e341c3e1822712591f0e37580690f8641aa4a4c6c30dd61c5c4a4875292c31cd439c86eb20ed252633a86f119c2258450789488dcf1bac385863b0dcd0cee02f863f067525862dc863b058a1b9a4a4cce1172a1f2c3ef923284430c9c110477b8d1e1d7486945839c020ab46ef44b9806612e2110c2210b06307a376c26d0d91160e06a806304421fd406b858284430494031822101aa01c4376856b25c61dec38e871b0e32341c7d7892d850e48da3bdc063024a088c37694570ad6087c2128f1711de596c601846f06091bb6092822300c61c5c8859477024a088c03187170ea6035417c82ef0dda128c905910b00e2341c7d7821f084a44ac9508f17192636349bc939703aa514c3bb8e63205a40bc5c681c7222d1cee21282948ddb097c13186cf044606fe38b96490529049603181250fea06fc38b87510e9a039c51a45e9aca6473a2c1d0f5252d15e61b6909089df0b2c2a642878362198a092c4ef0af21dec143813900c604942bc84ef0305052e0a583488af3018c0df87170dca1b0c560428789de0494a2b828688f3156cb1642878bd213bc0928063037e0a1c39d93210af21dec99082fd17f6018c38b86e50e120a0c9c18753272e043c0588479218620ac0f091168af306fc2f48063050e0b4c27781250e2e0a2414286e507ce1d4c0878abc850f17a405b81bf05ea2fec277812500c601c414392e30af2156c4fa892d0b0517a65fd84ef024a08bc031828725c617a4155873b05961bb414189610b9a13ac28989730eee3e3c731902f1f761b74ab586b5129125ce7d38e751fce2f145204961824a13bc5fd8063050e4b8c2f4873b125a1bb614492cd023d17a60318125050e4b8c1ee83e717f613bc0df807122161bb401d89610ab617a494b926b01c24a6436592c909d64c0c7668313205e2b7c81c496180c606fc09284ef17f61bb4143892d85061dea376d33f023e156c94b4287837e018c09284ef050e1b9442b86938e2e2b02143d2e3050d13be0df82e9024a0c9418f832717f606fc17380630d261bb413e83e709de25842ae8555182a25cc4eb85850c3224b24ebced103ca29624b0c717252e291c3658753192632042c246ed80c60c7c1738327064a1c5c42b9279252e15542ad85850ea61bb43f493b10c1224b60ea8abc8d27018c38b82810dca374c3a985550ab6161430c81d5140a2af22f4d2970bd217320c1d2e3051104963498183149a04940df47bba19e38b427c90c28d27060c52681bf00c64b8c14c87170bfe1504372805b0ea60404840418380c623b434987bb0306293409c877a8d27258414c87bb03062934031892d0d3a1b3439c86cb0d1a01c403184a3282611249bc834b0eee3c847069039205e40441b18692925b24b406a8182925b060c52681bf00c64a5c2ad813e8ef724b43bd8775206525863dd8a4d17ea018a496d0310eee433a1a1ccb906851eee0c18063037e1c5c36186e519c21d4c5e789d68307018c4768183149a17fc3dd8063037e2b3c611872512c21cec2e487390e2e1d3c49683e52482008c83b49618076156c6bc847501491eee5268063184606fc56781830e4a1eec16582ff08aa331c49647bba1d6258494b855d0f7513be2ad938d0d9a4a5a0c1cacf149a018c0df87170d861b9467087530c7644fc94b8a3d18963314277854107ca1f2c9c091c9172a0bfc00b801b246611540c14cc580c606fc38b8a4d0dca1d4c670913f189632a63928c2298971b0cb1682c520ed2b3e526806305322fd403188ed00c606fc38b86e50ea6338489f8299149a1504b168acf00763312526ce870652018c69b8e87037e32a47868c4b07ca58445264c4b80c634dc7438ca91e1a24b260ac53f0aba156c8618e2d18963052786cc67088e) (ReplayFast.packedGroup 6 0x2f3e72682351f6d28d651a904d20ae1d6482c4a35946a1dac3af905c946b28d48274bc5a20e1d9c3b9910c969b1d843bc910895e33a0472091591bc908961129510959f0adc72843b5889e0ed2564cc7f203903ce08080f2955f1f64b034509a402162a058c0b10a1244b456a42cf859e1c52146c70105192aa61ea911906952556761895506d20d4c7474a87969a213a534c7f7129519c632c865325f248a2268cac909a219c2511d22926a526be4cf89ae941b0d7c8074057909a015a4a9c99f155125060da8410925f036caa948cb97fa22b202bc057150d21a63b59032904b2424902838c8fcb1c04ae84671aa263b62336c4af095a148a320c08d282d1866320861909ce2502320c8690b16197c4f045f38c76288a2dfc7b30c76572a21dcf81215e092c72643fd9482581a02bc0d500ae213406d83fd102e0b4422a84a287fb0f9498587a52b9e10c20b5c6670cca03c202bc3e5178a512c1ec83e311be213406f805707fa176c31887a5272e47f460785bf02d6205a1fec5f307fa2f0457e8b6714ee2e4c5c48bbf087601cc3d687e5125d0ff62f9942107fa079c5358a69159e2c322f9cc1714d90ff65788af70be62bec9bf8667107218843d68a0c80af037c42688df07b2512c1f28bc5076e0aac02b86310f4a4e5c8fe8c0f102e12b40b5cef70096133c041c7352252250caf0405780ae0784972816b03b21fcc0d695170ce22d2c5a8937f165a05bc3d68335071e232c46888cd0cda020c210897d169e14bc5ee8cc3104905ae0ec8b5480af19c41d38aaf0b9e190456e8abf15ce298455a8aab035a1fcc0b586250f5a0ff44a988cb11a22334336842110b625f45ee8057179d190655786210cca4b940ee8a630be64dfc41c8640982f2bc40f38b9c982b386408d8dce97fb058c1c38bfc87fb1fcc19a87ad07fa254a5fbc3350f5a2fda5fed483228d0d26902930d06912fde97e838e97eb13f483e43fd9196236c1fe4bc5836a2f125f9cbf517e63e5c85a4bf597e637b41188dfc97e738647cb8f3097bf156436b4bd19ea20d848374bcfabd220925e2c7fb25b92e36ad6829525a2250a51ec31914792d6607a8adfa27e027a567c83914f1287603b8a1c958301dc7554a5990723162103c5b1040d29363ed891694831f1c9154a3d979a16ac37d9586886311542184a37a5c61c5251ac75520a1288e3d992528d8f337467e43a99072323a1cfc3a9073d09ae13586c68e1f09b4387483b808258621edc83b07b5268e06b89a2941f0b149a749f3907253ea4ebc3e717a1088608c82208163044c05849bf825e3e2a143c5d9050d25561b38df284c309844aa44cb8256132a4d3c3df134d26de2ae8d8c8f1f1fdc3c743db885e26fa1dac3db0769268e9ce8d4a92eb033c7dc4965882e25924b9d2a10fcd258608780e713e5201640292ba80c7018c81d44fd906e018a1dfc58d09f90c3618683be887710e421d8b929293076c5dc492d9622079c548491583d6299a47ccaf703c62ce2467c62127b9221631887e0906b4f3458e445d88ba3a723fec83b12e9081601782048fcb22144a947bb846e37f23bdc8cf06050ece3da817707be0eca234cb8d08d11d1641d8b0c8e771bec3a2471fa78623e237ac0391e791bce0709273016e183c70e46eda7f60c12373c17707b6068a364c74f26a11a4e349802318891a4e6228835002e016c5244315862a0efe1df84928d1f4c9c101467d87ce22ba337c66f146d17a65999217165d15ae92592568a8b2d7c9eb8bde89d32c3455144878e5e2e8a23fcb5f03b22c1a234c427279e31ea233cacd073f0e7c5374427936e109a218d32917f9109e9e98b8e879b0f7c91643a9886a452a1cfc43b15710cee2a289148643523492b428f83ca077c574422180a22d62103c5a715890496438847a80b3018c02c411f840e0f32031c11f00c60b84092406380c6049408f828f0256132c519803b278e08840bb8c9723ad088609584cb14664f1cabd833b1345018e1d487b5024a047c14782fb08d208a403188ed04420a6430f8cd90d861c2c31d8321073e1f54a62926686430c8409283a904520a3c03188ed0442047c17d84690532187c361870b0c761ed417687e50f3a124439a8071238625246e28c2a8753018c14788ed024a047c17b822100ca55ec9f986990d4a187c3fe829887433b143dd428f823e049417d828f04de1b22147c11f024a0e84092811f05ee0bec90c82210642018c233828f0e121f0c5fd901f1da238b4090903084430494110811e87430bec3764321824a047c17d812f09d1088617b84a2823f047c09283a104ce0c841108fea8743018c08f82d106420494171856b05be0ea41109219066256ec11182650742442c93c8f3522561624964848720e6434c85c909106fa11fa1d0c2e30ad6088c132831f0e761ccc33e4321824a047c171856b05be0ea41108321064a10c40928ee9259618f403183a10aba156c291860b0c221bd40358ec72256109c8da43a187420f5c250443180c6047c19288ed0642049417183a9044210c46d783d90742156c3474431a896047c1928321024a0b8c1d4822100c62fcc218855b0ef6433a218c06322ca0e865238d79045906fe1cf83a0823f049411083a9023e06fc218805f00c600ec92094e1275a475c035822d0de6268c3f087a5239e148c998855b0d8e)) (q (ReplayFast.packedGroup 6 0x5dc1ef81bd08b6069401d927482531fd4420965281ff1e949cb81af0cf2174c89b87fb173d025604e809503ba096409981290c8e20640388631162603fcaef87a5109a254c24b83491c8a2daa07fc09d012a079c0ee8259026601c4533898d151a06bc228844b01fe2a3a04ac29104b204cc0948647012a270c5884095813a0a4404a82590266071433d81290c8e1d2403883eb0c62577c1da40958522025457543b596261e9442683491c890256094864704b204cc14889b301290a4609495d50c8d096604e81e903d6078c094864710320fdc9be84ad04b24e2453342598252582c3234129903202740948133052209640f481eb07ad09661488259025204cca05809c852309640948133013a0ed44e3829107be13fa148c3b504b20a4445981290266027448a89c70ff605844b8815d02a206d404e8071160248dc06b8b7509a203cc60e91ed081e2dcc17594b089ff576448a444d826602740f481eb149d0a4612c8129026602740f481eb05222dbc588965d15210a460948133013a07ac0f4825910320a441fbcaeb07af125c5274291825204cc04e81eb04b20ed44e38b6b14ce0a445b6838b87be5762148c1290266105c21787f304b22064038837b11821eb41dc8335010a11bc4bd897d12fe260c32588db119a221c47883f7224a0e2c24982910bf6084c18582ff0602038c080873f0ade2dda1dac09d025204cc0f581af20a6038cb1d810f13e62a6212cc1290266078c04e41998f72534c4b9414788b61efc44e4129825226bc0a34129833204a404e81e1089a293a0ccc1990253051c8a88129013a1884332807116e6113453385b10cfe24cc8a083b522a20274310866507ae05dc31e9145034602640a8825916d5113e06b8b74889b1a340a343b583ce2baa0a3c953028d06a63f987ad03510cee210816f035a07242b1885a835305bc0d6955d0351096618a85e2828f02740a38259151e07845b681af08aa113a12cc1470252303440c8259092e2db212ccc090fe6027431086650b9e19ac038833b1a1606b412c867f29aa24c42fe88890c9e49640e4852f29ce304212cc58d1345051e0a389f1013a0ed454881e104b22dba1dac819013a125c5b781dd2c722c420a3c7ad025202743108665103201c490b843913024ce421085b10b4e166c0a38497076a035c61943b5813a176c06b8c2916ea07745ee8b1701c6034456f414780e2485c4c08421131a2a5c54c8a95227e038c5ee8a672616042c0828895149e2c345464129825202bc4a983b50b4202743328071179a24c44618147242e2a4422684550cf9051e04e8a8f03c22db422a844c8253254c1da85a1013a19940388bcd126a241c2d5862102522a3c51e8a1d03c21cfc608902316d904a604e866500e22f3449888c3242e2a444f8892d028e0784094444fa5624c4407189f318210ed64cf91510b420ed42278129089a02ba094ca67013a19940388bcd127a21fc49a89070b56188418c86fb1582287451e8077096a2ddc39f84ff16ea135429a81290b150ed604e866500e216842d584eb0c4220c40f081dd29aa293c3d4844f0c7e0f941da921c9063503404e467d83c22dba2d0c09d0cca01c45e68819092e0ca44999141013a19ec038884d12a612941f183e507b258dc55487491c8a326c74f45099a92027219dc8a901390c561f2879112a621344d78d45104906660ee809d90a20272081d32912c24ac207fcb0d1521027604e80ff16f6501c099810328963102081c09d163a30140818c1301fe2deca03813300e22c344a98c188207027407f8b7b280e2c6c09940ff82062a74b1a8103092e2a7204ec103153a27e404e80d723a6414c9c48c35185e038c07f864718761684298833b106102765bd819902ba30140818a9d13f201c406b80c9038248dc8cb81752bc6576404e91350266562c0578c13062a31044f68c190ff6134420791ed05b20bac5268bf289a31feca6b431582062a740cc815d13f248dc07c8103153a035c3d8867713f2578c099819902ba032491b81750c7e058418a84e70ea2142218ac103153a027431f89f9232e53441e387b10cee01c409f85c5238218744208d7e8333040c54e89f90192034431f938713f2040c54e80c9261a465a081c4d10332040c08993cd22262c720ccc4d116f204ca081c4d102662de46208c0f183201c40cc8c13242e260c47884d1026610bc08989f9279a2c7482981730206042444a8c05082e0c5433e80ae833320d40cc8b7a906b134493b4199906a1ed4220913503323ad241ac4d10266044ca03883516f513462688b1d13aa45448b949d5980a304c2688b1d181e30640388b0d18822f2c8b944d1981e301460c807107ca13440b089af109a0d246a289d5182513461f28c0500e211044578171029621342684c0f92a604cc5bc8c0f224e2c72607c113279a27e42259172906b454441a4b7983be2dea58dcb1d07b2113c9cf942e962b3d0c1ba909e953712b44268ef7196527de1cc85590c59191e3238851187d191e6078b7913ee0e9c58a864703d22c6a4fbc64703ce2c6a323ca9b0266191c6078b7920a6038c4fb807123a6035c07f8c2d01e205ac7848c389537303c54d8b78981f078c09981e1074e4e945bc89f703ba578c58d4b4d86162d345e24bfdac0a2ff47c382b71e352ff615982bf20151046208839323d9) (q (ReplayFast.packedGroup 6 0xd6476a43bf9a36347433143b595c20ed42cd859f15b90ed65708ad90b6233021c5d203116e2a1a1a9c01d0be61092199d17905e2547c2fc40df81be0252198c9551c6d0b5616a8ce901290c5627e8862861b3dd47bc880d1ef50a463d18290819b033404a42c5803a107a148c80b23321cf212cc0d71705030600e80c08373139c07d94b68357213462d40e7a35a469c8ba4071803a578c00e88510c7e315c4ff8b8901c231bc21a80e7116611045b880d5189a311c6ca8095035a1fcc0b787ad0832462c199929b003a021c049914700e1065600e95d881cf00741c580e70267035404a40e781ce214462b80e1188e3134637801d083227fc5c484352bb20f9c27e8bd507860c32073c01d10a205840a895d518da18fc0da87fb01aa2c04a9180d72bb248fc4b8913518ca0f9c07c84d117aa103c8f682eb05b252dca588df1027e13541df8c5e81c318fc06a844a810b007460f87b110821fd490296010f1e203c9c88cda80e3053c91b402980ae01c401381ab15c5009e20d8084803b038425884af01ce4dc400e8ea101c1007607080d50039008e0998489091e425200ec0e70cea007425885d50052009c011819528a650620cac095003a1a7c1484133a06a121481340e1826603840ca89b9130e21440f589c0832b214409980e1032a26ac4ce4195826607942594191857e3cc2099c057003a00a40138023109a0fb4a0c81330322015c84c855b01ce12c425792f309450646426805700e2205c42f8ce8826712b402b9099005221349cb80e1026637ec89d413381ce12bc2ad94ef05d20b12070c0e70cea510c3558029069a039c33a84b10baa514c073863f01c216d406f8315003a1aac34f8211032204cc0ca8cdb183d065634f80e101be0074108802300523004073863f0b6a025418a8675288612c42578195109a128423a8bfd0ab64bca0cac46908de065412c81b91e6e0d4ca164259968650b20dcc367285906568468f4305663f62099c0e70cea510c352802307ce0f9499787d502660cc41168195122d064634f80e101be0074108802301ce18fc2da83150cea510c2ea86a5032207041d787f5136a24241f383e5032e04cc198822d238611a42378f9083231a7c00e8211012a06441f383e50662470c099942d03f23c7479783651d1906462fb89b481c30c5400e802701c2015c1eb8315032233e4013801d01c2015c073867528861aac014834d07ee21441f68c1f08d211bc0dc844d04b243043e887cd0b9a511c1da425984b2105c41e8a20889b123427e43f7862a064467c844d07ee0c540c88cf910a2009c0148023003a1aac073867528860d344848c830fda1732226c6ab01ce19d4a218029069a009c00e80231d9a320c1f3863f033e48d422c4315803a00a44b090528323009c00e80e101ce015c33a94430d5600a4011834d03220b1418a83e719060fdc2268ecd07ad11360738675095a1f4499787d523ba06549c643f78c7e039c33a84ad0baa12bc0c981970c3a1f243e591dd27190c5635580e70cea510c014834d004e007407093d906290f5e4c88a0103be272218ac851004e007407080e70ea2015c33a944308de11a40c882c50d5600a41a685cd062a1fb41dac0270052008c00e8c8301ce19d425886a90d561754352869f12122d0c4aa81c10cc6201c24885f48323009c00e80e1095a015c07387510af618e418a82fd05f60ba431f86752886007401480270d4a1a7c01183ed08d206441f38c83076a1c2c05480b121e2245c00290ed09f227a21dac0e70cea12b400e85d5095e19b4569852483231aac0738675288600a41a6863f095a00742ea84af076a0f5c058866d0a4a1fb43ab8191147625545a143d7a17241fc1a9909c876b1aac0738675288600a41a6801d004e008c4848c830fda02c487990b906be41fa18aca071402078c4e44291842233a212cc991082e26620dcc99d119228c2099c9e713d6078c4e240f78ab61a22057cc8b190a12d4643409d838e231204ac09d012a02bc07b8071026611340f5922308da2a7a038c09d01ee025412c80af153e079c58f960b0c8e1884332817320a627ec14880710db205440ae816103720c5461e92a30b3a497212ccbcb01ef02bc2848095013a03dc53389c716fa07ac1da813281ef02bc04a809d03c607840998a9f131a0ed2057c09d015e03dc1fb8c1f108209644d98aeb03c604cc961951522161b2c38b91310d59096605780f707ee02740f4906281ef58d424b40af813a0f5c09981e304b202bc0ae8161089e06bc07b444f813a0f5c09981e3012a2df431f844b9082307c3d880d716124e4494b40af889602741eb813303c60254038879126162df43d887f50c7e2dc44f18c1f1082203c3f080af296a1d3417c939116920f1c5f9444baac2191c04e83d70266078c12c930b089653745b9444ba61602741eb813303c601c4235844e87af025404e807101a25584323844b076a13fc22894dd01ae0f5a27fc3150521114604a844b076a0274ab086470cca0344038815102ba4a8c8a08933286a2f342cd8c3116b230f2225d32b04b10fde04a962f01390f5e61b846b18610a4604a809d0cf6301c148813307ae2f2c3a443d7812a301c148813313de0ed64e9946123e6212458487f5183e1e7438b955e852316b404e419987ba066212cc09513f6513c4e341bd8c7e) (ReplayFast.packedGroup 6 0x385c6f482b91c612dce15f8f2696e30afc7064b6f9f2a3c0415c8fa696db0ae47b74b6b8572378a5acc2b91ed92d3638980b305392d2605b806500550e0e02983832b092d0e66a8cd30cc52cbe6b68d6a963f35cc6ba8662837b1b940de4b1d82aa020258dc7b508951c862b98720962f06348504b158bee11ba589cd191b0e0d546c84b0faafe2c3c0d24b1187ce112a582c17f02952c061228e1495d7168c6514ae196422b841278f1e8f9705842d08fdb0f952b8e5718e971ef20dc47a24ae395c63bbc1b78ed295c70db41bc90a887370e6c1824ae184aa2c824b0c9611069081e5708207089d2b862d3901a840f2b8456e959d040d2b86655959d15b92b7e2d885ab14e12b7656e8cb10b3e2b2a56ec5b10b362b1a56dd4a5074e2e9c0f08cb495b355d46554a9f95f607a45df439b87360c0a54ec5f723e906a63d6816f12f606a44be49379072166c92c893680cf05942e9867d106a019c41e4a9783d22a5a54cd4e502f2223254bc1e715452a563108629165528d639182a8918328d44609043055e3fc2460c2bd118128d685e8fe1056240b20ddc1bb08c236a20e7c7a9039d191e51a8b4d0eda2f1229bc6a10a6e191a51fc7ed147d2a4637b8550951f455c2af4a8d89fa36b2543c8130ab61a1a11fc23f1f1d2a16033802a94cf1b8c4e4493d8f5e1ecc480c5b50ac620520d4c90109aa06a2475d053127a4c2a04ac84b26c9020e041809485570aac47548c98556232252fc2ab19a1293e15591bc8da70aac3694a4d9cc20252379c2ab0de50cce155833285230aac14840ff855603fa524d543012921fe43f8094859f0b3c04a405780ae0252523c2ab25191b1e15586c6947b0aac6bc454d85561532106c2ab041928c61558ada944738f404a448b89160252510c2ab19c528761558cdc94170aac523491b8556246a42fc2ab10bd281e1558bbc818b0aac0624a018556470a46bc2ab11ad27ee15595ba93f30aacac549f18556594219fc2ab067d27be155929693d70aacb1249e98556481a4f3c2ab2bc90cde155833693c30aaca8f49d58556548a433c2ab10cd274e15594d693930aac90449c78556302a346c68d012927169ec809493870aaca6349c1a99a02524dcc2ab280526d615593fc93670aac8ca49af85564d9a4d5c2ab22dd269615592c8933f0aac935499d85564a124ccc2ab22f126461559176931b0aac8cd4987855645b24c1d13d0129158e2b180948e6b1cd404a42d385a60252108c2ab04210b1e1638094859b0b3404a42d185a20252165c2cb0129036e06d809485870b0c04a42a385460252150c2a10129082e155820a86470c8c04a42a985560aa239cc73901290c7e18f8094853f0a7c04a40838fee202c041486390c6025207ac0f51fa925fe079830292e728a429440d981b20252475c8eb250925c627e909a92b300ec0218e31030e3b8a041c7390105255622d86ad1287116ca84493f87be0652371c0dd0dc524f608485a0925f016c05b85a0925b1fb43f3491f8016247c15782ad1a25247e6b282b31a11245685f80bb05a923c67d08e29216e42ecb0f90bc91c70aac6a348db86ba3c72465c75d1e59232602181c1233249ca460c2b71f7922de46088b720ad230615782bd200522de15b8fc28da7070c476820b0da6489a454c057127d1cc68cf8730913b13f48724895a1a23d5415d9030837b1c8c2a8401d803a06f20ccc01d0331051e00e8146911b0074a4a4889803a48ea443c01d119521fe00e892e8ce300743384863803a288a041c01d0105041e00e81068c33007430c485b803a4d6a218c01d0861212600e8b8c88a70074229471f803a1c7a371c01d0dc5083600e820c907b00745424835803a2922418c01d13c1209600e89a4900700746a847ed803a250a196c01d06591f2e00e948681eb007407a47b9803a4c623d4c01d24951d5e00e94408e930074ac1473d803a25c2370c01d14151ab600e92748d570074a5146a9803a48da352c01d1791132600e84c881130074044469f803a551a346c01d2a411a2600e8a5e8cff007494e467d803a533a336c01d12b1192e00e92a08c8f007493f4639803a48e2296c01d0a5917f600e92548bf7007447145f7803a58022fac01d123d175600e90aa8b6b007491445ad803a465a2d0c01d1129109600e84248b3b00748a3456f803a45522b5c01d2255158e00e91288aa30074356402b803a00aa29ec90f0a8d142600e888c89ff13fc7be82b3200513fe15f82b71e2910ee21d84ff049a093c71344ffa3ce3d3a268c4d11eae1b8481944d189a20ae415f905689a33df415e8f2889670abc6eb44b180ae31c2257c2b71f7d12b67ae8f85057a3cba24bcd011e41124680e902906ea3c7a247c38d00860352236d1eb2151035641280d5226d102e236840b1ea911b61b3836b1ef10f2658283bb078a0f2459740d5871a2424888814908da059c4128803036a185430786091bf2154424792b3137a1a9c248801d017a0354925853d29222af2248d2092221123e353869d00ae1cf2236c38d12124444412801d100625c222ccb43162a0dac1b38f6888a315f4182444fab6e3b44565444b8c7e1f9a20fc60d0c2646621fbc0cf01ba0fb600e856a800f105400343d7a5ca106c1e1d2e125da53b4576436587860f5c833836521650f5e1e1837106ae42221e1cef31d96)))) (q (q (ReplayFast.packedGroup 6 0x19ec2e884a90c562f2c4cb89ad0cde13f420d898e90ab262442a960f1309232e2d0930a90ab07a4239477583d22612239c85113510746166908b0eea074402285d30bb2059c23947e98d062af23e2c3f1015d1dd616682710cb627e40e147298cb2195e3e888128bf3182c30685f88937126c8ab849b0ba6037c8534613819a00aa2fcc6f70e51126e23980450ba61764305860f0c02059c24d80a3291609e4294449b8ba6176402281670c1618048c88c89019a023c2d0449984ea1fa21eccd291a56198a197c59318c90ca624c8329065d0e5e29391cf11a6138c31c432f8c260cbc24c849509364b8c02b839707b218042eb86570cb2196c90185f915a6070c02c89410016010c8ba82b3148e343468b8ccb19ce0fcc0e3811514d90e5e02b92e30ca61954569839687b30f6402b88c9101607048d8832f00ae010c60288fb0d9a0f94a32816687b30cbc1f188df07b11d1e6f382b31c0d0f66197849909364cdc02b87d5038628f42ce804711664c2c197861307b21f5c94a43d9865e1264309849b00b2015c5058c03147a4b8c05887c307b240041598f7a87b3126c02c849513c6015c3a3841b17ae2bc41ec89688e8f11d49724613865e126402b813704fa00ec51e8a310b3a57c224cc32f25c6015c24c81c10c26065c42684a32826341c48f8cfd236223ec361874707c628c23a3c05726f204e43ba89f48ca323243fd83d68c27213446f832f0c260f8c24c81c125c6015c2518059282612cc683891f19fa46c460488fb0cc61b0c3fa937917ae245c12a824f05f2232a309c8df0932070419792e300ae184cb1c8463109a128c02c94130836015c68391b119fa58e43288a0b181223ec33186c30d961b343fa83d907c65194927822d122e2f8c41c8be08ca3015c683899d00ad184e426832f07ca015c24c8043138e4b8c48f8d0709b202f4a29849900ae30140e0913b25c6010c4e38059123e341c8d883d713ce1824abc88fa89672e7c15c84b2893312644598c02894334a415c8d7e89334c2c24c88b311be015c0d5c84d00b206ac1eb4499865e4b8c06880571a0e247c42693370d96070c50589ef03620f8c1ec87d70f8a01a44bf438b894212641c58187096712cc6ec44a18942184c0c38d3c8c2734fc1568e0089433a4c0c38dde89330ae4159934087173a341578e8a865f51d4559832f00ae282c24c881110ae16d2197c80d094a1b2c02b88fb0ca2070c32f865b11664c2c309880d09421b2c02b89ef10160cbc3de82e517e60e2c2c3c3d700b10cbe3508651038606c40d9865f101a1284a0986cb00ae27bc3c8872b065e04dc09d812d01a2237c45480590b0e1d1c66f834310aa0acc8008ff90eba3ff242ac30d1ee61d747bb47478c7647044df94ae8ca3184c40684a128261b2c02b89ef1016010c0e089ab0fc6194438d91b10e8e28a43058a8d00160acc42a813702764dc429283431a3521565238c2b1932346a328cc0700ad184e406880b0d96015c32a81c313aa1f8c47d86110c26180c250941300ae1a841cb832f026e04ec2928854872f19d432a86510ce60ed46e18d9d077e0acc6a940ab80764eb409c80aa82971f7c30e839702952a3e7238a8e88af095c22b4a098ef21d7c5048adf206d30ce8d888fb1012466256fc2b31e5929ce6008ba5159e071c08e8a770b4e2b7c89f8a72986302dc06794de982317246084c2f8a4a0a042914c2d8b4218fc32043f7a5620fdc523479789f24bdc019879689b7392c71782b71c0d047e1c0811f09b530ae2c683b5227202c2541ca8317e216a45444c298ede30a416e82bf212d30a63b782dd1e950436273810d0b09166661485990b5631a2614cc5f0b363172611c96f014930667b982bf2209305e4f0866296f7183c30585d916f5304e302860900d930066008d54959f395c63a82bf159d30461da8ba5974a304415b82bf1e2530467fd82b31ee9303e6eb82b71bd12b3e5678e56981b1b2c4f74c0ba00e43841598f8298131c6c6498c078d9623ea27fc4ff1a613016012801b09b1300660082b705663d92600cf0f057e3fc25f9c03b0086067a5f2c7fb2a4e36a25eecbbd18ad0cee21b866b0f5a485ca6a833b130104f609e8056977b19ec5de942c954f2aac2388aa728592f56063934b05a92f2602d8c44978b2cb40ed8b88977b27fc54bc67b152e50022a3cd8924c6151a5c6c91f25c62e325a9c1b515a7070c02189c695831fd44208a9b8bee2042164c7ad059128c651e92408a6f1a6c29b49bf95364e5a208c7fb0821250e2d78ac0900b28c402b458f8302250a26dc24109b512762c78b52840b20e424e41b986ae0812043c087037115be02289be868f116c2b7840f100a0d1c2a840938126021c2ce8509038524863c4855092231674331438982720e22373c28315a516564908911096a19a42ca439d8cb6127c0bb86e70342068c01d80a9073a3f6a5cfcd3f1bb12e360058b8d055e0adc6bb4b8d9aca0ac46d14b83846e37da5b5cb6b1c212df66e482b71b8d2dee036802a96f3293c4cc869b1a812dde27884fb1c060acc6f1482197ca20823b7c76f16ee3c2c15f8fdc96ef0acc15b8f4896eb2dd46848d23057a344a5bacb7505720afc6bb4b759b460aec6b24a2f945e002c6d182b51a25272e95a89ca96e72dcc8274b7196ea2ddc5b88dd896ef0aec15e8dde96eb) (q (ReplayFast.packedGroup 6 0x17521c8c313062200921b5c39106d60d64808439d862e0c640124391941a4072073d13701cd0cee41086b4854b12a40e142138f923082105cc51189e4ab462a414b991a07845cb4129864e0c7c09486792c22052c37984d918221974618414b864e0c7c06783f705ca20d2094c327064a2af409486e302ea02345024129864a0c7c1938abd09b2291c608853b18620b9c3a88a7312ee25ea07bcf651cfe43e48778c431f65021644a8b73057a0ae47ba401b804a2104508802502520e9c00d818f0c7e307c4f187b110821fd433b8b15010a2a743a6880f0fc20f9c5ca939119be4e4c0a58e38803b116c90d82a50ff61ed41ef858f0b420072012c851004a17b41094025957a00941d3833b115a526c443816326fa18cc2338655036606c426484c70aba0e7406f820b09063c8a012c02501ed084e109960b01ee0e9a109cab113122b3401389e7020611841094025872200941d34391a3fa058c2f68851157900963da801b004a05dc1ef88af02c2057455c87fb12a9041e08394f500550ceeab48abc842713a455c40f7959a2ac43d689890036009407b88510c7e2ae48298acb0ff629bc3328621087a22cc0a88937158e084c19d84e7011e2b0c2278c1d118e55dc562433b8cea057402181b50675084e8298a6f15962b345588937158e19d40ae80430e7a06d40d383b704260cee0159539054a54f2109c16f159a10f456589890f5a24dc56384e7296e084c1c888d1119a24e44be943510461cfc10340f78036009455c88511596188456689891562449c53788b302ba010c3fd873d02de10f43d681b50c7e038caeb80b71692191400791112b92168426a88ef226e1ebc02d861d25c628140d387db199a29fa012c01b10a22b2c31086650b9e009455880f714de06a682980b711d503de56687f3131210e43d6921f0b1a485c335833b03522b1a012c01b10a22b2c1f58acd0c7e17b43da83df088244d4537816102ba24dc5638675004a039c20a91750f961a744ba402582ee0f7c3da83b307621c7c5a480cf017a0be4a6f401b804a009c2ed88511596077453781af003644ea012c0f71266450401240f79166010c42887fb01ee27cc4c440f79596009c312935d286a2b1455e8add019e14d433c8835050e216a012c027154605543fd81b50c4a176c0128acb254644ec45984630f22052489b91ed25c60b2c69388c8804b1fec31b884b102251643c892fb01ee2b1200dc5ed0036009455c8ab115463a44566898911d62c3401349f393ce3a4455e49e7a68a2af24d6c1c3268e16724d4c2a906452686421936c814b4fc4052499d820e3f524cdc045148d265e60586b3056e0afc78c439f873e4f6c233439388b6486a184c393072a0c224c9c7fb13c1263e73e8c0f057e0acc704498988e62b324c2c03116d125fe0f28ad492f7300423481b5251d103e00781c1081d25a673a8e5916fa587c7384925a26e2054234846f0ff2293c600491d84863bd2469c559008e541a42acda905b247b2427c84f1f1a08d4703484f849e08dc6f7482190423ec411a8e3a9043093c5c148058d1211a235ac6b51ec51dd654481e314c91b660ef81eb16cd1ad677e82431bc11ace7678c0a8cdf516452f464f971e078463c4643815a2084002462b996e07845d546299f023c1c1218dec8bc307a401345d1a4460b9482942578482095c6ea445d9ab2093c11b8df483af075c22e8b0489631ad435986b12205128e138827f0dad126686c8a03218d115625884a287975454194855b109d0f0601383cb078229f2198c3311d850d86138849880cf019c1b08cfb06e634321b0c35d06b633d211fce0d047e407207fd02f1c1a40cc5018f8e81871c8c38b82d480cf360c689836119fd009e0138ac114c5009e0618a57004e254c52a402780ce292c0d680c314ae11cc07f884d22ca294c0138a508187019c52581e3018505fe45984610d1103fe02b80c30cf6019c55e40c390a22982033c0c314a221440d787fb0fee019c0e1868922ea115452b8a55082e2fd419a85ed14a5019e4268a570fea298c4288a61035e070c033815f036e0e9c07185d0818719e40d7846301fe070c02188350186298c071815110a229840bf884d14ae019c0af83a70ba327cc0878a5c82ff198c297881110261e443d2872b23320e9c52d93630c424bc2061c7f510822c243d89199018503fe0668025003229440d78679019e02dc3798e1d0ff61fd40bf8a5514c6294c20d847300ce0cd489d8a57109a41b2033c1af0386010c52884632276019c52a8961019a02dc3218e1d02fe294a033c6310f4a06bc0e186790ff603fc88a8a49127a019a255c05b005512a632d896f0b3911ce40c847310a22fea239c8df09fa015c254841b12a611ca254c839155511ce41c8abe805312a4315899b08ea18ac4cd84a900520e9c402898e805318a44d684a9005211cc33584a70ba212ac33286210cde265c0d687f30c9e249448e897b0bc2485c0a88441132519be3158953133518ae01481e308e518a601484732896078c4cd44a9805211cc0ee8984805300a44cd84730eea12a48898988895300a44cd84730eea11cc4c4905301c626b431489a12c1627cc1d3402993122f2c25489ad130a11d48a889931c92263c01489968c53262442a899b0952261436c905302c2057442d44a988e618a48a8899300ae) (ReplayFast.packedGroup 6 0x43144f08271211609748498e2f13c63e9c0298033094e06341e88e75022a01ec013886b033e467c8c993c521b60b747f387110166214c10a829d06720dec1f5920520e90f46019818d13ce23fc4f184a7148e0b6c174853f1fce436c8e584bb0e223b8458c93d10f261e1c451907511b20f4488849e780a6229c439807b022a39d417493b921b5278e096813b1cea2c5c86749e199924b8c86c903305623f9c05d80451313246c4e1497b826e04cc4dc82d5019219bc4bbc7cd122917ae2f58ba092eb18e40af801f29b1230602184d8904f0f941f3848290371c9ca1d47e98ba647c48ef93f50c6619fc30e468b807619e437980cf233228cc41a425784ae1a2a3a6cae10e991a2e7ce868b1aba3772345c24f0d151f963d4947e895700ec05b84aa8d4704dc241460784ee206a2a4c7b5230d089e2a7872081f303e411383028a7340c4631903688e311c45de8aa683a7181c0e9440f952e2a9c62b44059d7e3aec15f8e8c87db156402389c683331ed40cc43d587ba0bfa1e7c0cd0cfa26b20bdc78902f60f5217fc7e50849062674d8eb305663b9208fd5631bc903de34e86a30e1503b606880c90272195a053c03b0a9a029c0e181b5109a03b432a865b0bea300c9858abd237627dc5bc868112de209c3da846e81db00ec05d854d038606d432a85f5146a300c330805b00be013c98582ff090609cc13e822f050202440768559081e03dcafa811f03124ee410c86dd21b5062644f88a3112623641e781891e8256e484943cf9ea256e485d418988fa0f3a08fcfa91f4e1d547d540f7823e03dc78184051e0903de15f80f71f3e396c7528477038e0624579411f87da0afc08f93b9113e228c44988d901ee11dc1e790ad214a12b601c95b881ef3bac01a80f6823f443487c90b1023e3bc21f6c4ad07da30a47bf8e9b023e3d9a256cf651d323df408f8f48881f12b419844058eaa3c021f6d3b9114623641f6411f88ee062408f43ed87da1d547a343ed890a0f3c3aa8f62879f0e041e740ed838606d4601930b16f227dc55e40a78a9a00ec05d884d01da120c13e828105b20fb4053940f0ab6152430087e8814f02ec01d884d01da0b641f680a715790a9e4cc8c16814f02ec0e0854d0ce646ec053899913c226f493640a7807615348dd80a700ba03b442680bb03820b64241828104fa09cc13382dd054e264c8dd86731c860e6493642a7854e180430686590d0652ec3f0840f17bd03b601d80bb0382153442680ed080a0d1429c8b75103e0bc42a78835157a25d43e786828a7326ac42680ed080a00ec0e0854d0a7246ec460924f014d14e642689750c1e28cc29c497581764a4c40fc403182d10160e0854d0aaa156c60183ff080a207c51487e881db00ec05d83ed109a212c55e400981da00240774955811a1b8a3d0c7a10f4e154248dc85f226d23ae8ab852691730af415b8ea6915f22e445742af855e3822434ceb1055e3afa3b9c8eb0ee621a2475d0cf0eda40c2468c77921b1231e81a90d90ec24382460c3990ab2246a457d5b3115e417a45cd5b3057a0abc80448af856e3f221fdd0a72376259a03cc76b0ef240d2039c3fb00e601e2204cc0308124662203c8090cc5031633086550cb6101c0624895a2d2070c0a4913a86cb0d94a8c483d86f23aea400c80113c112b64cc8007149d0d9625682bf057640e21abc35706c91e7e3cf95c08aff00fc72344518c3a198c987857f08a1004e3c380129043079c0f58b06901f057cae047e18c16175c54842579f3a093412b47b1979a4d745d647af83c22b0a3a6ce25275e3772318c7b5272e18c4ae9917e8e3f0f7c58d46b58b4e2baa32bc67f03410d5e1ab82b117f10b0616088b90925193613e84828c8b014c27c803300fe31ac4354637953e2e9a312d3d516b917e633b86791a6611bc589458f90b620d2245c27f09050d5e1ab8d4e875f408481284f91c150dc691e8831150a20f21acc3591d920dcc79c435986ba0d6c74b435786b20dc41ab901886b33b041ac8eb6839b1e8c3ea87d105e20bdc17e848b0bf219e407e810f039a0ebc1a985cb0c8d122e178848b10be0b52245c2f10bee122c1ee846f0ff6195a1d7c7f910250d163398c7285ff016c02f82ff146a0c1a17acad91745075e41b81b511de075c90d91ed08b6003c45941d7906e23bc3d1910b0ff651640da8cb70e3a1fb421288fb05ea0b7416c82db10aa0b5ca1181d719622ea43a183af068a15545f2434585ea06d441b885507f200741a243af8c2a18446d986f70c9a1f540a342f5906e23bc3d194590e3a23ec21287ed0ff606d465b82f51752163c1d784e9196218443a186250c9a18dc44182f305d635f437b830f0e020a6231bc3ff131a35a2312c6150f4608a4a19814705320cdc3ea93e28b1f20dc47787a328b21c7447d84250fda315c3fd860f0bb2163c90a943305320cdc18781f91a11163e3058c57036a32dc44195d705e60bac94f86f719621f543808743066e3cea274c83705550bd641b88ef0f46516438e88fb22161fec0da8cb70cf211840dd80d703ae262408782f5062632c456e874320a235ec4bc44c982662af2148d459036a247c6838f890521131e31f84c68107205c0418810898f0f9c3f2446788d211bc46043f787ee377c6f5835f1bb50fde1fb8e1f06ea386a1fbc35b06c638d21d8c0cd01b6))) (q (ReplayFast.packedGroup 6 0xfa2110c09d00f239dc09b8e3100a204ec868811305ae0b7c1718fe9217a438405981c70aca08840748fd310f20c24437806b00f616244ac810316c5097e04e813b21a204dc71880791cee368c6d28235049e3ea486c82d705be0b8c7f490e104423f4c184870e843f02744269529113907b6193809c81b31d8486c40c384de231a04ec09d21c240d403c8e7701863d6416a87670eca231c86890e502722134718824701b207b47d482eb217a12040e38b5f24924ae429641ed81863d6404e90e1206a1d9c86881391c6200c43b290e5118e044c07d818d02a71f6c84a40d981863d6404e88c721c240d43b390d11f8e431c36081391c62091c03c8e7700a21d94872811301b21f6c14240d99eb200c410f826d212a063403d886d1126080ca34908706da003c77140c380f240d404e80c31f520c0c06c823b047a38c451d90d881b301e473b8055206a027487093c5114a21c43b388c701b203be4d982c681b34344089827904f642547188fc7218e00cc9dd40c3813a03bc463409d813a3ea406180d901df098c4e640d9a1b240d438d80c3013a3ea4177804500f239dc7f480b3206a044c718805104aa0be485e852d0902071c074887b111e1ddc872884d16be097c84a818d03d9030e04e8fa905de0b5204ed03500f239dc04e80c301de3d6416a80d907f6117c01880391c624e0c86340ef8186027403c8e77206a044c0778e31027e08ec7e382c7218e3fa4019956b10d622ec522831d09d6008c13c815281df28ec04e40c3813a40d4061823b046238c44dc8f5881870274061897b1c61030e04e86e500f239dc02a81131b463694037813f1f8e431c01980ef00f606340c390951dc6288416a80c30176089c154875306fe1f6c44e42a981762004a1d40ef813a01e43728e77206a0154089886b10ea238466482d50186293c1f582f3217a12040e3844301de20642b0875285371b14490409d80f239dc81a805521b2085c452887d02260aa47f480b301d6158411e86dd118a0b54022919f117621c444f8957013a42f435a81391c621ddc87288290c8a036418e829b03b61c3400087530d32133a322c1391c6240d486c823d0226191438b46b58d6a40d2154d03521b20aa4718871b82721ad63bc90d0855301bc81a8079027e0aa41fdc48105e642f2154c0bb044e1c8c03c8e77042e467c45d823d0226368c6d2831d28a60aa203cc12f00f103ee11d8053152501e609680fb00f2458c1cc83fb016e309c61290bf01b118e606b8f4c80f304b438d884d21a21d2403c90d90fb6008c35a80d70c711d2607d812d21a240d406b88d10e36213481a93830fb61c2471880c9212a008c5ab818d04a22c1a07dc12d0e36213486890350ece01e487090d9246203ec06b87090fb60bec84a80231f5208e45f385a717d503ee91890d1025a01e486c90c701f61c6a31cd591195503ee42680d7068603ec31c87db00465644415471b8d0e227238cc255048e43644d98f5883a71e1485381d30b011c5e8ab90c6899f13ac27c84cf218d1b869898811181a2682353c6cd0aae23ea32dc41d0b310076365801d08ab0fc447d401d901620344d586cb0e66156c06b81c10d0e12ec52786e108aa007417982f107fe1184a11942d0722018c20e8add1e4e0d6c80a401d8d12220c55e801d001d12ee683891f119102e605d80b91a0e247c8cc43f189760fc432d86550e321cd439980f90f7a011c022803b038206bc05787170e3a1a9c51e832910a21f0c55e938d13ae11049f983008d4f0fc432d86550e321cd439980f90f7a011c01d80af0652120c42887c30e124e3225dc3f10e6603e40e081af06521c5c4288c1f157a110424f40f987e206d40d881af015e1ccc19487170e3a04ec09786a9060a03e4560846e891b21442e243f1815e1cd438e869b07e204ec24691b123aa341a246c0af07e204ec39a871d17190fc60e180430e3602bc39987350e2e291c4288c98872f34a41598dac861b04b409b8c12815f48c439983290e361cd438b86a70d3602bc95491d5072e0ed418681af038245a4a16835986b22a921cbc0af01a20fc40d887b9072e03cc09f43978e6a1ccc38d80af0d3647541f881b103821ee4068871901920f4438e839723fa560451543f18e6a1ccc38d80af0d3647544d1846301a21c6406483d10e3a28a40e191b11a0e04dc29287e3072e2042186c71b0e3a1c641df95b5284e46c2057d2e3015d082e1598f6d0f8a3ce2057c7330e2e1c6438d869b0e6a1c7425d828701ea26dc35380af09fa435c8618d9b101a46c4a1d90d522d23b7c35e9072815f1c6438d869b06521c7439a84bb050e1c5c35389b70e560c34057800b1fe646c4a1d91691d5e0d647e886bd1ffe20343439001089a513410540af86521a6c35387190e2e1cd438d871d09760a1c18689b70e560acc1df80af03825132186c85101eb03d406880b081eb0d0c07a80b0815f0acc1df8f6d036a07048b48e971e720fc435e80af091a0c3225dc6730cea17141a191d528510e5e09980d7101a1c6c4e48329026e04b409d80c901a20e5c3ed87d907a21494a5791850ba61d2440781c1287652f430a834d00da242442a82df1a66340c51c8d871a9a0fc462443d18c220a1c8e0433d9ef6435c1599000867316840cb91d0833f0114971885f067a33241089157045e437486c869d0d5e) (q (ReplayFast.packedGroup 6 0x1adc27c86fc813b156401ec047148d00d6004805b005200d486c8281132900d60048035212a049439f809d00523d6403c803d09060b9413390bd1f52134c05b803b09b2227c2ac8893095a431a01ecf590d6e002401a9095024a07fc44882e105b63ea43988fe8806b1cfc04e802900123d6403c8da31b4a04c413e864d1dc600d417082db1f523fa439883891122448c86c40298e7e00a4718803d1b8201e46d18da500761b9a01ec0091eb2425401e8245046601f681a82e11f5100f600480291c624254092805b1eb201e401e8ee3006a01f477681172bda080c87186c1218e14649ca8041250e179406081710345045e0148e3100123d647718035024a225c440950b0956055c771407d9eb200f47718035005238c439f8dc10e7e0b5404e807903da0a044488483022d00f600480291c62016c7ac873f00f200f40aa90d903fa224410f82d5013a0a0405484830a3201f210fc00921a20b6c106c767206907f60aa90d9005238c400490951eb2467c0f682ed1f52134c17890bc83db464c8cf80090e7e01e47f482d5013a0b841408fa9090652aa0aac75f21a104967ac908706da3b8c0a484aa822f42547ac8201224607f486390d928d20db428c81ec805343440048f591b4636940378031005240d408b8eed05c205547d49095108e146c36086bf218e438c09281fd210e0db43c48ee3235a1f8ca1891110292012c2f385150a0a0e8c0b395db2a6504960298f590062049444c4155822e00a481a80091eb20b847d4815505863fa20aac2350e6222449d486bf0faa438a08bd0d1005240d47768f5900120b847d48235006201e400a818d212a09fc1254015a7a222944388053143100260049035005239dc0049035002a38c408b8f59048e00c402882d5017601e46d18da502aa061407d807b1f5221b4449816907da09b486390950d821d844e8820321b2438c843836d0dd61b14771829b041a206a0aace77001240d400a8e31022e3d64123803100a20b5405d873f00f2368c6d28027043e0fb486386c1031a42541368fa927720e0c79e889f09d623dc0aa804309b207042a7881f060d055686380791dc605541d389b10c5a14fc2e6426d801240d43b090d904da01e43b28a01109a439210fd035022e091c02881691122224c8cf88bd27720c747d4903509020bac85e41699502080486c8fc7218d054e1359094818727940534015801240d400a80298ece434200ac0090e7e00a40618029045e00ec00482d5017639dc7ac873f00f2368c6d28fa900aa4ee444f8893016a13641f6854f218e0c1c01c86c1103e100c79e8015038206c4a428168816b08048638fc7118d00a601d8009206a39dc7ac807900523ea402a82312772227c44980b50402431c2898fdf015902d67ac8009206a3ea41188e7700aa4ee444f88f705aa02ec39f80791b46369426c8a0107da14fc2a790c7060e00e4360881f096e167427588df041100a6004873f016a231a004ce771eb201e46d18da5001238c401d802905863fa48ae88b122f621740a990d1043e09bc7d480b529c609ac86c8513212a1adc863824d0072443a10fc22f04ce087a137cda31b4a4f14131c233046e42541c490d882a70024718802905863fa473b915d0ebe4364458885d00763d6403c8da31b4a1d8c872815327da538c96581770a4229020a9ce771f524f14119815280531cfc0048e31013a1a8c01482811b810276426825f21ca0a041314029801238c473b8f5903de01e44da86a30c9a43641178267212a1adc36d8fa9278a227c4ab80150a9a301451e8fe910761c4c5a690c707d6129c01c89271e7a1e0c1a79086802b08bc73b8fa9278a227c47b909500763d6403c8da31b4a14fc06785590a9e431c01c84b713623cf427585db28d20db48438ee302921e241a79215287649b4015840129d21902004c06f1cee088471881151eb239dc028807910a209bc241822f002a00a416c82d7217a00247d440298062014403c85610aca434446985cb0b92431c275853f005100561178f59006239dc02880791fd20a1429f80150ac2159486885590b96431c27580298d82568200ac0b3045e01e40148f59006201440f7809d01d63ea443c887704d209948bd801512ae436484a95b902820dea142ce771fd202cc1178f590062014403c8c05050a02740758fa910f221dc134826522f6255c86c90952b720dee5a6908728d20fac8c0428580f21584608426f80f20b0c06f8fe92bd215842b285c921a1098e2c890d884bf01e442688651139092e2418221909a237c44e41eda8623b8a04ec055143501e604e80791cee04dc09d8e3121a201440f689bb21b213ec16684f522ae47548c884b1218e128c117825d0066425423d8fa910e61b74b1141ed813a07b484a81371c623d64018813b21a201e473b8051049611ec4358875022608847f480b301d603a42b281c721c20b9c85e4221813a07b484a81371c623d64018813b21a201e473b8051049611ec435919f05ba0b5c870821fa78a3ea20f6c09d026e38c47ac80310276434403c8e77022607b412f82211f52087c7f482dd05b2438485e856500134f140e388a510fa002210fc09d026e38c401881ed04be08847d4821f00f239dc028813b21a2044c0598263217a0b9c50f90e084c702cc0188051038e03a443c885d10de085403d837b030a) (ReplayFast.packedGroup 6 0x21345fe84fd102e032c33080d70ff61e9423a913b00f60f5a074c0cb01ae1fec46f80df101203a402c86c701ba11d421883d681d3037421880cb0ff6202c3fb80e91296035c46f83c3019603a440588090ff22122074c0cb0cc21fec40480d70fee194c32c88df01be12540e182c522ea0f9497286510629032ea3680d711be037c2aa80cb0cf2213407580d909fa11d41eb40d98caa357c1ec40cb81ba033c2aa80df019603a406c80eb88922502074c287035e0b143d4868b137a28a489d8495034d036606f855b0aaa0a1c065884d102203a48c080dd019e00ac39989bf084a16fc0758331021a237c06c8475078503aea1d924f001611d41cb40e9909a237c413858681b33a7c2cc833c8197155446f80df123e12eca29930b035502e6a2580d701be0f1c16a87f509762514065855b13ea15742aa891f0cee02e406e9453050e284c1a48abd285a3b34355880d089e113436340cb878e0b5406f891f0cee1fd442c40c58fea210c37083e0818303045e88eda8183030474a835d1e6d03061b9931c816b02d47a283691ea902d61b98578814b090c3cb407d934e0b7c1d9407b836e0b949944079803a22ca02ac0c5081100d62508a8c80474dbc81982311ead00262d0814e8003214444e884d0002438444e807b006a42f41798fe905fa39dc05982f91f5201541738023206a002403c87db21b2085c452887d06221de407580df21a215842e44035890240d4004800121c20ba417182dd1cee3ea47f481c700aa02cc01a80e910f221dc42e895712560a5c348842b043901ee44e800900f2210401240358002438403c82e91cee0b747f480b305c63ea402a8483045e002446280e90dba21e486c885d091600d201fc0b1076a1f2453a40358b8e4252004c009206a00d400090e1007e4c2c17e8688807f00fc00090e10af6002481a8079016e4ecc0908e30807f00242cb9034806b046c73b40098002438400482e91cee0454718832504bd00a6138807a8013000487082dd1fd200247d481f1061601e40148483045e00d473b811d022a434471889b50076193413990d9212a3d6417386dd0d6e42f48b381c708fa0e0444f88a311ce10fc22283eb05260fd408189cf084e249c3d58549106e1df48ed881c806b000417490e0805300247d4800121c200d4718803f21a20474014403f859a3d6400090e105ba3fa403c8da31b4a0ba473b803f00fa02b47ef90c704c63bfa03ec51f0a26436479590c6807f3d64117827d2ad6484c84a889128d20db41008ee3218e144ca1840358002438408a802985d239da004c00105c64382000c00121a2083401a8079001200a42414009801200048688275223900d600090d100120b34106400180fa00fc7188001206a163401a80790242214427e80a514fe2a2424081e303d242f4532802720a6582c17b83a71f521884332943501f624cc01780330d2d0296000803f00fa02947189035024201e484a8023031a009c89a801a814b002439f8279118d01f601f8e31000240d401a8079109a048444e90e5094a0f2c23983e3151500fe00480010e7e00fc13d88c6807f00fc02d80010e7e2654463403f800201f4004903500f200fc7d48dab01b100fe73b90351fd21c4c01a80090dbe00fc8f7407d80120b1c0048001206a00fe4dc80d88003000401f407b89060b32014c8a9001100060048045005238c401a807904e209d412e909509ee3ea40c6805304322294438807d004e01ec0009593006613ac4b390c680fb01e408a8e77016e0b3426c809d0a7e1262014c00904e600a201ac035045e00fe004807900f900d61178009206a00d471882550e3243641638a22806b00240229035045e1cfc03c803504c23ea411e90d901de029201ac009045e462401f9095033a08bc03c8009008a587481a80350e7e368c6d280b521b208f47d4805f073654ea05ac03f212a01e400480451b463694373403f8012011481a8035045e1cfc03c8da31b4a094c128823921b238c47d480ef04c24fb4a7083050c7a05dc28683ab0c3900d600480351c6208bc03c803f206a01f612582cc807f08bc12a8d5721b100d6004822f005240d405b84ab007e00d486c403f80f208bc01f950d02e2016c054863d1b463694129823d212a3ea417b953b265206fc26f93b2806b355c004402984be1a8c16640099eb20024014803500fa38c402d822f1b4636944ca90d9046e09340a98fa880fb091c11a807c806b030401a82d5206a00a40048f590e7e0bb4178829f1f5242f424080cb1c6212ac9948117113e224c05a411780f240d42408117019638c436f80570e7e056455b9095024a2d7c14188c6824b078421b88511919045e02b831d14de2ae445f843710ba0562065c121019503060048035016e0b5481a80291eb201e46d18da5013a431c01c82ed05e23ea40608e31024203ec0c389590eca3b8c26c90e50a9e213415483908183016c255854d00764ca437193b70b664a0a01acf59006a38c40188029001207bc03c82e105b60b947d48fe90dbe4f4438980b7113e224c0b4809d218e129c360892704061e0c11080c128d2120c84a828b210e0db43628ee3008644448d691690cda1efc1a340c19eb200d4718800905c23ea49e8889f112601e40148169013a088445388e90dbe0304872875d21b209fc4f540c1a18e01e4426848b21b2))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc3ea8152818318441554079818220fc02b80c1001a20dc88584fd01d6068c0d387a328b206d4aed81250dfe16fc270812902a61d3c03c810d22622b720a9c0570dee00349a8822904561b8c1f44129817247b4208898c821b06d4a2c87fb05ba0bcc44180dd0812240c2ad941c80f3126c05c82dd00f1030602b808303ae02d60ce8c568107015c10b84fc801b11340064073808620d2006c05700e60034560883703fe06bc0e180430cf218ec0418133019a1e8c3d2879d2a0a1ea441a88630be628cc37f929480e7015c03984c900ae2b040ff407380ae0034560863b106e03ac0d1807303da0672039c0570f3a1e8c43186ff0b7e138426391d71f8a066c2378469069628dc060400d958220dc106800d0ff6516403982cb128101ce106800d106e51640da81ab00ae02d40398299106e003447787a3041a516439a87ed0f3a218c0da83f90ff64e6c09980b10b9a225431f839d1ade35c4aca8f6a816b0834006883705a25162039c837041a003447787a30f3a218c26383f9112a20dc106800d28b206d40d5400d80ae083441b80eb001a01cc40b88110e6a1ce43fb85b50fda192c0948885052a285418f81330446060c303926d1d9901ce006820d063e015c10687a3106e1e744318153021a003435082ff0c1220bc05a85cd0162131c380807308d207545e4828c82a7015c08680b50b9a02c4006820d0f4620dc3ce88630e021ecc07584fd0fae0f7450a80db019a054c1b082d300e637ec39484690d120dc20a9c05706b2201410f410d906e003410687a30f3a218c26387010f661a840a98161021a015c18f86790f4a036c06687a92616059c9878e1d101607320b0c837001a08343d1879d10c602d40a984c7063e1a4c146415380ae131c35087a50f3a11bc44a83d507ba089205ac20d026501ce8788777207d00b602b8ca51072328a006c20d001a04cc2e6400d906e28dc02b8837041a03ac14c821d04620034968870b0dd2054c3f680f709fa02d48a99175272e05ec3ea87d3281201cc2fc802d25f2364c1b38d1a805b015c9ba802d02c20f247cd82351e8905860b080cd0cfd01ce02b829907660c8c039417b80ae03dc41b80eb25a2054c3f6870b0dd202d48ba84fd1a1e20445e3894b0cb21f7cb2092f9028a44ea05ad2d106b22aa443f80b510222b8c3ef8670816b0d6420a87d50fa605ec05a8cf70745003600682cf15e20b4440b88130f46196432987f90fda036c099882c801b088432487151ab60032118c20d026602c2110c221047609547da4221a09a090c7c9421d841a04cc02b883704320a64075820d09fa02c42e6821d059e0b7c039922323ae11a4554821fa0fe0d6c7b0421d906e086410f821d052a1e8c3ce8862843b015c10f883704320a6410e83df073a2aa4abd904d0f1e414c3b4856308de11a4821421f80ae20dc10c82990de20e74828875d2099087602b8073053108669688bc280e7015c0568643000a20fc039420d80ae13f41068217883a03aa106c05703ff07b40fec0eb033b015c0ce84fc83db20dc47794590f4611520d5c2cb23d9069e02b841b0751068e02b84fd106e020c477819d8836323c41c8c8c82d316d4408407b957a015e426807b12a6287402b407b833a05a446f807a82a71a6ca8140cb8346054c0658f5e82a7054c2a541a380c6054c83041919caa0afc742407ba8b201ea09ec00122c2437a094c64b0fda2c42065c2bb000101ee03d812900f60644601813d032101ee02b884d11c6068c03d884d29e101ee42680570346205c4098dfb0cb2194c32e87f9149e01ec5fe88030f4a11d489d8145180a0d4c09d8ba501960d0a0d1c329180601ea0cec84d11c6015a0c8c2d502d302e41944159899620d20aac15500023ab41588eba82af055c1578e1682af0adc15e8dfe82ab22e4434413d909a04f20a9c2bd0321053e198801d121104c673382b71cb904a65ff88a8824b16d42b58812822f433c7fc82b31ee503ee0f18abe81d303a47fb82b31ee103a615f82b71e2103662a293bf0c4902e606b800b81be01ec08b813110261ccc40880fb0172053c00584fd084a03a4092400b829e045c098881301f601ec05c80df0aaa03640949453072e002a0a7c117150e04c642887fb022e03ec03d80b901be04a602c8125883a106c0128c8d191e16c441c833d0ab62ff208bc0fb00f602e406f8117101a202409284bb0722125c6828d2d1079049609281171012203407d807b01be15542ae93970906209c1ee81290086059c0a48d27050d04a676688b30691049606f8117101a202407d838d0976045c40680fb071a24240a4807b01be120c2ae8043019e4e5c6168166822f03ec03d80df05aa045c27f848b024a205489b8a68824b037c08b87cd09fd045e16a811701f601ec06f8125025214d40878ebd0abe0b9c0238a0e82532e9416a875f0ed6265c00082e7083a0c8456e412585aa037c03d8117174a03ec05c81252b8a0b543af876b132e0004173841d180200942cf921b0859049606f807b022e2e9407d876b00021074428844e822f214403d80df0ab60b5424180dd02524c2c2fa911b157903ee42880d708e203ea086c4e50d9103ee42880d700f62f72077c071178903ae075883f14b103ae4fe8c5681d306d48f6878907f20a4424184c71129032e272937080f703a406f88df05aa) (q (ReplayFast.packedGroup 6 0xa6602b89de852f015c315414b80ae052a14ac05705e90a4e02b839e804b015c012429180ae193a00dc05700350a3602b8486850b015c56e420780ae081a141c05715b509f602b8a0084f7015c467427980ae11a206cc05701b109be02b85e884db015c24f426780ae2412131c05713f5098602b89ea84bf015ca16425980ae4e8212ac05717d5094602b84828497015c1f4424980ae32b2123c05717cd091602b8ca68477015c5d1423980ae32aa11ac057195d08ce02b8cb08463015c59d422d80ae32d2115c05716bd08a602b8be8844b015c59c422180ae2cf210fc057167d087602b8b068433015c599421780ae3232106c05718ad07fe02b8ba883fb015c5c741f980ae2e9a0f6c057172d073602b8af2838b015c23741b780ae32da0cdc05718f106565cf84b30b0503be4c78ba509f613fa076c0bb1325027e2e9849b12cd01c653d80ed08e201c404f81e303d2096406b89ff164d027e0388a7b01da5624238407194f6027c076847101de027c53d807118d203b454c8470813f01c453d80ed08e200340f181e9013e27fc54c8b28813f169c29f81b70336199c5768b8501a2027c0278ef908d606543c89336836f526c0db419582a206540cd8163036f2224576419b970e27fc59541958c42497a038c1950b2629ec0768471001a04cc06880c9062201c459681db171206bc2fe87a91b1641520cac5310b2629ec0768471001a078c0f4866701a203240ca890d121e244c499943526be17c42b480e3106a2bb4ab08b8681db015c53d800d18ae2ef40768b7f01ae22244ff8c5102d62a542d3935d1266243c54c8c530a620656aa8813281db015c53d8c57177a00340ee8b230c7e55840688c55032a31442d3819b18a6027c0278c272106307487f815101d9066e02b8a7b18ae2ef40ee8b232ac2315449b8ac118b1065602b8a7b18ae035c5de4179893a2ab43aa84d6829b066c293804e81fb015c23340a38146013e560804e81c3003c073404f81fa013c428814d02f2013c07e81e9168e59740708ad6829b07e40a640fd81fa05e2094c109106903f602781e9025203f40ca89ff1701065659280fd8252065457a81af0386010c0708027019203f20cac057036e065440c804f01c207f40e283492cba11bc4b28b90838b06a453841b7809e06545cc930b0bf607320d5cc2d088106560278851036e11340a681b503d2078c0f581ab170229c40fe88ad0266035c0ca8b9117620c4420e816b076e10cc310849311ca1ec20dbc1a9036e21440a6804f248a07ac01341b7809e21440f641ab809e2bd40f1817990a20532094c1e3009d03860f5804f80ae21440a680e1174206bc0278b3703ce2b0c06b8133111a17f40649245193a56443978179036e0ccc6c589f525c651c2027c057035e070c428804f20a6057463b84ab2269038602b8851029a07140f081291586013c49f8c76809f015c106800d029a575465088cf03fe19944999141009e2b0c0f08ba1261606ac0a88ca50bc621043fa91be809f015caea8ca10cca173c46788c30cd618fc5138a252cba024c06880c901c22e8462781250baa32940b78151009e1eb421e88a11046178c49189370fde1fc43a0879509b9083602b814d126207fcb0595610f5e2e820ffc057001a05346509435089e035cac841fda26a11040ae81fd0956414a0feca71019216b20d5d0532c1e038c10281aa83f3078c5da41ed83d2053602b8ca3029a32440fc81ed1766449c2308b45263e25fa0fcc057029a3244651846503fa2eca0a6c057029a2ecc0fc8cbf194607f60ed8b4503be038456a414d83f232fc42080571946317c20b81f9197e1fd41f5814d155231f419a8bf483f307e456a81fd08a62eca07ec0fd106907f602b8ca32afa015c65181f915aa317c4f6893f18f907e602b8ca303fa06a40fc41fd83be2eca0fcc057194607945a241edaafa003465f843518be077c56a80d70266065465d841d076e0f9c188872f17de07e416041d781b6184a0e6c1eb157506ae0d58851197906ae02b81ab175e327c0eb8b412cba07320ebc05703d2327a0e6c1eb15a106ae02b81e3193d069e3078b7505b633920d1d0311c1a13cc817419d80463e3c1248efa833727d49bc84fb09660e820c6ca4f05a9060e6ce84891ae105ee1ca91cd0459058602b847e82a706bc418412980ae17ac65141258c7e195a086c10d14fa04942298b5a824b015c4288bdb03c62f62086c05710a22f6c0f58bd881d7033408780db106903063178974816b015c0c68835016a2cf45a584850e5e000205ac0570b4e23e2052c1752365005600a8fa28107105c1e2908c80f3014c052402da082383c27c903c801b003406f8837005a1fd454d402d80ae00b4301860101d613f441b841d05560672016c057005a01e441f81fc80f3015c0168083016900b602b84fd01d610740eb8057106e003488588ef28b21fec0da8733025201e427e80eb083a00b42d581250c96257c060810d05e65724441412580ae13f441b80eb083a00b42d5800d0ff64ddc0da945911de464414c86fb061e07e409287d50432054c274860f0bb234240a3921510a9054e02b8d1101ae120a092cd211ee6347c4bc40c1906e003488588ef28b21fecaed87330ad64ddc17f864b044604943f080c082531ccc05c812905fe26ba092c83722160034a2c856b2bb6) (ReplayFast.packedGroup 6 0x1a631f80231c5e44d410980a5008a36846cf9191041e0b3434c903300d21e62052cda11b3e187c223813b014a4fe46e04023825602bc0118725001604fc08586c30ab6053e09980f911f5042e09580af00461c94005813f0ab61634476872b106e187c06880c9026603e440688090d4e23ec0ce804f029e55e4425810b02d60c4470681fb89f240ba0b5c04f048e0954114853d04f605ac92d410b8e4a002c476861f026604fc2ad80f911f61abc35384531c5e40cc7ab8e7526f24374085803118060bac17983ff16de00fc83a83631e79053e31f812b015e008c392800b027e1a042ad88ed0c3e114c09980f90d4e20344e494650fba22540a78b02833b16e49a5818387a2262a057c023030604ec0578181004902be0c1813b05a2035c057833e8047008c17f82d0804723b40ce8023248202b402f81610bfe06ee28f85212bee00ec0ac868300f50586afb800b007605640b0402381ae04e40ce88ed0266114c8988181015e202447d86c3004606ec188821d0456212c0ee8254837704e46b380fb009e022c35480ab09be4c3a011c133027200ec011830f1aca359c29c8f8f05de017c9f586a90b3a1ed434f82f9275a11420cec09310a204ac82988ed0016061c1358d671cc605b408e8479206105b60118f211aca398c8198f8f023a09340dd9030825705b40958183016e23b40ce84cb0c3e150403293f30dd60c7466f85ed1e6648c20cec16d0256060c476820104d635940fd828f206614e417d819c851f1b0ca4e863d278e0ff40b884aa84d70c6400542018c3e1504032913527e507ee6b38d651e42016c4ca9033049a06740ddc26b203905b6095800b016e05b4265805b10a2232c0c341ab8b42070a0c3c6d9053105b60958183001602dc476816d239e157402384d90596061c0b0880d2931061e2e98679035e070c0af885b003505b60958183001602dc476816d1b86156c0d582cb030e048466b8809037606bca87801a8377002c428829903d6099a0b0c28f02c1061e0b6855b03560b2c0958dc3030623b47908e0d205e080444b88811aca3c842ad80b7101a20240c381c1287615d400d4187a07240bc0198ebb2966061c1bc815a835704ac0c1800b148e09f4021880d038617bca5981af0452077c5b2416d8256060c00580b702da037c13e81998ee240c20b6c00b02da013c29381ab0a4a137c27181110fb648c44a881988357002c31a863d03332a0c16782672061060e12882d082db068c093c127024238b2095c12b025e05b402789b7074244c466f416d825e04ac0c185270d86035c0b64183825e0606366855d02db04cc05788fa821739d485d81c7090208aa07dd031206613c481740f783c20882041c1b3008a06d44e1407d8eb61d54819403f9c66432427c90da804f40bc257904a804b149c1d0804e803b2bdc0f1822480370b545ea840680172144005801d0ff6293400e800b004a44dc16888ef01be006c03e8027010618546e193c1007e060a013c0270c7e01ea041c01d001606d40e18025226e0b2c8f6814903ae1fec39a80df00fa3dac27380270e721fb430e817500f501f600e800b004a44dc0da82cb2b9247b2013c01d001606d40e18025226e0b2c8f6814903ae033406f80430d2a1f94085934b0f19009600e800b138a002c0da81c3001e270400ec00b036a070c02187fb004a007412888550292003c22d86ad030250ca00ec01b001606d40e18025003a26aca2c82d5004e0ffc3e8901e804f002c0da8025038600744d58d2500861fec5ba87bd0a6e4454a2c81bb10a21e8c3f687cf0fa21f2c03d4025801605fc0058851003644dc1f881b503861fec0128027119218342eb84630c962c42013c00b226e006c42880250ff606d40e189d507e2010c308802710aa06640a489d30172033c2ae82db00564e5c4f2924e804f4f041f3807a804b002c3fd81b50386275413e825109762b4c2aa8471083a35946b386628037002c01281fb0035002e560802510a2002c55f80270352078c5364027801621440418abe80170cc44288025001601f423880270e8a0c8203ec00b10a200940d481c500fa03dc238400b801628b400583dd0f6a214403d863f2b6211040d5864122ea46b40738a670199020e2f0802480fb214419280248017002c03e81c510a2009404181e314da29ac12f80f786922592041c02510a201f40058331156a29dc55f89ed068501f6428802508e2002c01281a90782009c0f4802529120cc42398851156a2afc0b68bf6801717b41498343010621440128775078a0c5c00583df00f5002e3da807b02ee18fc38f8bb701f6363c03e84150666252c005845901ee0b9c1728a75185617242369090866728ec02481a481f718fc6b184911ac2211451d804922922aba041c851004a0ccc01381770c7e0f7c58785ed293e00944288775078a214401282930eea0c5c04180fb14d9020e20b808312e240743e682df18cd0d0e428847100490cce0c2885106390cc6428802515ce178419881a914f10cc64288ae703c60092194c4df009d0c9655a81e314d50c8e13c81c51e450c860f48ab4863b17b403d431594ea013a185c635009d0c1e09b82d480af015c326402980ae00a217fc0570d450bd602b83448417015c10542cf80ae2082160c05709150abe02b8d3a8557015c31b42a980ae103a14dc0571249))) (q (ReplayFast.packedGroup 6 0x34403c819d009d01e6014805b00d21b0c01286cf00fa01640b98809003e058407f819502524de4156807881ff01a436186cf01ae300c1758f3f1166274c441407d8052016c03486c3004a1b2c36783f12262032433991630b82222c2dd804f0ea607440b0803f28a61d84601937880d3035c0a7405b801601a4005805b062640bc014805d20663c84706861f0ab60fc447d86cb207201f426c8043129a3aea03ec00b016e1c9202ec55b0d86115202dd2e30053016c005872500520174503800105f601f2031c31300150176014805b00161c94664805b0052266c29f805d013a002c18980fe8053016c0058b710242016c16a80630052002a031c05d00b60b541f68063009e05845b88f8f0a8202ec6928b75026a010c0e0899313e104d6005804f00ea3c8475d813506f206ec1b241359d763c8401882d50002563c4488897233e22040ad9449296640443628789037a4f4481b406396e23e3c029854100023c8435d805d00b60b541f6902f017613ac03184d900860e1c75d872f026906ee790836d0faa2b2209ac031096e03c447e88ff113221cc58e820280c7017402d82d507da14fc2de806301fe1c2400f405d80b601a4005405b826a017406b805b0f0a3324012413580ba000409a801f0e121dca02dc04f16e2021402d84fb2c52134202ec1f10002035c2fe805d00bf1cbc00e405d81ae00042e1804f00ba29ec0b981e300fa1e1417781ba80bb07ec53d401d80be017400e41fb999225da0f8c1f1003e0344064867f140906ee0dd816083e3214402c41e385aa0004268807d0ed21db417781732075068e100805880b72dc4000805b0345074666b8d9909f2367a09ad31500b1049e4c9881480530bb439240118022042a001c00302e6049c0228135019e074416681e3100e00a441a86e310a201ea014c0291836304c3f341e3808a06640cf4135859a07440228199026a067e42f8814826b01141668a3d0b3a07440cc80010052002c3fd87f70fea070c085915722ea04d4173961111e20eb413c41998ab6370c40487bc826b04d40054127800605cc16682e90ade0274000819f00231d547198fab2c3e4322001c1730332049c16382d3000201f40f18e0d20663e3c7dd80530d6207c436e871123de398c17e902d1252532c44f88a512ae21c49f488f3000600441f583f3128e40443c191751d76037c55084eb26e5078e0b98199024e0b4c000800b0eda04847174199824e002c392804500160c4c523809d0a7e03fa0b9c13b003e0a240998173033106ee158876d1fcd05ce09d817300021db40cf41998276007c099817300021cbc144915701fd05ce06b933f029d01f603e90370eda436a0b6c045019226220b0ce0d03f640ca094cfe709f23f8a093c289003d02be091800a80bf017c5a540ad83c6506a052c80d10121ef439c893c80f313e47a9406b9c5a04746e44069824e066202dc085057613cc7a9401f909601a4030800b003e008e167825503ca2c2a00fc06900c201ec005805b0046000418c80af0fb6083c18e93f3002e007c094406980c2002c02d80230002214403482670c7e44d4109806b030e097c05782010fb61f346ab848e80d719e4829922315ca254405b85a105ca359476b406980c2002c0c2805b0b6201a429f80df01ba033c128827d0e4a40c4706809d0dc619fc81780651f1e01e4100903280d3016c01180010c7e084c034867920a6488c572817312a202dc17285a1040201ac76b406980c2002c0f081eb10a2016c0118001030e0a3405780db019a19fc10040618046000402d80d70266114c03080c901a21cbc052806916c102960528023000204cc397805b01ae114c03080c901a2078c0348246814b008c00081330e5e016c06b845300c2214406480d117e201a633f820100d101863978061003a212c5a5406180ba212c02fc9490471017633d805e80b7008c02e805a80bf07a414a405d800225ec052405b80b60184428802300ba002c05682ff01be17440c3805f0caa19d468a8da1038617241da824d032e424202fc63f0076017c63381970f920a9202fc2ff019a00ec02f859d005616842ec81712c361772056c05b10a2008c02e800b05aa02b40c3826b0bfe359c176816c815b016c01182d500c200ec3ab905280b70184428802300ba002c00081bb015a061c33c905302e602dc2558a33293a016c3b985a10bba18f4285896c815b09ac0dd8061007602b4054888702c106ee17f82cc82c31b8c8bf88510162291c4fc833720a652cc14140b18b3a03340d540ad90a2023c8c88833059a1734058903080c3008c02e800b0076132c92095f7015a058402f815900f619cc8dd8635146208a4166849b043a308c0dd87c900c108a663387c91846367c69a82371a250876819811b1ce906ee12982411f1d0186849901d047a3e6202ec05d037602b202ec03b00ba023c2ce8d570386168405d80cd04a20b5202ec7c70fb200ec054805d00c258c450b420f847e26ec42342018fb61032057c00b0632080439290330eaa02bc17d90368403002c12882cd088e0b84171810b026b1d54719812b822a39e2085ce2f022a39d2057c76d1c1a090c7c7406b9b3e1db46b2406980460004052863f00d244d43b686fb009e02bc09d852b0a4e01ac09a845c815f18fc30f8e0d008a090c644806b1f1d029609c81370ee5) (q (ReplayFast.packedGroup 6 0x3fe46088b281df18f402740b389ce546a040c133001501c6722807080ff0fc416a407d8e9a115c5908b011bcd01d6a5c82bd29720ae47b840619c0a0adc030406b8a4e013c60c8061057e047a030c79b21f9014e02984fb09e2378c15f8e3e80a700fc15f87591efd00fe72584f3220100e627d84f11c7e0adc70140338a4e013c6e684fb09e2372a018c98b009d00a62158437045500563d291368023411c27c904c800700cc00a8029002201ac4dd80250276094412e822f000600c2019c02900d600444dd80250d9e156c22a401580d600a400889bb004a0054367855b13dd0056014806b002226ec012813b05ce0ba416e825104ba08bc0008969002a38ac7008df51c5e129c35c81f30e2202cc36e93b5113e255c47b8927053a1e0c1f587ff132245d471a8dd10e5e472a00ac029002201ac4dd80250276094412e82e905ba00040ce8968802702f4113401180520044171802900220b74009801500662e9409d8038806700a400882dd002600544c7806b00022f4c019896b00a613cc4ee88ff10e61634091800b00fe08bc03040398052004416e8015131e002c17480fe802b1b0c0404013805201ac012813b0026156c428938d0049004e035802900220b74000898f09fe25acb0f8bd2802300a4009801505b6004200ac02905ae004a008c02900d60054012813b00260b640088c030ab6523a008c001005201ac012813b0022002a018c4ed0279005600980bb00d600a400a8251045e09fc13480311c56377c7198e211bea00e436082db1b923cf41b6836f06aa374471a8e1b00861b1400791ad038219b40a3403180520054005801300d60b6c09582db001600c408a8e5280630944117827f04d20b6c01f805d0002002c05d807527a2227c449958f022a33bc6788e6f00620dbc1aa80431cf639ac26c91ad0a9e49c203ac1151cb100c60188e711cb239bc72786c127a20db4667403f82c2002a00ac02902760c9c030401380d600a403a80ef002638cc86480150d8601a436186c10062094422a822f04fe09a429f855b212e3eac869805309e601f425b401580d6004c8648e3301de01d4014802521b600fc09d855b049e013c22a81990d9606240ca90e6802703bc03a806b005200547158e010d821c4c05780251c5e04ec2ad86db04a230144e484550d9638d4085826504c60b7c1708e211c52486c6e483510166386c3ff837d0025042e00a80ef005201ac03a80af004a156c22a86cb1c6a04ec128822f139238ac01c86c11bea0a2c0858dc91e7a0fdc18489a482173014014806b1c560b94523921b0086374435e834f1c3502be36180b908a90056077807500d600a40858025015e04a4361803104a208bc13f826908aa14fc0ad801506da430c7d286c100a64ee4907956c802b00c40ad836d0316005401886c109e61a3a057c0ef00d6042c0128075005202bc360812900160944117827f04d206e409180311b3a366c7d290911ce63b7c02993b9016e010c44f84d9112614fc2aa81c10406072c0b941b98016038c0b0412980d60094361806880c301843438058815f1b0c8618069015d042e077807500d600a409d855b00ba002c60289c908aa1b2c08590c502523b740218a47022a39c2094d0cb04a208bcaf68891112e467c44089291f460994131908f069a06e4838410b80d601d407780290276156c02e8251045e115436581290e261abc4e48c050062042c0dd819521ba1b6c0de95b92c46226a0ded07b069e0e4c4d241bb805204ec27588510f85042e014813b001601742ad81bb009e13e47708043148e042a0ddc0290ab61154365813b00d60664773802900ba01ac09d81991dc21b6c253855b08aa1abc128822f006207bc0dd8e4f05c23a8c494889f112623dc49382030f2612e20ddc0290276067608a800a8333156c6028a3d00ba010c0158a47017a326431a86850a52182c0cc412980163f8c0948fed032a3ab40218115148e397a0cac9cb2bd903be03a806b005200044c786b3056a3f8c0ca813b001603fc128822f0062000415a86bb05c20b944b580532c3e4ee427f889f0582224c3b7820313a20db41aa8fed1d5a03bc7e7419580020ad43ac8fe480eb00a46ef8f5b032a06ec5d2813b001603fc0358f53032a06740148ddf03762e94130826912d608bc02993b9114a21c445188d904fe1dbc09d800b00660b946008381148601d423e83d283771d64000419d832a00043aa84fe832b01ac7a98ddf005206540128f570276156c27c800b009e4ccc08a813b147a394c1728a47008615dc16293b70b6e01ea0cac19500ba3d520cac6c3032a394c09680ae832b0464034800a82e70dbc20590cb1f5a159c873415ba122423c84b85671f3103be90d91ac810302e44f7407d91ea23f447f919f113221cc10a8203077a0202035c02901de056c2ac800b00fa0b6c035816182460454739407da2ae056c2ac80ef001601f44c781231749056e8ab804701de291c4e3800b00fa04d64c780ff822a2b3a077c04700fa03bc07f80d7214e46e436888150fea114c14d916300b2235400f40ff81ae1332077c07d005203fc02780c90c72455c40a899301ae04ecb1480ee81ff01f400084bd22c62224ab0805e80b700ac60984be805300a402d807d8aba1b3422a40798a52013a02dc02900b601a4361807d00b2009440480d70192) (ReplayFast.packedGroup 6 0x4b8c1f8800922c6022c01e86a902565074987401b87e2035c47d86cd0d864b8c06880091a0e247c9bc80571012006c09c809313ea1de4504805b009e458c050808b003e2444095857d0155016e4fa937909e203ec6a18f2480af002402accfd00732144006401b87e24b8c898800901ae23ec36686c3029a006c404858d26f2247c68380d10192114c3959397006616e402786fb007214bc32f81c302a2014c109810a80a700742a1803f855609645a881db045900e6004891f1a0e2444a1d9545024a0e2c57480ad055d00ce9a581830b89006e0978009123e341c06b80c922c6031434085bb00361bb43a9877b04d900662ab92988013002405d89930032035c06e82510066153c2ad866f05ae0b6c01f8287007200ac30580c316f500fe1f686730c2219d42e58a172242029c4c540398012006406b80330176156c33782db0a9e264c16b83ed04a2037416e891110a2082404894b1142e4cca019c019001202ec4c98039006619bc50e81b50d0e00346de8dbf233100ce004801901ae0b6c16c82d704a208bc06e80bb13260b7401c80330e3a1cdc2ae8555180620340da8883272e107c97183bf007e01543f0828116f500fe6dd8cf31b3a36d469c8db91b6e0dd437a40338012006405d812701ae094406e87cd0fa2219c16b828b12aa029a00cc0090176264c01c8033000600643378815007e04ec42f87cd0f4a5414035403f8012006401980030072002cadf803f05b6001408a8190807f002401f899910a2051a01fcb530011006600480330176300c00c813b01fd00ce09b854c8033002460180bb13260b6444182d70e3a0b6c16e8019001202ec07f8c02803306d40688b7b116605243548fd51ed61854308806c801300e40048019026e035c01983f1067e053c0c086cf00ad00ce00c80d7026e002401c8ba5007e00cc029401990a2006202bc003022e149c0278e050566047a022c6cf08a900ce0b9804f0f0a00ca00cc251001200e400c80b904ea09cc07c804f25c6014c8ab803380c2000a00cc019147a011452384d90b3a02f400682510016002401c805b00ae2e9401f805303ee09cc0b98de50f0a0454019405b84a2002c19e8e8903ee09cc08a8de480af0fc419f80090072202422a86cf077e56d47b58679281e209c03d4045947a002c0048039008a011c021803b174a070c1f8833f017e045c6cb8032803300341288009007219d402d8c0500ae017419e8ba507e2272419f84551012026c08b86cd009e02744ce807b0032025ca4d80ff000638141a7825f083a082a04ec1af2c7e1bca02ecc05008a266c7ea405b801202e406e8535151d015e0068251001200e402b960f00b60cf45d2880d1392097c17388272436252a02dc27504e609c4022886718422c4202bd61100f50026004813b0ab6115436586cd1b86017412888511cda4e3401d80570e0e215c30680a4801300248ab813b0012156451e883b013a04d4005400990a204ec00480b9147a3014517805b04a21734608867509be1c24736938d0076015c255859d0f7a24ec40386d71259002609d825104e209cc13a885f22be217c40a87f7226e489c4288045042204ec128827304ba172c2e680cf01d2186c30b87b5016602d41a5802b001201ea074c25104e209d44228b110c0a01ec05ad2cf021e0b9c0a9405b902e2144006805a80d315648dc405b90be2ff2029cff9220a0adc867403f93762e9201ec1010b72046201cc03d009e00e42d7800a807300f42c680d7007200fc38e80c905ba264c4d482d705b222cc44181490d5203d41868682807f00fc01c803d009e014c36186cd026e000c02d806909e63dbc1598ff480d31d1c001405b96ee000a029c069007100fe971803981ae00f4027805300b61e1401f89b3026e00e202dc04f060e000c4c784f309f613fcb1480e8807f09d41398039800600e426d803f09e60adc7fa405382da035c01e804f026e02ec16e8003132620547a6805313261f34409403d8b1a02d402d815b0ada00f42c680b501f202e406e825100b6056c29380910b3a04b406789930c2213848cc8537084a049a0adc70904a104b6300860b185d016e01e858d016a03e405c80dd019e09442ae805b0bb2069c015405b807a163405a80f901720b6c16c82d7019e157433781270aa60b74ace899304a21f342c6805b0ce60a143e88d0280b7037406782871222024402d40f9a2ae056a05ac0d7007b163401e800b026e02d407c8160816b163401e800b026e05cc001812d019203448b1800d031204ac4d184df2272161416e865d0cbe263c40a81c3016a1f8c3b787db0a4d06263378bfc82e726ec475416191f60cfc754412b82c205cc20e812b065d05ce2cd8593047105860b0841d048a169c1194161825631a201ec1130b1a00f494583b4807b16340b9811304a2026c01e411989be44e44f7863b2aad026e26f8c0508aa1b0c3668527013612aca1b84d8807b16c42d4858d0226058426f8c05023200f425582e905ca000caac82072436106464a4119945e19d4089858d0b0a2b3c32e81190f7a00ec4c7417385b60b7489c416189be19d4128815b04e609d40e986090fd5056e128827304ea149a0a3c5c905b60b74a6f407f854601fa09ec61d24661bba095c5a718c104a600681b7042e0884586819a8247048408a8e68821718fc33f951d0ba9)))) (q (q (ReplayFast.packedGroup 6 0x13a036c4bd009d01ae2dc804e80c7140c02740618982013a02fc4c5009d017637f804e80b71c1402740578a1e013a02ac51d009d014e047804e809b0264027404589c6013a020c4e1009d00fe31d804e807b000c431403b8006020201bc4e51c4500d600180de805b0a7c20940158c522f3c12787ba80231c240274007809a1b5404f90a70f0a001c00881f50f4a47f4318802d240a1e3c01987a5012a000c00a85f3026603343d4807a8067000c48040158006194c00a402d8006429c3d282d3226d009e32f81c2803b205400dc7e30385004685387a500221b543c2800322fe1c0c2da801585a62052008d0a70f0a1b5431780030f4a24f43f34007a14e221c3c24005800a010400192e9011e001c0ae8612800f001402092e9011e17d2002c007008200542668517065600149c1801100362e6c341807b00060c7c16a864705e61a2200dc007008200548dc86d128e500568fe8003019a01040af84ab106a004404a807a8023000c0994007ac2a141c289804102864e0c3d28007002218bc0608e128023000c008868d05ea1604066866c802318bc70980030e721cd412580a101220bd451f814503ad002648480d51b09001e00187390c5e1cd4003400580060b4c00240078f4a24b2002c785000a45fc04887e3214e18bc4d640058f0a1b54853809f0006205432985b50f6618bc4b783ce8007001c0018009000a00ec00a8011003624545ba82d512ee201c3e7879d0fa21f043d1854d017625bc2548e43054e14dc4f488252b4e1edc054873d06a5006e0028b090012000c4dc885f102a44dc076801b0e3e06a407e401b8012001442f881501da22bc89b800300760054005801b22ae13644cf8a31272e13ac46a8277130e4c0c1ab8155006e0c4c013401b800a246c0678009002a000c003884b00f600ec005930b02b21a4c4d5802d04ee22bc90282a906260daa008c005001234940028653033d001e004801b000b000c00a800b001200142778c030ab61554003801128a628cc6b7811d19d500462ad800b278e35c408e8cec800f00540314005800600142bf80b8800b000c2bf8015000600ec51e859d0386002425d880900a9000e4288011001200340018cfd143a032c01a8d810ff62044365853308a9000e0088003002a002400387fb003a00cc01e853f0e6e156c2ae8555000a1f6401f80450c2219d4a0e93bd0a4a196c10340458d4a30cc37586e50e0209f46848b43165e35bc69785671af500fe0da8006807b115436186cd271a0012019c69b0e66115200ec011001234945ba80070ff6005450b9453036a27a4002854f2719001e0088009000e1fe4404818c800f004400a8009000e300c057801c800f000c0058b7505aa34945b8818d01762664a1d82a7000e04840d7840504be0dcc46d401d802200540048c031a0e02e448f87bd008e4e340a64011800600540058009003a56fc4cd804502ae0484008401d803a14fc4718003002a002c00492e323aa33248c8915710be055c35788b7102a4cd401985bd009e13e40908026806720543fa8653001222bc1178003116e489c0ab8b8d002a002c019815501ce048401384f925ee013c47e91ab266618ecb27894f0f9204f415486fd06be1b6c80b403386ee0c4c5c58026803b02ec4c992e3033d006e40988170ff21fec42f818c8023045409840058a4e013c001800500ae00442798e150572379a008cb6d20910016293804f0006001400d84fb16b2004200dcb6b0005001627884f900090056004801b002a0b5448d801d135620543fa87f722ea0b5422980fd0d3e46443da83dd285500b64d588d513f1007600d8009002a0b5496c819e802b002400d80bb1326205422980d1002a22cc0e1859d01060074a5e85f706450076004801d002a070c45980d1036203cc09f80bb133228d408380d70919007600a88b3149e1a6c0e181b1003602ec4c988151026035c004813901121ee4369801f0f9a013c948808500ea13c42684015805a0344229801b0176264c40a80d7001207044d58b751a4a198c1538727018e016c00a8139010a00cc0b3814911060bcc89c94c9009e168c00e403382be1e843a7899c802b035c05d89930012006c40a89ab1a4a07045ba8663018e14bc1538151005a114c1bf92ff2a4a017c2c6804f002a014a016c0d1003602ec4c9881501ae0024049802d038226ac284815d16ea34940798663054e04fc0638571010e565c3ce82eb20d100b605d81248037002406480d101ae0fc447d86c30d9a006c46b8993036a00f4016804f2a4a031c1e88972805b00f400480d101ae006c06488d7132622cc02d813f00060fc447d86cb11de20dc0a881b50d9a1b0c35792e308a61cac030806b0df601742428477075e00b4175884b00660ce401f406b8b1a38547948e65163e416c3c085c10e420dd44b19059127226147ca82eb208211dc0e3823b01a607fa030c00925c60fc406b88fb0d861b3401e80d10036032446b89931166016c09f86cb11de20dc3958311061e01762c6885109d60544229803f26fa1424aa2816a80b70bc407981491105015e7b982b9209900f61f880d711f61b2c064801b11ae23bc366872b007a007c0508056807b032400d88d707e2035c47d86cd0e5600f402bc04f012622cc0a880d708a6214401fc01d0a8e4e5c01f403d8272032400d899301ae) (q (ReplayFast.packedGroup 6 0x1de0f3807a80e30784041403181ce00c2023c007008e0282020c6fb00ee188c25a85a525ea250c1bc890b1156096a01ec03d00e2016c02e8168807b01e464080410f461e7401e403181ae001c1948030814b0ca406b4035806a4f7a050c0350149022e01a808a811300d40444099806a02b204bc0350491025601a8b4a812700d41224085806a03c2041c035047501fe01a8bb880f700d411c4075806a0892038d2d101b901b60af858e80d3077c01d406783b207fa032c1e103ce0732016c02d0171018e1f5812880c3293405c405f87d6252a02bc3eb0691012e1f5826e806f0cb405c402ba24e02e2014c0990171009e04b80b8804723bc05c401d812602e200dc7fb017100660da80b8802b0fac0e24005806a0012003c851000d004eae48066800f001c00e8047012a01ec009801900ea0bb414482f1002a020408181868033004c04a807500f6001c00e801905120bbc2ac801b0102018c050858b0cba01a436686d1102900662ac80810142006c04a8559008e00648dc86d100c6008c949858a8047020400a8013008e0a841798022803b006c04a801d00be01a200ec015063e004c16d82d90542008c040401b80260b0c04a807b000e015c03a8081002a004c15182a100c20214036801d0142009c05382890035009e04a806d0102028402b801305460a84030801d00c60bb42c5865f03860b2c3f19292803b1c84050874f0105004e040809500f601d400385590026028433a85730e9e009c18f954505aa007436680470ba616d448840278026156404080a10e9e1d2c2b98675012a015c01385d300c216d43d0943b1c25009e00a80070102156400980ed003a0b9c06680470047054c0c3401da39e0b52009c0150102004c18f801d0096061a00ec09500c6156404080130142162c32f8015063e0074034801b8036008a00ec09500c6156404080a10b161b3436892928027004c181800705aa473c366807f012a01ec03a80cd003a5514111867d0f3e154200ec00705aa473c00a80810046001c16a8081001a025403a880d01e5004e0038081012a015c03a82d5239e01ec009801d05ee0a241e780150212061a00ec0b705aa003418080650cfa384c406904521ee1d8487d4013800e025402b84290026009c00e82d5060a0c0406691cf00ca19f4709880d00b1007618f80150852009c040921b0172007402580d900525554086401d804e156404080a1012a018c2c5865d0cbe0b4400e4027802610a40038559002a020404a807500560b549e587248027001c2ac8081012a015c013807100fe0b5436693cb239e004c0508037010719d42da87a1137a07047094071804e10a42ac8015010200ae18f82e901421d4490d80d9226607540be81d6804f009c214800d0056156404080a1063e00542148047030e012c30c402b800e025403d805705aa0c1418080cd239e019433e8e13101a3f2c80687612009009e2148026802b025403d8075000e00ac48b8447002a0b7417380710676009e1f7921b0171005604a807b00ea001c0158917088e005401382db05ca0cec03883ef00fb22cc05c4071909e375c48e8f14804f0254040801500c6009a025c10f0ab20282015c02b012a018c04082e305c20054013c0df0142009c2c5402b812a01ec03a80070096001c04a805700ea018c03d8015005603240d0402ba7ce01f40df822f0495005600a8081012a018c01582e105c6037c3f180a10b1619741688814805700ac00a822f012a01ec031807500ae001c03e93e708c606fc125404b843635cc684824f19a500ae06f8163002a08bc006809500f601d400387e3260200ac21d80bb00e100ae0b187e30096006404a807b00ea084c225819301f500561178081001a025403d8075000e095c00a80b30056064c04187e30f9203ea041c08301ad00ae117809500f601d40038257001a0054666804b00c6015c01580f881f7025403180572c62205207ccdb108c625b2015c04b0102025403a806d02be00ac05040b38102012c04a80750aae0064050816302be00ae066824b005619b40594095812a0202053c65f0362041a011d4990045025604a80df014d02f602380bc812b025407ac04701be022a079c123182903b62bd80a0800f00d400340e9a8a602e2073c035014d03763ce805d0079035e01a80a0805b024c016845b001d035602680530055034e14f80b8817f05d405f40d182fe02e2064c17502e2075a061c30b0d0502ee34e869902f502e642880b9017607a405d81e7018502260448005009d02ee05d8851017102ee06480ba819f189c33d800d08d612d43c885010df21c7a04ec633268e0272065c08f1195032601d81eb0cf606a40a540bb90a202ea063c011099502ee05d8218818b07ac01d40c3813e07740f640c18c7e0f3205fc0450c3902ee05d803a817b037c1c240bb83d602e610b803b0176085c01d81a9017102ee0ef8b9c8173079459a40b5811e1682057c841258102b602794ad010d02ae1d2878b069902a61948584814f044c5f640a582261362050c1130b9101ae0898110801701ac005409f88a6002a04ec1630fd1026e1f38c2c80d3011c03440998006271204bc0031381024e00189828123000c2b1408f80060332045c4eb0999013e295804e8113148c02740878a4a013a042c4c3009d020e2d9804e80f7144402740758a26) (ReplayFast.packedGroup 5 0x1486190a30062065c03e400d80de188c039807f00ee00341bb85de810b008c01d40118006039c0518010801b1654006407f82f20032007c2c9001d01ee1ed800e80f300343fe800e80ef4b1c0064075983a0032039c4b5001901c6298800c80df19a4006406d8cce0032033c31b001d0196215800e80c7169c00640578b520032025c1e5001d011e1e2800e8063105c007402d885e003a014c03b005a00c40148031005a0ca402381050006036c985806d007e02640638088808f06bc0e1802d015214ec0394029818600a2018c02d065203bc0188087008701340298003016100d62ce81aa806300b40778329006200d4044403180060334002809c805b003c018803b005a27fc42894a08083000ca4c937d0f4e02f2018c03b005a583c428802b2baa003c00180f50062010420b80268083003c00685a90636010c25a81eb208e2e4c18f83b900822d9a021d4a7001d00c6006800f0b52430c25a94a6805b00ec01681af011e070c021810f039d00b69188028805700ec0ef800e8053003c0f581df03ca2bf2011c1eb001d00762ec81d6801f2b04428800f036e000c040829703ce06a410f401181ce0044018401581ce0292007c00d001e018c01c803b0b52005400e823110a208840f09435039a24c40d788c31d6a012a00ec063002a00ec00e81cd10a203da00ec01d02be05940478960803b005401d8063038606cc0d781cd03c208841cc80470c590056aea800d007616a401c800f003a023c00a81e1286a24c449a88c3120e485c01181a903f9008e0069135088201bc0ae80cf01a9007e06d80a6802b00ec00e8015001a214404785a9226a11042f6806f02a2057404d80d50e76061a00ac851000600ec40c8039001e066c0d487ad242e10e40ff801512fa26040d6816f119a10840e4811b041a015c19a9013071e0c7c1dd8186803b2144007822d03c200640fc960f0469006600686670a6251ea007c03b001a003c4288039003200ac2d480030036009c014808f00fa0074069814901560384ae480c905a200b4214872b0046026c033801f08460a440c388dd0f5a0c648c9895d0efa50147e0400f80c6000c013802901a201f4040800f00ca008c425822080cf039c18a80d6809f013c003807880c7214403180030102079c033406980fa006489d81490051018e06888511032027c0c285ed03ce018c106400d80762144034800d00ee01d2006c00d2baa0212006c06910a201ec2d8800d286a24c4499914100e201a4428807b2616583c82981510126038c95182050f2202bc04b406980d2214403f81eb03ca06a404a408381de026203fc09f00d301a4062885100fd))) (q (ReplayFast.packedGroup 4 0x35c33a960f171200c402c80110f9a1f1c3ed91c900be175c05f400d801200040ba8017000a2144073800d2c1627fc045803103460092004c00102ea008400b8009006e003642880e70052000400b808517122eec0208bbf01160032004c001002e0014022800900275754041400980060004022800501de013c0ba8017010a214400380d70cea583c5c480130022017401e87cd00b6005402487db0012175c01940158cea006cab38091142d004e42880d70182000c02280ef009e005c0ba81a503ea004c0018675008a03bc02780bf01d21c3c2ba8c1a800302d403e80b510a202140658b89000a00c400080e700290006001808f13b62764033805700520d048188edf177601ac0178e7303ae0b0c168805101ca05047f2800110c222d49f44015800603bc1d88005800a414c497930a800b000c00280db002900160428851000a4df45df8b8900ae014c04680e700e62d9c023806e802b000c01a808510a200149be8bbf1712015c2ce801d2be200545dd80d7001a028c5b38047212200c400d8060802b00d40bb88510cea00a400a80e700aa1ed430e4035800602144288b891726010c33a802901ce014c051804d16ce167400e803501d2198c01887f500f62f0201ac53b0069010e0028851010a2e249be8bbf1776035c006804280df) (q (ReplayFast.packedGroup 3 0x6428800300720024015800115fa018c5608aff00162be40148007272e2beca1a8931118603340068aef004e00b4396873f000a054400f81c2800b00e403a8023000900360018039001200ac0008afd00c62b0457f800b15f200a4003939715f650d449888c3242e01a2005c00300da018c01c8009000200ac03880190e86006c9c58061001e2bba004c03910a2000c075809f0046027c06b8001169e03442f6800116620194038809f00ce015c0c78b5500f21fcc3a195c70f5a00fc48c895b09aa1dfc37c8088800300ac0004005801600a2000c0030102000c0428851000a000400b8009001a03bc022804f0026) (ReplayFast.packedGroup 0 0x804b0075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38491 : (runProg 6 (evenMask 217) (s38491,get4 s38491 0) p38491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h87 h90 h94 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3147 109),Z7622,(R u1 Z3 1)⟩,⟨Z906,(R Z4432 u90 90),Z906,Z906⟩,⟨Z1505,(R Z5436 u90 90),Z1505,Z1505⟩,⟨(R u107 Z2226 107),(R Z6809 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z165,Z3417,Z7708,Z165⟩,⟨Z1034,Z4790,Z1034,Z1034⟩,⟨(R u16 Z1633 16),Z5688,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2478,Z7152,Z2478,Z2478⟩⟩,⟨⟨(R u87 Z336 87),Z3649,Z7823,(R u87 Z336 87)⟩,⟨(R u87 Z1196 87),Z4937,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1863,(R Z6200 u94 94),Z1863,Z1863⟩,⟨(R u124 Z2663 124),Z7406,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3885,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1365,(R Z5238 u90 90),Z1365,Z1365⟩,⟨Z2038,Z6492,Z2038,Z2038⟩,⟨(R u56 Z2866 56),Z7482,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3235,Z7645,(R u65 Z25 65)⟩,⟨(R u87 Z968 87),Z4536,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1541 u62 62),Z5466,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2243 43),(R Z6839 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z186,Z3501,Z7747,Z186⟩,⟨(R u87 Z1071 87),(R Z4826 u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5755,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),Z7204,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3712,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u87 Z1229 87),(R Z4979 u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1883,Z6332,Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z7425 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4023,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨Z2060,(R Z6584 u94 94),Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R Z7531 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u124 Z3291 124) 126),Z7662,(R u65 Z65 65)⟩,⟨Z998,Z4652,Z998,Z998⟩,⟨(R Z1594 u23 23),Z5502,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R Z7775 u94 94),(R u65 Z232 65)⟩,⟨(R Z1121 u6 6),Z4858,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1771,Z5818,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z7236,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3767,Z406,Z406⟩,⟨Z1279,Z5022,Z1279,Z1279⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨(R u56 Z2792 56),(R Z7444 u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4104,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1419,Z5306,Z1419,Z1419⟩,⟨Z2090,Z6696,Z2090,Z2090⟩,⟨(R u124 Z3079 124),Z7572,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,Z7684,(R u65 Z118 65)⟩,⟨Z1018,Z4746,Z1018,Z1018⟩,⟨(R u87 Z1612 87),(R Z5625 u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),Z7103,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 Z296 70),Z3606,(R Z7791 u94 94),(R u70 Z296 70)⟩,⟨(R u87 Z1180 87),Z4884,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z1818 107),Z6008,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2590 49),(R Z7260 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3830,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1315,Z5200,Z1315,Z1315⟩,⟨Z1996,Z6454,Z1996,Z1996⟩,⟨(R u56 Z2847 56),Z7462,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z786 16),Z4256,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1456,Z5368,Z1456,Z1456⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨(R u124 Z3099 124),(R Z7597 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3186 126),Z7628,(R u1 Z8 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R Z4468 u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨(R u107 Z2230 107),Z6814,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z173,Z3460,Z7728,Z173⟩,⟨Z1038,Z4794,Z1038,Z1038⟩,⟨(R u16 Z1639 16),Z5710,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2486 u80 80),Z7162,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u87 Z343 87),Z3656,Z7837,(R u87 Z343 87)⟩,⟨(R u87 Z1200 87),Z4946,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1869,Z6302,Z1869,Z1869⟩,⟨(R u124 Z2674 124),Z7411,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 Z577 16),Z3983,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1377,(R Z5242 u90 90),Z1377,Z1377⟩,⟨Z2047,Z6528,Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7488,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3246,Z7650,(R u65 Z32 65)⟩,⟨(R u87 Z980 87),Z4556,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1572,Z5473,Z1572,Z1572⟩,⟨(R u43 Z2249 43),(R Z6848 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z190,Z3512,Z7757,Z190⟩,⟨(R Z1093 u81 81),(R Z4832 u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5762,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z7216,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3722,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u87 Z1235 87),(R Z4984 u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1887,Z6346,Z1887,Z1887⟩,⟨Z2731,Z7429,Z2731,Z2731⟩⟩,⟨⟨(R Z617 u80 80),Z4031,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R u56 Z2065 56),(R Z6596 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2999,(R Z7535 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3297 124),Z7668,(R u65 Z69 65)⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨(R u87 Z1600 87),(R Z5598 u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2309 45),Z6873,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3572,(R Z7779 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1128,Z4862,Z1128,Z1128⟩,⟨Z1775,Z5856,Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7242,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5030,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R Z1967 u6 6),(R Z6416 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u87 Z2828 87),Z7449,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z750,(R Z4204 u90 90),Z750,Z750⟩,⟨Z1427,Z5317,Z1427,Z1427⟩,⟨(R Z2099 u120 120),(R Z6739 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3085 124),Z7576,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,Z7694,(R u65 Z128 65)⟩,⟨Z1022,(R Z4771 u90 90),Z1022,Z1022⟩,⟨(R u87 Z1616 87),(R Z5633 u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),Z7117,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3613,(R Z7795 u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1184 87),Z4921,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z7264 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1319,Z5207,Z1319,Z1319⟩,⟨Z2018,Z6464,Z2018,Z2018⟩,⟨(R u56 Z2851 56),Z7466,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4280,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1460 u90 90),Z5376,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2202 u110 110),Z6789,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3103 124),(R Z7601 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7634 u94 94),(R u1 Z14 1)⟩,⟨(R (R Z934 u81 81) u90 90),Z4492,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1516 u94 94),Z5447,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2235 107),Z6822,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z177,Z3488,(R Z7735 u94 94),Z177⟩,⟨Z1042,Z4802,Z1042,Z1042⟩,⟨(R u16 Z1645 16),Z5720,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2495 49),Z7192,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z348,Z3675,Z348,Z348⟩,⟨(R u56 Z1216 56),Z4955,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1875,Z6312,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7416,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z593,(R Z4000 u90 90),Z593,Z593⟩,⟨Z1385,Z5249,Z1385,Z1385⟩,⟨Z2051,Z6540,Z2051,Z2051⟩,⟨Z2946,Z7504,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3261,(R Z7654 u94 94),(R u1 Z38 1)⟩,⟨Z990,Z4572,Z990,Z990⟩,⟨Z1578,Z5480,Z1578,Z1578⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6852 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z194,Z3521,Z7763,Z194⟩,⟨Z1099,Z4839,Z1099,Z1099⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z7223,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z3758,Z385,Z385⟩,⟨(R Z1253 u120 120),Z4997,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z1892 45),Z6356,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2759 u62 62),Z7433,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4056,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1409,Z5279,Z1409,Z1409⟩,⟨(R u56 Z2069 56),(R Z6600 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7541,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3309 124),Z7675,(R u1 Z89 1)⟩,⟨Z1006,(R Z4738 u90 90),Z1006,Z1006⟩,⟨Z1604,(R Z5609 u90 90),Z1604,Z1604⟩,⟨(R u109 Z2319 109),Z7069,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3578,(R Z7783 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1137 70),Z4869,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1781,Z5978,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z7248 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨(R Z1306 u81 81),Z5042,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u87 Z2833 87),(R Z7453 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z773 u80 80),Z4216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1437 u60 60),(R Z5343 u90 90),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6755 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 Z3091 124),Z7582,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z149,Z3357,(R Z7698 u94 94),Z149⟩,⟨Z1026,Z4775,Z1026,Z1026⟩,⟨Z1625,Z5653,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7138 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z328,Z3619,Z7803,Z328⟩,⟨(R u87 Z1188 87),Z4926,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1849,(R Z6136 u94 94),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z7287,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3866,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1323,Z5212,Z1323,Z1323⟩,⟨Z2023,Z6472,Z2023,Z2023⟩,⟨(R u56 Z2855 56),Z7470,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4328,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,Z5392,Z1471,Z1471⟩,⟨(R u43 Z2212 43),Z6794,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),Z7608,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z7641,(R u65 Z20 65)⟩,⟨(R Z959 u23 23),Z4520,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1521,Z5459,Z1521,Z1521⟩,⟨(R u107 Z2239 107),Z6828,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z182,Z3495,(R Z7739 u94 94),Z182⟩,⟨(R Z1064 u23 23),Z4806,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1660,Z5737,Z1660,Z1660⟩,⟨(R u113 Z2506 113),Z7198,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3684,Z360,Z360⟩,⟨(R u56 Z1220 56),Z4959,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1879,Z6320,Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z7420,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z606,Z4008,Z606,Z606⟩,⟨Z1390,Z5259,Z1390,Z1390⟩,⟨(R u56 Z2055 56),(R Z6574 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2971 u62 62),(R Z7522 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z3272 56),(R Z7658 u94 94),(R u1 Z45 1)⟩,⟨Z994,Z4604,Z994,Z994⟩,⟨Z1585,Z5488,Z1585,Z1585⟩,⟨(R u107 Z2275 107),Z6857,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3531,(R Z7770 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1106,Z4849,Z1106,Z1106⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z7228,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3762,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1266,Z5013,Z1266,Z1266⟩,⟨(R u109 Z1930 109),Z6380,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2778 126),Z7438,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4084,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1414,Z5287,Z1414,Z1414⟩,⟨Z2082,Z6664,Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z7568,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,Z7679,(R u1 Z104 1)⟩,⟨Z1014,Z4742,Z1014,Z1014⟩,⟨Z1608,(R Z5616 u90 90),Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R Z7086 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u70 Z289 70),Z3585,(R Z7787 u94 94),(R u70 Z289 70)⟩,⟨(R u87 Z1176 87),Z4876,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z1792 43),(R Z5996 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,Z7256,Z2575,Z2575⟩⟩,⟨⟨(R Z484 u14 14),Z3823,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1311,(R Z5195 u90 90),Z1311,Z1311⟩,⟨(R u70 Z1982 70),Z6438,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2843 56),(R Z7457 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z782 16),Z4233,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 Z1446 124),Z5353,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3095 124),Z7589,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z161,Z3385,(R Z7702 u94 94),Z161⟩,⟨Z1030,Z4783,Z1030,Z1030⟩,⟨Z1629,Z5667,Z1629,Z1629⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7142 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3635,Z7812,(R u87 Z332 87)⟩,⟨(R u87 Z1192 87),Z4930,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1853,Z6182,Z1853,Z1853⟩,⟨Z2628,Z7401,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z551 107),Z3881,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2029,Z6480,Z2029,Z2029⟩,⟨(R u56 Z2859 56),Z7477,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨Z1488,(R Z5431 u90 90),Z1488,Z1488⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7618,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3150 109),Z7623,(R u1 Z4 1)⟩,⟨Z907,(R Z4444 u90 90),Z907,Z907⟩,⟨Z1506,(R Z5437 u90 90),Z1506,Z1506⟩,⟨(R u107 Z2227 107),Z6811,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z166,Z3418,Z7719,Z166⟩,⟨Z1035,Z4791,Z1035,Z1035⟩,⟨Z1636,Z5701,Z1636,Z1636⟩,⟨(R (R Z2483 u80 80) u110 110),Z7158,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u87 Z340 87),Z3652,Z7828,(R u87 Z340 87)⟩,⟨(R u87 Z1197 87),(R Z4939 u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1864,Z6296,Z1864,Z1864⟩,⟨Z2664,Z7407,Z2664,Z2664⟩⟩,⟨⟨Z559,Z3886,Z559,Z559⟩,⟨Z1368,(R Z5239 u90 90),Z1368,Z1368⟩,⟨Z2043,(R Z6498 u94 94),Z2043,Z2043⟩,⟨Z2893,Z7483,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3236,Z7646,(R u65 Z27 65)⟩,⟨(R u87 Z969 87),Z4552,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5467,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2244 43),Z6842,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z187,Z3503,Z7748,Z187⟩,⟨(R u87 Z1072 87),(R Z4828 u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5756,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2512 113),(R Z7206 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3716,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u87 Z1230 87),(R Z4981 u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1884,Z6334,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7426,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4024,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1398,Z5269,Z1398,Z1398⟩,⟨(R u56 Z2061 56),(R Z6586 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7532 u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 Z3293 126),Z7663,(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4656,Z999,Z999⟩,⟨(R Z1596 u23 23),(R Z5588 u90 90),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 Z2300 45),Z6870,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,(R Z7776 u94 94),(R u65 Z233 65)⟩,⟨(R u70 Z1124 70),Z4859,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1772,Z5823,Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z7238,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5023,Z1280,Z1280⟩,⟨Z1964,Z6406,Z1964,Z1964⟩,⟨(R u56 Z2795 56),Z7445,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4120,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1421,(R Z5314 u90 90),Z1421,Z1421⟩,⟨Z2093,Z6700,Z2093,Z2093⟩,⟨(R u124 Z3080 124),Z7573,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,(R Z7688 u94 94),(R u65 Z125 65)⟩,⟨Z1019,Z4750,Z1019,Z1019⟩,⟨(R u87 Z1613 87),(R Z5626 u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7109 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z300,Z3608,(R Z7792 u94 94),Z300⟩,⟨(R u87 Z1181 87),Z4889,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z1819 107),Z6010,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R Z7261 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3831,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1316,Z5201,Z1316,Z1316⟩,⟨Z2003,Z6456,Z2003,Z2003⟩,⟨(R u56 Z2848 56),Z7463,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4263 u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u124 Z1457 124),Z5372,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2178,Z6786,Z2178,Z2178⟩,⟨(R u124 Z3100 124),(R Z7598 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3189 126),Z7629,(R u1 Z9 1)⟩,⟨(R (R Z931 u81 81) u90 90),Z4472,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1513 u94 94),Z5444,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2232 107),Z6819,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z174,Z3463,Z7732,Z174⟩,⟨Z1039,Z4798,Z1039,Z1039⟩,⟨Z1640,Z5711,Z1640,Z1640⟩,⟨(R u49 Z2490 49),Z7189,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z344,Z3660,Z7841,Z344⟩,⟨Z1201,Z4947,Z1201,Z1201⟩,⟨Z1870,Z6304,Z1870,Z1870⟩,⟨(R Z2677 u120 120),Z7413,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z579,Z3984,Z579,Z579⟩,⟨Z1381,(R Z5246 u90 90),Z1381,Z1381⟩,⟨Z2048,Z6530,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z7492 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3252,Z7651,(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 Z981 87),Z4560,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1573,Z5474,Z1573,Z1573⟩,⟨(R u43 Z2251 43),(R Z6849 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z191,Z3515,Z7758,Z191⟩,⟨Z1095,(R Z4833 u90 90),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5763,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z7217,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3733,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1238,(R Z4985 u90 90),Z1238,Z1238⟩,⟨Z1888,Z6348,Z1888,Z1888⟩,⟨Z2734,Z7430,Z2734,Z2734⟩⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,⟨Z1404,Z5276,Z1404,Z1404⟩,⟨(R u56 Z2066 56),(R Z6597 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3011 43),(R Z7536 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R u124 Z3302 124) 126),Z7669,(R u65 Z70 65)⟩,⟨Z1003,Z4734,Z1003,Z1003⟩,⟨Z1601,(R Z5601 u90 90),Z1601,Z1601⟩,⟨(R u45 Z2310 45),Z6874,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u70 Z276 70),Z3574,(R Z7780 u94 94),(R u70 Z276 70)⟩,⟨(R u70 Z1131 70),Z4863,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1778,Z5970,Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7244,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5031,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R Z1969 u6 6),Z6418,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u87 Z2829 87),Z7450,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z764,Z4208,Z764,Z764⟩,⟨Z1430,Z5321,Z1430,Z1430⟩,⟨(R Z2100 u120 120),Z6741,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3087 124),Z7577,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7695,(R u65 Z130 65)⟩,⟨Z1023,Z4772,Z1023,Z1023⟩,⟨Z1617,(R Z5637 u90 90),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7119 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3614,(R Z7796 u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1185 87),Z4922,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1837,Z6122,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7268,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3848,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1320,(R Z5209 u90 90),Z1320,Z1320⟩,⟨Z2020,Z6466,Z2020,Z2020⟩,⟨(R u56 Z2852 56),Z7467,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z797 16),Z4296,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1466,Z5377,Z1466,Z1466⟩,⟨(R Z2203 u110 110),Z6791,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3104 124),(R Z7602 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7635,(R u1 Z16 1)⟩,⟨Z936,Z4496,Z936,Z936⟩,⟨(R Z1517 u94 94),Z5449,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2236 107),Z6823,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z178,Z3489,(R Z7736 u94 94),Z178⟩,⟨Z1051,Z4803,Z1051,Z1051⟩,⟨Z1647,Z5726,Z1647,Z1647⟩,⟨(R u49 Z2496 49),(R Z7193 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z353,Z3680,Z353,Z353⟩,⟨(R u56 Z1217 56),Z4956,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1876,(R Z6314 u94 94),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7417,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z594,Z4003,Z594,Z594⟩,⟨Z1387,Z5253,Z1387,Z1387⟩,⟨(R u56 Z2052 56),Z6546,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2956,Z7506,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3262,(R Z7655 u94 94),(R u1 Z39 1)⟩,⟨Z991,Z4588,Z991,Z991⟩,⟨Z1579,Z5481,Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R Z6853 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3522,Z7764,(R u1 Z206 1)⟩,⟨Z1100,Z4843,Z1100,Z1100⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z7224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨Z1254,Z5002,Z1254,Z1254⟩,⟨(R u45 Z1899 45),Z6364,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2768 126),Z7434,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4064,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1410,Z5280,Z1410,Z1410⟩,⟨Z2076,Z6620,Z2076,Z2076⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7542,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,Z7676,(R u1 Z91 1)⟩,⟨Z1007,Z4739,Z1007,Z1007⟩,⟨Z1605,(R Z5610 u90 90),Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R Z7073 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u70 Z285 70),Z3579,(R Z7784 u94 94),(R u70 Z285 70)⟩,⟨(R u70 Z1140 70),Z4870,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1782,Z5982,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,⟨Z1308,Z5046,Z1308,Z1308⟩,⟨(R u70 Z1976 70),Z6428,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2834 u120 120),(R Z7454 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4224,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1438 u60 60),(R Z5345 u90 90),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6758,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3092 124),Z7584,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R Z7699 u94 94),Z158⟩,⟨Z1027,Z4776,Z1027,Z1027⟩,⟨Z1626,Z5658,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7139 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3620,Z7806,(R u87 Z329 87)⟩,⟨(R u87 Z1189 87),Z4927,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z7288,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3868,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1324,Z5213,Z1324,Z1324⟩,⟨Z2025,Z6474,Z2025,Z2025⟩,⟨(R u56 Z2856 56),Z7474,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4332,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1477,Z5398,Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z6796,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),Z7612,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3220,Z7642,(R u65 Z21 65)⟩,⟨Z960,Z4524,Z960,Z960⟩,⟨Z1524,Z5463,Z1524,Z1524⟩,⟨(R u107 Z2240 107),(R Z6830 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z183,Z3496,(R Z7740 u94 94),Z183⟩,⟨(R Z1065 u23 23),Z4807,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1669,Z5746,Z1669,Z1669⟩,⟨(R u113 Z2507 113),Z7199,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3686,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1221 56),Z4960,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1880,Z6326,Z1880,Z1880⟩,⟨(R u113 Z2713 113),Z7422,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z607,Z4011,Z607,Z607⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R u56 Z2057 56),(R Z6578 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7525,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z3273 56),(R Z7659 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,Z4624,Z995,Z995⟩,⟨Z1588,Z5489,Z1588,Z1588⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6858,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3545,(R Z7771 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1108,Z4850,Z1108,Z1108⟩,⟨Z1756,Z5791,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7229 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z395 70),Z3763,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1275,Z5015,Z1275,Z1275⟩,⟨(R u109 Z1931 109),Z6384,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2780 126),Z7441,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4092,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1415,Z5293,Z1415,Z1415⟩,⟨Z2084,Z6668,Z2084,Z2084⟩,⟨(R u107 Z3042 107),(R Z7569 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,Z7680,(R u65 Z115 65)⟩,⟨Z1015,Z4743,Z1015,Z1015⟩,⟨(R u87 Z1609 87),(R Z5617 u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2324 109),Z7091,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3591,(R Z7788 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1177 87),Z4877,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z1793 43),Z6005,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),(R Z7257 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3826,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1312,Z5196,Z1312,Z1312⟩,⟨(R u70 Z1985 70),Z6442,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2844 56),(R Z7458 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4235,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨Z2155,Z6782,Z2155,Z2155⟩,⟨(R u124 Z3096 124),Z7592,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z162,Z3386,(R Z7703 u94 94),Z162⟩,⟨Z1031,Z4784,Z1031,Z1031⟩,⟨Z1630,Z5671,Z1630,Z1630⟩,⟨Z2435,(R Z7143 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z333,Z3637,Z7816,Z333⟩,⟨(R u87 Z1193 87),Z4931,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1856,Z6190,Z1856,Z1856⟩,⟨(R u56 Z2647 56),(R Z7402 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3882,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2032,Z6482,Z2032,Z2032⟩,⟨(R u56 Z2860 56),Z7478,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z898,Z4368,Z898,Z898⟩,⟨Z1489,(R Z5432 u90 90),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z6801,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7619,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3151 109),Z7626,(R u1 Z5 1)⟩,⟨Z908,(R Z4448 u90 90),Z908,Z908⟩,⟨Z1507,(R Z5438 u90 90),Z1507,Z1507⟩,⟨(R u107 Z2228 107),Z6812,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z167,Z3432,Z7720,Z167⟩,⟨Z1036,Z4792,Z1036,Z1036⟩,⟨(R u16 Z1637 16),Z5708,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7159,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z341,Z3653,Z7833,Z341⟩,⟨(R u87 Z1198 87),Z4940,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1866,Z6298,Z1866,Z1866⟩,⟨(R u124 Z2668 124),Z7408,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z565,Z3975,Z565,Z565⟩,⟨Z1369,(R Z5240 u90 90),Z1369,Z1369⟩,⟨Z2044,(R Z6500 u94 94),Z2044,Z2044⟩,⟨(R u49 Z2898 49),Z7484,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,Z7647,(R u65 Z28 65)⟩,⟨Z971,Z4553,Z971,Z971⟩,⟨(R (R Z1544 u14 14) u62 62),Z5468,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u43 Z2246 43),Z6843,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z188,Z3505,Z7750,Z188⟩,⟨(R u87 Z1082 87),(R Z4829 u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5760,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),Z7211,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,⟨(R u87 Z1232 87),(R Z4982 u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1885,Z6336,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7427,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z615,Z4027,Z615,Z615⟩,⟨Z1399,Z5270,Z1399,Z1399⟩,⟨Z2062,(R Z6588 u94 94),Z2062,Z2062⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7533 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3294 126),Z7666,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4672,Z1000,Z1000⟩,⟨(R Z1597 u23 23),(R Z5591 u90 90),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 Z2307 45),Z6871,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,(R Z7777 u94 94),(R u65 Z237 65)⟩,⟨Z1125,Z4860,Z1125,Z1125⟩,⟨Z1773,Z5827,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R Z7239 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨(R Z1965 u6 6),Z6410,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2801,Z7447,Z2801,Z2801⟩⟩,⟨⟨Z724,Z4192,Z724,Z724⟩,⟨Z1424,Z5315,Z1424,Z1424⟩,⟨(R Z2096 u120 120),Z6708,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z3082 124),Z7574,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z7691,(R u65 Z126 65)⟩,⟨Z1020,Z4768,Z1020,Z1020⟩,⟨Z1614,(R Z5627 u90 90),Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z7113,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z304,Z3609,(R Z7793 u94 94),Z304⟩,⟨(R u87 Z1182 87),Z4893,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z1827 107),Z6012,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7262 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3842,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1317,Z5202,Z1317,Z1317⟩,⟨Z2006,(R Z6458 u94 94),Z2006,Z2006⟩,⟨(R u56 Z2849 56),Z7464,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z794 16),Z4272,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u124 Z1458 124),Z5373,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2195,Z6787,Z2195,Z2195⟩,⟨(R u124 Z3101 124),(R Z7599 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z3195 126),Z7631,(R u1 Z11 1)⟩,⟨(R Z932 u81 81),Z4476,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1514 u94 94),Z5445,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6820 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z175,Z3465,(R Z7733 u94 94),Z175⟩,⟨Z1040,(R Z4800 u90 90),Z1040,Z1040⟩,⟨(R u16 Z1641 16),Z5712,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2491 49),Z7190,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3671,Z7843,(R u87 Z345 87)⟩,⟨Z1212,(R Z4953 u90 90),Z1212,Z1212⟩,⟨Z1873,Z6306,Z1873,Z1873⟩,⟨Z2681,(R Z7414 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z582 16),Z3992,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1382,Z5247,Z1382,Z1382⟩,⟨Z2049,Z6532,Z2049,Z2049⟩,⟨(R u113 Z2937 113),Z7496,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z35,Z3258,(R Z7652 u94 94),Z35⟩,⟨(R Z986 u81 81),Z4564,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1575,Z5475,Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R Z6850 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z192,Z3517,Z7759,Z192⟩,⟨Z1096,(R Z4837 u90 90),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5767,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7218 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3735,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1241,(R Z4986 u90 90),Z1241,Z1241⟩,⟨Z1889,Z6350,Z1889,Z1889⟩,⟨(R u56 Z2746 56),Z7431,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4047,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1407,Z5277,Z1407,Z1407⟩,⟨Z2067,(R Z6598 u94 94),Z2067,Z2067⟩,⟨(R u43 Z3018 43),(R Z7537 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u124 Z3303 124) 126),Z7673,(R u65 Z71 65)⟩,⟨Z1004,Z4735,Z1004,Z1004⟩,⟨Z1602,(R Z5603 u90 90),Z1602,Z1602⟩,⟨(R u45 Z2311 45),Z6877,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3575,(R Z7781 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1133 70),Z4867,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1779,Z5972,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7246,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3797,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5036,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1972,Z6420,Z1972,Z1972⟩,⟨(R u87 Z2831 87),Z7451,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z767,Z4212,Z767,Z767⟩,⟨Z1434,Z5322,Z1434,Z1434⟩,⟨(R Z2101 u120 120),Z6742,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3089 124),Z7578,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z139,Z3352,Z7696,Z139⟩,⟨Z1024,Z4773,Z1024,Z1024⟩,⟨(R u87 Z1618 87),(R Z5638 u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7122,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z324 u23 23),Z3617,Z7797,(R Z324 u23 23)⟩,⟨(R u87 Z1186 87),(R Z4924 u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1840,Z6124,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z7271,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3854,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1321,Z5210,Z1321,Z1321⟩,⟨Z2021,Z6468,Z2021,Z2021⟩,⟨(R u56 Z2853 56),Z7468,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4312,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1467,Z5381,Z1467,Z1467⟩,⟨(R Z2204 u110 110),Z6792,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3105,(R Z7603 u94 94),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7637,(R u1 Z18 1)⟩,⟨(R Z957 u23 23),Z4512,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1518,Z5453,Z1518,Z1518⟩,⟨(R u107 Z2237 107),Z6824,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z179,Z3491,(R Z7737 u94 94),Z179⟩,⟨Z1062,Z4804,Z1062,Z1062⟩,⟨Z1656,Z5727,Z1656,Z1656⟩,⟨(R u49 Z2499 49),Z7194,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3682,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1218,Z4957,Z1218,Z1218⟩,⟨Z1877,(R Z6316 u94 94),Z1877,Z1877⟩,⟨(R u49 Z2700 49),Z7418,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨Z2053,Z6568,Z2053,Z2053⟩,⟨Z2966,Z7507,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3263,(R Z7656 u94 94),(R u1 Z43 1)⟩,⟨Z992,Z4592,Z992,Z992⟩,⟨Z1582,Z5483,Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R Z6854 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3524,Z7768,(R u1 Z207 1)⟩,⟨Z1102,Z4844,Z1102,Z1102⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z7225,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z389,Z3760,Z389,Z389⟩,⟨Z1255,Z5007,Z1255,Z1255⟩,⟨(R u109 Z1918 109),(R Z6366 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2769 126),(R Z7435 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4076,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1411,Z5284,Z1411,Z1411⟩,⟨Z2077,Z6632,Z2077,Z2077⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7552,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,Z7677,(R u1 Z100 1)⟩,⟨Z1008,Z4740,Z1008,Z1008⟩,⟨(R u87 Z1606 87),(R Z5611 u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),Z7076,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3581,(R Z7785 u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1143 u94 94),Z4871,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1784,Z5984,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7253,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨(R u70 Z1979 70),Z6430,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u56 Z2841 56),(R Z7455 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z775 u80 80),Z4228,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1444,(R Z5347 u90 90),Z1444,Z1444⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3093 124),Z7586,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z159,Z3382,(R Z7700 u94 94),Z159⟩,⟨Z1028,Z4778,Z1028,Z1028⟩,⟨Z1627,Z5662,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7140 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z330,Z3632,Z7807,Z330⟩,⟨(R u87 Z1190 87),Z4928,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1851,Z6174,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z7398,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1325,Z5214,Z1325,Z1325⟩,⟨Z2026,Z6476,Z2026,Z2026⟩,⟨(R u56 Z2857 56),Z7475,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4344,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1481,Z5402,Z1481,Z1481⟩,⟨(R u43 Z2214 43),(R Z6797 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7613,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3232,(R Z7643 u94 94),(R u65 Z23 65)⟩,⟨(R Z962 u23 23),Z4528,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1530,Z5464,Z1530,Z1530⟩,⟨(R u107 Z2241 107),Z6833,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z184,Z3498,Z7742,Z184⟩,⟨(R Z1068 u23 23),Z4808,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5753,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3707,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1222 u23 23),Z4961,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1881,Z6328,Z1881,Z1881⟩,⟨(R u113 Z2714 113),Z7423,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z611,Z4012,Z611,Z611⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨Z2058,(R Z6580 u94 94),Z2058,Z2058⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7526,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3274,Z7660,(R u65 Z63 65)⟩,⟨Z996,Z4628,Z996,Z996⟩,⟨Z1591,Z5493,Z1591,Z1591⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3546,(R Z7772 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1110,Z4853,Z1110,Z1110⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z7232,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3764,Z398,Z398⟩,⟨Z1276,Z5016,Z1276,Z1276⟩,⟨Z1939,Z6400,Z1939,Z1939⟩,⟨(R Z2783 u120 120),Z7442,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4096,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1416,Z5297,Z1416,Z1416⟩,⟨Z2086,Z6670,Z2086,Z2086⟩,⟨(R u107 Z3044 107),Z7570,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,Z7682,(R u65 Z116 65)⟩,⟨Z1016,Z4744,Z1016,Z1016⟩,⟨Z1610,(R Z5618 u90 90),Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z7095,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3598,(R Z7789 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1178 87),Z4878,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1807,Z6006,Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R Z7258 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3827,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1313,Z5197,Z1313,Z1313⟩,⟨(R u70 Z1988 70),Z6446,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2845 56),(R Z7459 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4236,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 Z1448 124),Z5362,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2175,Z6783,Z2175,Z2175⟩,⟨(R u124 Z3097 124),Z7593,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨Z163,Z3388,(R Z7704 u94 94),Z163⟩,⟨Z1032,Z4787,Z1032,Z1032⟩,⟨(R u16 Z1631 16),Z5675,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2455 16),(R Z7144 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u87 Z334 87),Z3639,Z7819,(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),Z4932,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1858,Z6196,Z1858,Z1858⟩,⟨(R Z2652 u60 60),Z7403,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z556 107),Z3883,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1361,Z5221,Z1361,Z1361⟩,⟨Z2034,Z6484,Z2034,Z2034⟩,⟨(R u56 Z2864 56),Z7479,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z904,(R Z4424 u90 90),Z904,Z904⟩,⟨Z1492,(R Z5433 u90 90),Z1492,Z1492⟩,⟨(R u43 Z2224 43),Z6805,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),Z7620,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3185 126),Z7627,(R u1 Z7 1)⟩,⟨Z921,(R Z4452 u90 90),Z921,Z921⟩,⟨Z1509,(R Z5442 u90 90),Z1509,Z1509⟩,⟨(R u107 Z2229 107),Z6813,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z172,Z3433,Z7722,Z172⟩,⟨Z1037,Z4793,Z1037,Z1037⟩,⟨Z1638,Z5709,Z1638,Z1638⟩,⟨(R (R Z2485 u80 80) u110 110),Z7160,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u87 Z342 87),Z3654,Z7834,(R u87 Z342 87)⟩,⟨(R u87 Z1199 87),Z4942,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1867,Z6300,Z1867,Z1867⟩,⟨(R u124 Z2669 124),Z7410,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3976,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1371,(R Z5241 u90 90),Z1371,Z1371⟩,⟨Z2046,Z6504,Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z7485,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3244,Z7648,(R u65 Z30 65)⟩,⟨(R u87 Z979 87),Z4555,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1545 u14 14) u62 62),Z5472,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u43 Z2247 43),Z6847,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z189,Z3506,Z7754,Z189⟩,⟨(R u87 Z1083 87),(R Z4831 u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5761,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7215,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3721,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u87 Z1233 87),(R Z4983 u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1886,Z6344,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z7428,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4028,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1400,Z5271,Z1400,Z1400⟩,⟨(R u56 Z2063 56),(R Z6592 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 Z2989 126),(R Z7534 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u124 Z3296 124),Z7667,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4676,Z1001,Z1001⟩,⟨Z1599,(R Z5593 u90 90),Z1599,Z1599⟩,⟨(R u45 Z2308 45),Z6872,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,(R Z7778 u94 94),(R u65 Z239 65)⟩,⟨(R u70 Z1127 70),Z4861,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1774,Z5831,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z7240,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,Z5028,Z1293,Z1293⟩,⟨(R Z1966 u6 6),(R Z6414 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2813 u23 23),Z7448,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 Z732 16),Z4196,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1425,Z5316,Z1425,Z1425⟩,⟨(R Z2098 u120 120),Z6735,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z3083 124),Z7575,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,Z7693,(R u65 Z127 65)⟩,⟨Z1021,Z4769,Z1021,Z1021⟩,⟨(R u87 Z1615 87),(R Z5632 u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),Z7114,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3610,(R Z7794 u94 94),Z309⟩,⟨(R u87 Z1183 87),Z4897,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z1828 107),Z6110,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7263 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3843,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1318,Z5203,Z1318,Z1318⟩,⟨Z2017,(R Z6460 u94 94),Z2017,Z2017⟩,⟨(R u56 Z2850 56),Z7465,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z795 16),Z4276,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u124 Z1459 124),Z5374,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2201,Z6788,Z2201,Z2201⟩,⟨(R u124 Z3102 124),(R Z7600 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R Z3205 u110 110) 126),Z7633,(R u1 Z12 1)⟩,⟨(R (R Z933 u81 81) u90 90),Z4488,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1515 u94 94),Z5446,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2234 107),Z6821,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z176,Z3472,(R Z7734 u94 94),Z176⟩,⟨Z1041,Z4801,Z1041,Z1041⟩,⟨(R u16 Z1642 16),Z5716,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2492 49),Z7191,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3672,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u56 Z1214 56),Z4954,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1874,Z6308,Z1874,Z1874⟩,⟨(R u49 Z2682 49),Z7415,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z589,(R Z3999 u90 90),Z589,Z589⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨Z2050,(R Z6536 u94 94),Z2050,Z2050⟩,⟨Z2942,(R Z7503 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3260,(R Z7653 u94 94),(R u1 Z37 1)⟩,⟨Z989,Z4568,Z989,Z989⟩,⟨Z1576,Z5476,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R Z6851 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z193,Z3519,Z7762,Z193⟩,⟨Z1097,Z4838,Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z7221,Z2522,Z2522⟩⟩,⟨⟨(R u70 Z383 70),Z3756,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1244,Z4992,Z1244,Z1244⟩,⟨Z1890,Z6354,Z1890,Z1890⟩,⟨(R u56 Z2750 56),Z7432,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4048,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1408,Z5278,Z1408,Z1408⟩,⟨(R u56 Z2068 56),(R Z6599 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7538 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3306 126),Z7674,Z88⟩,⟨Z1005,Z4736,Z1005,Z1005⟩,⟨(R u87 Z1603 87),(R Z5608 u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2312 45),(R Z7044 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3577,(R Z7782 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1134,Z4868,Z1134,Z1134⟩,⟨Z1780,Z5976,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7247,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨(R (R Z1305 u81 81) u90 90),Z5037,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u70 Z1973 70),Z6422,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u87 Z2832 87),Z7452,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z772 u80 80),Z4215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1435 u60 60),Z5326,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6747,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3090 124),(R Z7579 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z141,Z3353,(R Z7697 u94 94),Z141⟩,⟨Z1025,Z4774,Z1025,Z1025⟩,⟨Z1621,(R Z5646 u90 90),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7128 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z325 u23 23),Z3618,Z7799,(R Z325 u23 23)⟩,⟨(R u87 Z1187 87),Z4925,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1841,(R Z6134 u94 94),Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z7281,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3861,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨Z2022,Z6470,Z2022,Z2022⟩,⟨(R u56 Z2854 56),Z7469,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4320 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1468,Z5385,Z1468,Z1468⟩,⟨(R Z2206 u110 110),Z6793,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u45 Z3117 45),(R Z7604 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7640,(R u65 Z19 65)⟩,⟨(R Z958 u23 23),Z4516,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1520,Z5454,Z1520,Z1520⟩,⟨(R u107 Z2238 107),Z6825,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z181,Z3493,(R Z7738 u94 94),Z181⟩,⟨(R Z1063 u23 23),Z4805,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1658,Z5733,Z1658,Z1658⟩,⟨(R u49 Z2505 49),Z7196,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3683,Z359,Z359⟩,⟨(R u56 Z1219 56),Z4958,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1878,Z6318,Z1878,Z1878⟩,⟨(R u113 Z2708 113),Z7419,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,Z4007,Z605,Z605⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨Z2054,(R Z6572 u94 94),Z2054,Z2054⟩,⟨(R (R Z2968 u60 60) u62 62),Z7511,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3264,(R Z7657 u94 94),(R u1 Z44 1)⟩,⟨Z993,Z4596,Z993,Z993⟩,⟨Z1584,Z5487,Z1584,Z1584⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6855 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3525,(R Z7769 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1104,Z4848,Z1104,Z1104⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7227,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3761,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1258,Z5012,Z1258,Z1258⟩,⟨(R u109 Z1924 109),(R Z6368 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2777 126),Z7436,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4080,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1413,Z5286,Z1413,Z1413⟩,⟨Z2080,Z6648,Z2080,Z2080⟩,⟨(R u107 Z3037 107),Z7560,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,Z7678,(R u1 Z101 1)⟩,⟨Z1009,Z4741,Z1009,Z1009⟩,⟨(R u87 Z1607 87),(R Z5612 u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),Z7078,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3582,(R Z7786 u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1175 87),Z4875,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z1789 43),(R Z5994 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z7255,Z2574,Z2574⟩⟩,⟨⟨(R Z480 u14 14),Z3818,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1310,Z5193,Z1310,Z1310⟩,⟨Z1981,Z6434,Z1981,Z1981⟩,⟨(R u56 Z2842 56),(R Z7456 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z776,Z4232,Z776,Z776⟩,⟨Z1445,(R Z5351 u90 90),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6780,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3094 124),(R Z7588 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨Z160,Z3384,(R Z7701 u94 94),Z160⟩,⟨Z1029,Z4779,Z1029,Z1029⟩,⟨(R u16 Z1628 16),Z5663,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7141 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z331,Z3633,Z7811,Z331⟩,⟨(R u87 Z1191 87),Z4929,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1852,Z6176,Z1852,Z1852⟩,⟨Z2626,Z7399,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z548 107),Z3880,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1326,Z5215,Z1326,Z1326⟩,⟨Z2028,Z6478,Z2028,Z2028⟩,⟨(R u56 Z2858 56),Z7476,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z883,Z4348,Z883,Z883⟩,⟨Z1487,Z5411,Z1487,Z1487⟩,⟨(R u43 Z2221 43),Z6798,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7614,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,Z7644,(R u65 Z24 65)⟩,⟨(R u87 Z967 87),Z4532,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1540 u14 14),Z5465,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2242,Z6837,Z2242,Z2242⟩⟩,⟨⟨Z185,Z3500,Z7746,Z185⟩,⟨(R u87 Z1070 87),Z4812,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1673 u94 94),Z5754,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2509 113),Z7201,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z363,Z3708,Z363,Z363⟩,⟨(R u87 Z1228 87),Z4965,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1882,Z6330,Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z7424,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4020,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨(R u56 Z2059 56),(R Z6582 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2975 124),Z7527,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z3284 56),Z7661,(R u65 Z64 65)⟩,⟨Z997,Z4632,Z997,Z997⟩,⟨(R Z1593 u23 23),Z5494,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6865,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3547,(R Z7774 u94 94),(R u65 Z231 65)⟩,⟨Z1113,Z4854,Z1113,Z1113⟩,⟨Z1770,Z5810,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z7234,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3765,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1278,Z5020,Z1278,Z1278⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨Z2787,Z7443,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),Z4100,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨Z2088,Z6672,Z2088,Z2088⟩,⟨(R u107 Z3045 107),Z7571,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3324,Z7683,(R u65 Z117 65)⟩,⟨Z1017,Z4745,Z1017,Z1017⟩,⟨Z1611,(R Z5620 u90 90),Z1611,Z1611⟩,⟨(R u109 Z2326 109),(R Z7098 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3601,(R Z7790 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1179 87),Z4883,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z1815 107),Z6007,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z7259 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3829,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1314,Z5198,Z1314,Z1314⟩,⟨(R Z1990 u110 110),Z6448,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u56 Z2846 56),(R Z7460 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z785 16),Z4252,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u124 Z1449 124),Z5363,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2176,(R Z6784 u94 94),Z2176,Z2176⟩,⟨(R u124 Z3098 124),Z7595,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z164,Z3399,Z7706,Z164⟩,⟨Z1033,Z4789,Z1033,Z1033⟩,⟨Z1632,Z5681,Z1632,Z1632⟩,⟨Z2456,Z7148,Z2456,Z2456⟩⟩,⟨⟨Z335,Z3641,Z7822,Z335⟩,⟨(R u87 Z1195 87),Z4936,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1862,(R Z6198 u94 94),Z1862,Z1862⟩,⟨(R u124 Z2662 124),Z7405,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3884,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,(R Z5237 u90 90),Z1362,Z1362⟩,⟨Z2035,Z6490,Z2035,Z2035⟩,⟨(R u56 Z2865 56),Z7480,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z905,(R Z4428 u90 90),Z905,Z905⟩,⟨Z1503,(R Z5435 u90 90),Z1503,Z1503⟩,⟨(R u43 Z2225 43),Z6806,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3145 109),Z7621,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38491 ok38491)
