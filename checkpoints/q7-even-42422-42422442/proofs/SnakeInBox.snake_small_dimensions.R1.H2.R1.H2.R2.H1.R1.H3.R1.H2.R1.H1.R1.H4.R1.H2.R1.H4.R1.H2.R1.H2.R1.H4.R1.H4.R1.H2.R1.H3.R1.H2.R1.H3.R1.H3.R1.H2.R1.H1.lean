import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s21460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 10603675678) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 6494019600652427411464) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845)) (node (node (lf 79791760605869320014209028) (lf 3244417) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 58827831877675) (lf 109959619084332) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 7674728317161321299980) (lf 114912724033677) (lf 114912724033677)) (lf 132507192090799)) (node (node (lf 1187857) (lf 918844288233209928) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 16107159664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 936842191719497770) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 136905775456441)) (node (node (lf 10330428896601853558792) (lf 711652308303462424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 116009215361044) (lf 31339772715033) (lf 31339772715033)) (lf 679963) (lf 3424537))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 900806791725056030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852101) (lf 8560172030501967134728) (lf 48933703852101) (lf 48933703852101)) (lf 1908841)) (node (node (lf 2885787659) (lf 1116999920173121560) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 7527172397661583638574) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 7010555459613533536270) (lf 114912858267791) (lf 114912858267791)) (lf 62129722695729)) (node (node (lf 97317584773263) (lf 113262784921678) (lf 97317584773263) (lf 97317584773263)) (node (lf 91880723694654925561987088) (lf 113258154016826) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 1071954578587369522) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523800687)) (node (node (lf 1302683) (lf 783709906502271000) (lf 1302683) (lf 1302683)) (node (lf 1116994424628641944) (lf 122607493185586) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 778319) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 11275321384) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 765699906978791436) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185)) (node (node (lf 9887797121270128132100) (lf 548908) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 13690830912) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 6493992585651732906004) (lf 53331750412305) (lf 53331750412305)) (lf 111830139851395719213236274)) (node (node (lf 82814444134824463330082835) (lf 86871082516496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920815357025861650) (lf 113258154016832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728711) (lf 1099005863165591656) (lf 1728711) (lf 1728711)) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 1080947480969347096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 116009886122026) (lf 69823350956063) (lf 69823350956063)) (lf 942183) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 13422362668) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 8781388846397831544844) (lf 13758980235) (lf 13758980235)) (lf 1126030764498567338)) (node (node (lf 96216999387275) (lf 1597566) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 131955086458956) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 1098968479770247204) (lf 132505178595529) (lf 132505178595529)) (lf 2023543)) (node (node (lf 954846693886673028) (lf 112159850332176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 8855392030659290234956) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 828755797172748330) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 15100813465) (lf 1080947481909264408) (lf 15100813465) (lf 15100813465)) (node (lf 4362592313) (lf 7674512142180183867400) (lf 4362592313) (lf 4362592313)) (lf 1597603) (lf 3506497)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 1026913085091496068) (lf 113260301500446) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 8781415865796572561416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167)) (node (node (lf 84122371432581) (lf 1008913528579162128) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 1117015860944044076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 747685508603494414) (lf 112713499443340) (lf 112713499443340)) (lf 1080995317913796782)) (node (node (lf 44531361898505) (lf 1080973874818842696) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 927841584031465526) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1098971778305130538) (lf 1745107) (lf 1745107)) (lf 1121531563521933496)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 1004399483859370004) (lf 66524816023577) (lf 66524816023577)) (lf 104576584825608356753915930) (lf 3440927))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 7822338308443889827870) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 8781587002582412951560) (lf 57729796874249) (lf 57729796874249)) (lf 108807751488355205487820872)) (node (node (lf 11476770955) (lf 13087522846) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 738678309751390228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584161841)) (node (node (lf 97317584773261) (lf 116561319805012) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030849681) (lf 927851479636181056) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098995421161226388) (lf 1098979474886524984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523817073)) (node (node (lf 10671579275) (lf 112160387203096) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 14161281132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1827023) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 927833887450071080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 882793497290637324) (lf 128107132035209) (lf 128107132035209)) (lf 9150634525732254580904)) (node (node (lf 13758505101) (lf 1008913530592428078) (lf 13758505101) (lf 13758505101)) (node (lf 61026049810447) (lf 16107044928) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 7231916391796985692180) (lf 53331750395921) (lf 53331750395921)) (lf 9224480056519836713138)) (node (node (lf 7748434236364146507923) (lf 8855193839290336739344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053122240674) (lf 1117024657037197376) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023623) (lf 6789167521225479897124) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 105014031999119) (lf 9150485864056349065240) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 6051162634893771505672) (lf 69823216705583) (lf 69823216705583)) (lf 106994141370981130044981282) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222793) (lf 15033172012) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 6789167508031340363788) (lf 1679437) (lf 1679437)) (lf 13429734148749317144620)) (node (node (lf 113810124972175) (lf 13086752826) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 123159127523406) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178595473) (lf 828753601639153702) (lf 132505178595473) (lf 132505178595473)) (lf 7986896951)) (node (node (lf 2080563219) (lf 131951059927056) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 954876379156611150) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 7010591507102250238000) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 303139) (lf 10603560990) (lf 303139) (lf 303139)) (node (lf 565315) (lf 792721504474628104) (lf 565315) (lf 565315)) (lf 7852597349) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 136350046027806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302198343) (lf 8781442887394336833544) (lf 5302198343) (lf 5302198343)) (lf 16040927463)) (node (node (lf 110512261243017) (lf 878288798956634136) (lf 110512261243017) (lf 110512261243017)) (node (lf 128654538793122) (lf 136347898544172) (lf 128654538793122) (lf 128654538793122)) (node (lf 61028331806735) (lf 855771899660582926) (lf 61028331806735) (lf 61028331806735)) (lf 7584211053)) (node (node (lf 10035389073414974177288) (lf 1008918479804039244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941055115281) (lf 927841587252805686) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 936845490254381104) (lf 1744981) (lf 1744981)) (lf 1121530463204868280)) (node (node (lf 6789122479188201341064) (lf 10200907800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107875993) (lf 122606553661476) (lf 101717107875993) (lf 101717107875993)) (lf 2056395) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 11274649640) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 7674485122781442850828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807751488355205487591464)) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994347) (lf 524346) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 801728704534691860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507124957392)) (node (node (lf 6493974569610265067656) (lf 1117024662070427760) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1080961229026295952) (lf 109959619084352) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 974919) (lf 1098982773421408318) (lf 974919) (lf 974919)) (lf 8523751489)) (node (node (lf 10805747853) (lf 131951596797976) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244527) (lf 950352990869733412) (lf 35738356244527) (lf 35738356244527)) (lf 123709958062288) (lf 3309867))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 9150485872852442087464) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 1071944681640542220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939)) (node (node (lf 17043571204103) (lf 1597498) (lf 17043571204103) (lf 17043571204103)) (node (lf 61027123585039) (lf 116561655005256) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192721) (lf 801730904363253796) (lf 62128917192721) (lf 62128917192721)) (lf 1675403390463279188)) (node (node (lf 10182981044251920580612) (lf 927820693310373904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 792723701618835492) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 918817895323631640) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672799) (lf 7231754255613330292744) (lf 69823216672799) (lf 69823216672799)) (lf 1876163) (lf 3277113))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 131948912001068) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625468997) (lf 7010555458514021908492) (lf 59929625468997) (lf 59929625468997)) (lf 1957999)) (node (node (lf 96217938911367) (lf 109964249595968) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 123159530176596) (lf 131404458746027) (lf 131404458746027)) (node (lf 132506252353741) (lf 91270203408422) (lf 132506252353741) (lf 132506252353741)) (lf 16712130743)) (node (node (lf 10671562903) (lf 1080943082922835984) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 9150666041026793046100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101272217) (lf 3522833)) (node (node (lf 1351843) (lf 954849988058644510) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 936836692550746120) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 86865714036766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 7231979435594699227144) (lf 15503843527) (lf 15503843527)) (lf 16040911015)) (node (node (lf 7379454317793767399558) (lf 927848735823216664) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131685) (lf 95661807058990) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 7010501416418004992014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913457)) (node (node (lf 79724190736521) (lf 954876383787122766) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695672337) (lf 131948912050234) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762089264516544363790356) (lf 882803394237464626) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056435)) (node (node (lf 7969822190145161576584) (lf 1080947480969183256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717040758936) (lf 122606956314666) (lf 101717040758936) (lf 101717040758936)) (lf 6510321749) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 113260972589096) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 7231790286609372577804) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803301)) (node (node (lf 24740152582149) (lf 107213658521640) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026184060967) (lf 16107044922) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 1044923084413141012) (lf 44535523155985) (lf 44535523155985)) (lf 1085498367650955440)) (node (node (lf 7674638256168252850312) (lf 83572547584016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 63225610002451) (lf 112158642372672) (lf 63225610002451) (lf 63225610002451)) (node (lf 1777875) (lf 114359947591760) (lf 1777875) (lf 1777875)) (lf 8120967233)) (node (node (lf 87971266199692) (lf 1116976278525132824) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356211743) (lf 950360687853895722) (lf 35738356211743) (lf 35738356211743)) (lf 1013431976446263456) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 11677319212) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 6789140486433576091660) (lf 1663051) (lf 1663051)) (lf 16040943819)) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 13422805064) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573325) (lf 936838893184614436) (lf 123709085573325) (lf 123709085573325)) (lf 16712114405)) (node (node (lf 14295408787) (lf 100065222246416) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 1080973870188331080) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 7231979452087373643814) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 15100813471) (lf 8855392002071987912728) (lf 15100813471) (lf 15100813471)) (node (lf 12819284126) (lf 7010402333927667777544) (lf 12819284126) (lf 12819284126)) (lf 1990891) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 927851479636181036) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827885064449117683724) (lf 828739304498331660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 110621361578709332567834670)) (node (node (lf 7600770206283894702214) (lf 123158389325888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 801734202898137130) (lf 123709085524113) (lf 123709085524113)) (lf 8121131065)) (node (node (lf 10671546503) (lf 9150503874056812068880) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 950352988990685192) (lf 1515577) (lf 1515577)) (lf 761931) (lf 3277077)) (node (node (lf 1351717) (lf 783713200473751582) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 6493992579054663139336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6778560549) (lf 3457353))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 10603724830) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 7010528434717234380808) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813)) (node (node (lf 84122371432583) (lf 107212047908880) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747488267) (lf 1080976068271767596) (lf 32438747488267) (lf 32438747488267)) (node (lf 114362968260804) (lf 1071933684510982156) (lf 114362968260804) (lf 114362968260804)) (lf 132507192058063)) (node (node (lf 9346855575561) (lf 927851487487967304) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 16644030584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 696403) (lf 1044928582776586282) (lf 696403) (lf 696403)) (lf 136905641238713)) (node (node (lf 10330573028832560988180) (lf 7379409281792660979736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 122606285127700) (lf 66524279136281) (lf 66524279136281)) (lf 1007691) (lf 3522841))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1080950779504230430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 8781532959386884407304) (lf 57729796874309) (lf 57729796874309)) (lf 66527500755017)) (node (node (lf 2885804043) (lf 107212585287704) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 927837189206294574) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 7010591488410552565774) (lf 131405666967695) (lf 131405666967695)) (lf 7584194641)) (node (node (lf 114910844559503) (lf 1008922877850550356) (lf 114910844559503) (lf 114910844559503)) (node (lf 91882494649641645491191848) (lf 116556688949306) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 972894631594852500) (lf 882806692772347960) (lf 972894631594852500) (lf 972894631594852500)) (lf 8523735103)) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 136351858360472) (lf 122607895838776) (lf 136351858360472) (lf 136351858360472)) (lf 1040479) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061833) (lf 92363272175656) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 792721504743063564) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063176)) (node (node (lf 9887797121270329483268) (lf 112161125400620) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049810471) (lf 13825065024) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 7231862348601457147924) (lf 62127843434513) (lf 62127843434513)) (lf 16443662515)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 1080980466318344256) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023635) (lf 130852622024812) (lf 2023635) (lf 2023635)) (lf 3195139)) (node (node (lf 10551960982613777399822) (lf 1116976278525181976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 1071972721200316458) (lf 34638576148511) (lf 34638576148511)) (lf 843843) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3228021) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 13690830892) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 7010510422517748121612) (lf 15772278987) (lf 15772278987)) (lf 62129722466349)) (node (node (lf 87420906365063) (lf 107214598045750) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155279) (lf 136353133035596) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858284177) (lf 765703206855852070) (lf 114912858284177) (lf 114912858284177)) (lf 8121147507)) (node (node (lf 1237015) (lf 113259361976336) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 9150539935839179931724) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 855777394937020458) (lf 8120901657) (lf 8120901657)) (lf 3326221)) (node (node (lf 15100813457) (lf 1116976278928293912) (lf 15100813457) (lf 15100813457)) (node (lf 4362592305) (lf 738678308946083848) (lf 4362592305) (lf 4362592305)) (lf 8929278100447367282850) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3539279) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 116558836432926) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 7674638242969750470664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986815079)) (node (node (lf 92919001391241) (lf 1080971122617221136) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532267569981440010) (lf 123153758814252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968211596) (lf 765699907113009166) (lf 114362968211596) (lf 114362968211596)) (lf 1076488969238724782)) (node (node (lf 26939175837705) (lf 1117002671837872200) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 1080963973643763766) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 801737501433020464) (lf 1728707) (lf 1728707)) (lf 1121531563521802424)) (node (node (lf 101715094462601) (lf 7527028270378879615000) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279021593) (lf 90170691575844) (lf 66524279021593) (lf 66524279021593)) (lf 2056415) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 918821193858514974) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 9002947931467330224136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108807751488355205487820840)) (node (node (lf 13624254603) (lf 107212987432990) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 131953610063926) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 747685509006147604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192074417)) (node (node (lf 114910844559501) (lf 1080987068958376032) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030800529) (lf 954873077803057216) (lf 132503030800529) (lf 132503030800529)) (node (lf 729159) (lf 882809991307231294) (lf 729159) (lf 729159)) (lf 8523817057)) (node (node (lf 1319067) (lf 113259898847256) (lf 1319067) (lf 1319067)) (node (lf 11585104751532957843482) (lf 14966587500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1826975) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1080956277062369320) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 936836692819181580) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052579047833768)) (node (node (lf 918813498284261508) (lf 1080971124630487086) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 16643981376) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 747687708834709540) (lf 62128917192777) (lf 62128917192777)) (lf 2007157)) (node (node (lf 1220629) (lf 9664036880) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 131949851967552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 7010528450110397169700) (lf 1630359) (lf 1630359)) (lf 3285391)) (node (node (lf 8191075032088930599054) (lf 900803496814116888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 6272523563778688778248) (lf 69823216705567) (lf 69823216705567)) (lf 1892581) (lf 3408183))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 16107044908) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928551710789) (lf 7010528436916257636364) (lf 59928551710789) (lf 59928551710789)) (lf 110016382146554406048989228)) (node (node (lf 113811198713999) (lf 113262784528442) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 131955220676686) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 855775199403425830) (lf 123709085556937) (lf 123709085556937)) (lf 8523800631)) (node (node (lf 2080563207) (lf 136349106503696) (lf 2080563207) (lf 2080563207)) (node (lf 101717107859607) (lf 1008919574685155406) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 7674728344649111994430) (lf 14564368537) (lf 14564368537)) (lf 3375377)) (node (node (lf 319523) (lf 900806791724892190) (lf 319523) (lf 319523)) (node (lf 581699) (lf 801728703729385480) (lf 581699) (lf 581699)) (lf 7047258181) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 10604232734) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 7674647250169005228040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577798375)) (node (node (lf 6198790635083801870468) (lf 878301993096364056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981793255562) (lf 11677466670) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197523471) (lf 936836692953399310) (lf 61028197523471) (lf 61028197523471)) (lf 62129856946257)) (node (node (lf 10035389090457605750796) (lf 1080976073842098252) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695672361) (lf 109955995140154) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 1044931881311469616) (lf 48933972254741) (lf 48933972254741)) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 819738698689380376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136901614297257) (lf 116009618112550) (lf 136901614297257) (lf 136901614297257)) (lf 1663131) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 95668786282536) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 720657313635139596) (lf 128106595147973) (lf 128106595147973)) (lf 108807751488355205353373736)) (node (node (lf 7453250302387237781643) (lf 1080971123556745246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 13422362682) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 855771900063236116) (lf 1712209) (lf 1712209)) (lf 132507124957360)) (node (node (lf 7674566190327676371080) (lf 131954482593904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 131953275027600) (lf 954875276826345536) (lf 131953275027600) (lf 131953275027600)) (node (lf 581655) (lf 1044942876427747396) (lf 581655) (lf 581655)) (lf 8523620417)) (node (node (lf 1319061) (lf 136349643374616) (lf 1319061) (lf 1319061)) (node (lf 35738356244511) (lf 950352991003951142) (lf 35738356244511) (lf 35738356244511)) (lf 1013431976446263456) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222823) (lf 900812292907139112) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 1098966279404814348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763)) (node (node (lf 25840603766799) (lf 1335360) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 123158724870216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298487368) (lf 828752502127525924) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1675405039932047444)) (node (node (lf 1243039678052057092) (lf 1080943082922672144) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 927851482857455688) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288981) (lf 828752498637864996) (lf 6510288981) (lf 6510288981)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 7822347312344609701912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 7674476113383164837896) (lf 69823216607263) (lf 69823216607263)) (lf 1925351) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 136347495383084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 792710507479302156) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574799)) (node (node (lf 113810124955783) (lf 112163272884288) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971407) (lf 131955623329876) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 1071947981517602854) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943)) (node (node (lf 10268893319) (lf 7822320286348798918672) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 1080980467258097748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711885001) (lf 3358995)) (node (node (lf 1368227) (lf 1080950779504066590) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1044923083607834632) (lf 1613893) (lf 1613893)) (lf 7315693605) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1080950779504181278) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 7674701293364533772296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781927)) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 95665967808558) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 7010510423617259749390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584210993)) (node (node (lf 97316511015053) (lf 1008919579315667022) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416572945) (lf 136347495432250) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 936846589766008882) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056427)) (node (node (lf 7969822190145161560200) (lf 1116976278525018136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136351858475176) (lf 116010289201200) (lf 136351858475176) (lf 136351858475176)) (lf 6510321741) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 116559507521576) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 666609717912698892) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273)) (node (node (lf 42334217707533) (lf 927848736896958504) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637904994319) (lf 16643981370) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 87970863218708) (lf 53331750412361) (lf 53331750412361)) (lf 132506722107568)) (node (node (lf 7674638256168252833928) (lf 7822104113566684741648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11289668611578869858322) (lf 954876376337989696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777863) (lf 1071971071261786192) (lf 1777863) (lf 1777863)) (lf 7584096321)) (node (node (lf 1302559) (lf 83571339903000) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 950367284923760682) (lf 69823350956087) (lf 69823350956087)) (lf 843877) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 12214255660) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 7010501415318493364236) (lf 5302231115) (lf 5302231115)) (lf 16040943787)) (node (node (lf 81604190059559036492267526) (lf 15033172035) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221931) (lf 113263388508236) (lf 131403519221931) (lf 131403519221931)) (node (lf 132505178595533) (lf 1044925284241702948) (lf 132505178595533) (lf 132505178595533)) (lf 16712114389)) (node (node (lf 10268876933) (lf 9664151568) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 1117002667207360584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 7674728331454972461094) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 88521357598865) (lf 9150539907251877609496) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819218590) (lf 7674485120582419595272) (lf 12819218590) (lf 12819218590)) (lf 1925315) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 954873077803057196) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 8560145011103226118156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 110620845065368920025317422)) (node (node (lf 7600842263877932630150) (lf 131954482479168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 136354475212896) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178546321) (lf 828755800662409258) (lf 132505178546321) (lf 132505178546321)) (lf 66528306077753)) (node (node (lf 12282224791) (lf 1080943083862753296) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 950373879711924232) (lf 35737953558569) (lf 35737953558569)) (lf 761883) (lf 3293461)) (node (node (lf 10773096719422698307588) (lf 783713200876404766) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681115943859833552900) (lf 6789140484234552836104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3539273))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 548869) (lf 548869)) (node (lf 92370051022980) (lf 109961766567966) (lf 92370051022980) (lf 92370051022980)) (node (lf 8412670172896167502018) (lf 7231889363602151653384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845)) (node (node (lf 92919001325703) (lf 918841536031588368) (lf 92919001325703) (lf 92919001325703)) (node (lf 90067113590792198824411146) (lf 1080977167783411756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 720657313769357326) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192058031)) (node (node (lf 26939175854093) (lf 954873085252239432) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 100059853570102) (lf 1450033) (lf 1450033)) (node (lf 942163) (lf 93469226663978) (lf 942163) (lf 942163)) (lf 136904835801273)) (node (node (lf 10330573028832560988168) (lf 9150296712871999160344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 950352989795991572) (lf 35737953443865) (lf 35737953443865)) (lf 614427) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 86869874835486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 8560226073697495678984) (lf 44535120437257) (lf 44535120437257)) (lf 66528037642313)) (node (node (lf 9597722763) (lf 89620801224734) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 12214337590) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 8560145012202737745934) (lf 131405532717199) (lf 131405532717199)) (lf 7584194609)) (node (node (lf 97316510998665) (lf 1080980471888609364) (lf 97316510998665) (lf 97316510998665)) (node (lf 91882494649641645491191824) (lf 131949851967546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070630109332) (lf 1044936279357980728) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 69826975227967)) (node (node (lf 1269899) (lf 10201071640) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 116011228725310) (lf 34638576115755) (lf 34638576115755)) (lf 778271) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 92367432925224) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 828750301762093068) (lf 128107668971721) (lf 128107668971721)) (lf 9150666052579048063144)) (node (node (lf 9731940491) (lf 123158389325868) (lf 9731940491) (lf 9731940491)) (node (lf 34637770743823) (lf 14227767360) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395977) (lf 6494001592850987663380) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 12013723795) (lf 756683906530738192) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 1117009263874179136) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728663) (lf 134151156957292) (lf 1728663) (lf 1728663)) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 83571339952152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 1098994318964588586) (lf 69823216705591) (lf 69823216705591)) (lf 942187) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 13825065004) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 747674511205515276) (lf 15772246155) (lf 15772246155)) (lf 59930162339885)) (node (node (lf 96216999387271) (lf 1008913531129298998) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458762415) (lf 13691240524) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 792724804620124198) (lf 132506252353743) (lf 132506252353743)) (lf 8121147447)) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669491) (lf 954875279644983372) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272277) (lf 8781587021274110623786) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 123705863905425) (lf 92369580261406) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362543153) (lf 747685508200841224) (lf 4362543153) (lf 4362543153)) (lf 1876069) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8560081958509419560968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535)) (node (node (lf 110511187435657) (lf 1116999919636250640) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204361715851) (lf 1117024657037197356) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 801728704132038670) (lf 1695823) (lf 1695823)) (lf 1974385)) (node (node (lf 44531361882121) (lf 109964250038344) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 100064014368822) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990867) (lf 828759099197292592) (lf 1990867) (lf 1990867)) (lf 9187586568371679461560)) (node (node (lf 101715094446217) (lf 7822176175558769311768) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511308769138242404392) (lf 116009483894820) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1728715) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 954849990877544478) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 720654015100207116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 108807456308923179341512744)) (node (node (lf 11476787339) (lf 918841536971112478) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 765699907515662356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507191877809)) (node (node (lf 114910844559497) (lf 1117015865977405536) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318457376912) (lf 1080973869248479296) (lf 97318457376912) (lf 97318457376912)) (node (lf 729111) (lf 936853186835775550) (lf 729111) (lf 729111)) (lf 8523817025)) (node (node (lf 10403094669) (lf 116558433779736) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 134154579869812) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 7527172394363048755240) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 1044923083876270092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052578913616040)) (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 1032256) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750363153) (lf 765702107344224292) (lf 53331750363153) (lf 53331750363153)) (lf 1675405039932162148)) (node (node (lf 46730922074131) (lf 900799095143497744) (lf 46730922074131) (lf 46730922074131)) (node (lf 133052920774802) (lf 136347898544192) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023575) (lf 765702103854563364) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 7822338305145354944536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638307647519) (lf 6789032397843495747592) (lf 34638307647519) (lf 34638307647519)) (lf 1925349) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289417) (lf 16643981356) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162629) (lf 765688909715030028) (lf 59928820162629) (lf 59928820162629)) (lf 13429720636300764741676)) (node (node (lf 96217938911371) (lf 123158389325882) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 136353267253326) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178579145) (lf 882796797167697958) (lf 132505178579145) (lf 132505178579145)) (lf 16712130803)) (node (node (lf 3691241495) (lf 9664708624) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1080977168723214414) (lf 135802102669479) (lf 135802102669479)) (lf 15101272265) (lf 3440913)) (node (node (lf 352291) (lf 918821190502809630) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 828750301493657608) (lf 1614019) (lf 1614019)) (lf 7047258149) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 819741997492781086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 7674674271766769500168) (lf 13893181639) (lf 13893181639)) (lf 15638257863)) (node (node (lf 7379382255801213173892) (lf 107212584779800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128654337392778) (lf 123156980039726) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465414) (lf 87970460565518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946225)) (node (node (lf 10035389090457605750792) (lf 1117004870861127756) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 113254932676666) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 96767761547312) (lf 64327135043605) (lf 64327135043605)) (lf 8523833459)) (node (node (lf 7969822190145161576596) (lf 900803493190008856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297241) (lf 122606687879206) (lf 136901614297241) (lf 136901614297241)) (lf 2056347) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 11274813480) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 6051198665889813790732) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803303)) (node (node (lf 1155085) (lf 1116999920575774750) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 13825065018) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 882793497827508244) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367650955440)) (node (node (lf 7674638247921714299016) (lf 136352529105016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131953274978448) (lf 1080976068271767616) (lf 131953274978448) (lf 131953274978448)) (node (lf 974871) (lf 107762877825092) (lf 974871) (lf 974871)) (lf 8121098337)) (node (node (lf 1319053) (lf 10201579544) (lf 1319053) (lf 1319053)) (node (lf 69823350956091) (lf 950356289807319082) (lf 69823350956091) (lf 69823350956091)) (lf 123709958062240) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824393) (lf 7822338313941447966760) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 6272631652368769122316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960491)) (node (node (lf 43432789811215) (lf 1597504) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 131954818023496) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901283135817486237712) (lf 855774099891798052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712114419)) (node (node (lf 1243039678253408260) (lf 1116971880478507024) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 954873080621727816) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 855774096402137124) (lf 5973385289) (lf 5973385289)) (lf 3211529)) (node (node (lf 10805829785) (lf 9150512885654113337368) (lf 10805829785) (lf 10805829785)) (node (lf 105015642808479) (lf 630578721870413832) (lf 105015642808479) (lf 105015642808479)) (lf 1990887) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 8456192044) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947140) (lf 7010564465713276665868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438094895)) (node (node (lf 113811198828687) (lf 113262784528448) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 136353669906516) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 1098969579281874982) (lf 132505178579089) (lf 132505178579089)) (lf 2039929)) (node (node (lf 12282175639) (lf 9150485859658302554128) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 1117009264277127252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564270233) (lf 3178773)) (node (node (lf 1400995) (lf 1116979577059901470) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 87970057912328) (lf 46734412161093) (lf 46734412161093)) (lf 7852564549) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 1116979577060016158) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 8781505937789120135176) (lf 1646665) (lf 1646665)) (lf 15503777959)) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 1080959575597252654) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644899552838074382) (lf 8781397854696597929998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584194665)) (node (node (lf 97316511015049) (lf 1080977173353726030) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446953) (lf 8456241210) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704738771141) (lf 1044932980823097394) (lf 134704738771141) (lf 134704738771141)) (lf 2056437)) (node (node (lf 2080595979) (lf 83571339788312) (lf 2080595979) (lf 2080595979)) (node (lf 136351858475160) (lf 122607358967856) (lf 136351858475160) (lf 136351858475160)) (lf 6241820749) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 738678309214519308) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803241)) (node (node (lf 9887652990688889487364) (lf 1008898686447255592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61027123601455) (lf 1032250) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 1071944682177413140) (lf 44535523123217) (lf 44535523123217)) (lf 1990771)) (node (node (lf 1204243) (lf 8855121781696298680336) (lf 1204243) (lf 1204243)) (node (lf 11289920815357227327522) (lf 1080977167783411776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023641) (lf 1098992669026058320) (lf 2023641) (lf 2023641)) (lf 1729451534196801600)) (node (node (lf 34636696838159) (lf 900803493190172696) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356146207) (lf 950373881993625642) (lf 35738356146207) (lf 35738356146207)) (lf 876645) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 475180) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 7231862344203410636812) (lf 13893214411) (lf 13893214411)) (lf 16846250155)) (node (node (lf 81605370723237347941498886) (lf 15033983072) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 116561923440716) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 90170691780644) (lf 114912858316945) (lf 114912858316945)) (lf 16443547861)) (node (node (lf 14295441557) (lf 9664200720) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 7822347340931912024140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 8781532975879558823974) (lf 6510288921) (lf 6510288921)) (lf 3195149)) (node (node (lf 123705863954585) (lf 954846692342661144) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015575691422) (lf 8781289765007005958152) (lf 105015575691422) (lf 105015575691422)) (lf 1925283) (lf 3440961))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841543503883) (lf 1080973869248479276) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912724082829) (lf 855760902262603788) (lf 114912724082829) (lf 114912724082829)) (lf 110621361578709332567638062)) (node (node (lf 7600842271574581174410) (lf 136352529055808) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715651750) (lf 15033417824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 855777398426681386) (lf 132506252353681) (lf 132506252353681)) (lf 8121032761)) (node (node (lf 1253401) (lf 6198817661073102192664) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 1004417075240370184) (lf 35737953558553) (lf 35737953558553)) (lf 778267) (lf 3326229)) (node (node (lf 10773348923201055662114) (lf 783713205037154334) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 7674584199774221926408) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 125355601207458) (lf 112160789856286) (lf 125355601207458) (lf 125355601207458)) (node (lf 7822338331541218279556) (lf 7674611221371986198536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455)) (node (node (lf 110511187370119) (lf 927848735286345744) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532267570048622626) (lf 113258154016812) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114362968260748) (lf 738678309348737038) (lf 114362968260748) (lf 114362968260748)) (lf 132507191861423)) (node (node (lf 26939175854089) (lf 1008916280780783688) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365801) (lf 100064014319670) (lf 26941189365801) (lf 26941189365801)) (node (lf 679955) (lf 1071950180540858410) (lf 679955) (lf 679955)) (lf 1121531563521933528)) (node (node (lf 10330573028832560971784) (lf 711652312464211992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023593) (lf 950356288330924052) (lf 66524816023593) (lf 66524816023593)) (lf 1007643) (lf 3408159))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 900806795349000222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 936823496532164616) (lf 57729259970569) (lf 57729259970569)) (lf 66527500509225)) (node (node (lf 10403029131) (lf 107212987269150) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 936826795067047950) (lf 131405532684431) (lf 131405532684431)) (lf 7584161873)) (node (node (lf 114908697043081) (lf 1117009268907638868) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030849705) (lf 136347898544186) (lf 132503030849705) (lf 132503030849705)) (node (lf 9002984002601856041108) (lf 101165808058424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 115457101795695841518534718)) (node (node (lf 10671579283) (lf 109961363914776) (lf 10671579283) (lf 10671579283)) (node (lf 34638576050203) (lf 122608298491966) (lf 34638576050203) (lf 34638576050203)) (lf 1843423) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 900812289283194920) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 855771899526365196) (lf 119311039013001) (lf 119311039013001)) (lf 8855486620552901755048)) (node (node (lf 9731940485) (lf 107214061174830) (lf 9731940485) (lf 9731940485)) (node (lf 61027123585067) (lf 15033172032) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 7010555462912068419604) (lf 44535388905489) (lf 44535388905489)) (lf 16846315699)) (node (node (lf 12013756563) (lf 7822176171160722800656) (lf 12013756563) (lf 12013756563)) (node (lf 100067571941522) (lf 116556688949312) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023647) (lf 6494019616045590200356) (lf 2023647) (lf 2023647)) (lf 3227907)) (node (node (lf 105014166282383) (lf 7822320290746845429784) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576082975) (lf 720652915320127496) (lf 34638576082975) (lf 34638576082975)) (lf 942147) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 14227767340) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 6494019602851450667020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429734148749317144652)) (node (node (lf 96217938927759) (lf 107214598553654) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 116562057658446) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573265) (lf 801732003874881574) (lf 123709085573265) (lf 123709085573265)) (lf 8523800691)) (node (node (lf 3691192343) (lf 123154966773776) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 9150666036628746534988) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 1071950177185398826) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 1008894837821472912) (lf 7379454321087469649950) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1441187619047669808) (lf 765699906710355976) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315726437) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 131951999451166) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 792708308456046600) (lf 1630279) (lf 1630279)) (lf 7449927719)) (node (node (lf 110512261177481) (lf 107212048416784) (lf 110512261177481) (lf 110512261177481)) (node (lf 95668988559498) (lf 131949851967532) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535523106831) (lf 828750301896310798) (lf 44535523106831) (lf 44535523106831)) (lf 62129856946281)) (node (node (lf 10035244958226898321416) (lf 927853686511222860) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416605737) (lf 7822338321638029361206) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 882802294725836848) (lf 1728659) (lf 1728659)) (lf 1121531562716496056)) (node (node (lf 119309428007049) (lf 756688308737998872) (lf 119309428007049) (lf 119309428007049)) (node (lf 94300641436780481776779288) (lf 90170691674148) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 2056403) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1080950780444147742) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 7010402336126691033100) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 108807751456828358694338600)) (node (node (lf 13624270987) (lf 927848736225869854) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 12214845494) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 792721505279934484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132506789224625)) (node (node (lf 114910844690577) (lf 123158389571680) (lf 114910844690577) (lf 114910844690577)) (node (lf 131953275027624) (lf 1117002666804314176) (lf 131953275027624) (lf 131953275027624)) (node (lf 680007) (lf 104464342941758) (lf 680007) (lf 680007)) (lf 8523751521)) (node (node (lf 1269901) (lf 123155503644696) (lf 1269901) (lf 1269901)) (node (lf 35738356244535) (lf 134155385176180) (lf 35738356244535) (lf 35738356244535)) (lf 12986944728738600517712) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 87970326347788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227)) (node (node (lf 17043571204107) (lf 107214061682734) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 792723705108496420) (lf 62127843385361) (lf 62127843385361)) (lf 13724918087124272316500)) (node (node (lf 1243006692703223812) (lf 918813493921415184) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1089971177395601554) (lf 7822338331533634011208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 8781415881189735350308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 9150503878454858579992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672815) (lf 7010393326728413020168) (lf 69823216672815) (lf 69823216672815)) (lf 1990885) (lf 3178809))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160329) (lf 1032236) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 8781415867995595816972) (lf 44535388872717) (lf 44535388872717)) (lf 13429734148748914294828)) (node (node (lf 113810124955787) (lf 131954482479162) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 13825458254) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724066449) (lf 936839992696242214) (lf 114912724066449) (lf 114912724066449)) (lf 16712130791)) (node (node (lf 10268893331) (lf 900799095143661584) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 1117005965742243918) (lf 105015642841255) (lf 105015642841255)) (lf 16711950553) (lf 3457297)) (node (node (lf 417827) (lf 927828389891768350) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 882793497022201864) (lf 1630403) (lf 1630403)) (lf 7852630117) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 819741997895434270) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 828737105475076104) (lf 15503794375) (lf 15503794375)) (lf 15638257831)) (node (node (lf 7379454313395251101828) (lf 918841536568459288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981793255562) (lf 11677974574) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100948774286038799349235726) (lf 1098966279539032078) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7584211049)) (node (node (lf 10035389090457605734408) (lf 112163273293900) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62126769446957) (lf 116553870213178) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 1098975076840013872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403)) (node (node (lf 7969822186296669536392) (lf 927825091356885016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614182553) (lf 116009886548010) (lf 136901614182553) (lf 136901614182553)) (lf 1126021966727823514) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 7010429357724455305228) (lf 128107132035271) (lf 128107132035271)) (lf 136904835915977)) (node (node (lf 24740152582155) (lf 107212987940894) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941189316623) (lf 15033172026) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 936836693356052500) (lf 53331750412365) (lf 53331750412365)) (lf 132507124760752)) (node (node (lf 7674638256168252850316) (lf 684626311150501904) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1117004865827602496) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 1098986071956291652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121098305)) (node (node (lf 1220749) (lf 83567179153432) (lf 1220749) (lf 1220749)) (node (lf 35738356211759) (lf 950357389318963242) (lf 35738356211759) (lf 35738356211759)) (lf 123709957996704) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 927833890671411240) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 6493992581253686394892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987)) (node (node (lf 43433863553039) (lf 15033172003) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155307) (lf 136352864600136) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858317001) (lf 882795697656070180) (lf 114912858317001) (lf 114912858317001)) (lf 136905641320661)) (node (node (lf 10268876947) (lf 79173293277200) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 9150666034429723279432) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901717) (lf 1071946878650515492) (lf 8120901717) (lf 8120901717)) (lf 3227913)) (node (node (lf 10805829777) (lf 927825094578389016) (lf 10805829777) (lf 10805829777)) (node (lf 12819284142) (lf 6272532570977943535624) (lf 12819284142) (lf 12819284142)) (lf 1892547) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 918844280247222316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 7010591487311040937996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110621361578709332567834702)) (node (node (lf 6420178585566483398790) (lf 116561319460928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 14228111444) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353737) (lf 792727003643379754) (lf 132506252353737) (lf 132506252353737)) (lf 8121131113)) (node (node (lf 10671546515) (lf 900799098767605776) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1117024657439916144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16711884953) (lf 3195157)) (node (node (lf 1466531) (lf 86869874671646) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1098966279136378888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564517) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 86869874786334) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 7674728314962298044424) (lf 44535120453641) (lf 44535120453641)) (lf 9076870068535266164902)) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 95665967857710) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 7674611224670521081870) (lf 114912858300559) (lf 114912858300559)) (lf 62129722695761)) (node (node (lf 114908697059465) (lf 1117005970372755534) (lf 114908697059465) (lf 114908697059465)) (node (lf 62126769446929) (lf 109959619084346) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 97867273175090) (lf 119311307415701) (lf 119311307415701)) (lf 2048244)) (node (node (lf 3959676955) (lf 9150368770466037219352) (lf 3959676955) (lf 3959676955)) (node (lf 1116994424628641944) (lf 116010423418930) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 794719) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 747685508469276684) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081)) (node (node (lf 81000834017446539126980612) (lf 1008913530189774888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770743847) (lf 13422362688) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192783) (lf 1098966279941685268) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219)) (node (node (lf 3422724115) (lf 711647908914774032) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1117005965339246656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777815) (lf 127554087125096) (lf 1777815) (lf 1777815)) (lf 3162371)) (node (node (lf 10551960965571011592206) (lf 927825091357048856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956079) (lf 1044951123436044330) (lf 69823350956079) (lf 69823350956079)) (lf 876647) (lf 3195187))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 524332) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 738667311950757900) (lf 15772262603) (lf 15772262603)) (lf 15772246187)) (node (node (lf 87420906365067) (lf 1335422) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 123158993305676) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 1071946882005975076) (lf 123709085573321) (lf 123709085573321)) (lf 1117027414004498644)) (node (node (lf 14295408773) (lf 109960827043856) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091763) (lf 8265096220299510841420) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 792727000153718826) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 10805780625) (lf 9150666008041444212760) (lf 10805780625) (lf 10805780625)) (node (lf 35738356228145) (lf 720657313366704136) (lf 35738356228145) (lf 35738356228145)) (lf 1990851) (lf 3473729))) (node (node (node (lf 79791760605869320014209030) (lf 3539327) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438613270539) (lf 1117002666804314156) (lf 32438613270539) (lf 32438613270539)) (node (lf 112713566560397) (lf 8781505939988143390732) (lf 112713566560397) (lf 112713566560397)) (lf 132507192090831)) (node (node (lf 7600842271574581174406) (lf 13087260736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 136355548954736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8265082710607389065360) (lf 882798996190953514) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 113643491687329514818043960)) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 950352989259120652) (lf 66524816023607) (lf 66524816023607)) (lf 680011) (lf 3375385)) (node (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 7674593206973476683784) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p21460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9445ff82b9055a384460a82bd0452030460583df1bc51a6615c8e11057a37040608c0b184a09dc1768c290d321ad215cc2bd1b8203040f882b917fe094461286b90526196c34a86b48d730af435c4de38646378c7024e07855a381402d8c1b1c0e0852708ce110cb637041328c25057a07c414a86b9802202a435c47438e860032708cdc104ca30940608c0b18521a6415e86b49c1f02b4706c2f31af50ae615e80c1181607c415c8a588d6b1ad45354e0b83d60ab4109821506b2016c60d82ef17b5382605482949c0f183c1788c289c0b0ab40f5835704260844307805b18520bcc5ed4e038cba165a430c86110e620fa700cbd31bbb06d45f843fb87d217d428a83fa9adb07c46b64dc19bba37023dec8710f791e0e0c287518ea21e0a6ffc591090d37f6368815310cf1d344334dfb8f8221ac3d6440d8da211a42888515081a307a6fcc3ed081937de4328df58df21b326f9c3e907f61b446f8c7eb1bdf215c432474b827e1afc0f787e50fd61d043a587bd0ef2219419f86cf070605426e0cdb7183e309c1028dc117a508160f88045040937b63d488710fc937ae03282229bd321cc3dd420783e2081a337c66f1bcf1d3c4274ddf90e21e726eec1f11bbe08126ecc1f10c06081a6d2c21500b62f6a6d0c7490f411ae60f8820b0c0a307c61380c118162f4c24584730d72368215ec0c118160af46ec8c06857b07c415e8ddf0416173414a42bd8182302c0548ddd17a50aee15e82bb1b4937960568292850f194c1434de38f3a21c43dc4de18bb20a526efc04517a603046058ddd8552309a6ecc29d184d37260f886030d86082c009834a9b77179c35086689b5707c46d5412190e61eaa060c121049636dc60f81f1040e030410248c38d9e1ef4438885e8243230c5f08dbb182a07c45ff81eb024230ac3018dc918360d5c103820b045209840088013008a0134612860d1bb20b2c109879f0e8a1efc6ee8dad1825377609f833a9bb7194c61342cb857e0b2c6034dd9983e2f4c6d68c13074a301c14a828f0cb60c9c613848b185211cc3478ae09baf1d2c3e142cb855a0b341658da49b9304846e48c2a9bab07c41054dc9984e180c0f8820b002201140268bd3183e122c2398a63054636f46034da397a60114105412197fe3724609812106a207c46d14dd387da013430284089b9f0fb4026860508151dee1568101066504864618be103e2048428a877a82432ffc0f881210ef7307c0268605041504863bd8261184a18346dd8c150df617a411481eb11862f8401c81210d1a18ac41e883f0e821d143ce877708ae00240a941218ef60984612860d1b76305437d822903d6373c3a0879d0426115c156805b17b604845f84dd18ad2149a6e7c5e910be1b4a3bdc8c317c236ec60a8db7183e17d428a8dcd184a1bec6e786d28e9b1d343bd4dcf846a18340f5885f10c21d043a2879d107e084c31582ad0d1a0cba6e6c1f10bfe081a6e5c8710f5137260f588c317c236ec60a813f0d7e0d5419f87bd0e82217c6e48db7183e17d428a86f90d9d37266dd8c1506aa07ac35f88c317c204fc19f87bf0e8a1e7c3de8741107a08a41308c250bd21bec30684570c56084c02d8bf10d1a0ab45ed812182420cca461c8c3184d371e3cf8dc390e61efa461c8c303632f4c0d88bf0918701246dd81f1016a082c10285cf0bfe1814301824b183e122c23988c31856305461286fb15c62ffc60983551b862a9a6e2c009067d370e37883730a7e1c326e0c4730916298a3b0c8270ec136fe2b385248fd321ac3f44dbb84ba07c46db8c1f1b7603041034dbd85ae0a3a060c04917c201145e98027002600441f481f10b9a173c2f285ff0c0630946138c2b08e614541fd87e50fd21d043a4879d106e1d7c6de8c0701420a8c0604dbd85260ab416d82d905aa30a45ed8bff0ca2182402d81eb0b92086435f83510696304a6ddc25d1b7307c41024db783e2013430282089b6b21ac3ca4db38be600dc1014db18cbe02c414a4daf828636b6361834c9b57180c361834d0026082a461c14306991ae605683050c42230c10585cd05260bcc61486990d722a0a6d4c749107217226d3c2af05730adc15c8da597b630a40568d7a9b470d1c1a480130b9e082a6d0cbd3060a2f6c09a8105129d367e0f6805b058208526cec76b01ff21e43c240fd81fa005c07f4c1d8d861b7a604c96b136601c456b4c0380ae183410a4bdd84ee09c42ff864297b302c42cb4bd797b22f5c5ee82c518112f5e16882c717ad2f666018bd9059230723fcc85b0ff10abe5ff8c0b055e301a6cdc5a70ada13e42d9464d81c63652325c64d0b96192a6ccc5a71b2f15bc2da4d958342072a6c9c5a91b0110ce22084330a9d19660d4802488af183410b445188ae14ec22846578cb2195c2cb41a588c6165c32b84b08347068c0d280249b2315d40cc4d8f905618ce43a88128c6318cc2dd86309b1b116c23b4d8b99ae09746874d89987a09746214d878e36178a6c2c56d0b4e137c2d84d838b52105422e84d70955360620a84ae9aff169c27585b09afb11742414d7b8cb60a5a6bcc1851aef1e1443c877e83370e542bb81988323066c29f81909aeb194c3344d738c12195433d4d6f877235ba6b8c1a103992ab64d98acb06fa2ab26b7c16d03811a566148c270d2a302a053c0a70156165a6b6c0490415) (ReplayFast.packedGroup 6 0xdbc30b825705ba08825bdc1f71b5d1ee632a87b894b330a45ed88c18caa0b24051828890d307dc1a3484185be185c12b8dea836303045fe81e903611fb602d82c103d2210410a85bb0b7e07f416687ec908307a43ce879f10e221cc3c887ab03fa16f43f6c0a305820a223dcc2c30c1e30723a7c069044517660608bfd05aa0b5c5ff8c1b045a381222bc5bf04310d960db8be0859b372c3c8427783ee1b0c1a541ff904e1fb20d6c1010179002e3a7836117fe0d7c60d836506c60d44388800b03ee03045fe81e916f62df413b834d1b5a173c2ef86c7185617dc0ff820303fa009c01d8037006608c460f8be117a6309421981ad08120b2e23f859683ff17640608bfd03d21e44438879d03fe3094306823108ae084c02d82ad057e2f6c6f28c0683ff1e5c42b88650f2221c442880c117fa17dc35e85d50b9e09ac0ff868d0d5630a4613860f0ca20b34391867884ef1d3c1b08bff06be306c1b2836306a21c4400580c117fa07a40098023027a050c1a28be1006e0b2c61582770f7214440a9877910ae1e5c6d98c268f7303045fe86df0e060e4c6128231146109de0608bfd03d217342f285fb040630943c8860d046221c43ce8276859703045fe803703ee07a42fb82030f221e5c43888570f3a1de40a985110a2a307c16585cd0bfa3094306823104ef09dc10982bf180d0b2e0608bfd03d22dec5be840b0866309430682310596084a3a7c711001607dc0608bfd03d20d241a385cf0bbe1b0c009813d028630ac5f085f7006e080c3c9879710e6215c41f877902a6053c288851502fa307c1ce839908161bd4114826b04a610746128bff0c1a18ba388c0c117fa07dc1428c070d8b0a7c700428581822ff45bd8b7d1b620a1434dcbd30556309a142c0a9035e380c14a427783ee03045fe81e904ee0a5c00f80ad069e2f6c1a8805b042d09de0608bfd03d20ab416c8da48477215c43286cc83ff191437a86cc83f70fa428a83f88017302c0608bfd001608ac5ff822906c207dc11d8c250c2e0894033806900322dec5be834b0b9e1b142a78705073e15d4324400b83fe0d840fb800b03f6175434d822683f707dc1b08348828f07dc2e985d9044e00641a7400b83fe0d840fb81470d36002a0a3c1ff06c207dc2ea83488017302c0ff8361056607dc0608bfd03d22df41128259184a17b43888c0705320d241a386bd028e05140a18be1006e07ec3c8879310e221cc3d488370f76002c61482f705f2306c0e98bdb01460a1413b874587660ebc4ff400b8caa1824005471183fe1c441b081f71bc20d22388c36103ee007c1a342b383ee0ab4159840d802e007c11385d5069d0ace15681f7081a089c00c8065069e2f6c2ec82b30e21103615685d30c320a5c61482b5180d07fe60581f717fe07fc1568da683ff302c0608bfd03d2103443887910e8a06c61ab81b103fd1d160608bfd0cdb0a9c61341b1806e00cc0d88be0881b2ffc605866d08191c266138c290d2a194433446b9813e041405e466d8f521e740fb80c117fa07a41a886b9042216fc307800700b630a45ed866d0512383c603466d83ee03045fe82a505322f4c60380a91c1910360fb8347181607dc0608bfd03d2007c009802302862f8401b87090692173c2ec86bd0d8630ac2fb82010f2a1e5c4358857109621943a080c117fa17dc613840d0cd91d060608bfd05320a54603470981822ff43ce8bff03d216fc10a805b0e122f6a142c1e905320a12384c01f03ee309c32786530e121c4614b8c068e13194c3288c0705e630a235cc0c117fa07a41a8836117fe08ac109469b80320d1a2e1c70318290e362fd864686af03045fe85f3184d0bf60348224857b18742a742b98e9e21a209ac7090a7a1c42060cdc1026a093460a80c118160f9415e8a5e80170a2400585c8841721ac42041359b8208a415e82b9180e2ffc06082af026a0994612860d041630743a08847181636ec61342778d520c8a105c2b91bb6301a09ac2b901820abc5ff8c0703da37041148c1504ee17fc2e1813518260d54109879f0e8a1eac3df82b9180e07b415e81f11ada2f8409f833f0b8a0a240508da2826b37041148c1517fe04d460d83570182302c1ef82b9180e07b415785c304261e743a087cf071a1bd415e87b906461a343cf87450f561f9413b85ff03e2230452c820b05fa009c022804d009218445e98c1f17c22f74050841d051216f46d583f90a2a30aa09acdc1018209dc2ff82b9055e0af40f8869b14b2082c17d804502691a6e61480c118160ae41578c151b821ae415e8229180e2ffc2e18655183a1d043dc869a983b07b43ce87a9042a001c14446b981820f94605469b8d360c8a352c3230d4a309a2e1cbff0c1e30a430385c30b7e16ec6e080c104ee17fc60a82b9055e301c0f682bd0452302c6e28027008a01340248bd3026a307c5f08a5901420bec35c82891836304c3d483df06ae1d043dc87cf0fca0c8c1c6868d0dea2f7420e83f90a22145460e8c2a9b8b370406082770e9317fc6ea473f98520bec5ed46b9857203041578bff180e07b415e8dc1045216fc2e0860d051230943d587ad04ca1d143a48c150f3e1f041aa8dc504211ad632a8c288d331cfc00642b9818207c415c86990bfe082c022813505e60bbc60d86950d6904d65e982bd0182302c5ed8135020a252a35acdc10d32)) (q (ReplayFast.packedGroup 6 0x5c40ca423982ea0652115c6d50db2178a101c78510f21f620d6c4650b2d04161c485630309030630e861b0a9d02f62f486f70c55002e0f9861d05f9001e0f9800706da153c30e874e800f07cc110839b0dde0af2002c00b000e302c0028c1b07c62ac2005c0051836002c60983a5180e02f417682eb000e06b460580c117fa2f4c1528bdb020a1a5401982ad04060c943dd88730eba1ae2101c0051836001c1f18c0a836317f42198648835b001460d800b18260e9460380bd05da001c60580c117fa07f461386950c9e17cc15381ad0f2a21ac4258668835b001c60580c117fa309c15381e91b660d9205ec0051836002c60983a5180e001c60582ad01822ff40f48bff06b208ac0d68bdb05e630a430780bd042506b60038c0b01822ff45ff822b0016304c0028c1b06b20e9460382ad03d2033402d83010422196c3ce88710f2206b40d841fd83ea38220d6c1f501822ff4152874101522f4a003c00518360ab40058c1301822ff40f481ad185617dc35f8007074a301c0fa82d905aa0b6c5ed8bff1852016c1ac860f04321e743cf887110e61e443df833f00060a1410140078016304c0d68c2b0d7e03045fe85f7055a07a411c8c07000e2ffc16f81fd17b6028c14587ad10d61e543e0834100061b1410140078472301c0058c13035a30ac35f80c117fa001460d82ad03d20d6419e87c310ae1e8c3d7827917b60b9c61486550c1e001a13cc0a300b6115c14542398016304c0d68c2b0d7e03045fe800518360ab40f482d905aa0b6c5ed8bff18520d6402d860f067a371c10c41ad835a16fc13c8c290472309a13cc651184d07f616a82e10d6a301a0d6c0051836002c60981ad04f20d441ac835317fe30541708253185218240fe8c2484f3181c0028c1b055a002c60980c117fa07a413c8c2905b60b841738c0717fe2f6c1d2860d00b6028c612828b0bf61aac3d6886b0f420844114822d0b86191213cc5c1000a306c156800b182603045fe81e90c1e2ffc16a82df180e2f6c1d280a305161eb443587c1067906b66138239035a30a211cc00518360ab40058c1301822ff40f482db05c20b9c6038bff17b609c41ac805b0f5a368410c41ad984e001460d82ad0016304c0608bfd03d208e443987ab04e2301c16c82d517b62ffc02d835904321e844358855035909c60f483a505420a1a11ccc27000a306c1568853035b1c8c3488678828f1c8c34b8678800f0864003828a800b03045fe8147180e1b140024147828e03045fe82d705d2302c1158bfe800b051c0608bfd03d2001443587ad0bb2302c1158bff05ee0bd452c4005828e08a4156800b182603045fe81e90f2a1e8441c8357035a0b7417182e517fe2f6c614822d0462016c32a860f182a309410c8351000a07f4615400583d21afc002820283fb1c0c1cd41ad86ae051c0608bfd03d2302c1158bff05ee0bd46148bdb11821ecc3eb884f0e11051e0608bfd03d2051c5ff82dd05d20bdc17a8c0b180e30a45ed829911821eb443587950361051e0608bfd028e301c61382a1028e301c0608bfd03621fb43c88bdb10e20bec3dc8c28800b00142e441478016304c0608bfd05ae0bc46058c290c1e382c05ec79d10e21e4433681b0801703045fe81e90016305405e8c0b04721c440d6879110e21e740a38bff03fa0f8460d8271180e0bbc7038bda84e30f8460d81fd028e2ffc38881ad0f2221c40058c1501822ff405e8c0b04721ee43f6873e83fb002c60a80c117fa02f46058239028e09c40fe82af146507f60fe87cf17b507f60a38bff0e2206b43c888710f3a002c60a80c117fa02f4605823903ee07a415b87ed00b6301c10a860f185235ec0548bd307ca0c820a3c711035a1e5c42b88650f2221c43d480bd1816002c60a81f701822ff40f481fd18360dbc15982b1028e103413c829717b6301c05188c1051230a42de85c50c32089c00c834f0d8637d461542b183fa306c38881ad0f2221c43d480c117fa07a417482f705ea2964603427980ca1d7c13c821e83fb002c60a80bd18160f7c0608bfd047207a415882ad0576301c1768c270d2a17cc15383230ef607f2190c00b182a03045fe80bd181608e45be42bb85620ab40058c15017a302c1ef80c117fa08e414c81ad0f2621cc3dd832306421a5417c8bdb020a3802158c00b182a03045fe80bd181608e415d8c0705620f7c14c81ad0f2621cc3dd86a48577002c60a80bd18160f7c0608bfd04720aec3e78bdb0fa202a45e98b7d854a04140d6877b06411f460fb828e8f9f07dc056828e8ef737a43c942bb817a302c0fb82ba8ebf185c3e741ad801630540608bfd017a302c11c81b0817b03045fe8ddd17a600cc0d6800b182a07dc0f480bd02862dec1a68c2b0d7a17dc100879710ae37da05ecbe1184e03045fe8ddd17a600cc0d681f703d217cc1558db314621e443ca887110d61e743d4884b0ebe02f434683270cd235d43278291180d1a6e0548dbc8bb30b9435a85d8881b07dc20645d981822ff40f482ad05c60a240518bda835b1a6c0058c1501822ff4116823f17fe2df461240bd81822ff40f481ad180e194c05082890ef602f20d6c00b182a07dc2ec828f066602740d6469b98360f860058c1501822ff41f08bf114be06d434d47cf80ca089a2ddc1e90f9e1f4443888570f3a1e5c10982110b7600041004b7d83ee) (ReplayFast.packedGroup 6 0x13846b7486d89ee21b26cbc41101aa076c3fb842e9b2b15b4158461f843a1bcc30f4d87816a12226c0c64f0f15215e1ea88569aff029c0654d7b807e02526bac431050f0a1c28b41db8f12201c0ed4d71807a032c00b8094894b195c25284669adf10542554c2b88ba30a60da8486984f06cc2924c1f8822125a60ec043080d300e2b785b094b314ec2d84879811e15cc32084e290ef200440a48758aca0ac2439c56f069d21c60bb802490db15b42dc486b8c02102242ec585092d216e0bb814890b317f4204485784360dd2428c5650b61212602686051ba9125622d84948a93152438747618db60d4a061c7610185211620a844c907700fc0218522906f018c2a7447588ea12543dc87fc88af18d422b41db8b4221da08fc1db023d20ce0eb8a58904f17d46f941478c12051a0d2c5a903491ede18787b68bb316a42ec45bf8b3e16fa1a7c5a7069d209611b8c0283d307a46d941c38b4a070a108c1eb04210d0e0f78342867f07bc19f434183de0d0219dc1ef067508560f58214843307ac10c421383d6084a144c1ed05110a2e0f6828a87ef0fa41fb43f987d20fe224bc5a1092d146e281851a8a2f140c28b41bf8b4a06fa0e2c5a503891c9e2d18726893b168424e449b8b42126a24ac5a1092912662d08498840307a4100474790661d1a006c86b00191d5e43587568e8721cc3a147e790e61f9a3bbc8730eed1e4e4398792904721cc424480190b620023b7c85b0edd1e9e42d87a68d8321b4360477390da1dca40dc87510351ffe43a87fe828321e40a047d390f21f4a3dac8790f691f5e3eb885890431f5c42247ef8fae1fba209c82708251d9e41387668eb3209c3ac477990ae1de22e4c8710b911a664388698903f21c442846c190ba1b022e4c8370b91207641d85c88b1320942c4481b9046162229bc81d0a6d1fc641085368ee7206c29b4747903e14da209c7f1082505063b98140801b1d1c0064c1b8c1a085e0f58216982b05b40e0c5a50381304e2ae85af8b3e16ba1b2c56706c9301e0d081d502e207325ffc5a51add1fd62bb87f48fdb15d43f647a389c21e8a5fec39504710d1e0fb834687f700e41fd48c183da23025f0c1f31bd50c062d5830097bb16ac6ca440587da1012205c3ed08151b2628686c88293143c0a4420983e20822112c1f30449089e0f98226851f07d414745b78b4e16da2d8c5a70b61088e0f98222844307cc110421f83e6087a294c5090a51148e28485228a4f1424293446787e2119a203c3ed080d10261f68408895716a425545b98b4e16e220dc3ef08350a460fa8290852b07d414a429383ea0a4a256c5a9095912a62d484a8895f16a425744b18b5212c21a6c1f706990d2e0fb834a869307dc1a4419b82ea066a0e8c5ab03a12f6e2d58d70839716ac0e541cd8b5607320e7c5ab039d13ae2b684ea908307cc4204b7d83ea36c2548c56d1afd2a3e0ef80c7018a2a3601282b302de064a303c5a703c6181a3cac70b026a1e5437684569517052c0dc45218ad214820e9c5ab03a52a262b485210db61bbc3768457026929662d58301018a046401281771b2928ce06481b890ef06fc2c2849689c71054271845490cb00640b045218a121b6c29087070f2a17f4431c8090e3d213e01e80929073059c1ae4831818e057c0dc4819818a0092409c5a9082a153a2e1c6c50f0d0bf62d582fc8b6710ec2a744eb8b4e13ac2d942858b4e170a071c4111b1a10b414287fe81bf037c07180248fab16940b281c08f9f1f3c3ea8a9090131c6c38c85e28fef21b43fb48038bc608ac37687068f1b0f9c3d5818485d31e3417483e68fdb05c40ed808d03251e8e34387ec8f431e8c3d08a888f471ce43d147c190d61f023fac6f1072a1c3a3f9c7b90fe51fb62d580f51b01146628185188fc701cc08b47e18b1a153a3eac737151d1f463fb886d0ed91f3e396873115191f363dc876a8a4b15a429247cb8de20e5438547c983221f0e0c9817507351efe2a581928ee31f8c3b847bb87c61db23dcc87910051ede18e831b12a5061e0378073132906060c3852d030116d62d381dd0b691eae1f187dc8a4b142429243658a120d923d4c6270abe01cc20884bd085d1e8e3968a8a8f431ccc548479d8a9a1c2a3cac6ef0c6a1c1a292c6db0a491e3e107835c8f0b13846c9478190b61eda3bdc45d0b2d1d7e2d385b48ebb02346c8474f8112020c012411f8b5606840e5830101be047c15981928e8314246df473f8aea0652388c35b07521c263e586c590ea1f5235cc50307ea145a35ac8790f9116d62b885b48d4b21e440c85368d2b169c27b856d0b6119b643d864f90b62022326c0c90c3b13d4243461b80e20612303c4fd0b6d176627484ae8b8713c42d844578c72115a2dfc55b099a16ba2dec7e30f1d115e6c3871e881b21b43e643e390da1e021f0c86b10c50c86190878487bf14246e8436f8a1214921b2c3fd0a410d6606484dd08ba12121abc16d052d0d4e2848520869f078c2da434782860d1a04dc165052d026604c800f01350cf631083790e1d0c96038842c864715dc0ca432190f220a211cc57704710c060bc864c85fb06a406f81ca85d720c4174c8330fc10b5e2d381e11b2d0af62b9863b0e1d0aee43c88768567056c0ab80248563169c2da42af882a115214bc5a50766067c0e0428790260a1643a87f484f3))) (q (q (ReplayFast.packedGroup 6 0x1d0475c4ebd8d0e03ac2564e2f8c0a381a1f5c3eb1c5d393e26284c912bd364e2708d92835b1384727409183be02440d64ebb80c2025a75ccdd30a5138f62b58e3c9d6f034c0e14b0784f60eaa50fc389134d28561dc83b3160d1d1650a8745143d3ad63db831514613ace22d80d5037e3ac66c08496863b0c7418b8a309d5f05640af80249aef0ecc0b28e771aee0412543c9f7150e03544ab4ead87de142c2a74eab9a3a15ac4358e3c951b14fc54647c38b9a174c324414982de05220cac53d032906b62ba808d0f8606b22cac595037139f610386030e3d1efe2a1850d069a0dca215c53b0f7d0a1e02e803d012d0206281859d103501fe143842a800301fc00080809c9f1a1c2a34e4b82ea022c1c88198810f05cc04381929c7b05741b74d938d0e364a6e3c17b07aa2f6a28cc59d0a3136f60ef8e4e9533075c6e34a19825a39f24fdc3bb1531141e50c89fa882716646de41418a0e05021f5c3eb0825213e12a884e94330ab450c465b8cb6392a34dc0411c7907d60fa869a9d53159429144a583c21d7a180c1d7060102be2cb80af0949366e0f18d9a84f3075413c4ea780c610d420d447588b611d2400c4c908f620047054e2b83ae06847154ea58e5624ca3cec5770f393a8e2b28352811f0fb41f785d70ba215b427c844d089e023c322479d8f3a0c8a750c3ed07e203242444e978d1212c2719c4fb1d2d36467198d909d3f13d474d4de58796379274ec4db1d370fb41f884829a3b15ac68e4e9987e2142c0d08596900320044174e9787da0fbc0468575089d3a5674987390e6624d2749c8fd0e5623fa748c3ed07e2122270ec3ed07de3872740c2611d013a36746872f0e7623fc2f14e8f8aee142c1f786f102ea153a70fce1f03813a362f188f90e6224ba39ac7350e5224ba745c8f307ea23da494c917121a0fd449444e789ce078c2db4e8989c22112179c0ad0cb60bca342c6850d02178a743c8ff11f21cac47e4e858c2e092c2ff8209001e088a412c6610bc507ae0f58824909f04944274e8383ea0a542ed80249d0317fc02282089cff018409948bf86ce185c11048bd917e22f43a74e77833e1f52133c5ff04ce0104104425b84b639da73ec26d0d5e0cd253bc47314ed2e8e5c88b95045a2e8a73dc617044939b67368a24960b0f2c5824db591821eb46da81e89cf31afc09f833e9cef185c0308224943316ac4fc8e7707a60f2450c4e778b5628941e38b1c9cd31864110421f80ca087a4fcce6913f127f6328866a93f316ac4fe8a9b078227e24fec5ab07660ed44fe4e75892235ca739c061043d39c6029807a9cdf17dc54fc6bf0d9928561e083bb076a285254cc3d1078a28624fdc5ab153227ec1e58a9e9cdb0f0c58e4e6b858a028c1444e698b560efc1de83b1143d399e02b8216859f016c1678e668d831b042c44a4587822912733c60f042939964148e0b8aa6382a526c46d1499398e10a8e618c5a397e41087a49cbb18645f04e5b8aee1c3a179c2f30525396603d8e578fde1d6a72ac4110976125a3b0c5690ec1106634184190951394e22185fd0086102a728c1e110d921de2aa8876864314ac29985af06420702727c15d0ad6148c1b78601106206e451980c50812023454681929c9b010c2fe84430811392e16d82929a3b05742914c3999a2339c1188d1c80771bdc6704033806e00ec0198c389b7b154c6de4e498ee220d270fc5531c3d391e26c85b09c8b196c0fe4e4185b63902721ca9504f62ada720c65b052138fe1508cba9c7b097c6dc4e3b893238e62bc85ae9c6f03cc07780249c5f210c3164659809214a22bfc049009a148a0bcc4ed0d7503963c5864f0f12169406a84110ee615fc24b40df9c5e037c71781d1039e05e432c40e181c203940124833814a03ea09cc1370272031c4194e3590421e6a719c53f0a96114a3b2c7e70ec938c61908c129033031c40c485b834e216a717c17717b538b63ac884293ff059c0b289fe90e305e44384e2b81ce073a714c4f30b6d21de2ce83f510ed219600788649c4f0124712c6031ba91116008801f02c110de22284370a9d185630a86130a9d146e2cc851a8a330fd428c4e2389ca16da710c4f10b6d0246048839102ea364270fc3211c1538762b9863b0899386e00880949c3301bc08a4e1781ea12c2176c65b05da0a4a70ac4db0d6d384e3438e1189b612b2427c061109d383e03981149c1b20d43b881149c1716642d74e09878e070a703c0451ba9207640e81ff07ed36ce06a8db309313816320870e9c0703540df4daf833e36ba700c0d5183d21de28b887708f536362ce8d8d10ee145a6fbc3f3091136ee6dd81be9beb03fc0e14de98c021012404c1750331151e20a84a8835b077c0468190810b056c2bb8de9072e378c36c854d0a86151c37781990456202404282b3034606b26f9c047080d37ae2bb83971bc606562a681949bd315dc1cb87949bcb03540e14495882212526f1c5770c7a0e5c3874de181da03c40124ddd8df6349a6bec4db1af9376e19085ae9ba30e5c04581909b8f05c417e8301056537163028df89b8313242d74dbf8ce21ac26dec51b0c6620ac2d74dbb8a66125a60ac3c3033e3052546c173151936ce2c281be823f05c408f4db18c7a04d26d7c3cb0fa936b60238408951702d45454da787c6076a6d2c0f317b9368e05280ca9adf) (ReplayFast.packedGroup 6 0x12763dc80ff1b7510b626b884488273b244e843c7899a3c1a1bac54b039507160e281c30a6614d42c28587093a19b4393434983b22f6a17cc0290bce11cc10ec42707ed079e4348349003217541134111833e0ecc0e140d1843a03440808f0303ce04441ba819f1e62297c61484131c1613442658b4b1b063c2438b83cb019a19c40e1878b0b7a1e0443f83c70e4e2a7437086eb085a05d417c4413968e1cbc5a142f9872a0be21fec013069908760f3821d105203fc1fe8c150aee20d43b8882d0fee20ac31980d102023cc452f8c29085a05d437883950fea1c2c31086cb0a56132c209452b8de2360c40982f90c8218dc2878be10f7d104e22e852b0e5e0c645a384130cbe052c1f9819700d6361c08b452b833e2d2c5a18b2d0796154c2cc84130642052c788842e885b2c343978b0a87fb03441bacb1d0e5e30a458c42f99b063c2417c82fb06e908760688f03022330a45a440d1917a079c06884c1099a1344088873309822bba0e0c63b0fe9044658a8b29167a18ec3fa8b41161230542de887f07861c5c37587270ce215ea068c1e7117a03440888e0b03821ccc7988b6883833cc459d411183ce034408888bd105220b407f87f7043a067c60a81c10a5a14cc1fe873316221cec3fa8b6d0c4218f431d8a571e162d4a1fec0ff182a2d04584872f0fea2cf4310863d0c7629247858b28843b034458a87331641044608883cb07662d02088cb1507822c82068c1e7117a040406a8f310222382c1fe821d0ab6034421686710a5615ec5ba87330e762dca2bdc4ed0c761ac2295cb550e662caa1fecb230e662c5a088c82901fe21740888eeb07662b32088c82910ba141c45e81e70a561bc41ca83fd02220af42bd83c10e762c922bdcb1d0ce62c621feca9b0e462c72088c82903ce21741fe88bd0a560e5437883ad02ea0dd410d8110843b0f2c1d983c3168e0874586455b838a070c296857a8a0f1ee407f8db2822320a442e87b901aa10442ad8e5508b220d43b881110a46100e18d8e0e822320d43b8882d0fee044452143fd9dea2c4a10ec3950de20eb40ba837506e215dc2848d1d1c7a0ff40ae84030dae0d340cb8019012e086c10e85071d4d14ae50a83d1163910b63c58e3b0c9e14ac24d411180e6044421680b51bed22f60f38f03163627e426088bc93f33c0c59f873316dd22f678189f9117a20a470580d116b61ccc7974b1b964e1ccc58d48bd81aa067c77588bd038527e607f8eeb10ba22f61d98b4c8e8b28543a2451b8aa6146a32fc5531e2d14662aa8518850f046414340878aea021a283c9f90a0d11ee32f847a810b02146f5408b811622f2072c4bd01c935d62aa8d7481c712d407141e7837616b408081e69bcb0f2c0cf80d5098237941908e3881a3156c0684f2b8a621c9a068c4cd01aa3cb2067c0cf01a1152629d854896eb3cac39784d116822dd45a34f2b967a2d0c732c4c116eb3cac7324b5b96ea0ff45ad4f3182ba1492797cb4507fa2cba796c4111c713cae260885c9e5321743ec4a4f8c7a1c3a4a3c94700e2293a200ce2508023752793c50f0a1a0d2a5a4cb4d0e5e2d22792c77f03093c8e6c182e71e110e06037838103093c8600e802107de03dc2554f1f8c7204d242ec7b901fe03540e281c30a66217278ec16503893b6e76d89a49dc70e244da40d381a63b8a25fcae7097e2bca78dc3150225132e265896f09a22cb2265c4cd099625c278cc7790fd53c5e2cc85169e2b117426d84869e270c5418d8a309e2301ac0cb444d8c7e1132708c45d1c211dee2d4877a9e1f11740d64e1388ba384a786c7e7107d36ce06a8db30a66126a704c19f1c113c2e039842e9e13117426b85469e0f01c408a4b5980e22d62614c45d09b630a271cc78b01fe193c4148e39092d0f1e1e38f069b83166c6e0457b8af616ba6ddc0d51b753c1e185827b05a53c164148c129c771e2c07f864f105238ea704c0d31c113c0e39c8f018e562b3277fc9a5071628d277ec02d0be6080277dc2ab1a292916302840a8a470ecc522436f8a4621ac1b74ea79d4e153a77cc0491b710e1e1c3838913113bde0b683b9038928561e08a149deb0ecc1e08b1e9de703ac34385d89de3104425a842c8f1f05b41e6878e837f05946bc81be9ddf00b41004eed890237ca75acd9d0229206e40d81c29293133408b4401880214a226ec45d09ba121a18ec7b71d6a0c744a44eeb833e379224ac4b509290ff61fe8d1c9beb394c2454b059bea1f624d1c4fb0d750dfe1bf838913450f461e88b049dd3116c7704ee78aae167428b4d8181aa116c6c04ee589ca21426c0c1c51b023b82233c65f08cd3b8e186811281a3034434c4ee18972125a700c4c708b6380276fc56506dd3b7626381169db70e0c5524ed98ed6045254dc3c1077a2a6a40dcd9d022514be2d2845b01aa12e475981bf0a5e206c3c34bd997b20a3a76bc45b01011b7636e836e9dab03041124ed38ba2175c3214e978bae0fbc2ed83f11d2d3b46052805d01ed24ee4c68073127521660268dc48b131dcc2c447bb8f7604520a1c143069920ee21f883b081115e63318319017631ca23dc0b1052511e623c857908f510f621e88589d9f18146b64ecd8a7a14fc1b84ecb80ba024a764c9dd07ea272a763cd27197605fc5fa4ec58c02011c6fc4ec382ca380a760c0a901953afe30182089d73)) (q (ReplayFast.packedGroup 6 0x2f5c0a8461385aa185c1118017051d13566968c931a760b443918a96859b124426a4067800e002c4208617027e07bc0338bad19c2325c5d78289036200dc2f98d3707d2082469e846d059a2fdc029842507ee1f9434c809d0146342416a828e859b185c12d806106ce088c15682d50599082635784370c95019e003800b1082185c09f86130442088c45f835106d6005c54587bd0f220a3c35f813f04122c546438cd5058a019a104cccd17322e5c01b81b1041233fa309c6bf0016210409f82ad05ba0b540338151172e2e6430b8289036233fc01b85150bde16ce35f813f1bf90a2629f836b0cb508262f785151bf9054658a865305421e446e582710512028c6484067990e335466686530b65002e30b86f50e061c1432a82ad05ba0b54166820906a2002c73d806702a10b366708d311a122c541668270841304fc35f867d1515054609f81510cd21afc33e8613074a0824666467d8bde19f2334cbad175e153a32ac7050e06185c110822306d601a432a854f0b17162c38f46558b1e1c7a0a8cba7174a153a003c151000d174e24885d28c270d0419d86bf06a22eb45d7865a82a3210430b813f0bca17f42fd8d351a8a337464a86bf02a20ab416e82d505c234bc6828d430caa16ce05183a5051637ec1a041518a2a00e409f822104460d440308a8b17ea1f143de81ff0e9a1e441fc815100ea295a003c8410c2e04fc64a80070c8a192435586af10da1e146a18d39092216cc45f8d2f05a2174e3918aa28b670b746978723097f2dbc5a0873916d5001e4208c9517562ea430b87030e0a351432d835106d60d9c54580071a5e375c15682d505c21ebc6828d430caa028c1d2828a873f1cec57e42099a122e645cb8e6f0cb6217c1a887bd151507d625f8af083d333c412c810d1b9a332c01b8209013e33cc32885f303d21e6c6f386910cd20aac1508c3f03ea338a0f4cdcd199600dc104809f162a07a467182ab187e07d667981fd03ea17342e987c319d6184c32242098be604fc37a870319ea1afc366885f1bde0f843de879711022a2c1a08b1503d2338c1558e41187e33cc0fa869119d61c8c1d7873c813f184404f410d806a09646578ce5073e043430b85ff044a003c104410d8bfe185c3688649173a2e6c1b581b1086e043422585b2821b2fa46888d0f04120114621813b021a11bc24589608da3185c5ce8b9b0dea1c0c3828d170cb60d441b08d0b1b6e04fc35f8d0f151617d428a88c2873f339430b8b9d173632bc01a8259199e0e7c37a87030e0a345c2fb865b06a20d84685813f0d7e2a2c33ec7c705721b3232dc00b044a019c2a7461390da1716391842196062b3439c8afc873f32bc667803719ca185c5ce8b9b006a09641cf835106d60d840d88d0b1a1e04fc2fc84211a2e17ec3248645083a10dc3468d111a2a11b41fb87e503fe1ef4426833f0b8a199a210c5f9027e145435f8a8b0f8e0ae4368439f995e00dc30b8b9d173608941cf801900ce05f404381b10c92343c2e785e50bf60d2c68b88671a1500d612c853d0a9a1c0401a836d1612064c1cf40358e02153429e8259006a064c1d142db884a11b4124c3f703fe213433340bf82560cd204fccf10d56192c322841d0bca17fc2fe85fb199633b467a851507f207fc3cc81e9162a0aac6718c3f0152196a01ac2590c261c046728cf1195628546768039006a0cb41378ceb013e0b9c35582db1912192c3228ce3089217fc2fd865319de332c67a846d05420fec6f68e6a813f096467287010c2628546768039006a0cd412c86130e0233946788cf30ca209bc67582ad142a33b401c80350be201ac37083790c421a343578cef04ce11b43918ccb013e27f451888471096092440f87e90f4e19f41fb83fb10de12f421086ff12a9027e67982ab054230fc671803d1d820b647088c8909222bba01ac7010c2628546768cf102020474092812d191230fc677809f08de02fc34686ab006a099c1558cca817f17c43258645083a17fc1fb8ccb0fde0aac3b180be84b309ac12c8ce4942b110c50a4b15854207a2588c0170022025a585c0170022024a137c3690e0209bc1cd49fd8d2627f2584c36d04b52a76765805d180e03e254dc18f089602620a8c13f02a12a2e35f833e94af17dc01b82009183028c46080dd0ece1ec2524c5ed040121161aa8844948708b41004a158bfa19220f2c1e50ebd186e2b0861a8fff166c2648c1288ef1ffc3198476834f069c0e549f983ae2f72190c17b01ea074e0d081d281b303641de81c306423ac2433c13f0a2a1afc0a888670da1274609f814e80b3016403e43478c0236b20a2c869068e05140c948bd9c92044a422cddf0f7a399c2e0833e8f7f17ac21380011cae0fda3c0caa9152a14661078a3c815b02b4147447787ea146454584768daf06842d5828f09a20bf42a28bd88cdf078c43a466d8bce1834214869f0c5919ae2f581eb07ee1f9c3cf465f8bf219763c982008c6f0f5c5ed45878b563a622adc6ef0dda178c1158f1e856f15dc38540c38bfe082201ac5f108e600d415b86510cd6030c42642b78be211cc15b866f0ec50ade6ae8c9d006a11cc04f80be8067016c15b8214806300cc0188c3500723172018c031006a330a296c1a1039d14ae28a8adc89af3384654851519ad0dfe1bf8aac86bb1bac1ae44d18cba0a42265c6850d65) (q (ReplayFast.packedGroup 6 0x2b3417dc11f01da055c0ad81d502e22f74603873311a6235455f8de10e561cbc5658ac902bb18ec3fa83d6823f149c0ae8aef0a4e047c0aec0ed02ae056c0ea817117ba057439982fb11a623546f08a9285f7057439982fb0e2e2ac20aec15d097603b425281d502e22f7406688e111be2a644b68acd08421cec5808e0b010a20d4520877108050bee0ae84bb082203b40a581d502e22f740668c07075a1ccc395867509362014327863310f6146c39386cb0dc21bac56582b7072a2a920aec0ed02ba2bdc3998ac481db129407682fb158e2b2c395869285f703b4252870705f61ce40768b028d2703b4252842085f7129457e40ed894a03b457e80ed03aa05c42bb819300d60c8c1cb83790a4e2f740668c07075a0bec073896d15de2b3452084c1063604543b787df07cd0bee0b881d50aee064c2938bdd03420bec3f686fe85f7017441981b881db07545fe8c0701da0f5a08fc733158503b60ea817117ba039c60382fb023e0c8c1cb857703262ff40d0869311a623543978ac901da15ec36846938e66047e0b881d506460e5c2bb819317fa12945ee8c070342237446c8ac7023e1cc41eb80ed15f206e417d857b050d047e252852715d2236446e817103aa0c8c1cb857703262ff45ee81a114661fb4073811f1b7a2b7c5698c1d043e1e0457883f5096a356a293c52703aa05c45ee80f507ae301a293c693094a1c14293873311b1149e382869303aa05c45ee80ef0a4e1294399870711ba0acc5fe47078e661cb457d470583aa1a4c0b88bdd01de149c25288d511a62b1c1598bfd0e031cac565469391c2237c0ea817117ba03bc29382b30d251bfe0ea817117ba06842bb832303260e5c368c28703711a4e0ea817117ba03d425281d5180e0f5c5fe84208cd31b6c38f465b8cea1c9a325c3110fc5034e3258d9d01a5195670484c91bb5192e1de8eb68c8b0f9c101809a87cb01c430d83e5022918e6038894885a305941c282d08c2717f438345f98ae6204a063c577018a031c2e980830e9e0acc0b783228ba72a340cc45c7879219d438b87268b8b15cc22a421d8bd608722d2c1d517b9163e10a8e5f0c55162e1e081651b0115c62628e0a8a4f05cc6d244d5940a0fd450544bf8c9609ac1368190892b056c06381b8863b0c544454313863a297c1898a4b06322512189c311062625c2219c7ef0eb601e21f0c173106d0e7e1518d46867f10e4031841a864317dc77742ed80e235da16ac2bd012d0b4603785591af239da166c2611b990a2626383f51ae90a0e33f854684e300ac2f484270a2a0fe412ccf0d0c5d03c612e820681db05c40ea8bdd034203b407882b30372032c01e8193032215dc1cd422189ca300a0f7c56f03d3076415841b182f60d220a2c3d5064104b60b3838303050436208856102ca16943bf875101fe1ee43ea84950b021c843f8409f87d22072048c50b0a1a16342c7882480cf17d41104035806a251c03a806f12e500d649d89c6802717f4205400b88da10941fb400784b200d40868dcd000e002c0338013013e0e6c04f81ef1082185c1b0836b174233446468209036200dc2f98d1b1a3211b40488223002e01845f5842502120fdc0ff87e90f32203c58a815119f20bb4690409185aa0b84048409f83de210430b87030e0a195416a82e10b16196c1b08cd1191a024667c8d21054236d2009c0670016339c048870303ee004c1cc812d06be18d4355863919d633cc391809e825b1c0c67a870517262e541cc836303d2185432385fd19da149c28a8ac515e61cc46cc839e802702443818705072a09c41418869028a00640098449025a025a141ccef0b721a8c5648af904ef1ccc58042718c6a1aac31c8cf303ee027c3918ceb07ae0b8c1ec886902e2069a04fc8e110c502466e68ccb006e027c67980910d5e0e8c1cd835f19d61c8c21085710b710246325839b0746024419a4067801637340338cf0844314540fd81f59be21b4a0f4c70319ea1c145c98b9506c6204c21b843319de16e467685270a2a07d2033c06703de2eac0f441ef973e0d8479341e98e0a185c32d83611a3d019e420861719ba347c5d48bab192a00dc1b0828904b6088473d820903622fd415682d505c200640288d391a6a34146a18277084a04242fc80a30922351406e876503f5002e6e68ca9196232ac1b0800b1975001e12c8035021a37340038ca9195632ec4208c8517022e0c30b82890be6019c111806100d22f7c2a7802d0e0a08240d88cb7196a1094084846d07ee1fa44078151197a1aac32285cd0d11054634982cc80cf002c1b38cb30be62e045c1861705120ab416a82e1195a32f415082710f5a1ecc1f08de700ce1bd43818a9f197d019e5c08b83041206c465b8cb508da27f2005c841190a2e045c186170512096c1108e7b0cb62f7c15682d505c201443828cad197a08241508cb702121244460400784b200d40868dcd03d2185c003800b00ce17ec32481511cf6021c1d041518016185c2fd86450c9221b435588410f0a1abc1a883670c2607bc1568151190e335466f8cd90e46124425f415182a233f42e28d0683df088c02880610cd200ac26a85d30cfa07bc6458cfd05a2341a0f7c13f03de2c543c887bd06760cfc14185c70d3119f66438cd5058a33322e9c67d02a2321c66a85d319bd19f66458cfd0ba6341a334cbe317ce) (ReplayFast.packedGroup 6 0x16e60fc80a1047a3bf43cc87590f2e1de40a5806b032205fc01b85b90e7a0a841558c41054e33dc01b817f047a3bf43cb87790f321d943aa86a7008e26243ac8def0296107436984811a0210a468182570026338c76f8057135e133403b46d385420aac62080470be637cc20485110bfa1b4c37d87808eab14540aa45b9814205fc11e814b00d606444c48efd0f321d640ff87970ef200dc15082ab18820a9c67b8b990be61d043aa8d030bf6095c671805700fa01dc2dc82f90016340435789b10cc626a423e871d0ec706bc2cb45b9883a0d1c023840b090214742dc8d01099a26ba3aac0370e7a107421384290d4e340424083468e7b01f4004814e85f31a9c66b40a199a60a8467d40279bb2389c3018e251c0e08a4013804d00821d54395873d059a092c12e82f91a0a32ec69a87631a7e3b1c67881ed01420fa4306805700fa1d4c6ef86991cce04fc1a88dc91a3d0be61518cad19fe340c67d8ce3084e0be40bf80570f571fbc3ad807c8eab08a46198721189e31245e382cd049609742f88c4d187e3114213860d00ae05fc03e87550eb61d7e3f3882107ee198c316452b86821eac36d8ec4817b1d9429586f701791d065cb82a117511a9e69a82a119fd17de71f8cac817b2b8c4b587650a561ebc1a08107036e1a9c05e8afb10da21d43af8df315ae35c457a832198120fd45f740bd860a166c26480bd022e1dbc41785bf1c162b5c3a08af4817b1a342fb824106421e5c3cd8def104202f42e086cc8d4f2b8c4b58aff0d4e1a7469c8cbb006e1ecc2808afb083a1d042cd806710022bd23d9c8751b2a2bd46f985151a691ebe1a087aa8a570d0429587ab98820a84627452b8a561e0668182a11a7d14ae0db8765020e1e9c2948781054232b467f852b0a2a198c2368af30d5e34023d3c5fd0ef91e0665d85f7060a14a469a82810a2a2fd43c0826b000e08bc51d47819d8e06444d6477d808e10243a08df88ecb34241508d448cbf197c41f46cf84d206341d14567836e32b21a0c3410d9e0a7c2b343418682041c34d873d97ea0a8c5f346cf999a0a8c66e456b99aa0b8c6434341868215ac15186bf853e33722f5c5e90dee18a22b5c341199a159e1558d048a3f10a468043418ace0d0428f8859020e16cc15186f510b200a40358d350ad6180c07882cd1bb23b1c69f87630452092c2f58cf10c1a015c311c62f1c5a01f22b5c2a31976216469a856b1a89159e28f8859020e159c2d9ce271ada17942d945678c46147c1a086f5020e216467f8d050ace17c41668dd90452092c12c46238a3e216467f810701e2179430185b31a0a342465684730a5515ae28a896501762b722b3c06b032234146568d0919f633fc0bf84730a2a27321a0c1070a3e159c03582cd0ad6179430285b3068209741d187c90aea188c1518cad1a12340c67f851508e6109c5a746239a8a34d43b18cbb0a2a2d3c05d89648b670b3401480490b6636e4114824b04b20a8c69f8d350ec633c430680570c5e20fc42187e70eb20fdc05d807a84b334146818cff19c60be4213860d04b10d060358191068115ae166806b1ada03c46ea8191009a0d061a082a3195a34246818cfb02fe1bec4d9434183220d046a28ec71a6a32ec28a89da8acf01ac71386031c4a03c4166804d0322188c2b382a31d8e26ca2b3c06b032234146568cfb19fe05fc23989a88a3f01ac083851f0c0615ac2b380f1059a188e31182a31a061bf467d46239a7e1bf4693456b8c0615a42bf8dd48acf180c71381071c4a03c4103857f032236ac125853d0a7e0dcc5568cfb0546349a28fc623020e15ac39e86cf1d721afc16685670a3e25d43b182a308e633fa3b1cd3f084e34d239ec9790d9f15a435f456b817615ac35fceb91d9e0d4a2b5c5670ad615a44e7807116a1188e0838eb90b6716cc0248d6d0bfe36e412e83408b6701241518d091ada17fc6dc8d0304ba1bec67d43419a8a377469f42b9857234a437e8d4085731be437b8d248503145401c803d0196005c1408a5704522c44585841d02fa07ec78c81548503145401c87970f321de40ff815503f605f420e8094820f1cac390873d0b662eac5d48d0503da0a6466e81b7008a32ec6bf80cb1c4a007c0528d451d721d3464a8dc51a3e34d409f86bf07d217d428a803912ca054c08387750efa2fd43de87ef0572099c1a081fb0d9e34fc14086230b9116ce153829d199a2e645cb8045036e032c6bf801f1c4a34242f7874d0b6633e23a6c6c7069916ce6568eb91a1216cc6e28cfe8e7b1cac3908cf71a2a0a846678045036e032c657801f0e7a19943a645b38a2a00e42d9474d808a381c71285cf0c0a345c6878515007216cc1a68d0a8e7b06dc65780451c0e38942e786051a2e0d346878d0b0a2a00e435f88268e571cac15482a319ed1cae682829b1a291c866218c4f053a3102382c31507cd1b4618088188d271eac1f346599d56101a293c5730de20e4c702451b8e622bf225dc2bd15a50e363fa89ae85f735ec04a803d03710b560268658823f1bc42bb87f5071a1c2a076c4a5023e03b4563415d882212f424d40ed81da129408f88dd11b22a640ea817117ba055c0ad8de1180e2bf4383873115f202141eb819b072a1bc402e82d4823f0bec08f80ed02ae056c25281d502e22f7460388e109761cec46f8ad908422c046f0815c8977))))) (q (q (q (ReplayFast.packedGroup 6 0x9740228bed1c4a06dc5fb8bdf00cf1bec033407b8be20fa402b822f107a20fc4218ddf0b921a643f387591cce1414005821d07f201f403d816706721ba4331846b0ab20534089876b0ede1ee40a084990afa0fac29b422f80ae17c41f4862f0c5a19b4331821d013e1f943f786e31bbe1a643ad8e6700fa01ec0b383390706044c1ad840d0ed903063068427005e17c433581eb0cc63982033c03900cd00de37d85f1005e091c01b83f70cc61b344308630806f08ec3f5402d845e33ec0608cff005a004c66680270462098c12e8be70e5600dc2b38720846334242f8841d1b720814103800f0092010462085cb0bfe32b45f384731a0614540fd87e50f7a3424118823719c608941a883611cf233e2118ca3706ca28ea117c0c1005a004c6668379045e36e41038049008217fc6568be71b22340c123817f131108be11480c119fe17c40098ccd045e009c166869b049634246818be719c61bec306825904e2159c620422f802633340608cff0be200b420e82290e5633dc39080451c4a342470385ff1a061a8437d8631107e1f9c2b381fb807207ea060c01310923332019c13f108900b60098ccd005a212467f402d8026333401980c1046209741308d0317ce109c1f9822f0b6600b2118c0c10026333411882cd1a0508c60098ccd1df200cc5f38013199a36dc67f8427195a36e46ec8d090a2a0b54568422f995a2f9c67d819102fe269a060c013199a1cac39080451b721cac39081b7002633343958721008a00cc5f38cad006e33fc6e98401148900de0158229002633343958721008a33dc7128d090bde00dc3f581ff0fde1de4421875b018233ec0bf873d084e340c08cc5ff1c0d0306114824d04ca338c681860d084e1a8431640378056004c666872b0e4201147128d090bde07ec21387491a0500ce0098ccd0082099c68185e7006e1cac67b87210d42389468480bd0452093c1318ce319f6183437d862b107a20fc6ef87e70066322c08c805d020e025471e81b708d2291465683fb19fd02f60208db8806f004c34d8ccc80271d0415385f305420aac5cc8cf71882004c5f3803d024a02f41348335065a0ab40c580c1012e0264143805100c601840c6818f0a9e338c2fb803703e61e04118860d042a19743cf41f38d5608fa060c03d19ee0494134818b065a0ab419a868d17321d0420e80c1019606bc0db8f2303e608046718c8b045e340c54d826e8317017c0c5809284030b8c54e41f384d200f40f98061109e062c0c78ed506c20db40a48ead0049030620e8cf704d2049419682ad066a1a345cc8741002e02ac0528b0b1ade322c0c5818d031e09bc3c0822f19c63b54060836d0a9e0cfc100426f8d5610ec003854f041a08fe137830284030ab434686210402338c117c2310c1a016c731420185c21ac20fcc03d01322c2c20e844301960be40aac46907ed02f60fc80a1054e0a8467b82ab1882004c5f385f30e8205542fb8037045e02f41a382f91a02049401e8b990be61c740538d7f0d46120c0d783f108be0d8c1008a43047e338c68181f304b6018442786170bf600940a483450bc50d8e23687990f3607fc6f383f70cce108c3288d031a0e09b43558334868f049401e8b990e3a35fc23f8762817b0a841558c4103f202842f982a719ee004c5f38155045e17dc3b281250b6e1c7c37c8591017a120c11e8281826a2bec56582418e662c0a11ece5304da110c71e8098817b1d9405e8281026a3934353422f8bee04941178765006e00f43a081f9047a032c14080170d4e10fc32c8094847b06bc5cc8469090211f417c85970a2a0fec3f5874b0ef233e40a986c7027a0d32117c125007a2e643a081af045e032c23e83a0845f2e6438e80a682ab0a84155802d836e3102009c2a10556310400985b90acd004e15382a119ee07e400982f9005a0aac62085f302aa09ac1208335045e04ac2128d00845f00b42f98335065e040408d812b047a322c680822f001611b467187e905c2203c0a88d0684831a3435586af1a0e340432882da847b040408d812b191634040298e59001505563c0869d0f02055400982a1055631041538cf70be607e417c8427048200b403581b7047a094c671860d0cbe18b211ec3a30f9215d45238a530e5a29420aac1f900260be421382410dea1a74318883f0f263bf2009c2a1055631041538cf7173217cc3a08155002605f40d781b70bee05fc67d823d1a1218041af87810d3a0d8c1a3847f07431c742cb43478dea1e040168347083a18c429588430202046c3ac807b00a6322a1b1c39d07460d441298ce30c1a015c60d87a5104219b43168d01083a12046d6435f84d61c0c1d1423d854e0a8467b82ab1882055400981b70bee05fc67d81af02fa0e8467c835f04d608f434e878086bf28d41cc836306be073467e852313c908f615382a1055631040aa81b70bee295c3cd88210f22377c009817f19f633dc2f9826b04a61e04671860d00ae306c315835104790e8615382a1055631040aa81b70bee295c3cb8def0f221ef409f8a8b06a239bc11ec2a705420aac6208155036e17dc67b801302fe33ec0be86f5074209ac37b878082ab06dc0aa401385420aac620856705420aac62085f3008e00b4009820082ab090411e822f1a06001c67d40138f2e1e643bc87590e7a10740aa85110026101c3c084810a3d) (ReplayFast.packedGroup 6 0x321c2248cd904da00f4092868d0d56337c24882c9036e32a40ca80650072332c0fc860f0fca207c33d400d84da00f40928b91171a0fa40f68099012e0a1c00c805100c205cc64381b719960c8c05182c11952065425f803904121a343558cd919be1244307867b10aa36840068da9043204fc35e835106963342013c067171a2e446678c3d17c6336c134803d024a062c54d8335065a01640138099012e01840f983e0804f18ec367826e800300b4151829d0026000420e8427084600dc01380098012019e03382051b7201045e3406784ba098c5f44009971a2e446678c3d17c633640048269007a0cd41968099012e0a1c0c586ad031e01842d2830300ce0f8201bc037018306dc61e4037806e06dc62140378d3606dc5e340278002109c016829d0026009c6548bdf0d3632ba013c013005a0a8c0138c3d0002109c5f1803d08460a746678009014233645c88b8d07e600dc04fc71d1afe11f43b140378c42338426b809e804f000421184270be20fcc01682a3053a009c01b85150182310c5f48d111a1a049c37d810708d207d41fd40c1806e188434d8bed013f1bec294813515e901ee4d983df135900de68b869b17ed0026092812b17e1000601682a3053a004c0008009199e0814621400980020024102803680cb0494030884f044a025c0ba873e806f00b40008009006e0ab42f882a30ca6009c6dc869b18a601245e38c3303f61f946ef881f03d630fc16e82e1188e051c6284037854600dc1028db90d36081c0078bc70b96088c61f8237018100de1f98037040a122c19684f5065d00de13e82a30ca60a740f68205006e0cb41978065187e183416082c3185a04745e3802f046e01ea032c037188e019461682c918a218643568e7f0445019631083f3043e04740918367178e114462580f9188900de15f82c7058a30fc6288e5d18590026000862107e600b41518013187a00dc6658055190e027c0048065059219f466f8e69065a0d9c092812b01422f8c66c845101f3091c5264065801218841f9832d024a04ac66c845108da2a82004c00900aa321c05185f10ca60ab416e82e119aa337c34780f908da11c42358cd900ca04ac0db8ca919be182466a800917162e3c1f983e903da0fe40fd84d7029a055441e881f0b92050438a867882ab2f8c66f860919aa18a431686f5048e334c1d1839b0f920d842ba8cd10e460e9458f414d97222e3401e871d1afd05060f68dcb103e17241458679074a0e9c39286c081f317c407c83f6813f004c01682a3187a00dc66585f108d2027c15682dd05c2335466f80f900120fda07cc65300cb01943f2409f88d200b40098001054630f42f88653019206dc1988ca90d1a00e41244065903e051a02ac11b05be0cb201bc02d0546194c14e81ed0026183401b805517c608dc10980c11b3e09f416182bf00f5015601b860d002600b41518c3d00021884092805519a604941968059190e0ab419a803d031608345c88b8d0be2194c0db8bdd19520194234846d0196336458886ad088e10e4181854f00cf0da41ec406580b6028c10683e903da027c1fb86bd0fca377c34c8d9f043204f409f8c3906a20d2a02cc03d024a029414382e704023c240654055854630f401e860d0c420fcc1bc82350426367c64380a5050e017476580cb0aea06dc13c842d01f100de009802d054630f4004c039049d000601682a300260004017803904b20024151829d04be0502004c2a3053a019c5f44001805a0a8c14e8013000217043068009000218342e0802d0546004c10a8037002600b414e86530546000402a860d042a014c30482290be230f46658cdf04a60b84050805900163364356812b066501663f7875b00fa05fc12740558c1218342f88055042a016461e8c871996337c08d806505be20cc2518cd90d3e0b6a02cc60d0b8200de12e824b19d230fc0228e25006e33d202ac60d0b8200266678c4300ce33940228141049a389468680371a2d0006114802d05460a74009814d001200046678c4300ce33940228141049a38946868d170df609c40db8cae8003053400482290be200b415180010496087461f8c890c5e0114052811b107e032c3f381548003004c0a68009042a08a42f8802d0546194c14e81ed187a321c665811b00ca094c16f80a1106600041fb81ff10861bf43174001891a30f46438b8b171e17c41f4846d0cc606dc66c862d1952128c41e883f108605fc66f881f0b921f9c3ac800100b219dc1fc807d02261b9c28980550d4a1daa0a6c229042617c41f4802d054607b400980a31b3e08c441e883f10861f9c3ac83f907ee11a411d821500a601f434c814d047e092c12ccc3d049f06dc654423f987e06dc655423b845200b414e8013199e3394083824f020239c45f44231845217c4117c69d0c59087612e824b19d230fc37d80451c4a33d210ac21517ca092c5f1421584aa097c66542138be21e7c3af87a4801308a411780c10be200b4151829d00260504033825f04d2087461e80a108d20fdc0db87e50fd607fc6548ddf0ef2210c10a82130c5e00241c1814e80cf333c621804104c6389468681b71a2e019c657422f845217c401682a30ca60a740f6801304fa0b0416182bf00f6050434e862d107e1f9c1fb846908da08740838c43024e344210ec25f187a321c01e81251b4505065f18be9178e)) (q (ReplayFast.packedGroup 6 0x61c006899514f229ec0b2885d0ab23c92006c00d132e035442e876b080500360b2800d01aa2992029ca7d13e626644a981650c361dfc07f809b14e100f60288019000e0de45408d9910e60764252895713ee26740b2803d0c35014600380190006297c0288a751462366460186950966137c27c89570f6e07840ec899d13ee2a1c04d806f1d69014600c800314621cc40288d9918061a5425984df09f227cc0f08a850f6e254c1e0899901aa21740378ed880a307bc00c403d8efe03fc04d8a74807715740b38380806f13842a3402d8baa1922013c59d0511006600183a30032297a00fcb0507cd006625287a0802701bc0cf81be8007000c00380130726297c3e78019003e1cb40d889f6803f06c44fa401980260e4c1c8800706f21a545378a5f0e5a266c53f81650c0e255430d877f01fe36bc5394013800e12941ce80070ade07a44f4839d14be001c0098a6f0ade0d3c52d8c030e621bac0b6899114d6252c52e8a670d2a13946d7855914c2039453240138ade309c158400d80e21eec30d400b87ce0bac70540098b3616ba001c0030726001c6cc81d907b1001e5348a5f0e6629ba001ca5f14de1cb45364001802600b41518007187a000466b80470006028414e8ccf17222e340d781b7001633640958481013e006421e80cb0b22002466d8135014a1a7457f8acb1606009c34a870680170a8c61e81b719520a7466784b3001a002c5f1400d835e2e445c681250032002438e823d0b6e0a02005c17f032216dc4d789a50e6626d2004c71d0df23382003c003000200b4151829d1092343c6248d23008a389469b81b7196a3a0469986fb0d362fbc0c8817f026a26ca001c001005a0a8c14e80130006001c6248d891b6d001e70382050c0a362a001c0070bce194c5c68b91199e30f466b8047001a000c66c8481019606dc00f809d015602940538c870012002c11482531996183416081eb0f4a2084013841d045d009e203886b1dbe0dbc28084ff0a761ab4258400b866a0cb434686ad055a337c304802719aa0b74665805b001608dc20e858f10d600ea004ccd917c610fc0044027828e214c090828b074a1d346684003801a011c5c88b8d00062f8c134818b004e332c030884f012e063c21a854f06da3b52013c269065a01646438335008e062c34f85e70ca6009c423883d006e107458880cb08d2199a01bc05b0c1a028c15683ed006e08643cf87a502421f5c1458e7519be0b9466a85eb074a3384668860103ee1b0c34240378c1a18a437a826906a20e6a013cc8700b6183405182ad1bbe372c40f82190516009c73a8cde804f0b9466a81d113f60f0c1d78a2480071a7c00680470bce194c0018c87014a032c2348027006e332c336883f1046199a01bc25300a9009e114823700aa332a001c06b019a028c0298109000500362f386530202049408d812b17c6321c66c80a300a61a7c001c00319be0b242488d73001a0372001cbe3190e10a40058ccb04a6014c0518b8b171e2e445c6837905c21864734822306a20db41b0836b06ce01a46688cd50cfa153c1d2855105161eb43d887c104161d5c3b380dd01b6123c0de80270b82182c1a186a5000604fc3bf818300f1009e02386290bd61bd467086010a3a0e8c0db80870815002e30682370c5a397c6cf4007804e002c61e8cdb000e335a006c7d70ed1001e667826b00ca33645c88b8d0ca6003419a832d0d1a1aac1568cdf036e001c30781af00321c7467087a70bde11a43338847103e19ec33c84910e4615aa00cc047059635fa006cccf04d6019466c806b0202046c64380a300a6003434686ab19be0b2424880dd0ed21f5c33d860f036e001a006c01904d600340db8703097e11043e4400d8bfa003200cc5fd06be00360db80c90ef9002e01b8d0f1c5e310a000c02d05460a740098001001a0064005803718860464689403784ba0b341028c4c801700bc2f883e90ca6333c61e8cdb04d6019466c846d084a002c3f281ff0fd2372c426880f007a0cd4197810102360ab464380a300be00dc0a8828b02fa04f466f82e519aa0e94668835f069a1b1c38f403d8d1a199a00cc00d00d6000401682a3053a004c00c8ccf187a028466d803d195206440bf80511996095c4208c8700be3364032c6af017d017e029802f0be21094005810908650146654817f054630f414e8ccf005e17c41f983e900ae08cc0288cd9084a1eac0054051995205fc5c88b8d0d5e04ac0288cd100be135c29489ac80bf1b0c1fe809e80a308cc09f81ed00ae0d5419982ad04221e7c6e1874304fe0cea01ec013003200b415180c0806f07b405180530d3100660068001005a0a8c00c8c4d036e01147128d411a4a01ac1f98cb9032205fc28a82b900f5006601682a302320b34390400d800200b4151829d001a00645f48bc71d022fca00cc2670d36344a006c013005a0a741518001004e17c43298ccf187a2f8c66d8125007a09b4006844b0032016476581b704f23b4200cc0130002336c01686530be20a7466782a3187a00342248cd908da1074136803d024a0fa40f68c870146006402f8093031205d40b78ca904b600e466583f700b61f9434c813f10d2334200cc0130002336c016829d199e0a8c61e826d0032049419a40198002004c66d802d0ca617c414e8ccf054630f4006844b171a10ec5c8854f0c2a) (q (ReplayFast.packedGroup 6 0x15b40ca84f7012501e603c808f002601e40068695026a24c20a0c12312621ce4495400d801a04ae0098079025624c439689328257004c03c812b026b1cc449a412b8e6e004a006c01303620744303814100f2003425281e11141003603c812b001a04d41c481db096a05ba0edc885013e22b20b7c1db0822063c39688b6826b104448a888d116a12d40c7400d8ac201e409581d902de07a42db88750a7e12cc5ee80cd001a24544468135124d0036208800d092e116c0ee400d8712201c1f1872d111e003447341e18e5a228a0eec72d122d076e396888e83a301e448580130e5a24320dec3b1160d06c603c808f00261ce409fc72d125d023e74a892c802701e409583ed002a175c2e8801d11fa023c45c81bd1106004c0d888f1012e192425e862700e61ea46128c210ff61d4409f8e8707da13c474588751d5207740a5889507160602049c093089d06c603c813f1d2a1a5447c4013915601e4743807911fa023c45c81bd110604ac06a81b10ac60e2c00941bd814a23e403c88fd11fe1ca430388fa814b01e474a408f814a220c03c808f11f63a4c30388f8811f0294441807907da176c2ef85e10bae174434681bd1d1a023c76988f103c619bc7148e8b1a6506fe7548e271d4506f634680a5110601e447e862511e2023c39a40a5814a04fe47d807911fa1ca447f40a580f223f40958e87032a23c409f84bd014a06c62528894827f297c478810107da0054010801d1156076415881410b6a159447980cb112a025474580bb027d06561f683ef0ada13dc226418f833e0594759418b81ae1262093c0d50e2e130c093407980f223520c3c19f1d85051e2ce814683073a3447d415582ca14ba093c5bd10fe1e2c327867307963cac24d407982560fb40aa8183031601e40ca818711261d84093889b02c60a5c3c381b1031e225a0d8c19f0b42116c04087171145063e0a0818f113d065609581550306062c03c84a5033e16841f687611136228c60a87170f0e1cc444f81511dae225a0c3c4a500f3060c0c5818702aa04ac44e8195125e051c38b845b033e16842ed85df0bc2175c2e8859d01021e1c7468bff1dd624ac4728889072a1bc43fa8e33056e188448386cb00f106560c381830316067c1d9812b1222048c4958e9f111203547488e9b016a12cc40d83151189060e0c38182831f1cc4451418b830e22c40aa84a51121062639988a282ab05540c3c73311c105560aa818383de23720b7c17b004200746e380fb17b9002625b800882ab04ac47087330e2e22a404d819f0f0e1e243c583e30ede237439885a107da15bc601834f09660554445876102de24944848a911dae244a0aac5a107da1a540a8815502de221422d8761010225920b7c16501aa0f920aac5a107da24043b0845b010224120a8c56f0509053627d8e1c813b0e4c04e414787da1d84491413580e20372093c6f1024d04ae47a812b026a246a095c12b113223d41f68015003a2484398872d123a247c30386951b3205043b08887120602540ec890f11d6246403888af076a0b441fa88bb1832029c1ec414189e23a6a09fc07117a104ae09588f5026b1ccc490412b894a246a093c5a70ade3ab2092c6f10b5605ec75641238bbe17842e885db0bae3a32090c33304360cd2086cc5918d20a8463c4109917a16ba083c3b3164901ee0b2807a81f317a421381fa81cb098c75f40199be600640dc40dd88220fd422d8ef10fe6125a06dc63d0d6503061ea81b0814f1bc41c980a6817f1bc431e83930e1d02ae1fa8324814f15bc52740a182e21692001ca6f0142000a052c0710abe05946cb86fd013d02863968a5e800f2f4c60e8c808007000c53681ef000d02760bd86f110ad000e5368a6f013a000c05289f28007027400180070ade0a1434a89eb13da229c4528c030f2a2a2425984fd09ca1b2c4f8893f13de16741fa855508b6104428b8d8d102220543dc87f91dc2040c778409d800e15bc050809d050a298a04eca6f0142029404e8a6f0b46001c2b7800313322a0c0b28a911c8e16c453e8a85096613cc2b0841112a601c406a8d9703b6188438786e101ca1dcc2c08e028143029c0508a5f14de001c398887312a5028605380a11295029e05380ab14de297c3988a6b000e300c2728a64815729bc52f80a314c229bc0038a5f0e621a5453540a794de001c053869514be001c39884a51331029e00380a7094a2652053c0a714de001c60184a5132e297c27287311331029e2638e01101616f43b88a5f01aa29bc003856f00061cc477b8403022228c405386f10e1e18f453840a7800e12944c940a58e62297a051c4110b1502863038006813f035425e841102ca369c30d409d894a001a043c4bd1b2d01fe2bf8e2480f715840388d9680f315541fa84b5082201fa034c2d90159019e0ef859308ca12540dc82b30106174a032cde30c7a0c9c2ad86810d6501865bd837280bf1bbc31a870e80b72fb47398ce880b31754379834d06e101561c2800a80a701c420880d7097a04543e6849a80a30df4025c6930c3500fe1fa80e2807b00fc0b040198096101a001ca5f000e1294001400d82ce186a001c007003236640ec89e90032001c6cc805106f2000c2b7803d0e62300c259887303b2014c1428c2709ca28c41e0800d12ca24dc4a8894f129a15540b28075021a0612006ca311e26) (ReplayFast.packedGroup 6 0xed41e08a1c811b023427d85c48407080c11e423b84762aa2103c20707e2385c00642498c763a22123c3931b61091636588768487135450340d988b612dc06c423d861e08f211fc82b001108f61bd83e684770dec51e42378a322aa211ac64f183d08ce03884bd022908c60b3837d07761e32117c7830ff508962748ebc830f105c34540eb81d62df417f4127824e061a10fc4cf0ac201c406a807b0d2e133c208815d100e202c3fb8771085e1aa408a41fb84f607ea085c10b1a19086e27a821a843b12c4006421b8c3a1aec38f845f03ed07be0f78b32843307642db42178d06187a10ac341022507be5b2821514521cb43998b6303de2d7a094c08d0251085610a8b5f0e662d9210acb650436273410c8b61042e2d8c2b782150562300c34a8b0f03c613945a7837d12ca027c5ae421b842e0b5c5b14065872e019210cc73116c9085e3968b64842b08544b2872d10e62d8a10ac2171452085418a8002842f1cb40f78b62842b08543968b62842b0f0460184b30e622d8434a80a709ca2d3c52a8b5d00e6035442e8ed884030bd45f041cf88421c1c3808ac6821b075c0e7409181223584086829f1aa5073e10a868701d2085c2a5817b0402164c1eb81ce842f03a45ee421581d213a425685d90b260dd2109cd0919c20a6468b420987e20822108c3ef07e212a4006420b8d6e0bcc722813683c316740f0420987de080400642078d0e003434242058b423b5a100c4e90955017e2bb805f0456156c15b40a981523a0a0ffc00103f6345414c8cdc83f70004682412b83f604ac66e82a5189d07ee6678efb188503e60f980f880ff212403f835283e307c46d840f981f207ec155839e83f7315c1508c6683f320ac60941f78c6a08aa0f8c6d50db218f426541998c06381a0b0c6871c2904be03889e6825315d42714119834220c207cc1f31aa2357c14f8c7281e303c407c8d4b0546316a07cc2ab054231aa078cc7d1aaa0a7c6b14091821a0a8c1558d4880fb0e6415e407792ee2d4c06a8a2680af1b5436440418002313c35f8d04806b1acc2fe85fb06a500ce2bb87ca8023101c0088404805f0bbc056402983ee2ec4014826703ee2ec4014858d0a1202445dd81f916fe00bc5e2803304022e1428a8bc1091211cc56e403383ee2ec4014802f178a2efc5dc86fb0a72150c38681f916fe02445dd858d178212242398ae2805f143428485430a72180c020870f0dbd00a60fb8bb100522ee401782651b9900be5df802f03ee2ec45bc85410a7221245dd8453084e2eec5bf8035176a16345e08489055229da017c035176a2de412281f7176200a45dc804503fe08140db8dd51c4a21241268bc1170a17945e28bbb17661a8407c860d1e1a18b2014cb7903ee2ec42a2853906f200cc5c2819702fe00a45df802f16fe01f40ff89a6805f00a45df8b7903ee2ec41bc8033170a05fc29c8545032e00d45da85090a82042c01788591b9e115427684ef17821a8449e402f806a2ed45bc810b00522efc0fb8bb106f200cc5c2817f04862eec0fd802e80532de40fb8bb106f200cc5c2817f0a7215140cb8035176a090c0788b7f005209445bf81f7176216346db8bbb09122f04239898a8067142428785450a7201240b081b3033100a65d98057005200d45da810b048605fc03b875303ea00cc5db40f183ee04645d8407d8a12150429c845308aa120442c403583ee2ec401a8dd9040e2de40fb8bb1006a389c5c2802b0452092c12e826117662ee45df80570c1a02445dd842700fa1d4c6ef821706a20d546e48bb6812307dc4248bb0806b081c0fb8bb10a8614e45e28035012209741308bb9177e1c3437d8ecf177e2de42a085391776114c2138ad6812307dc77c8bb0806b07dc5d88091177200d45df85ff01e100d65c281f7176202445dc825d1b6e2eec28a820716f215042a285390c42109c2298035032604a41028b7e8253142453d858d016a04a42448b4e825302ec0ef8964806b150429c82070c42114c5bc8bbb084e16342848035172e04a40978b7f177a12142378b4e8123081c5bc8b85005607dc5d885090a8a14e41bc817f032e0244114824b04c22ecc5df80570c1a17a437d82711776373c20e86228123081c5bc817f03ee2ec40f8858d0a1215046db8bbb0a2a2634119824717662efc2ff8e851082185c1708091178612c44ee89d90ce6274a103c1f70d362ec2048c6ab012107fe28481fe84031424287818d007907fe20e842708522eec7768bbc83f711cc5e041f783ee2dfc0fcc1b5172d07de5e082ab000507d6286850f069907ce0f982a505520a6c6a641f383e6317c14c8c6c83e70a741538c5483db14242cb40f7803a008407b41e18aaa1ae20e3c1c705c60f6a0eec4051bd2184a047c8cf03ba023c46441dd83ba07840f5c2210019078646788cd0e5a231a0eec8c711961cc446741db83ae1b5a017c02f0f7d04b62b1812c828f166c0a341d188c60a0a0d4c3f10351039674b800c8083010407240b18162119a0d8ce9d001904e60eb813883533c840064195870e3bfa0b7c3c107a104fe37786171cb501f60bf807c82570a9c1548c3c802317340088294814b02b414781a9039d003600688d081271ccc486408f8e66231a03cc00117e9004e499873311f500360958079001a004c052808f1ca204fa047c13f1b360fb400a83ef003a)))) (q (q (ReplayFast.packedGroup 6 0x167456b8aff15da0fd43398663082211d2007c00f0c0e00bc5668737160100be39687291591003e003896d0e5a2572003c4a5001e2b2c00789a5001e00b42d38a5f000e214443a8565037e12cc0da81d9035606cc76f8ea90dba1c741f9883b03da11645be81f3008e2ce458e8a250176067c14c8071166236140178b410cc612743fe8478808f07cc07c84b302021ca40178ac90d5a0a2c39180f107b60c9c0ca402f8d2a361459a8b19017a288c59e80bb033e097a003c00f159a003c562802d001e1ca4560802f157e131c0388a5f0176158c1fa803f001e00b45618007159100be34a8ac8803314cc30d40079c4613940da8006801f00b4023800f1372273c4f183b513360c5405d8019130a067c06089df0d2a272426380d31036267c06680d500ba275200cc9cf043207a40ec81a1096614fc2b2856d0396276c4e480cd0182277c27289d508b6104414d8ee8801f011c0168003001e2c0c18a8731047a09bc34a8ae30176006403d8ad680331dac3b780ff0fbe0f9c12b81fc801f04040f481d9034200bc2b2856d001e00640c88af506422b8a03dc0711db9011e016804700061cdc39689e115ca3b8c34a80bb00f6131c4dd8003062a00bc4c3825b033e007c06980cd01aa26844eb805d8d0e139452c84ae808f00b41c480030e6e1cb40178b010d2a284c55e82ed15b100be18a81e9005e14fc3b783490fbe0eb41f3402f820208640f481d9096614fc1a48bdd019a00bc10a402d894a09f4016895d008e054401689690e6225b2023c02d12da1cb44b5402d952200b402e89bd008e300c2b7815109b207a44c089bf01aa27044e2867302ba202c2de82b90389011e023805d005a0afc4e1404780ba00b44e084f1043238840da82c1137e26044288a91137a271415c8a5f0916011c01e8dcf013e071c07c405d805a017439889b481831cdc12c409f897a03546538c310546327a02ec02d00ba05444d8405d80060c541608a9100f601744f189d713c226ec77184bd09e2086415589871e520f9a02ec2c10e5a277c4ea89b909e2388425e8219036a121c4c28eeb08b2035402e407b93961cb44e4405d846a1e2a016ca91005a01ec02e82c1013e280c10f8ac2813f28845898b31024e2ca202ec07b005a1a342d3821903d207640d082bd0a7214f429f856f0396073404f807114be00bc02e83191802303c150869d0d222fe46068c110bfe1844136409f83d215bc03d802d15222cbc3948b3080f700b403d809f1806136439880c10e62284c10f8aee81832a4456c40b58de201e204fc02d0e6e1cc4581407b83d214fc0d081d9039a072c15e802d063e1a3403d807100ba2fa203dc1e90a7e06840ec81cd075a072c066856f0aca086426c84b3057a0c7c548819107ce1f7c3b78113016a06e4432844501f603041ce810a80f3027c19e807a80a305941dc8050805b01e4548802d1806054425984d915922c040018315141e2b5457580d505860b12016c079152200b4564826f16ee28bc1538d77164909be3968afe805b2a442788e2110a206d414283db0006122c6ff804710921c7c07c860105ca0c9c36f802d0d6106561378194850b38840da84f110a20a145488003091637fc023803d10921c7c07c86010dbe1b0c16382b38e8a0aca163c53f0a7a3b341bb825307450b163b5823280f32a440ec82bd043213c40f4856f0a7e06840e581cd000600bc03c82a700e22cb43968b568587141c391885c8583136461585b6857f1ca44e2404b86fa059c1d7804a857b0764275800e802f068400b89f8853f38d431741778e2e0eaa02ec2e3066500f6243848b16fa0a7a00dc7311571005e0dc81770079003e0d0800f003a0bea007c1a105f6005c007801b00ba0a1a14acedb15590a2e14582948217042c1718bed188a040c647410b97da042c62242b382de39b4586416f82de0aca15cc9b707962602159c9fb142d0ac6372883885570ed412d4005899e01c4002833318150aa60bd83d6854f25ec5ac89e0854b26c45078daf15710a7e42480f0807f167401f429d84f6300214dc269100906561d1819517f6305c1558bcc85332f245ea82a117950a2e14582a1053e320a14acd6718de0aac6a7428b9aae0a8c63041a782ee069a126c3ef07e2093200bc0171c35025e31e863b012d0506746814111f5061e2b985c5055e061a144c9330e5a23ea143c87117b90a0e6fa86ba850324cc399892a84ff3a5449788f90e5a24b213ec1e31c5109e618e88fa84c305fc4e841fd84c228420c8ca1f15ad04fe4d7837d155104be097898300e625f2097c06f025d041e5158a2d07ea289a05ec13f017a041c5a5413f944628bc1da8a1a817b0f041e58b18808f2df42418487008e102c2e681fc809302f46dc80490321047e09f811e84e3173c323426f84de251403a896e84df01c40378a4681d30034074820901c909b621b864284d701c4039898e84cb166c32a403980720992103c3ef040d04660eb811880af1bb402b41d189c20742134c59d08ed031e0ef80c684cb17d4433418f8972063a131c3b305a101ee25e807a84c30e244bf425f81aa206a12dc9bb0766261a0dfc849037d096639889e2840f17442ef8206843b0fbc1f8821c84af026c55d4251801a13a4108408d8c760232127c06f070a0612126c4ab0019092e39183e681bb155425a80dc847b) (ReplayFast.packedGroup 6 0x4c2ed85df0bc2175c2e885ad1d1a3a944984013802600842ed85df0bc2175c2e881830026008414085d70bc2177c00985d10bb63a32010c00d0442022c01c802300420fbc00680371de6023c10480cd01d23a8447c88ab11e60f4c0a384c51c623c72045c02111fd00e601088f9004600841f7800d006e3bcc04780e909d216a41f68ea100723a3c68e83dd11c623cc74584c51ad60f34455403980422252011c021006e05344784021806e05340108093120d00861f7800d006e3bcc04780e9029a16a41f680390042228c45b8e8f1d42077c68e83bd07ba24a4695402180720fbc00680371de6023c1df87330b460fbc00680371de6023c128867101d213a42d483ed004600842eb801d113a22c47478d1d1d420284472811f044e0f74491891102da1c9c28183f50aaa21f46ac8d6b0e8e083c20f808b183100e601c873311b9028638b88ec80730fbc00680371de6023c10480cd01d224bc45b8ea1077a3c7448b80ff028e13147824037806e2374009c1eb002500de4708733015202842ae801300720fb42ed8021110622ac07187610362023c47b88f3099237042c388e9052620a4416871307920aec3fb80370ce21c9c29886eb11c604942b980ab11e100de441855d1b8220d43b8800d07da00541f8801d043a00dc066809511e201c41fa83c7180a0ad461140a9814215740098733110606c44798dc1105203fc6d788e88143004c01c800d112a08840c4889c8027001c0918013125500e6054800d0b523a3c01c8171014218da054c1d5007300342d48e8f0072005401180210ba200740018dd51d060acc1ec80f0807300342d48e8f0bbe008c1a580e5019600e400684db0d0e084201cc0cb0072003428581af0e3a1dea01cc015003a008c05481b5036e174400a8dd5000605f41f6879d072e0cd418982131a1632bc01c8d0e827309e418c83171105028600a80230bc20374050411f91ca1bac49740e5819600342ed85d701ca047c3448f09036e1bfa08fc1b10195039600680e509b606a2065c021002a032a06fc5db0bbe17842eb85d1028100b60eb802c808b01140cc84011d7100b608c80de805700ac01640618de205d408f8061006504be54b826515c903de2cd859903dd039607b80e4824f15c46c781e08243195c0c340fd8982035c33a8e0b10521ee415d84990b0603f2085c72f159904263d18ac2820310540808d6e820f18ec4d141018ae61f8207ec6eb079e196a051c3290145027e25c809e81f7093409c40f987060ac2075c0c909b9038e2f0820680af1c6402b40678bba019a06cc59b01b1037607a800d1bc1034e1e4817680a719d402940c18e2e36bc0cf87870d8a06f205ec5c302ed029e0d081d701ce046405381b8816b02ec03d40a7818a0a1a052c0a519f9028e34380eb044902460eb89f9055214b203cc3b304060d5a02ec3b3061e0e143224051851a1982023c32d060e0a7201fc59b01760422016c39d052a0242015c39d06fe024200dc3b30c89003e09d826701f1001e003856f069e003c00d8acd12da001c001856f03d2129418a802b136a1d145098abd155e026c1be82e88057001c6cc84a50ade07a40d9852500060c5457b80bb036a300c016802b000e1bc400180bb094a12cc2b7803f13c2198c2bc83350a4e0e4c4e582450e1500fe00386f1000602ec2b7802d007e0cd4293839303ba2b64387807107ea28645e8403f8af22c02015c6f1180612cc2b7869509ca029c0ee804704d602645e88413020e0fd403c8b688037001c6cc81b30ade07a4252800f00362574003802b0e6225a2015c52512ca300c34a84e5005624e42ce85030ab2168c4a0896312be256c4ac89ff033e116c20887170dd61622015cc030d2a139405389391282258c4af894302ca0fd41c2807500ed006e00180071b3206d40d9856f03d2129400780bb003600ac331803f02de0f6463e403f8006198c34680bb180615bc37a83510de215e4199833502420ab411483930e1e28641668c3b17aa31e46328c5f02fe16ec1c7402b8a4a300c564869509ca26945018abf00ba2b0a00dc003001e02ec0038d99036614940da856f03d2129460186f5005a0c5400d874507b230dc39880b500562aac56a8a0f00a226c2015c0bb062a31c427286af0d5a31f463d8c7f0cca00ac051401190b20044078402b8c1200fc11483270c5603f441e883f185e377c3bb82cf18c6094c0f3825518ee31d45e7802b04c102d634a84df15e6283c1528ab915d6067c3c387170409006e003802d0e62000c2928c03003602d4051c9ad14162bcc56884e501462b9a05ac315017602d456a89b1054a367403d40b589ca029c01fc0b5131226ac01f89a6816b16742ac80b50e2e02f4131819f02aa28e205ec12f1412090c0718a04816b2ad450080a31565006e29286950a4e2bcc50789b10036098c51f409f81aa21743b5809e807f1554039803e813f02ec78d40778ac208bc778405d80e2104406a818f01ba2c5a023cb1f00ee289c77a819f103500be36581e0801f00b400784a51351003e003856f005a07a40018ae51582300c2b7873115c21a542728961062a281c0078051159d003e4b08acf140e2b6c05a8aa6800f00b40078003000e181c27381e30cde16dc2598b03005e2d143988b70805f011c6cd802e808f2cdc3988b66800f001c007896a805f)) (q (ReplayFast.packedGroup 6 0x16fc41a8771006900b62b9824903a2212414880f0804300640048acd003a03b44d2800b158a16642ae895d004216fc6e08abf158218ec293832d02f10086378817b00320024566801d15262574185827b01da26942d58829106a1f4c3dc877101a616140168ac3007203340568021078e00a4022854e80731bc40bd800901da26942d58bdd020206d455f80358c7202ec01c402d898219d40c5401d801203b44d2800b158a16644ae802d106a1dc400e8aa502f60f5404e814503a628d456180cd0069007638b83c5003900b607689a50b7e304c55f84c1021100763758009105220b415d83e30e4e00ec3388a35064e036a00ccab100130064004800b001f001c0e7400b8006004c2b4805f1e621b6c292806100fe1bc40d981b7073204ac020832700590026004800300561ce40058241001e136c22e80eb1e2a10640da81b7003a1ccc4b68315007a0de4049801b02da26d41ca8aae807b004c01e8a4100ba01e44da8239155d00f66d8863d004a19fc358400f801e00763998abc801f1ce4004802b00160904001873315ca00744b6800f098a2b6443c863b148204a402e89b4801f002c2748739001200ac0238af7033e09040098e0b1c3e20a40b6816501fe2abc4da811100661fd40078577072a013c06680830d560164256401d8e720024015804700161ccc57b855315ca09040018013025e0c5426480bb1b821a1c03d803f106a26d4066877100a21e1408b8a4100e62b62005c00b0e66002402380030056004c0038af715de073c732896d002f032430e84f50b2200f4033832907b5002e3998009008e000c0158013000e2af457b8aef039e2b940cf809f01b212dc4b68a971c3e0ca40b68165155e26d43788de3072a077c024804f025500260098007039e1cec00880090a4a017c0d9815902be15345ee80dd003900260768733136a000c55e8007039e2bdc00b8009075a0ec41d78a97155e38ac04e814502f625b45208aef03a601bc26080cd1c1a382a004c73b00221ccc00381cf0026002457280a112da002c26684c115b22bbc2b9857b0c7635f40e8868307fe0222005c7330e7600440048ae5014225b4001801715ee03b44da8007039e06840058e0b06fa0e1441a8aaf14821dc4293809d017e091c56c8a970a721c741e3877b01ae2bba004c7330006005c57b80ed136a1cec0088007039e01ec4b6810d00122bbc19584b700aa290203dc4c901761ffc005883506fa0e143b88aaf148201ec2938ad8801303b44da855d0342075c0868aef096e116c0048d11105613ec1348ad8802f03b40098305062a0c244b68a9703ae039c0d3808f002e04c2023c02b07820ecc55e401d8a9a00745ed40458ae62afa01ac4c1006900e678a8ac0806b0c4470c402b800e283450187331425006639d8010800b075c00281b70026046406280850236022c001828f008a07fa002c013000a068401c81190142075c180810d0b5606e400c80470a7e05ec0e480a909f600ac0f680b3014e0ca4178871d006a10241a9402b8b2202c4001807f0cd200aa054c013000a075c0d081b90032072407d8329002600140eb801903920242053c1ed09a202ca050c1a103ae0c040098a330142011c230864c8143075c06484f501420a0c09d40a180060cac194864d08f6075c0d08a331df203240204095800e04fc563400f83be000c00983950fea013c105800e81270ecc1748296805b134438f4005800a00b2047c0050da102360028e36811700140534089800a200a042c005050d020e00281f680cf001410d4065800a07c2030c0051511017e002852080b300140334051800a0192027c005018d011e0028eae807300146de4037800a115a012c0050455008e00280248003000469c40218a76129c25080bf065a1ada00ec6f107ad0066002830105fa3aba009c01311a5005602380028027004c39988de8027001c46c40118022001c57c401184ee2b22006c00503ca077c009857711b22b1c0768f31141a2bf41e0801517fa374455b8aa907b208ec001819f0e2e05b437587110e620cdc57c800d0856064c0468173151e06e42ca8593034639f43268011009d003600280830112068c00681b8802b00140f288d903be004c076857702ae00540ba8e4b072a066c063875d0e9e00641ed801d00be019c38d868100a100761ca806080330014378837100b22dec0a1879504e21c3200ac003000a079456380ed11b2077c00983d9156e2bf40db8015010a1cc457c401595521bac38b80ed141a067c0ad81570782077c46c8a3d04760c3c3988af9002a2a540de87090f1d005600280e1065204c40c68d68802707940e7400d82922062002c015002600340028931026a23f2006c015000a008c1444005800a3b940064005800a003400a8e2309ca181c0ec82110d0e06a200ac01304fd00160098019000a244c06f88ef07da00341ac888b002624c426c8a91094a0864484889f11f60bb445940058bae17842ef85d10bb63a340068d850026005400e84e7094a025401084d9000604e4011890b111a001445040238e521cdc47f40218026245439b88f28033176c2ef85e10bae174400c80071d190066010800d125624946c2890907ea17442eb80130c8624c42ab800d07da005400e84e7094a222c04a889f098e01c461086f70dfa3b9c40a88170ff21d4400c80aa8043) (q (ReplayFast.packedGroup 6 0x15dc0ba86f1003a18f431d8a3d002e06cc0ad8809012e3aec061806306e62e8c0fa854e802f001c000800d12ce003c00e863d147a18ec56980730c6a008c378800b135e05d42888621002a0de42bb8323032e06d41338e53002e1abc15b848b0d96009c56f4017802a0de40008007001626bc0078577032e2b1c0068967147a0c6c5698b89170e33046648cc707c2153c11683f50836331456f822304020bdc708400d8002001c005800d135d005601680110002001c00589af001e00145068ac7000600347988ab7008e259c5788afd033e005418a8021003e1f6c0498a95019a0354319816d15d22aa46c98e1300662b4c0178ade801700040038005141a2b1c0be8019012a002c008802900362ada005c001000e00145068ac700322aa41dc817d012a003c001800b156e2bc404d819f00361e1c1848315152a259c00b8afd07b22b7c38b80a3040a2ba200cc001000e006454a8005141a2b1c0018ab701822bf200cc001000e2b1c00c8025001e00040038005141a2b1c0098003156e017400d8a3d06f20c9c0324025801e001c0008ac700060c3c51e8393004900a60038001158e0c5c0014025860a003c0008007158e004c18b83090022019454a40238002001c0028a0d158e0f0457e4015800a001c0008ac700060034023870512cd00160038001158e004c07689af000a259c012802b15d203d407780f3152a0c3400a8aa9012a059c1db83e70fb21f7435a83e30c362b4c0148afb073a1b94096810501f20d6c0a5806b041a08dc19b885b004600d4270863f08a2013413a4035800e0004563802915f61cdc00840298006001c0008ac701da26bc0028967002a02545548167004a00ac57480f5152a0c341db83e70fba0f8c30d8ad30ae61f7c3b780cd0026007434684e10c760924157804300d602340c0810f022a061409e80bb0172134c2ac81530eee203200ac001000e2bf455b80030002001c01a8afb0de205ec012802b15d203d454a80ef158e06842d5827b051e00a439880110bf2005431e82470e3a1dec2cb80af093e1ac200ac001000e03b44d7800512ce2b4c038802500562ba407780f5051e2a5451e8099002900d60008007158e1cb457e402b800e000456380190002001c56380ed135e00ac5548167012a1684002896715fa0eec3758ab70e5a2bec001800b062a2bc402583e70a06156456987d90d4a08c42b9863b0d6a0aec207806b00de114c1ae85c7147a21241068a95064e09ca015c007039e00040038afd0002001c563800512ce00ac51e831b01da26bc1c28025019a00d456982330ed61dbc3dc87df0496057201ac001000e00ac51e8ac701da26bc002896700de0c6c1c28025019a18ec0058ab715e21c5c1da855907ce1f643ee87df05760f8c3b7824f022a14d42598dbf0e4d00ae3788001000e2b1c07689af000a259c1c9809d152a2bf41868053097500960008007158e03b44d7800512ce00ac1c48095070a2bec51e809d152a2bf4186802515d2014c2938ad2804b001c0008ac701da00ac04a89af07122bec00e8385147a18f41bc81a1002602fc12385490a72069410b80248057000c0008007158e03b44d7800512ce00ac554817b03a60eb41ea8a95061a0f9c3ef876f0fba0f8c3ec82bb0f6a2adc57e872d15f61bc438b801d0b56390c01a8ae902022b4c30d85350e4e19c470880b515bd00d633a80d705a500ae001802b006a14b2015c1b5005600d60008007158e03b44d7800512ce2adc1d7831507ce1f7c3b787d90576012c569816706a2007457e83d70b461bac39687171b262bec3938ae9001619c4578857b0a06156456f86a5097202ec2498112805700040038ac701da26bc0028967156e0ebc18a83e70fba0f8c0258ad302ce0d4400e801303a6153457e872d15f6017c03e8af1045215640c2806d005500b600080070a362b1a015c02b073a1bd43208035020631ec638825d04a6316c0168c62806b3284652825d04a6326464d802d8bda2924306829e8057328c0818c76803b001c0008019158d00160038001158e001400cc51b00210016003800101da00644fc817b012a004c0eb81a7011e058c4d780a1000a043456f8af115d2007427d8ad307ea01dc035807502620cac51e401d80020254003813702660ca4195806b152a0e6411b805a8033039c0008007156e2a540eb800303b607ea004c0211529000600480011e022b2a000c00900022b140048acd001600aa000c01d0032002456683cb0e2e067c2cf801300022b043978011000600b456180350d8a02040bb83a908b209ec19b8a9300ae06b41128abf1c9e049c70f86cb02da059401b8aa50fea269201ac19f0f0e20ac3ea8c150ae2269455281c1157d00b62a98205047d00060048acd000200ae39780108003002400185990aa6007400c8acd079606ec00b895d004203446f28a9315863c3c0b08e1309b62afc03484cd0001005e009801680430f2c0cf827b017a382200ec01d00220024085401d801200ac07689a5000600740eb81a10032001408680a1158a2b0c56080f7096e116c0108abf04d207e2010c10d158606842d5863b09f62b3408383291526076c048827b0cea00a46b2811d02410076001802b003200244ae80ed134a2b34397801100162b142cc801d152609ec18583c900422a941eb80fd014a2b0c0da802d157e) (ReplayFast.packedGroup 3 0x9800700022b1c0028a0d001e002c4d78015001a259c00b823b005a004457e800300a2002455b4017802e001c000800f00160e3200bc0070002003c00589af002e3cc457840178c42001c000800d12ce2b1c002801506f2003c00589af0aee28342888017029600b4008863d0c7628f411d8ad3063605d45fe802300e615540cb81b504ce394c0188019010e2ba40018d7d15be131c1fa80bb08621f443254019800e00040068967000a002c50688db11ae05ac0b4814f0eea033c34c819d03861e2c3b7810f016e000a00bc00700022b1c00a800f002e08ec31e801c802f0004003800d002a0de4007800b135e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21460 : (runProg 6 (evenMask 217) (s21460,get4 s21460 0) p21460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z907 u26 26),(R (R (R Z5236 u26 26) u90 90) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1774,Z6806,Z1774,Z1774⟩,(R u113 Z2556 113)⟩,⟨⟨Z167,Z3889,Z167,Z167⟩,⟨Z1051,(R (R Z5480 u86 86) u127 127),Z1051,Z1051⟩,⟨Z1982,Z7016,Z1982,Z1982⟩,Z2817⟩,⟨⟨Z353,Z4592,Z353,Z353⟩,⟨Z1199,(R (R (R Z5649 u26 26) u90 90) u127 127),Z1199,Z1199⟩,⟨Z2101,(R Z7326 u16 16),Z2101,Z2101⟩,Z3087⟩,⟨⟨(R Z586 u16 16),(R Z4927 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z6170 u16 16),Z1421,Z1421⟩,(R u45 Z2308 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z5268 u96 96),Z984,Z984⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,Z2628⟩,⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z5551,Z1102,Z1102⟩,⟨Z2029,Z7110,Z2029,Z2029⟩,Z2853⟩,⟨⟨Z387,(R Z4672 u127 127),Z387,Z387⟩,⟨Z1222,(R (R Z5737 u93 93) u127 127),Z1222,Z1222⟩,⟨(R Z2202 u110 110),(R Z7350 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4978 u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1464 u96 96),(R Z6252 u16 16),(R Z1464 u96 96),(R Z1464 u96 96)⟩,(R u45 (R u43 Z2393 43) 45),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1005,Z1005⟩,⟨Z1877,(R Z6919 u16 16),Z1877,Z1877⟩,Z2674⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4319 u26 26) u86 86) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1160,(R (R (R Z5609 u26 26) u90 90) u96 96),Z1160,Z1160⟩,⟨Z2058,Z7190,Z2058,Z2058⟩,Z2916⟩,⟨⟨Z429,(R (R Z4771 u26 26) u90 90),Z429,Z429⟩,⟨(R Z1279 u26 26),(R (R Z5773 u96 96) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2232 107),(R Z7390 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3318⟩,⟨⟨(R Z747 u16 16),(R Z5017 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R Z6434 u118 118),Z1582,Z1582⟩,(R u49 Z2496 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1028,Z1028⟩,⟨(R u109 Z1925 109),Z6943,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2731 u118 118)⟩,⟨⟨Z329,(R (R (R Z4468 u26 26) u90 90) u127 127),Z329,Z329⟩,⟨Z1181,(R (R Z5628 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2081,(R Z7305 u16 16),Z2081,Z2081⟩,Z2999⟩,⟨⟨(R Z509 u90 90),(R (R Z4830 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1388,Z5824,Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R Z7593 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨(R u78 Z816 78),(R Z5053 u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u64 Z1632 64),Z6758,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2520 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u86 86),(R (R Z5240 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1780,Z6815,Z1780,Z1780⟩,(R u49 Z2576 49)⟩,⟨⟨Z178,Z4032,Z178,Z178⟩,⟨Z1065,(R Z5500 u86 86),Z1065,Z1065⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z7054 u16 16),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,(R Z2835 u127 127)⟩,⟨⟨Z360,Z4608,Z360,Z360⟩,⟨Z1203,(R Z5665 u96 96),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7330 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z593,(R (R Z4939 u26 26) u90 90),Z593,Z593⟩,⟨Z1432,Z6188,Z1432,Z1432⟩,(R u45 Z2312 45),Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5286,Z989,Z989⟩,⟨Z1856,Z6871,Z1856,Z1856⟩,Z2649⟩,⟨⟨(R u65 Z226 65),(R (R Z4204 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z5593 u26 26) u90 90),Z1111,Z1111⟩,⟨Z2043,(R Z7173 u16 16),Z2043,Z2043⟩,(R u64 Z2858 64)⟩,⟨⟨Z393,(R Z4692 u127 127),Z393,Z393⟩,⟨Z1237,(R Z5754 u96 96),Z1237,Z1237⟩,⟨(R Z2206 u110 110),(R Z7360 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4983 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),(R (R Z6278 u16 16) u118 118),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1014,(R Z5375 u96 96),Z1014,Z1014⟩,⟨Z1882,(R Z6925 u16 16),Z1882,Z1882⟩,Z2678⟩,⟨⟨(R u78 Z288 78),Z4404,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1164,(R (R (R Z5613 u26 26) u90 90) u96 96),Z1164,Z1164⟩,⟨Z2064,Z7231,Z2064,Z2064⟩,Z2942⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5783 u96 96),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z7413,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨Z767,Z5026,Z767,Z767⟩,⟨Z1587,Z6716,Z1587,Z1587⟩,(R u49 Z2505 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1032,Z1032⟩,⟨Z1943,Z6961,Z1943,Z1943⟩,(R Z2756 u62 62)⟩,⟨⟨Z335,(R (R Z4516 u93 93) u96 96),Z335,Z335⟩,⟨Z1185,(R (R Z5633 u26 26) u90 90),Z1185,Z1185⟩,⟨Z2085,(R Z7310 u16 16),Z2085,Z2085⟩,(R u43 Z3015 43)⟩,⟨⟨(R u43 Z525 43),(R (R Z4834 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,(R Z5842 u127 127),Z1393,Z1393⟩,⟨(R u107 Z2271 107),Z7644,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5209 u26 26) u86 86) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6767 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2524 49),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z957,(R (R Z5244 u26 26) u90 90),Z957,Z957⟩,⟨(R u43 Z1789 43),Z6826,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113)⟩,⟨⟨Z187,Z4056,Z187,Z187⟩,⟨(R (R Z1090 u86 86) u93 93),(R (R Z5507 u86 86) u127 127),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2006,(R Z7060 u16 16),Z2006,Z2006⟩,(R u64 Z2842 64)⟩,⟨⟨(R Z375 u16 16),Z4632,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1213,(R Z5692 u127 127),Z1213,Z1213⟩,⟨Z2155,(R Z7337 u16 16),Z2155,Z2155⟩,(R Z3104 u128 128)⟩,⟨⟨Z612,(R (R (R Z4953 u26 26) u86 86) u90 90),Z612,Z612⟩,⟨Z1447,(R Z6236 u16 16),Z1447,Z1447⟩,(R u109 Z2325 109),Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R (R (R Z5314 u26 26) u86 86) u90 90),Z993,Z993⟩,⟨Z1863,Z6895,Z1863,Z1863⟩,Z2653⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1150,(R (R (R (R Z5598 u26 26) u90 90) u93 93) u96 96),Z1150,Z1150⟩,⟨Z2048,(R Z7177 u16 16),Z2048,Z2048⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨Z400,Z4712,Z400,Z400⟩,⟨(R Z1250 u86 86),(R (R Z5760 u96 96) u127 127),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u43 Z2222 43),(R Z7375 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u78 Z708 78),(R (R Z4987 u26 26) u90 90),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1574,Z6298,Z1574,Z1574⟩,(R (R Z2482 u110 110) u128 128),Z3524⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨Z1019,Z5387,Z1019,Z1019⟩,⟨Z1886,(R Z6929 u16 16),Z1886,Z1886⟩,(R u49 Z2682 49)⟩,⟨⟨Z305,(R (R (R Z4428 u26 26) u90 90) u93 93),Z305,Z305⟩,⟨Z1168,(R (R Z5619 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2069,(R Z7296 u16 16),Z2069,Z2069⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R Z483 u26 26),(R Z4806 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1360,Z5793,Z1360,Z1360⟩,⟨Z2242,(R Z7430 u118 118),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z775,(R Z5035 u127 127),Z775,Z775⟩,⟨Z1591,Z6724,Z1591,Z1591⟩,(R u113 Z2509 113),Z3585⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1036,(R (R Z5460 u86 86) u93 93),Z1036,Z1036⟩,⟨Z1960,Z6974,Z1960,Z1960⟩,Z2787⟩,⟨⟨Z343,(R Z4556 u96 96),Z343,Z343⟩,⟨Z1189,(R (R Z5638 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2089,(R (R Z7316 u16 16) u118 118),Z2089,Z2089⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z545 107),(R Z4864 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1409,Z5857,Z1409,Z1409⟩,(R u107 Z2275 107),Z3399⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5216 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6773 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2528 49),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R Z5258 u93 93) u96 96),Z962,Z962⟩,⟨(R u107 Z1827 107),Z6856,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z192,Z4096,Z192,Z192⟩,⟨Z1096,(R (R Z5532 u93 93) u96 96),Z1096,Z1096⟩,⟨Z2020,Z7074,Z2020,Z2020⟩,Z2847⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨Z1217,(R (R Z5713 u93 93) u96 96),Z1217,Z1217⟩,⟨Z2177,(R Z7346 u16 16),Z2177,Z2177⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z616,(R Z4962 u86 86),Z616,Z616⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z6244 u16 16),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,(R u45 Z2330 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R (R Z5345 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1870,Z6910,Z1870,Z1870⟩,Z2665⟩,⟨⟨Z259,(R Z4276 u96 96),Z259,Z259⟩,⟨Z1155,(R (R (R Z5604 u26 26) u90 90) u93 93),Z1155,Z1155⟩,⟨Z2053,(R Z7183 u16 16),Z2053,Z2053⟩,(R Z2891 u128 128)⟩,⟨⟨Z404,(R (R Z4738 u26 26) u90 90),Z404,Z404⟩,⟨Z1270,(R (R Z5767 u96 96) u127 127),Z1270,Z1270⟩,⟨(R u107 Z2226 107),(R (R Z7384 u16 16) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5009 u93 93),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1578,Z6410,Z1578,Z1578⟩,(R Z2486 u128 128),Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,(R (R (R Z5418 u26 26) u86 86) u90 90),Z1024,Z1024⟩,⟨Z1890,Z6936,Z1890,Z1890⟩,(R u113 Z2719 113)⟩,⟨⟨Z320,(R (R Z4450 u26 26) u90 90),Z320,Z320⟩,⟨Z1177,(R (R (R Z5624 u26 26) u90 90) u127 127),Z1177,Z1177⟩,⟨Z2077,(R Z7301 u16 16),Z2077,Z2077⟩,(R u126 Z2983 126)⟩,⟨⟨(R u78 Z492 78),(R (R Z4826 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1371,(R Z5813 u127 127),Z1371,Z1371⟩,⟨(R u43 Z2246 43),Z7539,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357⟩,⟨⟨(R u78 Z807 78),Z5043,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z6740,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,(R u113 Z2515 113),Z3614⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨Z1041,(R Z5474 u86 86),Z1041,Z1041⟩,⟨Z1966,(R Z6997 u118 118),Z1966,Z1966⟩,Z2809⟩,⟨⟨Z348,(R Z4572 u96 96),Z348,Z348⟩,⟨Z1193,(R (R Z5643 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2093,(R Z7321 u16 16),Z2093,Z2093⟩,(R u64 Z3065 64)⟩,⟨⟨(R u107 Z556 107),Z4880,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,(R u45 Z2299 45),Z3417⟩,⟨⟨Z883,(R Z5224 u93 93),Z883,Z883⟩,⟨Z1755,Z6781,Z1755,Z1755⟩,(R u49 Z2532 49),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u26 26),(R (R (R Z5237 u26 26) u90 90) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1775,Z6810,Z1775,Z1775⟩,(R u113 Z2557 113)⟩,⟨⟨Z172,(R Z4012 u96 96),Z172,Z172⟩,⟨Z1056,(R Z5484 u86 86),Z1056,Z1056⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z7031 u118 118),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,Z2819⟩,⟨⟨Z354,Z4596,Z354,Z354⟩,⟨Z1200,(R (R (R Z5651 u26 26) u90 90) u127 127),Z1200,Z1200⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3093⟩,⟨⟨(R Z588 u16 16),Z4928,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,(R Z6172 u16 16),Z1423,Z1423⟩,(R u45 Z2309 45),Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z5273 u96 96),Z985,Z985⟩,⟨Z1849,Z6866,Z1849,Z1849⟩,Z2636⟩,⟨⟨(R u1 Z206 1),(R Z4120 u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R Z5571 u127 127),Z1105,Z1105⟩,⟨Z2032,Z7129,Z2032,Z2032⟩,(R u64 Z2854 64)⟩,⟨⟨Z389,Z4676,Z389,Z389⟩,⟨Z1223,(R (R Z5742 u93 93) u127 127),Z1223,Z1223⟩,⟨(R Z2203 u110 110),(R Z7355 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4979 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1465 u90 90) u96 96),(R Z6256 u16 16),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,(R u45 (R u43 Z2394 43) 45),Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z5363 u93 93) u96 96),Z1006,Z1006⟩,⟨Z1879,(R Z6920 u16 16),Z1879,Z1879⟩,Z2675⟩,⟨⟨(R Z273 u14 14),(R Z4338 u86 86),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1161,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1161,Z1161⟩,⟨Z2059,Z7195,Z2059,Z2059⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4786 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,(R Z5775 u96 96),Z1280,Z1280⟩,⟨(R u107 Z2233 107),(R (R Z7392 u16 16) u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3319⟩,⟨⟨(R Z748 u16 16),(R Z5018 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,Z6438,Z1584,Z1584⟩,(R u49 Z2497 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R (R (R Z5435 u26 26) u86 86) u90 90),Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z6951,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2750⟩,⟨⟨Z331,(R Z4476 u96 96),Z331,Z331⟩,⟨Z1182,(R (R Z5629 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2082,(R Z7307 u16 16),Z2082,Z2082⟩,(R u43 Z3002 43)⟩,⟨⟨Z512,(R (R Z4831 u26 26) u90 90),Z512,Z512⟩,⟨Z1389,Z5825,Z1389,Z1389⟩,⟨(R u43 Z2252 43),(R Z7608 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3380⟩,⟨⟨(R u78 Z818 78),(R Z5055 u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u64 Z1634 64),(R Z6764 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2521 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3688,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z5241 u26 26) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1781,Z6823,Z1781,Z1781⟩,(R u49 Z2577 49)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,⟨Z1068,(R (R Z5502 u86 86) u127 127),Z1068,Z1068⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z7055 u16 16),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,(R Z2839 u127 127)⟩,⟨⟨Z365,Z4612,Z365,Z365⟩,⟨Z1204,(R Z5668 u96 96),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7332 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z599,Z4944,Z599,Z599⟩,⟨Z1433,(R Z6233 u16 16),Z1433,Z1433⟩,(R u109 Z2320 109),Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5291 u127 127),Z990,Z990⟩,⟨Z1858,Z6872,Z1858,Z1858⟩,Z2650⟩,⟨⟨(R u65 Z227 65),(R Z4216 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5594 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2044,(R Z7174 u16 16),Z2044,Z2044⟩,Z2873⟩,⟨⟨Z395,Z4696,Z395,Z395⟩,⟨Z1246,(R Z5755 u96 96),Z1246,Z1246⟩,⟨(R u43 Z2212 43),(R Z7370 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R Z4984 u26 26) u90 90),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R Z1490 u30 30),(R (R Z6280 u16 16) u118 118),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z5378 u96 96),Z1016,Z1016⟩,⟨Z1883,(R Z6926 u16 16),Z1883,Z1883⟩,Z2679⟩,⟨⟨(R Z296 u86 86),Z4408,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1165,(R (R (R Z5614 u26 26) u90 90) u96 96),Z1165,Z1165⟩,⟨Z2066,(R Z7293 u16 16),Z2066,Z2066⟩,Z2946⟩,⟨⟨Z459,(R (R (R Z4800 u26 26) u86 86) u90 90),Z459,Z459⟩,⟨(R Z1304 u90 90),(R (R Z5785 u96 96) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2239 107),Z7415,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩,⟨⟨Z772,(R Z5028 u127 127),Z772,Z772⟩,⟨Z1588,Z6718,Z1588,Z1588⟩,(R u113 Z2506 113),Z3574⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1033,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1033,Z1033⟩,⟨Z1949,Z6963,Z1949,Z1949⟩,Z2757⟩,⟨⟨Z336,(R Z4528 u93 93),Z336,Z336⟩,⟨Z1186,(R (R Z5634 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2086,(R Z7312 u16 16),Z2086,Z2086⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z530 43),(R (R Z4835 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1394,(R Z5846 u127 127),Z1394,Z1394⟩,⟨(R u107 Z2272 107),Z7797,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5213 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6768 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2525 49),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R (R Z5246 u26 26) u90 90) u127 127),Z958,Z958⟩,⟨Z1807,Z6833,Z1807,Z1807⟩,(R u113 Z2603 113)⟩,⟨⟨Z188,Z4076,Z188,Z188⟩,⟨(R Z1091 u86 86),(R (R (R Z5511 u26 26) u90 90) u96 96),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2015,(R Z7062 u16 16),Z2015,Z2015⟩,Z2843⟩,⟨⟨(R Z377 u16 16),Z4636,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1214,(R (R Z5708 u93 93) u96 96),Z1214,Z1214⟩,⟨Z2170,(R Z7338 u16 16),Z2170,Z2170⟩,Z3105⟩,⟨⟨Z613,(R Z4954 u86 86),Z613,Z613⟩,⟨Z1448,(R Z6238 u16 16),Z1448,Z1448⟩,(R u109 Z2326 109),Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R (R Z5327 u26 26) u90 90),Z997,Z997⟩,⟨Z1866,(R Z6901 u16 16),Z1866,Z1866⟩,Z2654⟩,⟨⟨Z244,Z4240,Z244,Z244⟩,⟨Z1151,(R (R (R Z5599 u26 26) u90 90) u93 93),Z1151,Z1151⟩,⟨Z2049,(R Z7180 u16 16),Z2049,Z2049⟩,(R (R Z2888 u118 118) u128 128)⟩,⟨⟨Z401,(R Z4720 u127 127),Z401,Z401⟩,⟨(R (R Z1251 u86 86) u96 96),(R Z5762 u96 96),(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,⟨(R u43 Z2223 43),(R Z7378 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z4988 u26 26) u90 90),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1575,Z6350,Z1575,Z1575⟩,(R Z2483 u110 110),Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1020,(R Z5389 u127 127),Z1020,Z1020⟩,⟨Z1887,(R Z6930 u16 16),Z1887,Z1887⟩,(R u49 Z2688 49)⟩,⟨⟨Z308,(R (R (R Z4430 u26 26) u90 90) u96 96),Z308,Z308⟩,⟨Z1172,(R (R Z5620 u26 26) u90 90),Z1172,Z1172⟩,⟨Z2070,(R Z7297 u16 16),Z2070,Z2070⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4809 u86 86),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,(R Z5801 u127 127),Z1361,Z1361⟩,⟨(R u43 Z2243 43),(R Z7449 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3351⟩,⟨⟨Z776,Z5036,Z776,Z776⟩,⟨Z1592,Z6725,Z1592,Z1592⟩,(R u113 Z2511 113),Z3589⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1038,(R (R Z5461 u86 86) u93 93),Z1038,Z1038⟩,⟨Z1962,(R Z6978 u118 118),Z1962,Z1962⟩,Z2795⟩,⟨⟨Z344,(R Z4560 u96 96),Z344,Z344⟩,⟨Z1190,(R (R Z5639 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2090,(R Z7317 u16 16),Z2090,Z2090⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z547 107),Z4870,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,(R Z5859 u127 127),Z1410,Z1410⟩,(R u107 Z2276 107),Z3401⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5218 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R Z6774 u16 16),Z1731,Z1731⟩,(R u49 Z2529 49),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z5264 u93 93),Z967,Z967⟩,⟨Z1833,Z6857,Z1833,Z1833⟩,(R u113 Z2616 113)⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1098,(R (R Z5541 u93 93) u127 127),Z1098,Z1098⟩,⟨Z2021,Z7087,Z2021,Z2021⟩,(R u64 Z2849 64)⟩,⟨⟨Z382,Z4656,Z382,Z382⟩,⟨Z1218,(R (R Z5714 u93 93) u96 96),Z1218,Z1218⟩,⟨Z2178,(R Z7347 u16 16),Z2178,Z2178⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z617,(R Z4963 u86 86),Z617,Z617⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z6246 u16 16),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,(R u45 Z2331 45),Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,(R (R Z5346 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1873,(R Z6913 u118 118),Z1873,Z1873⟩,Z2671⟩,⟨⟨Z263,Z4288,Z263,Z263⟩,⟨Z1156,(R (R (R Z5605 u26 26) u90 90) u93 93),Z1156,Z1156⟩,⟨Z2054,(R (R Z7184 u16 16) u118 118),Z2054,Z2054⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨Z405,Z4745,Z405,Z405⟩,⟨(R Z1275 u26 26),(R Z5768 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2228 107),(R Z7385 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3284 64)⟩,⟨⟨Z724,(R (R Z5011 u93 93) u127 127),Z724,Z724⟩,⟨Z1579,Z6422,Z1579,Z1579⟩,(R u49 Z2490 49),Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1025,Z1025⟩,⟨(R u45 Z1892 45),Z6938,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z321,(R (R Z4451 u26 26) u90 90),Z321,Z321⟩,⟨Z1178,(R (R Z5625 u26 26) u90 90),Z1178,Z1178⟩,⟨Z2078,(R Z7302 u16 16),Z2078,Z2078⟩,(R u126 Z2984 126)⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4827 u26 26) u90 90) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,(R Z5815 u127 127),Z1383,Z1383⟩,⟨(R u43 Z2247 43),Z7546,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3359⟩,⟨⟨Z808,Z5044,Z808,Z808⟩,⟨(R (R (R Z1622 u93 93) u96 96) u127 127),Z6742,(R (R (R Z1622 u93 93) u96 96) u127 127),(R (R (R Z1622 u93 93) u96 96) u127 127)⟩,(R u113 Z2516 113),Z3615⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,⟨Z1044,(R Z5475 u86 86),Z1044,Z1044⟩,⟨Z1969,Z7011,Z1969,Z1969⟩,Z2810⟩,⟨⟨Z349,(R Z4576 u96 96),Z349,Z349⟩,⟨Z1194,(R (R Z5644 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2094,(R Z7322 u16 16),Z2094,Z2094⟩,Z3067⟩,⟨⟨(R u107 Z557 107),(R Z4900 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,Z6006,Z1418,Z1418⟩,(R u45 Z2301 45),Z3418⟩,⟨⟨(R Z904 u26 26),(R Z5225 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1756,Z6783,Z1756,Z1756⟩,(R u113 Z2550 113),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R (R Z5238 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1778,Z6811,Z1778,Z1778⟩,(R u113 Z2558 113)⟩,⟨⟨Z175,Z4020,Z175,Z175⟩,⟨Z1063,(R Z5490 u86 86),Z1063,Z1063⟩,⟨(R Z1991 u110 110),(R Z7037 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2820⟩,⟨⟨Z356,Z4600,Z356,Z356⟩,⟨Z1201,(R (R Z5653 u93 93) u96 96),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7328 u16 16) u118 118),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3098⟩,⟨⟨(R Z590 u16 16),Z4934,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,Z6182,Z1430,Z1430⟩,(R u45 Z2310 45),Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z5276 u96 96) u127 127),Z986,Z986⟩,⟨Z1850,Z6869,Z1850,Z1850⟩,Z2645⟩,⟨⟨(R u65 Z221 65),(R Z4194 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R (R Z5588 u26 26) u90 90) u96 96),Z1107,Z1107⟩,⟨Z2038,Z7147,Z2038,Z2038⟩,(R u64 Z2855 64)⟩,⟨⟨Z391,Z4680,Z391,Z391⟩,⟨Z1225,(R (R Z5749 u93 93) u127 127),Z1225,Z1225⟩,⟨(R Z2204 u110 110),(R Z7357 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3229⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4981 u26 26) u90 90) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1477,(R Z6262 u16 16),Z1477,Z1477⟩,(R u45 (R u43 Z2395 43) 45),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R (R Z5372 u93 93) u127 127),Z1008,Z1008⟩,⟨Z1880,(R Z6922 u16 16),Z1880,Z1880⟩,Z2676⟩,⟨⟨(R u78 Z275 78),(R Z4352 u86 86),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1162,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1162,Z1162⟩,⟨Z2060,Z7203,Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),(R Z4789 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,(R Z5776 u96 96),Z1296,Z1296⟩,⟨(R u107 Z2234 107),(R (R Z7393 u16 16) u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3320⟩,⟨⟨(R Z749 u16 16),(R (R Z5020 u96 96) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,Z6442,Z1585,Z1585⟩,(R u49 Z2499 49),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1030,Z1030⟩,⟨(R u109 Z1936 109),(R Z6955 u118 118),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2753⟩,⟨⟨Z332,Z4496,Z332,Z332⟩,⟨Z1183,(R (R (R Z5631 u26 26) u90 90) u127 127),Z1183,Z1183⟩,⟨Z2083,(R Z7308 u16 16),Z2083,Z2083⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z519 43),(R (R Z4832 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1390,(R Z5827 u127 127),Z1390,Z1390⟩,⟨(R u107 Z2269 107),Z7620,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3384⟩,⟨⟨Z821,(R (R Z5195 u26 26) u90 90),Z821,Z821⟩,⟨(R u64 Z1643 64),(R Z6765 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,Z2522,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (R Z5242 u26 26) u90 90),Z936,Z936⟩,⟨Z1782,Z6824,Z1782,Z1782⟩,(R u49 Z2579 49)⟩,⟨⟨Z185,Z4040,Z185,Z185⟩,⟨Z1084,(R Z5503 u86 86),Z1084,Z1084⟩,⟨Z1996,(R Z7057 u16 16),Z1996,Z1996⟩,Z2840⟩,⟨⟨Z366,(R Z4620 u127 127),Z366,Z366⟩,⟨Z1209,(R (R Z5671 u96 96) u127 127),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7333 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3102⟩,⟨⟨Z605,Z4946,Z605,Z605⟩,⟨(R Z1435 u26 26),(R Z6234 u16 16),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u109 Z2322 109),Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z5302 u127 127),Z991,Z991⟩,⟨Z1859,(R Z6885 u16 16),Z1859,Z1859⟩,Z2651⟩,⟨⟨(R u65 Z232 65),Z4224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5595 u26 26) u90 90),Z1148,Z1148⟩,⟨Z2046,(R Z7175 u16 16),Z2046,Z2046⟩,Z2876⟩,⟨⟨Z398,Z4700,Z398,Z398⟩,⟨(R (R Z1248 u86 86) u96 96),(R Z5757 u96 96),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨(R u43 Z2214 43),(R Z7371 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u78 Z702 78),(R (R Z4985 u26 26) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1572,(R Z6286 u16 16),Z1572,Z1572⟩,Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,Z5382,Z1017,Z1017⟩,⟨Z1884,(R Z6927 u16 16),Z1884,Z1884⟩,Z2680⟩,⟨⟨Z300,Z4412,Z300,Z300⟩,⟨Z1166,(R (R (R (R Z5616 u26 26) u90 90) u96 96) u127 127),Z1166,Z1166⟩,⟨Z2067,(R Z7294 u16 16),Z2067,Z2067⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨Z463,(R Z4804 u86 86),Z463,Z463⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5787 u96 96) u127 127),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2240 107),(R Z7419 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3326⟩,⟨⟨Z773,Z5030,Z773,Z773⟩,⟨Z1589,Z6721,Z1589,Z1589⟩,(R u113 Z2507 113),Z3575⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1034,(R (R (R Z5440 u26 26) u86 86) u90 90),Z1034,Z1034⟩,⟨Z1955,(R Z6967 u118 118),Z1955,Z1955⟩,(R Z2759 u62 62)⟩,⟨⟨Z340,(R Z4536 u93 93),Z340,Z340⟩,⟨Z1187,(R (R Z5635 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2087,(R Z7313 u16 16),Z2087,Z2087⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4837 u26 26) u90 90) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R Z5849 u127 127),Z1395,Z1395⟩,(R u107 Z2273 107),Z3394⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5214 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6769 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2526 49),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,(R Z5247 u93 93),Z959,Z959⟩,⟨(R u107 Z1815 107),Z6842,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2604 113)⟩,⟨⟨Z189,(R Z4084 u96 96),Z189,Z189⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5516 u26 26) u90 90),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2017,(R (R Z7064 u16 16) u118 118),Z2017,Z2017⟩,Z2844⟩,⟨⟨(R Z378 u16 16),Z4640,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,(R (R Z5710 u93 93) u96 96),Z1215,Z1215⟩,⟨Z2175,(R (R Z7339 u16 16) u118 118),Z2175,Z2175⟩,(R u45 Z3117 45)⟩,⟨⟨Z614,(R Z4957 u86 86),Z614,Z614⟩,⟨Z1449,(R Z6240 u16 16),Z1449,Z1449⟩,(R u109 Z2327 109),Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R (R (R Z5342 u26 26) u90 90) u96 96),Z998,Z998⟩,⟨Z1867,Z6902,Z1867,Z1867⟩,Z2659⟩,⟨⟨Z247,Z4244,Z247,Z247⟩,⟨Z1152,(R (R (R Z5601 u26 26) u90 90) u93 93),Z1152,Z1152⟩,⟨Z2050,(R Z7181 u16 16),Z2050,Z2050⟩,(R Z2889 u118 118)⟩,⟨⟨Z402,(R Z4728 u127 127),Z402,Z402⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5764 u96 96),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2224 43),(R (R Z7379 u16 16) u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R (R Z4990 u26 26) u90 90) u127 127),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1576,Z6402,Z1576,Z1576⟩,(R (R Z2484 u110 110) u128 128),Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1021,Z5391,Z1021,Z1021⟩,⟨Z1888,Z6933,Z1888,Z1888⟩,(R u49 Z2694 49)⟩,⟨⟨Z309,(R (R (R Z4432 u26 26) u90 90) u96 96),Z309,Z309⟩,⟨Z1175,(R (R Z5621 u26 26) u90 90),Z1175,Z1175⟩,⟨Z2072,(R Z7299 u16 16),Z2072,Z2072⟩,(R u126 Z2973 126)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4810 u86 86),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R Z5806 u127 127),Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R Z7464 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3352⟩,⟨⟨(R u78 Z804 78),Z5039,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1615,(R Z6727 u118 118),Z1615,Z1615⟩,(R u113 Z2512 113),Z3591⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨Z1039,(R (R (R Z5463 u86 86) u93 93) u127 127),Z1039,Z1039⟩,⟨Z1964,Z6984,Z1964,Z1964⟩,Z2807⟩,⟨⟨Z346,(R Z4564 u96 96),Z346,Z346⟩,⟨Z1191,(R (R Z5640 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2091,(R Z7318 u16 16),Z2091,Z2091⟩,Z3052⟩,⟨⟨(R u107 Z548 107),Z4873,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,(R Z5861 u127 127),Z1411,Z1411⟩,(R u107 Z2277 107),Z3412⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5219 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R (R Z6775 u16 16) u118 118),Z1742,Z1742⟩,(R u49 Z2530 49),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5265 u93 93),Z971,Z971⟩,⟨Z1837,Z6860,Z1837,Z1837⟩,(R u113 Z2617 113)⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨Z1099,(R Z5547 u96 96),Z1099,Z1099⟩,⟨Z2022,Z7092,Z2022,Z2022⟩,(R u64 Z2851 64)⟩,⟨⟨Z385,Z4660,Z385,Z385⟩,⟨Z1219,(R (R (R Z5716 u93 93) u96 96) u127 127),Z1219,Z1219⟩,⟨Z2195,(R Z7348 u16 16),Z2195,Z2195⟩,(R u126 (R u94 Z3191 94) 126)⟩,⟨⟨(R u45 Z633 45),(R (R Z4965 u86 86) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z6248 u16 16),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,(R u45 Z2334 45),Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z5347 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1875,(R Z6917 u16 16),Z1875,Z1875⟩,Z2672⟩,⟨⟨(R Z268 u14 14),Z4294,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1157,(R (R (R (R Z5607 u26 26) u90 90) u93 93) u127 127),Z1157,Z1157⟩,⟨Z2056,(R Z7185 u16 16),Z2056,Z2056⟩,Z2893⟩,⟨⟨Z406,Z4747,Z406,Z406⟩,⟨(R Z1276 u26 26),(R Z5770 u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2229 107),(R Z7386 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 (R Z3286 u62 62) 64)⟩,⟨⟨Z741,(R Z5012 u96 96),Z741,Z741⟩,⟨Z1580,Z6426,Z1580,Z1580⟩,(R u49 Z2491 49),Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),Z1026,Z1026⟩,⟨(R u109 Z1918 109),Z6939,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z323,(R (R Z4452 u26 26) u90 90),Z323,Z323⟩,⟨Z1179,(R (R Z5626 u26 26) u90 90),Z1179,Z1179⟩,⟨Z2079,(R (R Z7303 u16 16) u118 118),Z2079,Z2079⟩,(R u126 Z2989 126)⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4828 u26 26) u90 90) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z5817,Z1385,Z1385⟩,⟨(R u43 Z2249 43),Z7549,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3373⟩,⟨⟨Z810,(R Z5046 u127 127),Z810,Z810⟩,⟨(R (R Z1623 u96 96) u127 127),Z6745,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,(R u113 Z2517 113),Z3616⟩⟩,⟨⟨⟨Z165,Z3885,Z165,Z165⟩,⟨Z1045,(R Z5477 u86 86),Z1045,Z1045⟩,⟨Z1973,(R Z7012 u118 118),Z1973,Z1973⟩,Z2811⟩,⟨⟨Z350,(R Z4580 u96 96),Z350,Z350⟩,⟨Z1196,(R (R (R Z5646 u26 26) u90 90) u127 127),Z1196,Z1196⟩,⟨Z2095,(R Z7324 u16 16),Z2095,Z2095⟩,(R u64 Z3070 64)⟩,⟨⟨Z565,Z4921,Z565,Z565⟩,⟨Z1419,Z6008,Z1419,Z1419⟩,(R u45 Z2305 45),Z3420⟩,⟨⟨(R Z905 u26 26),(R Z5234 u127 127),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1768,Z6787,Z1768,Z1768⟩,(R u113 Z2551 113),Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z5239 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1779,Z6812,Z1779,Z1779⟩,Z2575⟩,⟨⟨Z176,Z4024,Z176,Z176⟩,⟨Z1064,(R (R Z5493 u86 86) u127 127),Z1064,Z1064⟩,⟨(R (R Z1993 u110 110) u118 118),(R Z7053 u16 16),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,Z2823⟩,⟨⟨Z359,Z4604,Z359,Z359⟩,⟨Z1202,(R (R Z5662 u93 93) u127 127),Z1202,Z1202⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7329 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z591 u16 16),(R Z4936 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1431,Z6186,Z1431,Z1431⟩,(R u45 Z2311 45),Z3462⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z988,(R Z5284 u127 127),Z988,Z988⟩,⟨Z1853,(R Z6870 u118 118),Z1853,Z1853⟩,Z2648⟩,⟨⟨(R u65 Z225 65),(R Z4196 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z5590 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2041,(R Z7159 u118 118),Z2041,Z2041⟩,(R u64 Z2857 64)⟩,⟨⟨Z392,Z4684,Z392,Z392⟩,⟨Z1234,(R (R Z5751 u93 93) u127 127),Z1234,Z1234⟩,⟨Z2205,(R (R Z7358 u16 16) u118 118),Z2205,Z2205⟩,Z3237⟩,⟨⟨(R u109 Z657 109),(R (R Z4982 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1480,(R Z6264 u16 16),Z1480,Z1480⟩,(R u109 (R u107 Z2409 107) 109),Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,(R Z5373 u96 96),Z1009,Z1009⟩,⟨Z1881,(R Z6924 u16 16),Z1881,Z1881⟩,Z2677⟩,⟨⟨(R u78 Z284 78),(R Z4384 u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1163,(R (R (R Z5612 u26 26) u90 90) u96 96),Z1163,Z1163⟩,⟨Z2062,Z7230,Z2062,Z2062⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z449 65),Z4793,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5778 u96 96) u127 127),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2236 107),Z7411,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3321⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨Z1586,(R Z6715 u16 16),Z1586,Z1586⟩,(R u49 Z2502 49),Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1031,Z1031⟩,⟨Z1939,Z6959,Z1939,Z1939⟩,(R Z2755 u62 62)⟩,⟨⟨Z334,(R Z4512 u127 127),Z334,Z334⟩,⟨Z1184,(R (R Z5632 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2084,(R Z7309 u16 16),Z2084,Z2084⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 Z522 43),(R (R Z4833 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,Z5832,Z1391,Z1391⟩,⟨(R u107 Z2270 107),(R Z7627 u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3388⟩,⟨⟨(R Z828 u96 96),Z5199,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6766 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2523 49),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z5243 u26 26) u90 90),Z941,Z941⟩,⟨Z1784,(R Z6825 u118 118),Z1784,Z1784⟩,(R u49 Z2588 49)⟩,⟨⟨Z186,(R Z4048 u127 127),Z186,Z186⟩,⟨(R (R Z1089 u86 86) u93 93),(R (R Z5505 u86 86) u127 127),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z2003,(R Z7058 u16 16),Z2003,Z2003⟩,Z2841⟩,⟨⟨(R Z374 u16 16),Z4624,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1212,Z5681,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z611,(R Z4951 u127 127),Z611,Z611⟩,⟨Z1438,(R Z6235 u16 16),Z1438,Z1438⟩,(R u109 Z2323 109),Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z5309 u127 127),Z992,Z992⟩,⟨Z1862,Z6893,Z1862,Z1862⟩,Z2652⟩,⟨⟨(R u65 Z233 65),Z4228,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,(R (R (R Z5597 u26 26) u90 90) u127 127),Z1149,Z1149⟩,⟨Z2047,(R Z7176 u16 16),Z2047,Z2047⟩,Z2885⟩,⟨⟨Z399,(R Z4708 u127 127),Z399,Z399⟩,⟨(R (R Z1249 u86 86) u96 96),(R Z5758 u96 96),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨(R u43 Z2216 43),(R (R Z7373 u16 16) u118 118),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z4986 u26 26) u90 90),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1573,(R Z6288 u16 16),Z1573,Z1573⟩,(R Z2457 u16 16),Z3522⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,⟨Z1018,Z5384,Z1018,Z1018⟩,⟨Z1885,(R (R Z6928 u16 16) u118 118),Z1885,Z1885⟩,Z2681⟩,⟨⟨Z302,(R Z4420 u127 127),Z302,Z302⟩,⟨Z1167,(R (R Z5617 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2068,(R Z7295 u16 16),Z2068,Z2068⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4805 u86 86),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1306 u93 93),Z5790,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2241 107),Z7420,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3328⟩,⟨⟨Z774,Z5033,Z774,Z774⟩,⟨Z1590,Z6723,Z1590,Z1590⟩,(R u113 Z2508 113),Z3581⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨Z1035,(R (R (R (R Z5442 u26 26) u86 86) u90 90) u127 127),Z1035,Z1035⟩,⟨Z1956,Z6968,Z1956,Z1956⟩,(R Z2760 u62 62)⟩,⟨⟨Z341,(R Z4540 u93 93),Z341,Z341⟩,⟨Z1188,(R (R (R Z5637 u26 26) u90 90) u127 127),Z1188,Z1188⟩,⟨Z2088,(R Z7314 u16 16),Z2088,Z2088⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z542 107),(R Z4859 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,(R Z5851 u127 127),Z1397,Z1397⟩,(R u107 Z2274 107),Z3395⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5215 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6772 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2527 49),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R Z5248 u96 96),Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z6844 u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2605 113)⟩,⟨⟨Z190,Z4092,Z190,Z190⟩,⟨(R Z1094 u93 93),(R (R (R Z5520 u26 26) u90 90) u127 127),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2018,(R Z7066 u16 16),Z2018,Z2018⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z379 u16 16),(R Z4648 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1216,(R (R Z5711 u93 93) u96 96),Z1216,Z1216⟩,⟨Z2176,(R Z7341 u16 16),Z2176,Z2176⟩,(R u45 Z3121 45)⟩,⟨⟨Z615,(R Z4959 u86 86),Z615,Z615⟩,⟨Z1459,(R Z6242 u16 16),Z1459,Z1459⟩,(R (R u109 Z2328 109) u110 110),Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R (R Z5344 u26 26) u90 90),Z999,Z999⟩,⟨Z1869,Z6909,Z1869,Z1869⟩,Z2662⟩,⟨⟨Z250,(R Z4252 u127 127),Z250,Z250⟩,⟨Z1154,(R (R (R Z5603 u26 26) u90 90) u93 93),Z1154,Z1154⟩,⟨Z2051,(R Z7182 u16 16),Z2051,Z2051⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨Z403,(R Z4736 u86 86),Z403,Z403⟩,⟨Z1254,(R Z5765 u96 96),Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R Z7381 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z5002 u93 93) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1577,Z6406,Z1577,Z1577⟩,(R (R Z2485 u110 110) u128 128),Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,(R Z5402 u127 127),Z1022,Z1022⟩,⟨Z1889,Z6934,Z1889,Z1889⟩,(R u113 Z2718 113)⟩,⟨⟨Z310,(R (R Z4449 u26 26) u90 90),Z310,Z310⟩,⟨Z1176,(R (R Z5622 u26 26) u90 90),Z1176,Z1176⟩,⟨Z2076,(R Z7300 u16 16),Z2076,Z2076⟩,Z2975⟩,⟨⟨(R u78 Z486 78),(R (R Z4812 u86 86) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1365,Z5811,Z1365,Z1365⟩,⟨(R u43 Z2245 43),(R Z7483 u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3353⟩,⟨⟨(R u78 Z805 78),(R Z5041 u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),Z6735,(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,(R u113 Z2513 113),Z3613⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,⟨Z1040,(R Z5473 u86 86),Z1040,Z1040⟩,⟨Z1965,Z6993,Z1965,Z1965⟩,Z2808⟩,⟨⟨Z347,(R Z4568 u96 96),Z347,Z347⟩,⟨Z1192,(R (R (R Z5642 u26 26) u90 90) u127 127),Z1192,Z1192⟩,⟨Z2092,(R Z7320 u16 16),Z2092,Z2092⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z551 107),(R Z4875 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,(R Z5870 u127 127),Z1412,Z1412⟩,(R u107 Z2278 107),Z3413⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5221 u86 86) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z6777 u16 16),Z1754,Z1754⟩,(R u49 Z2531 49),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R (R Z5267 u93 93) u127 127),Z983,Z983⟩,⟨Z1844,Z6863,Z1844,Z1844⟩,Z2626⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R (R Z5550 u96 96) u127 127),Z1101,Z1101⟩,⟨Z2026,Z7101,Z2026,Z2026⟩,Z2852⟩,⟨⟨Z386,Z4664,Z386,Z386⟩,⟨Z1221,(R (R Z5724 u93 93) u127 127),Z1221,Z1221⟩,⟨Z2196,(R (R Z7349 u16 16) u118 118),Z2196,Z2196⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u45 Z634 45),Z4976,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1463 u90 90),(R Z6250 u16 16),(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z5348 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1876,(R Z6918 u16 16),Z1876,Z1876⟩,Z2673⟩,⟨⟨Z270,Z4296,Z270,Z270⟩,⟨Z1159,(R (R (R Z5608 u26 26) u90 90) u96 96),Z1159,Z1159⟩,⟨Z2057,(R Z7186 u16 16),Z2057,Z2057⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z414 1),(R Z4769 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1278 u26 26),(R Z5771 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2230 107),(R (R Z7388 u16 16) u118 118),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩,⟨⟨(R Z746 u16 16),(R Z5014 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,Z6430,Z1581,Z1581⟩,(R u49 Z2495 49),Z3555⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96),Z1027,Z1027⟩,⟨(R u109 Z1924 109),(R Z6942 u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z328,(R (R (R Z4466 u26 26) u90 90) u127 127),Z328,Z328⟩,⟨Z1180,(R (R Z5627 u26 26) u90 90),Z1180,Z1180⟩,⟨Z2080,(R Z7304 u16 16),Z2080,Z2080⟩,(R Z2996 u90 90)⟩,⟨⟨(R u78 Z503 78),(R (R Z4829 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1387,Z5823,Z1387,Z1387⟩,⟨(R u43 Z2250 43),(R Z7574 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨(R u78 Z814 78),Z5051,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1630,(R Z6748 u16 16),Z1630,Z1630⟩,(R u113 Z2518 113),Z3617⟩⟩,⟨⟨⟨Z166,Z3886,Z166,Z166⟩,⟨Z1050,(R Z5478 u86 86),Z1050,Z1050⟩,⟨Z1976,Z7013,Z1976,Z1976⟩,Z2816⟩,⟨⟨Z351,(R (R Z4588 u96 96) u127 127),Z351,Z351⟩,⟨Z1198,(R (R Z5647 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2097,(R Z7325 u16 16),Z2097,Z2097⟩,Z3076⟩,⟨⟨Z579,(R (R Z4924 u26 26) u90 90),Z579,Z579⟩,⟨Z1420,Z6050,Z1420,Z1420⟩,(R u45 Z2306 45),Z3432⟩,⟨⟨Z906,(R (R Z5235 u26 26) u90 90),Z906,Z906⟩,⟨Z1769,Z6800,Z1769,Z1769⟩,(R u113 Z2552 113),Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21460 ok21460)
