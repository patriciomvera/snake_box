import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566557) (lf 8560172049193664806954) (lf 57349)) (node (lf 30239724216359) (lf 954870333990141982) (lf 30239724216359) (lf 30239724216359)) (node (lf 94300641436780481642561560) (lf 9297978751853001097240) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564270233) (lf 1135023665873649748) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001391241) (lf 3244301) (lf 9445804952201567518828) (lf 92919001391241)) (node (lf 90068884532267569981440010) (lf 1144027568137027662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691307167) (lf 819750793317302300) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906709733) (lf 9371900852629469298742) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059465) (lf 3342661) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221903) (lf 102266125287482) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165191) (lf 864785697058848798) (lf 13893165191) (lf 13893165191)) (node (lf 1135037413930598572) (lf 8559955857719852957704) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852171315) (lf 837753097467166744) (lf 7852171315) (lf 7852171315)) (node (lf 1071970524325265550) (lf 9150395800859894513704) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298276040563618513108) (lf 7010501419716539875348) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 9002866888664269963312) (lf 1204363)) (node (lf 8486322024707362447522) (lf 113262785298510) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1126004372998078618) (lf 7822320290746845429784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 7379562416274619760686) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403045515) (lf 3440927) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 900803498022076440) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371810785588751483038) (lf 1135006070465789980) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16577798375) (lf 9298276008120105762874) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1135002773273673774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 9150395795362336374814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 9445480638052814864392) (lf 7449976937) (lf 7449976937))) (node (node (lf 837756402512576650) (lf 116561319952468) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 134152566751396) (lf 7600770210677578252312) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728659) (lf 9298059825442386935848) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 9445795896623801139220) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 70927023841345) (lf 9002866889763781591090) (lf 13221568645)) (node (lf 26940786647049) (lf 878304194132918326) (lf 26940786647049) (lf 26940786647049)) (node (lf 1423205655862738972) (lf 819741997224149020) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 876647) (lf 7822239241346715402292) (lf 876647) (lf 876647))) (node (node (lf 9731940485) (lf 3260715) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349415) (lf 116557896908828) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362543153) (lf 900825483422728220) (lf 4362543153) (lf 4362543153)) (node (lf 136904835899561) (lf 9150539933640156676168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544936) (lf 864793392700719162) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1663115) (lf 9298023791147809767454) (lf 1663115) (lf 1663115)) (node (lf 13577380159482652917808) (lf 1098953083654176776) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 2080612377) (lf 927848735823216664) (lf 2080612377) (lf 2080612377)) (node (lf 105015642742935) (lf 810742501127651352) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 837768498280611892) (lf 974937) (lf 974937)) (node (lf 113643749955257345633878072) (lf 1044925280483213348) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13355835527) (lf 17249018049) (lf 8560226103384309628990) (lf 13355835527)) (node (lf 128104984289445) (lf 927847087293972544) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705583) (lf 954855485616750620) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925315) (lf 9371900851529957670964) (lf 1925315) (lf 1925315))) (node (node (lf 113811198713999) (lf 3178813) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 1144001176435408926) (lf 34637770711055) (lf 34637770711055)) (node (lf 11953940559313576148996) (lf 1135023662652096540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846282987) (lf 116010288349232) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 102816619585683) (lf 1144024266179592264) (lf 102816619585683) (lf 102816619585683)) (node (lf 129756332327052) (lf 864785697729937448) (lf 129756332327052) (lf 129756332327052)) (node (lf 112434528969722038816768052) (lf 8559955859918876213260) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414891845003001860) (lf 109962102112284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524279136297) (lf 9150368770466037219352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004269683425430) (lf 1144016571477246010) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8523833403) (lf 8560081975002093977638) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 155655) (lf 141304224719085) (lf 8781713122063677227050) (lf 155655)) (node (lf 88859811120682653817520134) (lf 94569274826792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 3959840811) (lf 7600896311467144855576) (lf 3959840811) (lf 3959840811)) (node (lf 680011) (lf 6715425586424339398702) (lf 680011) (lf 680011))) (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 1135043458626453624) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911309471) (lf 927837185984806940) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 7600923351756606799930) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3490121) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015105904783) (lf 116559776448596) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535120453701) (lf 1116987276192055326) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449731119) (lf 738665109437841416) (lf 7449731119) (lf 7449731119))) (node (node (lf 118757524684948) (lf 107212988088350) (lf 118757524684948) (lf 118757524684948)) (node (lf 3825639445) (lf 954846689523630104) (lf 3825639445) (lf 3825639445)) (node (lf 14027448465) (lf 9371765736944066543656) (lf 14027448465) (lf 14027448465)) (node (lf 9298262528114529304756) (lf 9445498659048394145812) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597587) (lf 141304358953151) (lf 8781587024572645507120) (lf 1597587)) (node (lf 1384489) (lf 139651064365182) (lf 1384489) (lf 1384489)) (node (lf 4362559541) (lf 9150512885654113337368) (lf 4362559541) (lf 4362559541)) (node (lf 1040479) (lf 9298023799943902789678) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3195173) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 1134990678645768216) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362592313) (lf 900819985864507420) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 9298059838636526469184) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 864790094165835828) (lf 4362477609) (lf 4362477609)) (node (lf 119310502109321) (lf 7084369466302363254814) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944145) (lf 7231889363602151653384) (lf 7449944145) (lf 7449944145))) (node (node (lf 1946329101) (lf 139648916652158) (lf 1946329101) (lf 1946329101)) (node (lf 34638441930803) (lf 9371657641756916432920) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 9298275998224501112872) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 747687701855387684) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 8658067577) (lf 1153029265336860728) (lf 11074183301)) (node (lf 57727112224777) (lf 1135014320695902262) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356244527) (lf 927828389891653660) (lf 35738356244527) (lf 35738356244527)) (node (lf 942147) (lf 7084387492795500675124) (lf 942147) (lf 942147))) (node (node (lf 1171471) (lf 3162419) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 756691608480841758) (lf 34637904994343) (lf 34637904994343)) (node (lf 12953567408) (lf 1135012667535654940) (lf 12953567408) (lf 12953567408)) (node (lf 1049465172316979368) (lf 9372081009808703979598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283269) (lf 3457393) (lf 117110136283269) (lf 117110136283269)) (node (lf 864788446778294416) (lf 1116994971833925690) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027415693) (lf 7822347315643144585246) (lf 14027415693) (lf 14027415693)) (node (lf 16577896691) (lf 8560145008904202862600) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 1144021517937393688) (lf 303139) (lf 303139)) (node (lf 1107989974220161174) (lf 900814493675225112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974871) (lf 1144013272942362676) (lf 974871) (lf 974871)) (node (lf 136905641238745) (lf 9002866882067200196644) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 40133852209157) (lf 3195139) (lf 9445804926912800079934) (lf 40133852209157)) (node (lf 1044931881915957412) (lf 1116999922857476160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 69823216672799) (lf 95669054717980) (lf 69823216672799) (lf 69823216672799)) (node (lf 1597603) (lf 9150422830154240180278) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955783) (lf 3309885) (lf 113810124955783) (lf 113810124955783)) (node (lf 91277957943850287122169870) (lf 819747500822282280) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490495621) (lf 1144052852273938460) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 1044951124778221630) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 1117009265485086804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 1116987276863143976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 8781587004781436207116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125905692598437) (lf 116561319460892) (lf 125905692598437) (lf 125905692598437)) (node (lf 66524816023605) (lf 6862999526919656341528) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 1116998272247857216) (lf 5973385241) (lf 5973385241)) (node (lf 16980598971) (lf 1071947978161717286) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1138821) (lf 139105000128748) (lf 1044931877552980016) (lf 1138821)) (node (lf 127005338443943) (lf 1135014319756378152) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911276699) (lf 9371783742546483036184) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 6863008546213539004462) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793767399556) (lf 3277077) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129205167055019) (lf 711652313672171544) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866527) (lf 1144009971319816220) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547813) (lf 9371810782835944980538) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 3490127) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131404458746023) (lf 810743600102408238) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874309) (lf 6862972508620426952734) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 9445471630853560107016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080612379) (lf 98965710602275) (lf 2080612379) (lf 2080612379)) (node (lf 3557072917) (lf 6198817661073102192664) (lf 3557072917) (lf 3557072917)) (node (lf 14027399313) (lf 7379562412976084877352) (lf 14027399313) (lf 14027399313)) (node (lf 8523817079) (lf 855765297222058004) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483134469) (lf 1153061709118619886) (lf 9003056039848619868208) (lf 2483134469)) (node (lf 57727112241189) (lf 878307492130979886) (lf 57727112241189) (lf 57727112241189)) (node (lf 8389091381) (lf 9371900836136794882072) (lf 8389091381) (lf 8389091381)) (node (lf 1769680) (lf 9298059828740921819182) (lf 1769680) (lf 1769680))) (node (node (lf 1206980094170578948) (lf 3326245) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 11543904284) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362592313) (lf 1144014369366392860) (lf 4362592313) (lf 4362592313)) (node (lf 8121032777) (lf 9298086860234290741312) (lf 8121032777) (lf 8121032777))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526737) (lf 1135006071808557108) (lf 97318524526737) (lf 97318524526737)) (node (lf 7969930299079227113608) (lf 7084387480700872769566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315726385) (lf 7010555456314998652936) (lf 7315726385) (lf 7315726385))) (node (node (lf 86441664369572064459407374) (lf 94568939978776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855638) (lf 6862945483724127797272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 837765199745728558) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926621122617) (lf 9445498667844487168036) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1105927) (lf 17249067261) (lf 1062977062656868408) (lf 1105927)) (node (lf 57728185999369) (lf 878307492936286266) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211743) (lf 1144001175226662940) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 7379562419573154644020) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3359031) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 819742003264143390) (lf 61027123601455) (lf 61027123601455)) (node (lf 140750441922736) (lf 1117002666804314140) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449976939) (lf 936823494854443016) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3195253) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92487031319406406334308386) (lf 927847086018904128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15906513093) (lf 9371900839435329765406) (lf 15906513093) (lf 15906513093)) (node (lf 16846315699) (lf 8707800026287440527368) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351843) (lf 100066497314844) (lf 1351843) (lf 1351843)) (node (lf 35737953558581) (lf 1135001674298916888) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023641) (lf 1116992774689718326) (lf 2023641) (lf 2023641)) (node (lf 1121531563521933528) (lf 8707800041680603316260) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 8781695128555888640080) (lf 110510650499207)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 96114251527134608856891422) (lf 105564659515420) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 7852597349) (lf 7600923349557583544374) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600770206283894702214) (lf 3277119) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 927833891879370792) (lf 105015240155307) (lf 105015240155307)) (node (lf 14295801989) (lf 7084306415907579953182) (lf 14295801989) (lf 14295801989)) (node (lf 1639378441399517284) (lf 1153049056546455635) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8929061901273685835922) (lf 1144050654458658936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 7379481348182792060968) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028021) (lf 8560081961807954444302) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229502117) (lf 138551552344092) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953443865) (lf 9150395792063801491480) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 954873083708735560) (lf 1777877) (lf 1777877)) (node (lf 16846315707) (lf 8781695105466144456742) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634747998) (lf 7231979457584931782704) (lf 1138823)) (node (lf 127005875364007) (lf 107214867365946) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 9150449835259330035736) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 7084387489496965791790) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3424537) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 810731505474502680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551768223) (lf 900818886352863260) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449944167) (lf 9371873833230728282170) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 900815592649981998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485877828) (lf 6715425577628246376478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696983726) (lf 7010510420318724866056) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671579275) (lf 105564056191040) (lf 10671579275) (lf 10671579275)) (node (lf 134702322573477) (lf 6715326495137909162008) (lf 134702322573477) (lf 134702322573477)) (node (lf 942163) (lf 9298023796645367906344) (lf 942163) (lf 942163)) (node (lf 16712130803) (lf 9445588731040941719572) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630814725) (lf 1148555360443678910) (lf 855781789896474674) (lf 4630814725)) (node (lf 31338833174537) (lf 927848737702264884) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389140509) (lf 756691601501437980) (lf 8389140509) (lf 8389140509)) (node (lf 843877) (lf 9298276001523035996206) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3260711) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693907596) (lf 102264245534748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 532537) (lf 954865381221548060) (lf 532537) (lf 532537)) (node (lf 108807751456828358694338600) (lf 9371900858127027437632) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980840616371454885892) (lf 3195245) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 954863186225037366) (lf 106114751766697) (lf 106114751766697)) (node (lf 1663051) (lf 7379562407478526738462) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 855758700152291336) (lf 7047094321) (lf 7047094321))) (node (node (lf 104464276209814) (lf 864780748853870616) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015642841255) (lf 9150341748868272947224) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109332) (lf 1116988376643207214) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950943288) (lf 7010564478907416199204) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11208302727) (lf 17249067201) (lf 1071986461069115448) (lf 11208302727)) (node (lf 97318121824393) (lf 1116999922454822970) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638576148527) (lf 837761893560287260) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990887) (lf 9371810779537410097204) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 3178809) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810471) (lf 927828394321231902) (lf 61026049810471) (lf 61026049810471)) (node (lf 1630403) (lf 1117005965339246620) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 90165523972132) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 133602945179827) (lf 1144019868133081152) (lf 133602945179827) (lf 133602945179827)) (node (lf 114362766885004) (lf 783720904437121064) (lf 114362766885004) (lf 114362766885004)) (node (lf 68727597867061) (lf 8781695088973470040072) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 55528894308389) (lf 105557411520540) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953558569) (lf 7084333434206809341976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 927843789363068986) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 9445795905419894161444) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 84122371432581) (lf 3547567) (lf 9445804936808404729936) (lf 84122371432581)) (node (lf 10994520702000933650442) (lf 1144024269602144328) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 140200686117051) (lf 136350985551900) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693605) (lf 9371810780636921724982) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842271574514024582) (lf 3195205) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 1144006673993547816) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893181639) (lf 783720903766032414) (lf 13893181639) (lf 13893181639)) (node (lf 16980484325) (lf 9445363544462503018504) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (node (lf 31339638579221) (lf 94568200765464) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071971074416656582) (lf 9371729708147047514152) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104664461525) (lf 8781695092272004923406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412490009117514285188) (lf 864780749256523806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94298575369917379513745432) (lf 7379517368183718068248) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777865) (lf 1117005968829251662) (lf 1777865) (lf 1777865)) (node (lf 8389615733) (lf 9002803834970951778346) (lf 8389615733) (lf 8389615733)))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658419804) (lf 9445615764733333897258) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1116999920575774750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531963) (lf 9371765728147973521432) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1135043457082949752) (lf 16711884953) (lf 16711884953))) (node (node (lf 110511187435657) (lf 3260685) (lf 9445831974898843418734) (lf 110511187435657)) (node (lf 102816082665643) (lf 1117009268907638868) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117039) (lf 837765192095219740) (lf 140200686117039) (lf 140200686117039)) (node (lf 16443580645) (lf 9298276005921082507318) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559503) (lf 3375433) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015105904807) (lf 105564660170816) (lf 105015105904807) (lf 105015105904807)) (node (lf 15503777927) (lf 900814494077878302) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 9445399573259522048008) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 107212585435160) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 864774695634042904) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 7084369471799921393704) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 9002749779680795328532) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1335435) (lf 141304358985967) (lf 9445615768031868780592) (lf 1335435)) (node (lf 8486285992611741450374) (lf 136350985904248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1126004372998013082) (lf 9150485864056349065240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820701) (lf 7600923345159537033262) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3473695) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 927825095786348568) (lf 130304007577771) (lf 130304007577771)) (node (lf 9371810785588483047582) (lf 1144013269854748700) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257863) (lf 7600959383852160712768) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1144009972528431150) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 9297969747952281223198) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952877) (lf 6494019600652427411464) (lf 8657952877) (lf 8657952877))) (node (node (lf 237595) (lf 136352529252472) (lf 237595) (lf 237595)) (node (lf 134152566751380) (lf 7822131139562495524888) (lf 134152566751380) (lf 134152566751380)) (node (lf 1744981) (lf 9150512894450206359592) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 9445804903823055896596) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 8658083961) (lf 1044939574134423608) (lf 10000375941)) (node (lf 57727649128485) (lf 878307492667850806) (lf 57727649128485) (lf 57727649128485)) (node (lf 1423205656265392156) (lf 837756396002066460) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 942183) (lf 9150404814656219037748) (lf 942183) (lf 942183))) (node (node (lf 11611021453) (lf 3457327) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994347) (lf 136349106503708) (lf 34637904994347) (lf 34637904994347)) (node (lf 70922862534705) (lf 927847081589604380) (lf 70922862534705) (lf 70922862534705)) (node (lf 128108474212521) (lf 9371900862525073948744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190661) (lf 3375473) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 900822189719748666) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893197963) (lf 9371810767442782191646) (lf 13893197963) (lf 13893197963)) (node (lf 13577380158383141290032) (lf 1152996279987929096) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 4362330141) (lf 954870333587488792) (lf 4362330141) (lf 4362330141)) (node (lf 135802505322663) (lf 819749700382408728) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 864790096044884020) (lf 729111) (lf 729111)) (node (lf 136905775554793) (lf 1071946878650089508) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 1157564759124410560) (lf 8781587032269226901566) (lf 11208417415)) (node (lf 128104447385737) (lf 927848738507571264) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705567) (lf 1116985074618007580) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 9372080995515052818484) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 3195197) (lf 96217938911371) (lf 96217938911371)) (node (lf 61027123585063) (lf 94569275457576) (lf 61027123585063) (lf 61027123585063)) (node (lf 97926681115941660810297348) (lf 1144030862041055260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 127550328823864) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 133603213631667) (lf 954876380364570702) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 900814494748966952) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 747674507715854348) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10773348927598900822020) (lf 109964249595932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66524279136281) (lf 9297942723055982067736) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 900825490133680192) (lf 1777753) (lf 1777753)) (node (lf 17114833147) (lf 7010564480006927826982) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155659) (lf 1153060609606975724) (lf 9445795908718429044778) (lf 155659)) (node (lf 88859811120685952352403462) (lf 878297596123529256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 3959775259) (lf 7822257240352062128152) (lf 3959775259) (lf 3959775259)) (node (lf 1007699) (lf 7084360467899201519662) (lf 1007699) (lf 1007699))) (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 1144052854756982908) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866551) (lf 954858784151683100) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 7822284280641524072506) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3359055) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458746027) (lf 136350985748600) (lf 131404458746027) (lf 131404458746027)) (node (lf 57729259987013) (lf 1135001674701570078) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 7674584199774221926408) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 11544060048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7852204085) (lf 1116976278524887064) (lf 7852204085) (lf 7852204085)) (node (lf 14027448521) (lf 7084387486198430908456) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040562678857908) (lf 801722101290909716) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7158066364012550996100) (lf 141304358887615) (lf 9445669811227397324848) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 878300895061114926) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362559517) (lf 9371873814539030609944) (lf 4362559517) (lf 4362559517)) (node (lf 778271) (lf 9371810776238875213870) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1143997877900525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 532543) (lf 954863182198259740) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 9371846814931498893376) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430824) (lf 900818891184865332) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 128106595131529) (lf 7822239229252087496734) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 7674611221371986198536) (lf 7449944113) (lf 7449944113))) (node (node (lf 6241361933) (lf 139651064135806) (lf 6241361933) (lf 6241361933)) (node (lf 31339772796967) (lf 774711505085333528) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9372062974519473537064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363702) (lf 8560036937906308562980) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221666949) (lf 70926889590849) (lf 1044949469739221048) (lf 13221666949)) (node (lf 31339370061833) (lf 1144014371850010678) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244511) (lf 954849988058529820) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 9150422829054728552500) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3195187) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 94568604368926) (lf 26941189316623) (lf 26941189316623)) (node (lf 140750441922736) (lf 1144019866924613660) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020816129196200) (lf 9298276022413756923988) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 810731505810817156) (lf 3482023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 1135009370343440442) (lf 1466419) (lf 1466419)) (node (lf 15906463941) (lf 9371873817837565493278) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 7674728314962298044424) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 107212987154460) (lf 319523) (lf 319523)) (node (lf 1107986125593821334) (lf 927836091439497240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 837769597792239670) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303956185305) (lf 9445588739837034741796) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 9445831948510564352062) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 1135012670153392192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 69823216607263) (lf 98967589650460) (lf 69823216607263) (lf 69823216607263)) (node (lf 8929278100447367282850) (lf 9297996782744185028662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113811198697607) (lf 3326269) (lf 113811198697607) (lf 113811198697607)) (node (lf 91277957943850287122137102) (lf 837761899331797032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 125908377215173) (lf 774711505487986718) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 1062965523287736382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 8929061901273753084066) (lf 1135023663994601556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 1135001675372658728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576181) (lf 9445777877827245113356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517145063557) (lf 136350381572124) (lf 99517145063557) (lf 99517145063557)) (node (lf 31339638497305) (lf 7084360455804573614104) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901705) (lf 1135012670757371968) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 1153012772662345766) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204357) (lf 140754468897004) (lf 1062946276330897456) (lf 1204357)) (node (lf 100616656707719) (lf 95669055676462) (lf 100616656707719) (lf 100616656707719)) (node (lf 138001528610995) (lf 7379562404179991855128) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 7084369475098456277038) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3293461) (lf 1138699) (lf 1138699)) (node (lf 129205167022219) (lf 756688309945958424) (lf 129205167022219) (lf 129205167022219)) (node (lf 105015642808479) (lf 819754091852234780) (lf 105015642808479) (lf 105015642808479)) (node (lf 15369543845) (lf 7822320309438543102010) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256140) (lf 3375445) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384938639) (lf 819750799357165614) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535120437257) (lf 7084333437505344225310) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 6272640657369000624136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3959660571) (lf 98966986424372) (lf 3959660571) (lf 3959660571)) (node (lf 7852171301) (lf 774706007527112728) (lf 7852171301) (lf 7852171301)) (node (lf 1712273) (lf 7600923341861002149928) (lf 1712273) (lf 1712273)) (node (lf 8121147495) (lf 1044916484390191124) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630618117) (lf 1153061709118619838) (lf 9445777897618454413360) (lf 4630618117)) (node (lf 31339370061863) (lf 1135014320159031342) (lf 31339370061863) (lf 31339370061863)) (node (lf 8389091357) (lf 9298275989428408090648) (lf 8389091357) (lf 8389091357)) (node (lf 2097368) (lf 9150512897748741242926) (lf 2097368) (lf 2097368))) (node (node (lf 147336437276682) (lf 3162407) (lf 147336437276682) (lf 147336437276682)) (node (lf 792728653582860428) (lf 95667175669788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 70922862583865) (lf 864793387331960860) (lf 70922862583865) (lf 70922862583865)) (node (lf 8121032745) (lf 9371873836529263165504) (lf 8121032745) (lf 8121032745))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 1144013271063314484) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560226109437932765320) (lf 7822257243650597011486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657936433) (lf 7674638242969750470664) (lf 8657936433) (lf 8657936433))) (node (node (lf 105014032031887) (lf 878301993096364056) (lf 105014032031887) (lf 105014032031887)) (node (lf 93696104703966975552176150) (lf 7084306412609045069848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 864786797510000686) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 792723698129174564) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 141304359002305) (lf 1071984262045827128) (lf 2617368583)) (node (lf 97318121824421) (lf 900827140340645946) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956087) (lf 94569274605596) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 7822284277342989189172) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3424567) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 837756401773658142) (lf 61026184060943) (lf 61026184060943)) (node (lf 17181450416) (lf 1135017065582231580) (lf 17181450416) (lf 17181450416)) (node (lf 8255283307) (lf 950373879711924232) (lf 8255283307) (lf 8255283307))) (node (node (lf 954862087049461892) (lf 3228021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92487031301390908245950482) (lf 954868683783176256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027366541) (lf 9298275992726942973982) (lf 14027366541) (lf 14027366541)) (node (lf 9224480056519836713138) (lf 8781587002582412951560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 107214597963804) (lf 1368227) (lf 1368227)) (node (lf 31339772813353) (lf 1144008873553674264) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777815) (lf 1135007173199233078) (lf 1777815) (lf 1777815)) (node (lf 1153058410315186392) (lf 8781587017975575740452) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 9003056057440805912656) (lf 92919001325703)) (node (lf 32438747488267) (lf 927851487487967304) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691405495) (lf 109962706092060) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 7822284278442500816950) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842263877932630150) (lf 3350935) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 954855489643642920) (lf 97318524510351) (lf 97318524510351)) (node (lf 8412670170696942895236) (lf 7379454321087469649950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484331) (lf 1099009165123027054) (lf 16980484331) (lf 16980484331))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1144052853481914492) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 7822203205952626606120) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205973) (lf 1044913185855307790) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125906229436549) (lf 139648916504604) (lf 125906229436549) (lf 125906229436549)) (node (lf 66524816023593) (lf 9297969744653746339864) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 1117002670294368328) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 9445777892120896274470) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634616894) (lf 7674701315354766327856) (lf 1204359)) (node (lf 127005338427527) (lf 105564660326464) (lf 127005338427527) (lf 127005338427527)) (node (lf 138001260109995) (lf 9298023787849274884120) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 7822257252446690033710) (lf 1663131) (lf 1663131))) (node (node (lf 10403029131) (lf 3490073) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 819738704729260056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7084410014100092207262) (lf 927840484519739420) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047274535) (lf 9150539925943575281722) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (node (lf 8781442908838841073806) (lf 927837190414254126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135754527527676485877768) (lf 6862999530218191224862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1076488969238724782) (lf 7674593206973476683784) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12550660251) (lf 107215269789760) (lf 12550660251) (lf 12550660251)) (node (lf 134702322573461) (lf 6862900447727854010392) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 9371810772940340330536) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 8560226080294565445652) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9463472261) (lf 2105473) (lf 1071954575231483954) (lf 9463472261)) (node (lf 57728185999399) (lf 1144013272338382900) (lf 57728185999399) (lf 57728185999399)) (node (lf 8389042205) (lf 94568603435036) (lf 8389042205) (lf 8389042205)) (node (lf 876645) (lf 9372062977818008420398) (lf 876645) (lf 876645))) (node (node (lf 9731940491) (lf 3162411) (lf 9731940491) (lf 9731940491)) (node (lf 1062944631225090188) (lf 105562780467228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8657575993) (lf 1116994970222805020) (lf 8657575993) (lf 8657575993)) (node (lf 136904835915977) (lf 9298276011418640646208) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840616371656237060) (lf 3244397) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318390276241) (lf 1116992772810670134) (lf 97318390276241) (lf 97318390276241)) (node (lf 7181295691) (lf 7600923336363444011038) (lf 7181295691) (lf 7181295691)) (node (lf 13577380159482921549904) (lf 936823494652919816) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 104464276209806) (lf 864774695835664408) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015642841239) (lf 9297915701458217795608) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 1135002775152721966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950812216) (lf 8781451909986754379812) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355786375) (lf 17249050873) (lf 1153055653616320568) (lf 13355786375)) (node (lf 128104984289447) (lf 1135014320964337722) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148511) (lf 864783491727163420) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 7822320306140008218676) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431687) (lf 3211577) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770743823) (lf 954849992085504030) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663171) (lf 1135020364117164060) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 950356289538883622) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 102816485367955) (lf 954873081829687368) (lf 102816485367955) (lf 102816485367955)) (node (lf 1062963874826322060) (lf 810742502201393192) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 66528305913909) (lf 9445777875628221857800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10773132748219717271556) (lf 105564055535644) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35737953558553) (lf 7379481339386699038744) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 954865387127341114) (lf 2023623) (lf 2023623)) (node (lf 8389615731) (lf 9445804912619148918820) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 8781713156148537688168) (lf 92918464454789)) (node (lf 10994736881380318601250) (lf 954876383787122766) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 106115691372719) (lf 138550008840220) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852564549) (lf 7822320307239519846454) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3227973) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221927) (lf 95669055520814) (lf 131403519221927) (lf 131403519221927)) (node (lf 15503794375) (lf 810742501530304542) (lf 15503794375) (lf 15503794375)) (node (lf 139104127590573) (lf 639585917635510280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 64325255864371) (lf 783709901133414424) (lf 64325255864371) (lf 64325255864371)) (node (lf 936862535504150670) (lf 7084360464600666636328) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664461493) (lf 9445795893325266255886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526037914533249156) (lf 878307491057238046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94300641436780481776877608) (lf 7600878297068635340824) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2040025) (lf 1135020367338766414) (lf 2040025) (lf 2040025)) (node (lf 8658067573) (lf 1044928579018096682) (lf 8658067573) (lf 8658067573)))))) (node (node (node (node (node (lf 155653) (lf 141304224768245) (lf 8560226092389193351210) (lf 155653)) (node (lf 88859811120685952419553314) (lf 1135014319085289502) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228341811) (lf 7084387477402337886232) (lf 4228341811) (lf 4228341811)) (node (lf 778333) (lf 1144050656337707128) (lf 778333) (lf 778333))) (node (node (lf 110512261177481) (lf 3293453) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218878664843) (lf 1135023667417153620) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200686117023) (lf 864786790262095900) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241477) (lf 9372080996614564446262) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3424585) (lf 97316510998665) (lf 97316510998665)) (node (lf 96218744414351) (lf 109962706681928) (lf 96218744414351) (lf 96218744414351)) (node (lf 8486430125394151096454) (lf 927836091842150430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 6125057697579801018376) (lf 8523735119) (lf 8523735119))) (node (node (lf 84122707067016) (lf 10939924508) (lf 84122707067016) (lf 84122707067016)) (node (lf 64324987412517) (lf 900803493189877784) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 7822239234749645635624) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618382004) (lf 6494001592850987663380) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1597579) (lf 141304358985919) (lf 8560226095687728234544) (lf 1597579)) (node (lf 8486322021408760414342) (lf 136352529481848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1126002723126591642) (lf 9371846792941266337816) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 7822284274044454305838) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3490079) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 954846693550620696) (lf 95119232770189) (lf 95119232770189)) (node (lf 9371806279240076607646) (lf 837769590141796380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638257831) (lf 7822320312737077985344) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 3288719401) (lf 819754097892048948) (lf 3288719401) (lf 3288719401)) (node (lf 128107132035269) (lf 9371756724247253647390) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976913) (lf 765686707202113544) (lf 7449976913) (lf 7449976913))) (node (node (lf 237589) (lf 138549405024380) (lf 237589) (lf 237589)) (node (lf 134152566636692) (lf 9150296712871999160344) (lf 134152566636692) (lf 134152566636692)) (node (lf 64327135043605) (lf 9150539916047970631720) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 9445831925420820168724) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 70927023808577) (lf 1071961172301299768) (lf 11074117765)) (node (lf 31338833158153) (lf 927848737836482614) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564735) (lf 864777994168942620) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9297978767246163886132) (lf 843843) (lf 843843))) (node (node (lf 11610988677) (lf 3178801) (lf 11610988677) (lf 11610988677)) (node (lf 26941189349391) (lf 138548129792028) (lf 26941189349391) (lf 26941189349391)) (node (lf 8657575993) (lf 954868679756480540) (lf 8657575993) (lf 8657575993)) (node (lf 1117020816129425608) (lf 9150539936938691559502) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108257235077) (lf 3408241) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 927843787484020794) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027415749) (lf 7822320294045380313118) (lf 14027415749) (lf 14027415749)) (node (lf 1990771) (lf 7231979435594699227144) (lf 1990771) (lf 1990771))) (node (node (lf 4362330137) (lf 1116999920173121560) (lf 4362330137) (lf 4362330137)) (node (lf 855784546461073558) (lf 837764098891923480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 954862088592457780) (lf 974919) (lf 974919)) (node (lf 141303956300009) (lf 1098968476816965668) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 8781695118660283990078) (lf 13356032135)) (node (lf 128104984289417) (lf 954870336271843392) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638307647519) (lf 1134999473395925020) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 7084387493895012302902) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955787) (lf 3244349) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049777679) (lf 783718703803252776) (lf 61026049777679) (lf 61026049777679)) (node (lf 11953940565910645915652) (lf 1135043453861691420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 130856044576824) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282175639) (lf 3506553) (lf 12282175639) (lf 12282175639)) (node (lf 133602945163411) (lf 1117005966950203470) (lf 133602945163411) (lf 133602945163411)) (node (lf 61028197556239) (lf 927836092513239080) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187076642734132) (lf 1152998479011184652) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99517413531813) (lf 113262784528412) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953542185) (lf 9371729699350954491928) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 927847087897952320) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 855775192826708006) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140754468946164) (lf 9445804915917683802154) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 878304193193394216) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576115755) (lf 9150422813661565763608) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 7379508373079091216430) (lf 1007691) (lf 1007691))) (node (node (lf 7379454317793297612932) (lf 3195157) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129204227498123) (lf 1144052856904466556) (lf 129204227498123) (lf 129204227498123)) (node (lf 105015911243935) (lf 1116988373152940060) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906676901) (lf 9150449853951027707962) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 3440975) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403384971407) (lf 138550009004156) (lf 131403384971407) (lf 131403384971407)) (node (lf 40136939708425) (lf 1144008873956327454) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485263) (lf 8560027915313891016712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118757524684936) (lf 13087637648) (lf 118757524684936) (lf 118757524684936)) (node (lf 31339638464533) (lf 1134990677302804504) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 7379535391378320605224) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 7010564470111323176980) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 140204578824383) (lf 8707908134668730171440) (lf 1089541)) (node (lf 31338833174565) (lf 878304193596047406) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389140539) (lf 9150539907251877609496) (lf 8389140539) (lf 8389140539)) (node (lf 17248755921) (lf 7822320302841473335342) (lf 17248755921) (lf 17248755921))) (node (node (lf 1155085) (lf 3260709) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 86871082516508) (lf 130304007577765) (lf 130304007577765)) (node (lf 8657575999) (lf 1116992771199516700) (lf 8657575999) (lf 8657575999)) (node (lf 15503777959) (lf 7822347334334842257472) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3162467) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 954862086713409588) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035209) (lf 9297978755151535980574) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 8560054936911655288840) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302559) (lf 107212584484888) (lf 1302559) (lf 1302559)) (node (lf 34638441930791) (lf 6420223625954293252120) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 810743601981456430) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 8658067521) (lf 1062963868517138488) (lf 13221798021)) (node (lf 57728186064937) (lf 1144021519950659638) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956091) (lf 1116979577059786780) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 9297996781644673400884) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3227955) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060967) (lf 783713206245113886) (lf 61026184060967) (lf 61026184060967)) (node (lf 17181450430) (lf 927851479636181020) (lf 17181450430) (lf 17181450430)) (node (lf 1117020815994978472) (lf 9372062998708729348180) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954846693886673028) (lf 3506545) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439284441139) (lf 1144016569598197818) (lf 32439284441139) (lf 32439284441139)) (node (lf 13624713357) (lf 9150539910550412492830) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 8781532959386884407304) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 95668450738204) (lf 352291) (lf 352291)) (node (lf 1107989974220062870) (lf 954857689203769368) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 864791195556511798) (lf 1777875) (lf 1777875)) (node (lf 1153058410315284712) (lf 9445615761434799013924) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 9445795923012080205892) (lf 84122371432583)) (node (lf 1044931881915957384) (lf 1135014321366990912) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 96111964126363120197550110) (lf 100067101294620) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 9371783759039157452854) (lf 1876069) (lf 1876069))) (node (node (lf 113811198828687) (lf 3162431) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 864783497096069160) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117111478853765) (lf 6641584558137745408030) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 1071972722542493758) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3375485) (lf 12282224791) (lf 12282224791)) (node (lf 8929043885775664726162) (lf 1144030863249358932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858300559) (lf 1144008874627416104) (lf 114912858300559) (lf 114912858300559)) (node (lf 134706483601589) (lf 9445831921022773657612) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229469349) (lf 136352529055772) (lf 125906229469349) (lf 125906229469349)) (node (lf 66524279119913) (lf 7379508360984463310872) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973286937) (lf 1144019870012129344) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 8560145025396877279270) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1071953475719856176) (lf 1335429)) (node (lf 127005875314855) (lf 107214062059566) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911211163) (lf 7600923333064909127704) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 9150404811357684154414) (lf 2056403) (lf 2056403))) (node (node (lf 2885787659) (lf 3375385) (lf 2885787659) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 94568201715736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833775) (lf 837768490630152220) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074085041038983332) (lf 9150485882748046737466) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256136) (lf 3391829) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458745999) (lf 837765197866680366) (lf 131404458745999) (lf 131404458745999)) (node (lf 57729259970569) (lf 9150368773764572102686) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773255855) (lf 6494001586253917896712) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3959676955) (lf 102265521307706) (lf 3959676955) (lf 3959676955)) (node (lf 7852171285) (lf 6420178589958019465240) (lf 7852171285) (lf 7852171285)) (node (lf 14027399313) (lf 7822284270745919422504) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 1098959680723943444) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 1153061709118554302) (lf 8781713125362212110384) (lf 2483200005)) (node (lf 26940786663433) (lf 878304193998700596) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362510365) (lf 9372062965723380514840) (lf 4362510365) (lf 4362510365)) (node (lf 2097360) (lf 9298086850338686091310) (lf 2097360) (lf 2097360))) (node (node (lf 1206980094170578948) (lf 3211559) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1062946280693907620) (lf 98965710602268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362592305) (lf 900822184887795740) (lf 4362592305) (lf 4362592305)) (node (lf 7047028777) (lf 9150539929242110165056) (lf 7047028777) (lf 7047028777))) (node (node (lf 83417800140907063963435012) (lf 3260777) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524493969) (lf 837769595913191478) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560262142083443769480) (lf 9297996769550045495326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315529777) (lf 8560081958509419560968) (lf 7315529777) (lf 7315529777))) (node (node (lf 105014031999119) (lf 878304192119652376) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407757334) (lf 7379454317788934766616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 900815594529030190) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926621024313) (lf 8560081973902582349860) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9597689991) (lf 17249067257) (lf 1099005860212703288) (lf 9597689991)) (node (lf 92919941079177) (lf 927848738104918074) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956079) (lf 810740295393411100) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876131) (lf 9150449850652492824628) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431691) (lf 3506487) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637770743847) (lf 864777999537930270) (lf 34637770743847) (lf 34637770743847)) (node (lf 565315) (lf 1144024264971190300) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 936823495659749384) (lf 7315742795) (lf 7315742795))) (node (node (lf 954862087250813060) (lf 3277173) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816619602099) (lf 1116998270368809024) (lf 102816619602099) (lf 102816619602099)) (node (lf 15906414733) (lf 9372062969021915398174) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 9002947931467330224136) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 102265520603164) (lf 1400995) (lf 1400995)) (node (lf 31339772813337) (lf 6715398552731947221016) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728711) (lf 1144014372453990454) (lf 1728711) (lf 1728711)) (node (lf 1153058410180968664) (lf 9445777891021384646692) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 9445777915210640457808) (lf 110511187370119)) (node (lf 58827831894059) (lf 954873085252239432) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405487) (lf 113261241024540) (lf 106115691405487) (lf 106115691405487)) (node (lf 7852630117) (lf 9150449851752004452406) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574581174410) (lf 3547567) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221931) (lf 1116985076229275688) (lf 131403519221931) (lf 131403519221931)) (node (lf 1630279) (lf 9150341752166807830558) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1153052355081388115) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910025) (lf 3359103) (lf 1677910025) (lf 1677910025)) (node (lf 3825639475) (lf 711652306021744664) (lf 3825639475) (lf 3825639475)) (node (lf 131405532717199) (lf 9150368779262130241576) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 8781505941087655018510) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6641602578041397330052) (lf 139651063988252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66524816023577) (lf 9371756720948718764056) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 1135017068803883080) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 9445795906519405789222) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1335431) (lf 115457138711704186097745982) (lf 8560145030894435418160) (lf 1335431)) (node (lf 127005875298439) (lf 107215270019136) (lf 127005875298439) (lf 127005875298439)) (node (lf 855786745484361882) (lf 9371810764144247308312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 9297996778346138517550) (lf 2056347) (lf 2056347))) (node (node (lf 11476770955) (lf 3522841) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 837753103238774808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588751548590) (lf 954862082686615580) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449927719) (lf 9298113878533520130106) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 954858788178526254) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99135754527527676485861384) (lf 7084360459103108497438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696787118) (lf 8560036922513145774088) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12550627475) (lf 113262785069134) (lf 12550627475) (lf 12550627475)) (node (lf 134702322458773) (lf 7084261376612771282968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 7822320299542938452008) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 8781695095570539806740) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 70927023841401) (lf 1098976173398360114) (lf 10000343173)) (node (lf 57727112241161) (lf 1144021519816441908) (lf 57727112241161) (lf 57727112241161)) (node (lf 1423172670513905692) (lf 783713199668314140) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 942181) (lf 9372080992216517935150) (lf 942181) (lf 942181))) (node (node (lf 11610988683) (lf 3195179) (lf 11610988683) (lf 11610988683)) (node (lf 1062946280693858444) (lf 109960827043868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 532529) (lf 1135009369000722460) (lf 532529) (lf 532529)) (node (lf 136904835915945) (lf 9372062987713613070400) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190675) (lf 3260781) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 1135007171320184886) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 7822284265248361283614) (lf 1695947) (lf 1695947)) (node (lf 13577380159482921549872) (lf 1044909887320424456) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 104464276177038) (lf 878307490654584856) (lf 104464276177038) (lf 104464276177038)) (node (lf 135802505322675) (lf 9371702677753190219800) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098995421161226388) (lf 1144009974407479342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643491687329514818043960) (lf 9002812838871671652388) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10134610055) (lf 141304224751809) (lf 7674728344649111994430) (lf 10134610055)) (node (lf 128104447402121) (lf 1144021520219095098) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705591) (lf 900812289282998300) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 9150485879449511854132) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 3277113) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585067) (lf 1116979578671136798) (lf 61027123585067) (lf 61027123585067)) (node (lf 1613893) (lf 1144027563506122780) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 116009617260582) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 3408249) (lf 3691241495) (lf 3691241495)) (node (lf 133603213615283) (lf 1117002668415320136) (lf 133603213615283) (lf 133603213615283)) (node (lf 129756332376204) (lf 819749701456150568) (lf 129756332376204) (lf 129756332376204)) (node (lf 68727329169461) (lf 9445795890026731372552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348927599102173218) (lf 105557613084700) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 66524816023607) (lf 7600842268271616311320) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 1116994973712973882) (lf 1630359) (lf 1630359)) (node (lf 8389615723) (lf 7010528451209908797478) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 92919001325701) (lf 3178765) (lf 9445804950002544263272) (lf 92919001325701)) (node (lf 10994736874783047434250) (lf 1117005970372755534) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106115691372703) (lf 139649520484380) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564517) (lf 7822347328837284118582) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3260741) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 98967590404148) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512007) (lf 819749700785061918) (lf 13490512007) (lf 13490512007)) (node (lf 15906676909) (lf 7674485120582419595272) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410057) (lf 3473791) (lf 3825410057) (lf 3825410057)) (node (lf 3557187621) (lf 810731499300290584) (lf 3557187621) (lf 3557187621)) (node (lf 1071971074416656526) (lf 7379508369780556333096) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104664330421) (lf 6567779561946705330196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 900827138461597726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94300641436780481776877592) (lf 7822239225953552613400) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1777817) (lf 1144027566593523790) (lf 1777817) (lf 1777817)) (node (lf 8658067565) (lf 9445588743135569625130) (lf 8658067565) (lf 8658067565)))))) (node (node (node (node (node (lf 90119) (lf 139105067245805) (lf 8781695107665167712298) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1144021518340046878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341803) (lf 7379535382582227583000) (lf 4228341803) (lf 4228341803)) (node (lf 1007709) (lf 1144052855360962684) (lf 1007709) (lf 1007709))) (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 1144030866671910996) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015911309487) (lf 900815587817930780) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638241445) (lf 7379562422871689527354) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3457353) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971431) (lf 113261241565262) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646665) (lf 954857689606422558) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 6493992579054663139336) (lf 8523735087) (lf 8523735087))) (node (node (lf 972861642219094152) (lf 13087408156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639461) (lf 927825091356753944) (lf 3825639461) (lf 3825639461)) (node (lf 1712335) (lf 9150404808059149271080) (lf 1712335) (lf 1712335)) (node (lf 9150688575524852891828) (lf 9445480644649884631060) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1335443) (lf 141304358953199) (lf 8707800048277673082928) (lf 1335443)) (node (lf 8486322024707295297670) (lf 139649520787582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224227823600260169882) (lf 7822347312344609701912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 9150449847353957941294) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3178789) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 1116976280136253464) (lf 130303739125925) (lf 130303739125925)) (node (lf 1581121) (lf 864791188308672540) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 9150485886046581620800) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 837768496401563700) (lf 4362477615) (lf 4362477615)) (node (lf 128107668906181) (lf 6863008537417445982238) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976881) (lf 7010528434717234380808) (lf 7449976881) (lf 7449976881))) (node (node (lf 237581) (lf 138551552508028) (lf 237581) (lf 237581)) (node (lf 1499191) (lf 9297870665461944008728) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9371900844932887904296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 6494001601647080685604) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 8658083905) (lf 1153025966801928248) (lf 13221601413)) (node (lf 57728185999397) (lf 954870335600754742) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244535) (lf 900806791724777500) (lf 35738356244535) (lf 35738356244535)) (node (lf 942187) (lf 9371765743541136310324) (lf 942187) (lf 942187))) (node (node (lf 774698310208405636) (lf 3211569) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060971) (lf 139647641436188) (lf 61026184060971) (lf 61026184060971)) (node (lf 141300197744817) (lf 1116998268757737500) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129425576) (lf 9371900865823608832078) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912512144) (lf 954865385248292922) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15906513099) (lf 9150485867354883948574) (lf 15906513099) (lf 15906513099)) (node (lf 7852679219) (lf 7674701293364533772296) (lf 7852679219) (lf 7852679219))) (node (node (lf 4362313753) (lf 1135014318682636312) (lf 4362313753) (lf 4362313753)) (node (lf 1107989974220161190) (lf 864785696656195608) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 581655) (lf 1116991675178090548) (lf 581655) (lf 581655)) (node (lf 141303956283625) (lf 1153011673150717988) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1122313) (lf 3187075) (lf 9445795919713545322558) (lf 1122313)) (node (lf 792726454291169416) (lf 1116998271643877440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 69823216672815) (lf 1144006672784883740) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 7822257256844736544822) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3277117) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585039) (lf 810740301567524904) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295834821) (lf 1144050653250650140) (lf 14295834821) (lf 14295834821)) (node (lf 16846250155) (lf 1044939574134595646) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 133603213598867) (lf 1135020365459718222) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465414) (lf 954857690277511208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320661) (lf 8560226075896518934540) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95119098552453) (lf 116559171977244) (lf 95119098552453) (lf 95119098552453)) (node (lf 35737953542169) (lf 6715425574329711493144) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 954868685662224448) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 1044926379994841126) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1106053) (lf 140754468946156) (lf 936845484885475376) (lf 1106053)) (node (lf 96218610196615) (lf 878307491728326696) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015911276715) (lf 9297996766251510611992) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 9297969756748374245422) (lf 1007643) (lf 1007643))) (node (node (lf 7379454317793767399558) (lf 3227925) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102816082649227) (lf 83572547616792) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866543) (lf 1135002771930857500) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443547845) (lf 9298023806540972556346) (lf 16443547845) (lf 16443547845))) (node (node (lf 936828446616682632) (lf 3457359) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015105872015) (lf 139649520631934) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259986953) (lf 6715398556030482104350) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 8781388844198808289288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118757524668552) (lf 107214061830190) (lf 118757524668552) (lf 118757524668552)) (node (lf 64325255864357) (lf 1143997876691763224) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712329) (lf 9150422822457658785832) (lf 1712329) (lf 1712329)) (node (lf 8121147507) (lf 9002812830075578630164) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 8781695110963702595632) (lf 1409392645)) (node (lf 22542605918217) (lf 864786796906020910) (lf 22542605918217) (lf 22542605918217)) (node (lf 3959857181) (lf 9298113859841822457880) (lf 3959857181) (lf 3959857181)) (node (lf 17181638864) (lf 9150485876150976970798) (lf 17181638864) (lf 17181638864))) (node (node (lf 1206980094170578948) (lf 3309861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 92368640737308) (lf 130304007577741) (lf 130304007577741)) (node (lf 35738356228145) (lf 1135007169977434140) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 9150512907644345892928) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 1116991673299042356) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443769540) (lf 9371765731446508404766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726417) (lf 792708304966385672) (lf 7315726417) (lf 7315726417))) (node (node (lf 4228112399) (lf 878288798956634136) (lf 4228112399) (lf 4228112399)) (node (lf 34638307680295) (lf 6715371531134182948888) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 819750801236213806) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926621122665) (lf 9445480653445977653284) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7231862348606289805445) (lf 8658034753) (lf 1071971067906097208) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 864793393975787578) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356211759) (lf 1134993975837704220) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 9371783757939645825076) (lf 1925349) (lf 1925349))) (node (node (lf 81605370723245044522893318) (lf 3277107) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 810734804009386014) (lf 34637904994319) (lf 34637904994319)) (node (lf 140750441922736) (lf 954873077803057180) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925227) (lf 9372081032898448162936) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 3178869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 92484965266054652776169490) (lf 900825488254632000) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15906463885) (lf 9298113863140357341214) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 8560226073697495678984) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 98966985670684) (lf 417827) (lf 417827)) (node (lf 9076653868811560468630) (lf 1116987275789402136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 927841590339813430) (lf 1777863) (lf 1777863)) (node (lf 1153058410315284696) (lf 8560226089090658467876) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 8707908152260916215888) (lf 92918464454791)) (node (lf 1044931881915941000) (lf 1144019869408149568) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 96114251527134608856891438) (lf 102266124582940) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7315726437) (lf 7379562420672666271798) (lf 7315726437) (lf 7315726437))) (node (node (lf 6420178585566483398790) (lf 3211583) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 900812294115098664) (lf 97318524510375) (lf 97318524510375)) (node (lf 15369674949) (lf 6862945487022662680606) (lf 15369674949) (lf 15369674949)) (node (lf 8389501029) (lf 1071984262045827155) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282159239) (lf 3391869) (lf 12282159239) (lf 12282159239)) (node (lf 8929061900174174208146) (lf 1135043455203901560) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405666967751) (lf 7084333443002902364200) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028053) (lf 9445471634152094990350) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517413499013) (lf 138549404860444) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524279119897) (lf 7822230218754297856024) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 927851485944463432) (lf 8120901657) (lf 8120901657)) (node (lf 17114816699) (lf 8781505954281794551846) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597573) (lf 70927023726655) (lf 1098975073886732336) (lf 1597573)) (node (lf 100617059360903) (lf 102266125443130) (lf 100617059360903) (lf 100617059360903)) (node (lf 138001528610987) (lf 7822284261949826400280) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 9297978763947629002798) (lf 1728667) (lf 1728667))) (node (node (lf 2885804043) (lf 3408153) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695816810658) (lf 783709907710230552) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833759) (lf 864790088797028380) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 7822347331036307374138) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3473749) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7010555477762724118670) (lf 864786795630952494) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 9297942726354516951070) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983758) (lf 747672308692598792) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579283) (lf 107214867136570) (lf 10671579283) (lf 10671579283)) (node (lf 99517816152213) (lf 6641539518842936737816) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 9150449844055423057960) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 1153002877057695764) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 1153061708850118846) (lf 9445804919216218685488) (lf 4630683653)) (node (lf 57727649128487) (lf 864790095440904244) (lf 57727649128487) (lf 57727649128487)) (node (lf 8389140533) (lf 9372080980121890029592) (lf 8389140533) (lf 8389140533)) (node (lf 17181638864) (lf 9150539919346505515054) (lf 17181638864) (lf 17181638864))) (node (node (lf 147336437276676) (lf 3227943) (lf 147336437276676) (lf 147336437276676)) (node (lf 8707655931444491223180) (lf 100065222246428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4362543153) (lf 927843783054671900) (lf 4362543153) (lf 4362543153)) (node (lf 66527500509225) (lf 9298113881832055013440) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840614172431630340) (lf 3178861) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783057) (lf 864791193677463606) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262142083443753096) (lf 9371783745845017919518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657903665) (lf 7674647250169005228040) (lf 8657903665) (lf 8657903665))) (node (node (lf 87421510402190) (lf 864774695634100248) (lf 87421510402190) (lf 87421510402190)) (node (lf 93696104730988573316399126) (lf 7822176175558769311768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972894631594852500) (lf 954858790057574446) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445950943320) (lf 801730897383931940) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 10134560903) (lf 141304358969537) (lf 1153049056546455608) (lf 10134560903)) (node (lf 128104447402149) (lf 954870335869190202) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956063) (lf 819747494782369820) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 9298023803242437673012) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3522871) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 900806796556959774) (lf 25841409253391) (lf 25841409253391)) (node (lf 1614019) (lf 954876376337989660) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1071972719321268238) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 3342709) (lf 1237015) (lf 1237015)) (node (lf 100617462112403) (lf 1135012668878323776) (lf 100617462112403) (lf 100617462112403)) (node (lf 129756332376260) (lf 9372080983420424912926) (lf 129756332376260) (lf 129756332376260)) (node (lf 68727597867093) (lf 9445669789237164769288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1466531) (lf 107214866432028) (lf 1466531) (lf 1466531)) (node (lf 66524279136309) (lf 6862972505321892069400) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023635) (lf 864793394579767354) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 8781713118765142343716) (lf 2056315) (lf 2056315)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 8781713142954398154832) (lf 110512261111943)) (node (lf 58827831861259) (lf 1135017070347386952) (lf 58827831861259) (lf 58827831861259)) (node (lf 106115691405471) (lf 116559775957020) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693637) (lf 9298023804341949300790) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574581174406) (lf 3178821) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 1134999474738790440) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302198343) (lf 9297915704756752678942) (lf 5302198343) (lf 5302198343)) (node (lf 15906726061) (lf 7674476113383164837896) (lf 15906726061) (lf 15906726061))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 31339638579237) (lf 756688302966538264) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532684431) (lf 9297942731852075089960) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 8781587005880947834894) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412526040113757855906) (lf 878304192522305566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 66524279021593) (lf 7084369463003828371480) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 1144024268058640456) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9445804913718660546598) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 115457138711701987074490430) (lf 8781505959779352690736) (lf 1597575)) (node (lf 6715398561535624495238) (lf 109964250415176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1126004372998078634) (lf 7600959361861928157208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 137453047988378) (lf 9371783754641110941742) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 13624254603) (lf 3359007) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 864774701003046936) (lf 97318390292645) (lf 97318390292645)) (node (lf 9371810785588751548574) (lf 1116991671687872540) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040927463) (lf 9371900854828492554298) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 1116988374764159022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 7822230222052832739358) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712428351662) (lf 8781397851398063046664) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12550627467) (lf 116559172468820) (lf 12550627467) (lf 12550627467)) (node (lf 99517749035156) (lf 7379409281792660979736) (lf 99517749035156) (lf 99517749035156)) (node (lf 1990867) (lf 9150485872852442087464) (lf 1990867) (lf 1990867)) (node (lf 16712130743) (lf 9445777882225291624468) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 8658083965) (lf 1153019369732112434) (lf 11074084997)) (node (lf 31339370061861) (lf 837769597188259894) (lf 31339370061861) (lf 31339370061861)) (node (lf 1423205656265441332) (lf 810734797835190300) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 827427) (lf 7084369478396991160372) (lf 827427) (lf 827427))) (node (node (lf 95117487743109) (lf 3244331) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 113259361976348) (lf 1433647) (lf 1433647)) (node (lf 1056833) (lf 1144016568389681180) (lf 1056833) (lf 1056833)) (node (lf 128108608430249) (lf 9372081002112122585152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751733905) (lf 1144014370574942262) (lf 106114751733905) (lf 106114751733905)) (node (lf 1925323) (lf 9150449838557864919070) (lf 1925323) (lf 1925323)) (node (lf 13577380159482921353264) (lf 1071931485487300616) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 855771350710796430) (lf 900827138058944536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100617327796375) (lf 783720903363379224) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 819754099771097140) (lf 778329) (lf 778329)) (node (lf 113643749955258445145505848) (lf 855774093315080228) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11208351879) (lf 17249050817) (lf 8560172060188781084734) (lf 11208351879)) (node (lf 97318121808009) (lf 900827140743299136) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638576082975) (lf 927833887449874460) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 9150539922645040398388) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3309881) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810447) (lf 1134993977180651550) (lf 61026049810447) (lf 61026049810447)) (node (lf 55531042054213) (lf 1117009263874179100) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726059) (lf 1044928579018317866) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 133602810945683) (lf 1135017066924834888) (lf 133602810945683) (lf 133602810945683)) (node (lf 129755929673868) (lf 837764099965665320) (lf 129755929673868) (lf 129755929673868)) (node (lf 112434676557187077582389300) (lf 9445831918823750402056) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10773348921001831055364) (lf 107215269134364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 31339772715033) (lf 7822203197156533583896) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1135009372222488634) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 792724797640802342) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 110512261111941) (lf 3195149) (lf 9445831971600308535400) (lf 110512261111941)) (node (lf 10994736881380117200906) (lf 1135020368882270286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 140200686117047) (lf 810743593928343580) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 9150539923744552026166) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015049) (lf 3293509) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 100067102031926) (lf 131404458762415) (lf 131404458762415)) (node (lf 15503843527) (lf 837764099294576670) (lf 15503843527) (lf 15503843527)) (node (lf 16980484269) (lf 7674512142180183867400) (lf 16980484269) (lf 16980484269))) (node (node (lf 84628054252196339615170568) (lf 3506559) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187605) (lf 819738698689249304) (lf 3557187605) (lf 3557187605)) (node (lf 1071971074416623758) (lf 7822230227550390878248) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 134705544077493) (lf 738671706507608084) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 927848736225869854) (lf 1368103) (lf 1368103)) (node (lf 94300641405253634983526424) (lf 9150404799263056248856) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 1117009267364134996) (lf 16711885001) (lf 16711885001)) (node (lf 8389566573) (lf 7674728333653995716650) (lf 8389566573) (lf 8389566573)))))))
set_option maxRecDepth 524288 in
private def p35072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43d985070d963d3a1ffcf3b0756072c3a3809f1dfe046c1a988c910ce236411482611e9e1ecc066d08f07fd027e2ad8f3b03a2012404f8f510d1a07e40fe822904a609841b98397073a3c6c7a78f371eaa072c34d83ab0ce21d1c06687f70e021b7436f8f531e560b64204820506a20dee45a896b1195027e024855b1e7607443378ef7013e0dcc1cb839d1e6e3d543ff81cf0e8e19d406681f90c9a193c3438f4f0f661d7c4a78867116623241bd8f1b21160d4420184091e56027414d508b874e0ea411082f71e8d0dee0e7823b075643fa066c747039e440479d409f8cde3bdc024855b1e7607440fe81f50ca21a1c349869104a63d3c7aa8f1b21163cac04f837b1e6e04848438153029605942fb818c813f1a6c04f91030452031c19f80fd1dfa025c16b80531e4e31fc70588b7038621b444480cca207026477e82d71b59027e3768335018e027c2ab508b8ab6074402481fd0d0e3d3c845866f1dee027414c82f5110b1c847a9466f910a156c79d8373072e0e7479b8f550ffe073c3a386750cde43bc880c22904a6098478d8f4f07561ecc3af894f10ce22cc46490ff8a6e43e600483528cdf02b433750f7844643ce00c8298910b02b437680490ab607440fe86930ac119be37685608ab7074415682ab053e3d4477b8f2b0dae0254879855b1e961a4c87b81fb04a6098419c8f1b1e763d3c4428eff21f2054c33785a30b663d543ff838b0f661d944a990fd90da24ec37850f9839a04640908f3708120eac13f88bf12b20dd4466834e927f15042ae48859e9e19bc79d8ef7035200bc1c480950dae073405a887d110a219c43888bb127e09fc378842d192d43de1568f5105563bdc14f8f2b012a1b5c87b8eff21f23cdc1cc8f550cea3d543ff8eff005e06a404a86d70de202d449f90fb9252221287cc02f035202540e6840904fe22ec433887d016943de1b986d7039a0e5c1ce8f3b1e6e3d5420486750ffe1d1c13f88bb117e219c43688e1129e233421f875f07ba0d422adc2ab1dee0a7c7958095055a3d4436b81cd0cee00cc2ad90f51e6e102413f88bb10ce21f449b80b50de206a43ff8eff073a3d5287ac03309aa0e5c1cc8eff1eaa06a42d280b509ca220486cc95911f5156e1558ef700660ab47a8867709aa0a7c79590f3012a1b5c0e681d10ab607ec32886911eaa1ffc37889371276219c43688bb11f609fc27284030812169479b90d91dfd156e1558ef700660ab47a8867709aa0a7c79590f3012a1b5c0e88229065a094c130833b1e363cec7a7869b0ab6219c43e88d911ee24dc05a84e509c21bc40d485a3087210ec3588eff080205cc0aa455b9ea23bdc33b84dd09aa025436b81cd116622ec4968f2704fa09fc3258efd05b2100c20487451ea63cdc1b7801b004203cc2ba855aa1e7025436b81cd03a2004c016804d03de01247a58eff09aa19dc0d480b510fa2204433886d117623ec13f84e5080610242d28f371eaa43c63a6836e8d330bc414a41f380923bfc0228ef7005a004c00884d503a2193c328866d0d0e1a3434881f31e9e3d447aa85a509ca23dc47d886710da22cc49688810d323cac04a81a901691a6614c82bf05ea0bcc1778f531dfa3c6c368869900a6072c325820b0e8e0e9c1b68f36a1df0744026869303f143b604b8efd012a3bdc07e80930556011406350eb87563cea874c93b21cf256445550e58cf200d40f150e39dfe43861c48f3aa1bf1d341b7801303f9437679d90db87163d5286cc12106dd435e3988f50a1ab0b2c16690d39dfa3d4c05186e505313d7e1b4836b002619440fe4f418be218c2793c1cd00a60b5c103489f92ee227a07bc6850d8903d607a801901ed3c8e3a683990f0d3c667ab84bb1e753c4e6b486b51be50b061608f131e460b2479342c185823c641618f1485830b541608f309a8f09b413386870d8933ce054861e920f1d3434187808f5f241c7a187af1e81241e3da87b31ebd21de05186df05391b363668cf30d66351a43ac96312ca21d443b89071136146c2e3817ea1a3258c867c94b120d433678d8f3305823caa865c5f90b2a18c2864cb9f0d622e927a6d0c905b23d4c2888f4ca1933cac2888f288d9b1ad43588cf48d971b3432686caa18f166c2f885e0a18b161c861c53d0af5430604e82a1018d42fe293851f0bc142f620783710cbe0a7285dc6e70531414685d87390e6a414285dd0110e5e404a85cc6e10e2d42de21290b58fe61fc433550b3a12e06fc371c199005514de34d82088a6714dc2e785328dc31b8c370861ea16318040c650af92e22452856c5430b0142ae43b8910a14313e429e90a0a1531fa4853c283084542962c584f90afd428e27c90a18b1615ea84fc7ef106942763f48810a1373c54797823b1e694266372829c8e3f196432f87510e3620e238ec71f0cae1c7220fc6030319063e452892b12fd06160c785d30309107620f861d0839425e0b38197037d4256386870f01e51bee18982268df31a0c36246f38de61be433546f58dea1bec3355093833606e2848c34d07613956098817e8c0b17bc1f187ba8b7f165c2df86050b55390e8488e431cea0f5472a509198322ffc1e88bf09c870f9c1ed8e42a11f3bfc0bd8f3aa11b3d4c7a887271e65026e04d809f0c3d422e331864f009207f2844c1cd05ba101c13d508782420db2842c1c903bd) (ReplayFast.packedGroup 6 0x27c77f8389000100de45a800d92d622f2000c55b03a2000412988dd1e5600dc7a382f7001a07e4007821f07723cdc204855b000223747958253006e3d1c17b81d1001a07e400782230d523d4c36c821f07723cdc0228ef7012a0e9c403809f1dfe0b84466886d117e09fa01bc001100e094c0f983fd069d003604f8eff0d223d542ad800104a643bc343853307fe3cec7a787b30cda193446e8f2b100e3d2c01b84d503a20884111805100be3bf404b8893080e3d1c1dc8f3702361d1c006876111162192449c3a7013e3bfc3488f550ab6000412990ef0d0e14cc1ff8f3b1e9e1ecc336880703e60d3c7a383b91125237612981d105de14dc0fc864d0c9e43da403c25303e6156c0e881cd039e3cac79b82ef0a6e07e4326864f04420d540fa4537801e0044111865705310ff6129855b03a2100c2038f2b05de07d414a864f002207e20fac2ef052d07ce2ad90ef1e9607440fb81f303e90d3e04f8eff0ab6000412990ef1e960d3c7aa85a50cf63cec0e883fd0022006404981f90c9a1a1c34682231e9e3d4415f82ef0f663cac36b82811176219c4a787ff0ec90ff604f855b0002094c8778f4b069e3d5479d81d1100e01140fc86870d1a3d3c7a887b30a6e0ff2449cf370e8e0b843b088c9111725a44a743fd9dfe169433d8f3b09521ffc3b2895110d6236c84783fc8a6f1a347a8864d069e3d5400082531e7607441d382250442017c15f82ef1dfa3cac04b84a90ffe14dc21f4807813e3bfc2ad800104a643bc79d81d11dee201c1d384a90ac21a340fc800f043e0afc17786491e55201e04f855b0002094c8778f4b069e3d5440390f50ac1201e77f8f550b4a00dc79b811b05c22324433888b11250d3e0008253013e3bfc2ad8f3b03a21a440fc81f7008a0e6477b8f370352046c20283a909520d3c47188c885c3046c1a740b185aa0b84795400181623d1c0008f550d22156c0e888070806101479b839921bd201e0e8855b1e3602c47a388071e560b8479d84a9075a072c04f8eff11ba3bdc0d488df05ea0bcc7a98efd0d3a014c10588b311c7219c470843c91bf07447a38c6905c30afc17182e121a5237678d855b1e7602c47a383ad00023d5434881cb013e3bfc0e88045013a07e40fe822904c20e647a78f370d36046c1a788cb10d622d410282bf05c621a614c86e51ea5201e2ad8f3b01623d1c2548f1b075a00047aa86910396027c77f81d105aa101c3248ef7008a07e40fe822904c20e647a78f370d36046c102837b069d19260d48095087a14de13c81b5a2022382058c0b1100e00047aa80b11ea206d479586d70d223c6c0e5809f1dfe156c79d81d103fa0e6479b811b075610241a788cd10da22fc876827e836b00047aa80b10d223c6c0e5809f1dfe156c79d81d105e2201c0fc81fd045209841cc8f4f1e6e046c1d581b50126028c04e8efd1dee014c0178537116a21ac43488cb001a19241a941b59dfe3cdc08d869b03963b4c14c82950cc21ba43728403082a3d4c1a788cb10d622d4102853705ca014477e802b025217740da857901f1201e022804d0ac10d0684781348163156c0008f550d22074476980b11e561b7c1788701052e0a64403841519e502c60008f551e36027c2ad8f3b0162423c0c28bc107323cdc1d58409178611cc5e240b1813e156c43840019e36072c04f8eff0ab63cec0e88001075a3d1c0588f4f04c21a1c87781f91e9600b402285a51dee06a484584c706820afc17882ff1e563d4c36c8095111b02bc13e910110f902c62ad8f3b075a3d1c04f80b10ff63d5c26388719e76423c0c284b9178d02c679d87b30ce2027c77f823b0d3602c435c850707fe1d944aa886f11fa1d5404f8eff10e23d2c26a803709c921c604f8ed309ae013434988de8277423c09d43ff8b4616947a580cd89ae013434984f281633cec3d98671013e3bfc499886b10fe2234471893912a21d943af85a50c8e3d2c05886f11ea102c62aa8ef70352110c0d4802f1e760f6c09a800b0161000678d809f1dfe3cec1ff822904c23d3c33887b30d3600042d185a51e96135c026869309e6141c35c893510de237406640019e360ffc1308f4f0d363cec3d9867104521d5404f8eff1da621c47a584d7009a1a4c00086b90a0e237e27985f10b7100063d98671039624c4499893510ce21ac43788b3111a254446e85370eca0fec0008009087204e2438c09f1dfe00dc26e84d507fe09847a7869b1e761ecc3388229039621c443388b3040a033446d886b11f2254427188df0ec903360668f3a91bf156c3fb88df21ff1ffc7a84f4d8bea16ea46fc68d0e021b7436f8f4c90e3135433888de87ff027c77f855b1e7643bc7a584d50cf600dc2d283ff1e9e1ecc43888b310ce237e47b84e490e33cec11d869b0396081429b82bf001221c2449d08f026d21c677f8f3b0682129c1fd908f11be04dc4388892a1eb027c77f8ef703523d2c2d2867b0eaa156c0e890f487ff156c87781d10d0e07e402285610ab643bc7a5809f1dfe169434383ff1e6e07440fb81f9008a3bdc0d480110cf61d5487aced321fe3cac04a90f4a20325a445d50ff8dbe0a6c1aa85bd1955422e33d84d51e763d5c3fd87b10eca255443788fd09c90ffe0e5809f1dfe156c79d811b0e8e0eac1a988c910ce23dc4a783ff21de3d2c26a867b006e16943b084e30cdf)) (q (ReplayFast.packedGroup 6 0x6d626a867b0b4a139209dc54b0c3d04de43c889c806700cc79d411b8c321572019c2e11eaa224c0e88ed311923bdc019868d023618ec31e863f0ce219ec7a78f4b21de442c1538f2b1ebe025413e88bb117e219c436887d119a04dc77f83971e6e06d420487fb06a23d5c1d383ab03ee3c6a09bcef7012a06a401780ae82373b4c0008f3311260b847aa813b00923bfc0268f4b0b4a04dc7a788c91dee06a426a802d002e073c3fd8f5700661a3425b81d1081608cc78d81f70d4a1b2436385070f5a138c47d88fd023621b44378f3711ca25541dc843d0ec23d1c3a284070cd61b7c795440b8092013420581ef18a9102e2de8d66826f0124026824d0f66102c0f78136881735fc7a68d80827700cc34688c91dee000479984b71126074439981fb054e3cac7af81cd02760e5c79b840903e622ec43388e107ff069c21e41f78d4a0894363806300ca1f2c3e285e08277232477b80330e660a9c7958095039a3d7c0008f33096e224c77f81a9005e1924205888d11923bdc77f802f035202541708f55039e1fec40087f900661bb44498ed51da2190436c86db0c22248c43d8943016a21fc440886b10da24cc447813b00023ccc1ff87570a0e1cec12686b8839f00cc34688c91dee000479984b7112607440da81cf0e6607ec15383971e563bfc04a81a9005e110c473886f110602d20e7c8c91dee000479984b705c23d54449802d009a01247a58eff09aa06a42d2844311ca21b447d895309c619bc3b241b580661a3417081d11e6e06d439981f700920e8a0dac1cf0066000479984b711260a9c7958f5f0369147e03285e0806743740198f2a87fb20ac38c40338066442c0008f33096e0b847aa8f510ffe0ff433a88c91dee224c28f8f37072e3bfc0d4844311ca239c436886f12a624f437886472231147e01980011e6612dc1708f551ea21ffc1fe88c91dee224c1a5851f127a21bc88e451f89ae0b847aa8f510ffe19d40008f3303a23b4c37886cf0e6242347a7869f0cd61b1c36487990a3e1d4c30c87eb0e321c5c186857a8067000479984b705c23d547a883fd0cea232477b889303a23d2c26a803321b23bfc02481fb072e3cdc3a3911b09c2141c398908d1e9e1a7c364511d91ce069c221511b85c23d547a887ff0cea224c0008f3311fa21bc4aa91198ebe1cc484687ad1e9e445e34f86c6a22b1354272876311fa43b64a08954a1b300cc26a87ff0cea06a42d2844309ca436447250dd9192000413882b921de1582464c0011e6612dc1708f55112607440228733054a0ac47958f5f1ea207343ff83fd03f6232477f83971e6e06d620481f3036a10fa464c0011e6612dc022873305620b847aa8f510ffe19d41528f2b0dae224c378893d10de239c0d284428e67000479981d121da07e209bcd671e9a35a208dc11b0e8e073c47b88fd10ce21bc464889112aa0d4c3b083e3026d0b8686e869100020b841538732a227017c111511190fe443e4b588c6a21b0afc0008f3303a20b3416590f79ea63bf40519098a1c70afc0008f3303a2195c354829d1ea6028c1698efca1c3087c11080190cae0a7229bc6a51e9d0b8686e86911126000479981d121de07dc0fc839d0732004401680451dfe3cec79b8ef7035212dc0e790e3087a438447082bf10ce14dc4648f1b07560b82871c1d108060a6c36f8560a1c3073c08d843d11c22394433886d1192223c170813507520f7c7a38d591abe11d46b050dd8d22224c0008f3303a23cac0e68f5f21ba07dc0fc839d0732011477f8f3b1e6e3bdc25b84090c91437634880010e663cac34881d121ba100c2048f37073243c400981faa1bb0ac477b8f5f1e56073444980011e6643841ce90dd1dfd3d7e79580011e6643341628f5f00be3bf2870c2b11dee3cac0e686911126000479981d103f6003c0248eff1ebe437632484b71e753d7e79580011e66074415f90cd058e088c3548f52926307447af48e388123caa449d0f71126048487148939126238c201837303a224c286dc9691165224e1b981d1039a073c7958f3721ba3cec86d81e907120e2c77f8f55024243c43a682890516103c20d84191125436e79d837303a2438477f804903fa1a4486d50dd839a3cac1b981d121ba1a3415381f691c70dcc47181d1221a1a340fd804921c5443647190dc87fb3d440008f330d0e0ff2885c1d1009a1a4c0fd51098cea135401984e50eba1bc286ed0dd00021a44399cf511e661cc4399908d1e9e3d5c34f91078f8e1b1a882c86d116d440e0e881fd0d261a342b0492f8c9621cc49748e391c643de79b90f586ea3cea2bbc4d900c215dc353850491c70dcc0008f3303a2438477f804911c607f4876c6870d1a435c7a750df8dae09ea471c8e31e75422e39b871910563d5a471d0e11dfe0dcc0e888e3210e1d3486d48e391c63cac11480011e6624d40f98cf39176219c4628951896e0caa49cc8631ead24d67958f33219a0b0c1dc8f4691c7438477f812106e607444718931a1e24372471c1e9081e106c20c82890516238c3a690dc91f322cc4b488c491c70dcc44948df87163cea449c1d1210e04840248ed3043a222e26d861e843b19ac015821d0cd600ac3d4886582de0f32403c02105120dba0f9c1f304f63bdc36b82b11ea1156e12b83fd8e623d3a1a7c7331ead07ce04a8278813f1b747a840019e76) (ReplayFast.packedGroup 6 0x1c04324835d0c8a2032324c6190fca20b433587190e2e136418a857a8c8b09b434f882b07fa217438b83152142351a1aec02f0066000413682770d0e1b74380889303ee433434f81cf1e363cac11481d11b8628746d9866b062a0d741ac87511dfa203404b80531e4e20ac45b849f0e2e21b40d685631112033a13bc1cf0066000479d81f7219a3c6c79582291e663d4c36c82770ab71f2c1afc1cd116622ec103800704f90a366d6847b08ea24c213bc001096e3cca017c1cf1e7607dc00090cd1e363cac0e6803304523ccc0178f530db209dc10380070ab609f213bc1f71e563d4c36c81cd000222d443588bd04fa025477b82b1211900be01981cf00023cec0fb90cd1e363cac0e68229005e0e9c1468204805f00cc000826d03ee433479581cd06be07cc01782770c8900be0e8803303ca07dc00090cd1e5607341af81f308060da40908eff1e7608a4799827d0dae3d441588ef7005e12dc0d4832b222202ba1afc03300023cec0fb90cd045233cc79941cf806600041368f3b03ee433478d8f330c821a747a981cf06be0e9c1d583ad1e6e3d1c322855b9176219c46284b70ab5191601981e503ee3cac0e6889303a207cc13e8403012a025c1b58ef71dfa197c3a682b1062a3d547a883fd0ffe204c707455b806607dc00090cd04520cac799435f80663c6c0008f3b03ee433479581cd04520d7c0038203051b0a34459435f8c823cec0fb8001219a3cac0e6827d11760a3643388c503ee000486680330452254479941cf9e361a747a986970c8a190431c8033000209b43438f3b03ee433479581cd0452224c79981cf005a0114026804903d63bdc33a8f4b1dfe36b404a83150ab609f47a38f37117612bc1d6886711b223dc1fd87ad1a8e141c27185a30b4a3c8c7aa41cf839e00cc0008f1b0c823cec0fb90cd1e5607341148f33096e0a3413e80070ff2080a146c0011e663cec25b81cf03a200cc136868703fa3c6c0fb90cd1e5607341148893117622f4433886b11b222d41fc8203000e156c79b8397211d073e0e88033000209b434381fd1e361a747a986971e763b4c1d58f37039e00a41af81270dc219aa0e7c1f70002433479d803304da1a1c31c86410c863c6c34e8f5303a207f41468eff07563cdc1cc8f55039e100c79984b7075a3d1c1d38f2b039a0dc432f864910ce22ec13e80971dfa0c541fe84d31b6519260008f331e7600cc25b81f7219a08a43b241cf80023ccc25b81f71e560734449864904f63bdc45d886711c2253c21f81cf21fd20063e588ba8ec31ffc37841cf91261b740e7840b0ec51cce7a983151df9156e0fb8001219a3c6c79581cd006608a444986410c8609f445e88bf10d621b479d88b5119a0eac87c8202869f25dc4ad42d38db23d4a166d08f07f10a9632f8718851b0e5c8758f3683ef00047998f3b096e0a340008f3303a207dc7a382a51e360c0c1668019013a028c0888efd15f62c0c1698f530dca1aa414b8473044d0b36152855b1e350a960fb8f47051a3cec00081d1054a0eac79b840f059a0a5414d830b0dbe4232166c1f71e8e3cec15283ab1e6e103c88683a703960a34019822900023ccc0e8802101460dc477e865f052e0cac47c866e854b07dc7a3828d00023ccc152809d0146044477e82cb15f62c0c23d8afe854b072c0fb8f471e7600cc1148001059a0c2c1848efd0cde22cc43388e1054a4232166c1f71e8e0a340008f3303a20a5414c86e51ea60b346d984731b5d07de1468f3b006608a40008f3303a207dc43388b3069e3c6c0e582c9075a18fc10282030d3a014c869434f8ab60274051834e8ab700cc12b8f4f051a000479981d10e621cac7a88f530dbe0c1c14c434f8066095c7a7828d00023ccc77e8111059e0d3c57d41f7918a07dc019822900023ccc0518efd059e0caa0fbc8e100020a940fb88c500660a3411480011e66074414c82bf06550a9601982a503da0a340e886df05361d8438042a5851a3cec019822900023ccc0e882a50ab6095c3438f1b03fa011433a830d06123d1c257863f1166423443386df11c21c0439987618fee224c201843e8ceb224c000811115f9156e152803300023ccc7a7826d069f0c1c2de42a5851a00040e882a505321b7c0fb42a58ec20a36019889300023ccc15281e510020d3c144828d01463bf433a81111e362c4412b82cf05a6438c7a78f4721163d4a1a7c0011e660a9c7a88033069e156c78d434f9002000479982a71ea200cc0e881ff04da21bc372909910f60b247a3834f07fb1a7c1fe487b9e7600cc0f482a703ca200400081ff04da21bc372869f1e6612dc44981d11456382c335887b1e6e0eac70484730f460f1a43dc40f06c63d1c1d68e0890f3072c1d5835090df0004846480180020a9c400830d2119200615f80011e663cec25b82a500660794153822911263bf408889910656231443388b30cde3c6c183908c8cdf0afc31f80531e8e19bc10347f991661f2e4b48765918a0caa3b0c011013a440a399c01105351b6e3a68f548ceb19d4152889300023ccc77e811105962c4235cc95911c919d644980011e66074486a8dac8ce3072c15f8205040e0ebc0298f4706123bf2337c69d06163d4a31fc2bf03960eb410282030d3a014c7a9830d1df916f63958f5288171fdc38042e18dce187a0fbc6e52119073e2d285551e95))) (q (q (ReplayFast.packedGroup 6 0xe1c33c803103c6229c45588ad12d225644a088b312762244441889d02a23bfc0d480b504120dc41b5802102320e9414e90990272193c3678f530b461bc43fb87fd0e421e047ab87c71e9d02d60d480011e16072433c80311e760e1c0f188ab12b222040eb865f016a0a72104c2a11dee3bfc0d480011e1607241518f510cf200c479d838703c622ac4ac8881041202d604980b484130e9c1508ef71dfe06a479d80011e1607241518f510cf200c41c381e3114e25a4459889d115a250444888a912d6236c0eb829d2132193c32b86cf1ea6224c3ff87fd1eaa3d5c1048f4709520b341148247220e3d3a166c2cd1e7508261d38eff00023c2c0188f3b03920ee478d822d0d3a082400483409127000478581c90cf200c479d838703c61d8e87e88aa82a33cec0008f0b03920a8c7a8867905423bdc018838703c6220c45589591276075c0a8839b1eaa1ffc4498762918b075c1dc8371217a196400c82268ec71ffc09080011e16072433c80311e760e1c0f188ad128225544558959127605342d187630c8e1bc2171c1c9045a0b8c102489d80023c2c17782f11e363d1c116863e91270004785867900221bc436786d1053a0bd47a9415182420a8c7a882a11dee220c0008f0b039219e40188f3b070e078c456894112aa075c1b790f10ca2196432f87451eaa1ffc3b1875f0b461eb43d981511e9e004414e832d0d8d220e0008f0b039219e40188f3b070e078c457892911fe22ac4ac88e50806103c7a384a9087e10f43ff81a91eaa3bfc1cd81210296053c0258882911f22cc45d87cc911b000478581c90c9209e47a9809706023bf2444c6410415220e7a585a310ff1354272446d835e11b243dc1a51dfd21e688088a690e719f47aa40af834e02ba437c0011e16072415f82ff05a609ea436c54f0c3d21ae0d2813490cf06940d38eff1dee0484400c04302951fe62a6861e8fab014c10547cd85aa101c13d82790c82001c10547cb8dae1bc227ec4fd00551f2604a80b48f871c6c0d68563019d1d960eb86570cbe089c39bc01b06e119d67a98f470c931b6484445bd80320084113865906e1156e0008f0b005a00e401a8f4b1dfe16cc090815289c70004785803900623d2c2aa8ef689c3072433e839303b9102e45d88b304f609e43208007040d027e04a80011e163d1c0e4809f080e09e204fc8bf10da233404f8f1b117a21ac45a88a700023c2c0188f4700023c2c0e4840b210a18e410283ad1e75102e0008f0b06bb08b479d409f91ee229c0008f0b00623d1c0e9809f1e9e1a941ae8f3707560dcc20590850b7a3d2c2708f510ab63d2c114874d09c51916799823f1e75138e34084d50d8e1b243e485070a62138c26c85a30dea1e22270c4d500023c2c4538031210a08a449b88f70dae44242708f550a0e1a0c36445bd86e6000478588df1eaa3cec1c68eff0242012c2d981528ab73d541c78f3a88170dcc0008f0b0cda19e433e867f1ea23d547a5874d09ae1bd43c485b31e760e3477f43ab8d4a074c0008f0b03923b4c0f181db0cda19f433f82291eaa3d2c36386c90f8642fc1df806304490d7645380011e1600c40e4840d21ea078c31e81f786a207ce1d48f3a839f0ddc79d409f914e000478580310ce642141238f3a80670194112402f8e9a421a000c0011e6600cc11481f71e56073479d81cf013e12dc0178f47080e20040f9402f80023ccc019802f039e095c7a7835d1dee0ac486b435d80023ccc019802f039e095c7a781f7015a0ae43958f530d520c4436e908a839f07dc79581cf0dae3d4434686cf0c8e18ec019802f04ae3d3c79d889300023ccc25b835d1e8e101c39b87011eae1fdc404843f1eaa23ac3d9875f10e6255a1aec02f03ee3cac0e786d91ea61aa4367803304ae3d3c0008f330622422a04fc1f71e56000404f8f3284ef1f342e887d4839f00cc01782571e9e0004799835d07563d1c1dc81cf04ee100c2de802f077200cc12b8f4f00023ccc0e883110d52089c00d83710cbe422a0e7c02f03ee3cac0008f3303a2073a1d5c1f71e56000479982c3080e09da1aec0011e6607dc7958f37081209dc04fc2c3013e3d1a13bc03304ee07b40008f33005e3cec25b82571e9e07dc79581cd112609ec45d886711c210fc39587310fee3d4c7a886dd0e01027e01781f71e56000479982c71ea61aa415f803304ae3d3c398809f21150a360cf819d005509de0008f33005e3cec25b81f71e56224c0e88dc304ee3cdc2048dc1083a11cc23a81cf1b5909de0008f33006600bc79d84b704ae3d3c0fb8f2b039a224c13b8f470586101c13d88bb10ce238421f872b0e623d4c7a8868d0dba102a13bc02f03ee3cac44980011e66074414683b9039f0b1c1628f531dfa1aa402f86fa805f07dc00090cd1e363cac0e680330452224c79d81cf005e3cdc1d58205116a21ac45e88cb081221e4323827a805f073c79d81f70002433478d8f2b039a00cc114802f1e8e0eb410288b510d622f413b840703e509de019822903ee3cac0e68f1b000243340e78f3b005e3d1c1d68205116a21ac45e88b310ce238479984af04da1a1c449840704f6437c21f86cf08163d42017c0011e763ccc25b802f039e07dc00090cd1e363cac019822911263ccc146839904ee3d4436b855a851b0a346e1427783a200cc000826d0d0e09dc34f86dd005e) (ReplayFast.packedGroup 6 0x100c04b86d905be0a02005cf3b00023c2c1c381c904520cb426288a712d222ec06786a900161b6e7a98efd059b1b6416f809704f9033e056817304523cec0008f0b070e1314454896b11b602d44538969110e22ec12d8f4f065a0ce40eb81c9044e006c028805f00ca3bf404b80cf1e8e0b3416f8f530e8a100c13f86cf0db51d1679d80011e160e1c0eb8371093a0da43a6882b074a3d5c3d78744859b025c0008f0b039209e413e84030d9e1b6424d87c31ea5033e04b844505b6239a05acf3b00023c2c1c383a707720fe42548f46815b075c05a8f2b059a3c6c067805f05f224c419c80ad08e3002c11340ad815a0b3478d80cf05f202d47958f3b00023c2c1dc8f47070e12a42038e0b06aa3862056c1d7059a3c6c067805f05f214dc05680b51e563cec0008f0b070e131445388a9115625a44b5895911da236c472800b044e0e9c1dc8f470952101c16e83f9087a3d4c38c8815038211c2005c05f126214dc79d80011e160e1c26288ad1282224445389691176196432d82150d523d4c36c889303ae000478581c906e2100c13f8093001602540158ef7008621aa498c5371e7600047858387098a229c4b488bb03ae088c10f86a9077219d247ec2f90d4a096c88945379e76075c0008f0b0452091c29b8222819f0b3478d80ad016a3cac0eb8efd019e0afc16d82df1e8e3d4c1dc88f98d52089c03286dba1861c6a067c0b51e56025c1668f1b015a3cec0eb80011e1607241c386db11ce0bdc1dc84c5114e25a445d888704fa09e436c84031ea61aa438d8341044e158c19c8051019e06b424d44c580023c2c0e484c491cf000478581c91e8e101c13c88bf117625644b488ab013e077477b8679055e3d4236dcf3b00023c2c1c382cd1e3602b405a8f2b03ae072411482471e9e1a941a08f470952101c13c88bf117625644b488ab11c2027c09c843f1dee00e41578f4b1ea2135c34287ff0db619aa166c0b51e563cec0008f0b045a21cc1668efd070e237e02982d70392239c10386390c82077443c88de91cf072445988b512d225ac45388bd03ba18ec46f487380023c2c11681c91e8e0eb41c3888f12d2229c262c1dd03b619e42718f50859b3cec0008f0b045a07fc05680b51e563b4c47c84c510e63d4c27082cc87f7070467842cd9eae0bf40568f3b00023c2c0e48f19070e0b347a7869f0e320fec1578f510cf21ff40ee88a9115625ac4ac88db11ca10fc20188f687f700047858f3b070e0b347a782fd015a02d40eb8ef7057600c43408139115225ac46d83fb0f5a1ec43638f5506761d34335801f004a290c24b80ee89c30bf441584e10e3a12842ba84130822187a439cf3b00023c2c11681c90db20b6434e835f040a25a445a88a712d622f413e8003070e04e2270c2fd11cd131617e88f903fe02b400083a7098a13844398f5311cf0ff4415826b0e3a037c3e648739e760004785822d016a3cac36c82d906be25a4453887309722f62439cf3b00023c2c0e483d507b6423c0ee8e0b0ff70e6c43944e191f23cec0008f0b045a02d479584a310563d4c25c82d91ade0cec58b405d80ba1782262cf5711f20e9c79d80011e1608b40eb84c511fa0f541f1908f0e8a100c2708f550e9a0e6c84344e189c21fec456843f1282239a3a2c12103ae000478583710e8a1d347aa867d09c21fec45690ed0ebd23f679d84c500023c2c1168bb306762a7a47dc4110366126a47cc4c70c6923de79d81d707f60fe43d8908f1eaa220e0908737873643c2166c1c90ce61ed40ee83fb115225ac46d40ad9e76000478580ad1dee0abc7a882cd1e3608b439b83a71105237e04b82d704f9220e0008f0b039219e479d838703ba22a44b588db09720fe4847812100863d040a64737816a3cac36782cd1e363cec0008f0b045a07240568ef7055e3d4433c838703ba229c4b4835f1ea622cc45d83ab1e8e22b44a0889111562564472865f03ae220c19c833b065a23242018371093612740108127024a1cdc0db48c99e7612e40008f0b070e072413f843f087a002c3ff886b1eaa0e6c43347378cbe075c248873721290d7e16c835e9107000478581c91e7619e41c3822d03ba22b44a088910d9e197c0eb888308060dc4449c119024221aa1afc69d06bd21ae0008f0b1dfe00d479d8387211e21aa441c0011e16072479d8679070e08b40ee88a712d222cc45d83ab1e8e22ac4ac88e504fe21bc04b8efd01fa1f347ab8f190ffa10fa3e6c4c7068d0eae1d687cc859b3cec0008f0b015a3bdc1c382af1ea219e43678657016a3cac0e482cd03c643940ee802d00063bfc114812106823d1c254840704fe22ec4b488e1087e1ffc7aa839b02950d060eb82f707720882166c6cf00023c2c0e488a712d222ec166827f08060542166c8ab12b22394454896b11b6229c4b488bb1e7600047858387055e3d4432b81d70126025c77e805f01fa0be4111822704520ce41d383b91e8e12a43248407087e0fec7a987f70ffa1eb484a893882a31b3c0008f0b039209fc13e8407057e05447a340ad8d9e02d47958f3b00023c2c0e48031012a02b47a886dd1ea60e1c09c88a712d222ec13f827d0c92100c15f82d91e8e3c6c0a8c3b90ec904e679d80011e1607240f181db0ce608b47a783ab1e3502b605a8001015a1bb415d40b59e76075c0008f0b03920a8c1508f511dee)) (q (ReplayFast.packedGroup 6 0x131445389691166110c6eb8a1d080e3cac44e81f5052a36cc3b280190022028c22f83bf21663402221c1d700020ffc135800b067e18fc7a884431e56101c580463f813e08a426288ad12822244455895911ca229c4b488bb0c7e3cac20386d7119118fe00083ff04d63d3c00581d703ea1b9444244438dbe07d21ffc22904b63c6c0eb800b01623cec1d6809f00023c2c0e484c5114e25a4459888f040a3cac34e863f1ea61b9414b4119815a3d1c0058f3b03ae000478581c907fe08b412381191e363d3c79588fd1dfa0b6c04b84a9080e2f1413c83df117a25ac477846c87ff3d1c00583ff1e56101c6af43ff9e8e027c0058f3b03ae0ffc44e88b312d2229c26243ff9ab20a5414b80b10032195c1118f1a815b027c7a380ad07fe3cac221811980163cec0eb80011e1608b41238f1b1e9e1a9408c43ff83ae3cec254800b00023c2c0e48ed3080e357c11682471e363d3c35288fd1dfa0b6c04b8279117a25ac47783ff074e11b21ffcd5f03ae372c11283e1003601940318ddd06e2180c3a785e0815b0ffc0eb8f3b1e8e12a40b9809f001608a419984c5114e22a44b4896b116622ec46d83f9015a0e9c1d68f2b1e36101c3248db11ea60b6c2bac6a909c33bf425dc05f044d0ffe79d8f470952027c0058dd7080e3cac1ff82290887131445388a912d225ac45988db01590ffe79d84a90016075c6eb84071e5600047858d6107fe08b414b8f1b0cae04621ffc4a900023c2c6b08dd7045a101c78d82ef1e550d062ef818a84131a0409ac6a504b61b1a08cc2ef052a006411140ad82e6027c7a3800b1e76075c44e8295052e00640088021004a028c32f86e506e23bf47a983a702ca0b9c1fc90b31b62112c67c409f9e760004785838d071e3bfc09c8f54806b075c1dc86a504b60bdc110400b9e76000478581c9070e002c79582a305423d4477b86790062078c4558959127600d47a986d1013e1d847aa409f815a100c04f40ad8e9a000478581c91e760e1c0058f2b05463d4433c82a11dee00c40f188ad12822244056817303ae04e477f82090352046204fc13500023c2c0e48f3b070e002c79582a31ea219e41508ef70062078c455895911ca027c22084a903523d1c77f840f027104d63a680011e16072479d838700163cac1518f510cf20a8477b803103c622b44a08891015a05cc0eb8341013e12a421c8f47081e04d21a0c74d00023c2c0e48f3b070e002c79582a31ea219e41508ef70062078c4568941112202b40b981d7080610cc09ac1391dfe082408cc13502320dc209cc1d71105027e79d800b1e56000478581c9070e0a8c7a8867905423bdc01881e31156256447283fe806b3cec0058f2b00023c2c0e4838705463d4433c82a11dee00c40f188ab12b223943728035013e3d5409c8403081e3d1c25483fe83571a3c3c1409f80023c2c0e48f3b070e19e401881e31156256449d8760806b002c79586e50e063cec0008f0b03920e1c1518f510cf20a8477b803103c6229c4b488b3113a22b44a089551156256447283231daa3b4432386d30daa00d47ab809f1e8e12a41a08f550ffe110c21f875f032606ac3d98611124a25c44a287408683002c79582a31ea20a8477b8f3b00023c2c0e483870cf200c40f188ab12b2239409c840307fd04e63a68f3b00163cac0008f0b03920e1c1518f510cf20a8477b803103c6229c4b488b3113a075c14e8021100e0dc41cd8208813f1b940eb840f10560a7438c871d014602a4353857a806b000478581c91e760e1c33c803103c622b44a089551156256447281d709761ff4221843f0352100c77f8121006a1cdc7aa40358f621d7a005cf3b00023c2c1c380ad02e63b4c0058f1b045a21cc46f84c51dfa229c45482fd12d225ac46d8035067209ac0678f530d3e027c78c83f9074e23ec09c86cf0e321c6c41685750c3d04e60058001006a09ac78d8f3b1e1608b41c384c5114e25a40678f53013e3d5c0568173115225ac46d8f1908021ec47aa86830e9a0fe41d3869f1156256449d88bb04e2075c0e481391dee0aec04a86dd04fe19ac201802906e104e60008f0b055e3d4433c87fd0de1033e36c835e813f00d419c8f3b00023c2c1c3800b1e3608b426288a912d6236c43988df1dfa0bf405681731da6138425c83f9074e23ec37040359e760004785838700163c6c11684c5115225ac46d887311be3bf417e8271015a05cc769803505b23d4c04f8f57098e1f3427080fd0dba0aea04fc0011e160e1c25d84010f5a1ec43da8f551e9e1a0c88b40359e7600047858387045a1314454896b11b6229c4b488bb10e6237c77e82fd0392027c13e835f012a3d4c77b80fd0f9a3d5c78c80350802210c6bc409f80023c2c0e48f3b045a0e1c26288a712d2102c20188a912d6236c459887311be3bf417e86cf0c821b641028f53074e00d424e8719094e131c34f84011eae1ed47a7403590563c646b7833d15c9002e79d80011e160e1c0eb81c90016033c1238f4f0d4a23f41a08efd1e8e025c16d84a9080e09e445f88bb12b225a445588e1013e04e421f8ef7007200d43fb82af1e963bfc7a886850ffa1ffc7ab8f550f8e1d341cd8782819f3cec0008f0b070e02b40b984c5114e22a44b4896b1176236c05a80cf05ee0bec33a40cf83ae000478581c91262088400d805f0cb21aa41b88efd1ea6) (q (ReplayFast.packedGroup 6 0x478580af847e02ba058cf3b00163ccc25780011e1608fc05a80b11e5502d679d800b1e6612bc0008f0b047e02d405741db805a002c0eb80a310ee426484641b5a21e22a205ac02d00163ccc0eb82d1059e43da016cf3b00023c2c0058f33047e075c201802d1e8e12bc1c38035115222ac4b5895911b6239421e81b505920b441678f1b1ea63bf4354805f0df60d5405a817310cd06d60008f0b00163ccc01a88a912d6231c79d802d1e8e12bc11f832a83530eb434e82e282a31a9425d40b1858602be01a88a912d6231c19540359e760004785800b1e6608fc1c384c4805b100c79d80011e16002c799823f0392103c20984111e560e1c26288a712d222ec0168f53058e1b6413d402d9e760004785800b1e6608fc1c38f2b098a229c4b481c9005a0afc188840b1e3500b679d80011e160e1c0058f331e5612dc11f84c511562564472843f0fee229c4b488bb1da600d436b8f51005a024e43682b2806b002c0008f0b1e56075c0e4827f04f6025c86689350ae900b60058f330d9e1b5c7a887010c9a1a048458f4e80173cec0008f0b070e000478580931dee00c401a802d0392002c2078f2b03b602544558959110202ba005c035098a229c4b488b3001602c4795400b806a00b400581d700023c2c0e482f1052a0a5c01080a30cbe1b941b888c51dfa3d4c1d38f1b05ca014c10140b181263bdc04a8035098a22ac4ac888100023c2c01880ae815b029c30f409383ae002c0168093016202b479540b1813a1a62056c0350126027c26288a712d222ec01680ad05fe0b4c05840ad815a3d4401a8093013e1314454896b11b6229c4b4802d03ae05440d48f530db20d7c78d83b900be11c20d4c09901fa024c04f8035005a002c00086dd06860d1425384c71eae23dc1d381a901de121438c86a90d3e09aa0d4c1d700360dc432887510e9a20343804151815a3d4401a8093013e13144538969117600b40eb80011e16072477e809711be3c6c1dc8151059a3d4c35482270e3601942a7857a8233075c2de40b180023c2c0e482bf05fa09f404b8efc815b1b5c0008f0b0cf200d4049809f098a22ac4ac893b005a002c37887fd0ffe3d5c7aa84c7027221c2049c035005a002c79d80011e160724201840f1e560e1c26288a7115625a44ac88bb127621bc0498f510cf21b5c13f80971dfa03f437887fd1eae131c1a24093805a10442098ed310d900d60168f3b00023c2c11682471e3600d47a7402d9e7600047858387015a00b41aa80b10016024c6ad833f15f9024e056802d06aa0e9c05884031e8e002c79d81d700023c2c0e4822d048e3c6c7a788fd1dfa024c15f82ef1e56025c08c827911e225044604119894e11b2049cf3b00023c2c1168f1b03ae14dc6d6801905b60b9c4348f2a805f0afc177888d1e5500b605884a7015a100c0058119045200b40178373098a10f435c88aa805f00bc635402d805a069c77b402f9e76075c000802f1e1500b601680b102320cfc1998229015a100c7a3800b1e76075c0008f0b039243040638f2b0032008404980991dfa0b6c6d78279075a22fc78d895904b6089c4558f4f0cb219cc1b6837303b900b60588119066608a425380ad08063d1c00580011e16072401681b506e6076c455895911ca10f40d381a91ded06d6009800f1e76075c0008f0b06da19643a682271eaa3c6c1c783ad1b7d06a6016800f094e100c79d81d700023c2c0e48043008e3bfc7a5838d09aa19fc0ed88a9115622bc4b589591252236c47288ff09ca06d42d1812f1eaa10041fc874d0f5a0eb478d82270c9a10fc3fb8780823302c425380ad0806002c08c8a0903520dcc1ad84c5115222ac457896b12b224a446d88e511fe10f421f887b06e6129c79d80011e160e6c7aa867d0ffe3d440d38ef70aaa010c7a5803909ca168c3ab814d02e610020d4cf3b03ae0004785802f1ab50466201800b1e76075c0008f0b1da608b41238f1b1e9e1a94110822505de0cdc0078019003601940318f2b03ea22fc45d895912d222ac470811906da19443a786c90d8e17fc2f04119894e100c0008f0b03920dcc21e80c71dee00c40d481e30ff63bfa058cf4700163cec0eb80011e163b4c0588119095237346b083df075a0f841238bc71e3637a47a786030d4a088411282fb00ca018c7a985e10f8a1e6c7ab88171bd907d679d81d700023c2c0e4822d048e3c6c7a786a511fa088477e82bf012e09e208cc0ad1e8e002c79d8355023212a46e141199e7600041c38f0a816302b42018f4700163cec0eb80011e16072411481191e5607d478d83ad0162102c4b488a705ba0d541c380011e1607240ee81db0cfa156c7aa42dd9e7612c46e641f58452046479580ad08063cec0eb80011e16072412d8f4f0ce607d415f820d05f63d4c36c827b117e256445581dd06e600be1c6838f1dfe00bc7aa41f580023c2c7a7867302323cac0568f4700163cec0fa835509620e1c6e141f588063d1c79d81d700023c2c0e481f5044e1aa47a986d905ba09ec6d98daf117e0f444ac88ab03b907d67a38f3b00be3bf416d84a91b6504660568f4700163cec0eb80011e16106c1c384a9098a370c453835512d2373445983ad113a3c6c6d984671bda04647a9883905ce1aac27041198d521b948798226815b3d1c0058f3b03ae000404f80ad023208a41ff826b0952) (ReplayFast.packedGroup 6 0x164c31843a98912424a1c7c10103190e164b088d286f7258444c43698f3a1e64335435f8fd220321aec485106618740dc43538fda1fac33543518fde124441c43218b3616e217bc4e70b690bc62cd85b4812304841b4408f811e003c04842e78e1e1c4c33542e38bf6215431942dd86aa107216dc35508410b4e301818885a31c1c40e42cf87aa0ec2165c47d02da06e2164c6030231073e41d81ce858f066406881b6850323d446b41d983b2245213dc6df053109e64bb897484171e7c0b6820986aa0f22102c6290f2e114c40d420390c213320fbc6290f2e11a440d41e18bea07820fac4f90a6907ce4b8896e83c3218431941df90c2073a0eec6030351076e244816d212507664b88978816b17ec05a41cf8bf618ca0dac6030c6506a60b08188826b1a7c418411982ca0622067c92b114902d642d8632816305943d383c8815f0584849409f8bea1f3a04bc1990371014e01c81de80a3139c2db40378d5a1aac2f040358dca1c62019c7ef005f1e9c419400b83a61ab401940059256226a000c0051e66002c7a384b51e76001479982bf00123cdc0008f0b06ee08fc19581b5098900b634186c6800b002c7a382bf00123cdc0008f0b039200bc7aa83850cfa1d1c016840d1e560bcc17782f51dfa3c6c7a98053075e1a7410588b3116a25a44b588a711960d4c002835d03c100b60048f37005e3d543a380011e160e140058f47057e072401a8f2b005a3c6c17c809f1dfa025c14088bf12b223340fb402d806a3cac0048f37005e3d543a380011e160e140058f47057e07241d78351119e250445c88c1006e3bf41808f530db21a740164037812e014c4448280806b002479b802f1eaa1d1c0008f0b070a002c7a382bf03920bcc17782f51dfa3c6c7a983af00a61a741a8837b041500be0058f47057e002479b80011e16072401a802f0cda18e433c8f51006e0bcc17782a30dbe3bf478d8701075e014c3fb880904163d5c459840506fa12b44b488e1087d00de01a802f00163d1c15f80091e6e00047858f2b081a00dc77e82f91e3602bc1d788bf12b20142057c00b1e8e002479b840d057e2232028c63d0c72072445b88cd040a07641a8403780163d1c0048f371e56103401b8f5300023c2c01a802f0ce63d3c33c8f51057e0724064809706420a0410488bf117a1f1c4ac896b1e763d5c45b88ef102e014201bc035005e18e40058f47057e002479b80011e16072417a82fb06023cac78d8efd081a0ebc0298097041600dc140403580163d1c15f80091e6e000478581c90c82027c78d83af006a3d4c17a83011e563bf42068053041622d44b588bd111900d60048f3700163d1c20282bf00023c2c0e4809f1e3619040048f3700163d1c1d786d91e560bcc77e8053041622d44b588cb0c8e00d204fc2ef05f60b4c795402f80163d1c0048f37005e07cc0058f47057e002479b80011e16072404f8f5305ea0bec1808f2b1e363bf42068053012e0a0445f8959116e0d74101409f8c86002c7a382bf00123cdc0008f0b03921a7478d82ef05f23cac77e840d012e0a0445f8959119a00d60e78350805f00bc7a8809f006a3d4a04fc00b1e8e0afc0048f3700023c2c0e482f505f60c047958f1b1dfa027c1d78053117e44141054035805e3d440058f47057e002479b80011e1600d44b588a9117a027c79582ef1e363cec0048f3700023c2c1bb822d0989027e0e4840d21bd01460058f47057e002479b83a9113a12cc795840d08dd00d60178f51006a1c8c7ab4035916a002c7a380011e1600d47a786830f8e3cec0d481351e3500d645a802f1ea23cec0058f47057e002479b80011e1607241bb889d048e3cac20690df10f20772017c4e300123cdc0008f0b06fa002c7a38405057e07240f188a712d222cc45d827b005e3cac78d82f3075e1f5477e402d8416001c140400b8016000478586450016000478582f706ba3c6a005c0091e6e000478581c9005a3c6c1818311061e3cac7a98efd059a22fc4ac88ab001500b60048f3700023c2c1be802d1e56000478584c511be229c77e8969062a033c7a9402d80123cdc1858f530d3a19c44598969114e002479b80011e16002e0e784c48013000478581c91e76002c799823f006a229c4b488b302323c6c00480b11e8e00b479583090cde3bf2016c0b11e8e002408c8f1b005a027c01a88a712d23cec0008f0b00163ccc11f80cf11be1cca004c00102323c6c01a88a712d222ec4598f3b1e16072405a8f2b00120eac7a3400982323c6c01a88a712d23cec0008f0b00163ccc11f80b51e56033c7a98267219a282c6ac88b303ae072415a86dd0012081c34b869b0e323d3c415882f0d0219ac36386c90e9a17fc3e74009815e3bf479d80011e16002c799823f0232099c05a90cd1ab200d41598099141622b44a0889103ae0144004886b0242010c01540b5815e076c77e40af82323c6c016809f006a229c4b488b31e760004785800b1e6608fc0e482cb11be014c7958207016a1a7434d8f471ea63d3c37283fd1eae130c0574119805a00d445389691176002c0eb80011e1607240588f47077209e43b2811903ea0a7477e8f2b059a23e47a9427981623d1c01a88a712d222ec0008f0b03920c0c188830f0db63caa0fac05f02a209bc10f40af9e760004785800b015e3cca058c0b1057e3cec0058f33095e))))) (q (q (q (ReplayFast.packedGroup 6 0x22f60cd848d037522ee2dc87ba917320242b048b78d061e0445ac6590d8d13ae2cd877909d504d63d2813491671f8c01748af8bbe0622456c189031a04fc25a4897891205b41e447fd8b1618c22e4c5c90bf61ff23fdc5830c611ec63d889728b9337a44178bc707520fdc0858deb10921acc2e487fb1bce163c7a047fb8bde1d5c337863f0f8117266f483a90d66042c6f5882f178e0fdc6f1806b0b92379c3fd8f408b9317bc097866f115624542e48971112e05fa455c5ef0eae19bc454c63f0f79229606880d7005519be2f786250cdd22762c78630913714cc29886830d461b1a44cc53d111b161c2ab487b86aa0e7a160c1470cf9042e085888d058210ac43d4893838e2f4a446c5fd111922460958188911b042c215888c911f164c587488d858218c42c98b0091131f9c3f2866a910f1874408488592c22412441c1c7152921ee0e38bc490f3071c5e748738f7e256c4bb862912ea206a085c0b5021521a63cf87710f9d1b6e3f0862908ba1e5c40d410b8582375c1d48de9105e2f1c2f783f70d661b6c6f687e310a221a46808b03075237a41fb86330c6a432c2e88de30d9620cc0358f3d0932042c6d9832520211b6e6f486290fc21e4442187bf12b625dc4ba881b08ba118c6e68d0102da1b6a438c8510e4521be1f0886b8f2a1efa237c5f708dd00be24b802e8db71f84314881b103211142308705037a1b6c6d945a98b2e16a2160c2c1038621aa436c9430e8121ae160882f10d307045e3486789ee146a417c5fd0ff9205e3a1880792be25844a347fd8c621fee2c98b028fab07441d0475f87421d7c1d140b1891602c2237c77d08dd1f160cf85410c3d1f0e2cb812b0b551d7e02481f8858302d41608d010f660b0468483a90f861acc680832910a2343441d83f3159617f43c890cb0c62340c2c1858d0bd634143df87050ebe258a3e1c2c11a021c8c3d9c1c717251ec649589188e4717f431942c1816a0b021f2c97712150f663b8880c85830b040cd83a90e460fcc1ec83e51ba2371c24482da8e470b041d487b10e450b6e3f482da8e47066c0e381db179e2a545e190cb0f2a2f2435b85eb0f66424c0dd85d302ae032406e80df08e218c45df8bcb17a6160c22a87b50e161c8a3d9c1db17861e540cd8445092212345e98bbf0c5221143df895b12ee23444ba87b5103e055c38581b701be2f2a3d8c2c103360ea42fe8161015e18c42388633036e1114246858310760ca43d8838f82c20e3a3d8cb0b15f61acc58787af8c521e443d7427b83aa09ea160c2c1016a37a2160c7e907521ec45e387b305811ed6233870e8583286c0cd83a90f6a076c84981bb1606174c0b590cb01ba18c410f8de31b66040c080806b05811ed650d819b212606ec58185d901ba034430f86e905311ece3d88bc707ee17bc3f48445092212242468ded1b9a36cc3c8815b04020ed4468897712b62c0c8658de30d6e1efc3de883b0eaa20323d8c5fd03b602bc23886310c663734222848d1bda160c41d87951b6618a419286b30f5f1c1c3a0881f0ecb09e44a145c38b8617041da47618b2e179c099875b0c4616aa17bc59b05ed01462cd80508ebf1d043a3c94b129116d635987be81630d5405844eb89d616d23a2c491015d1cce0b081b7031a062406887328e6f3f84128909a8e6704f425a47238c522354469892b12c224444bd85690c1a2082387c20107691bee4be86f19296230a36dc0ed1bc90f1e1e3896e8daf17bc3128597025e1d5c2d586d58c7e1eea337c597025e19ba369c149028200aa367c16d0d73066c0df469b8d62146a34cc53d0c3d19063108640806711cc42c8032878f25c44ae43c5878a177c1e346418fb21e442cb85e70eae1902202c4050f6d1a5e3d386728cfb059433ac5f7031119ce42984e28ce3165c337c7570b5519b635887408c93122c01946478bee0c82322c48b0411190e04190b08c8316ac48a891912e224ac4ae897912e61edc40c8721100518fe857895c896b01e4036802a895b1d6c3dd43a998a60ea467581c1095a2eaa1d7c5fd07550ea662984b502da0ea46af83af1ad212b45d581c71ac22b8c23e90cb037a358c06e80df1ab2359431f88591ada1b2c38e84610e0a1ac4832463f8c6a040c26744ad8bfa12b231ec601031118e63ec81f68b7b25dc468434f869e23422dcc27912b515d627b855b92ee24742e5454f8f421e94335453792fa13964a5890e89c71f8c41944e18eaa0e8a25dc34b02b60ec225acc531aba12ec25a8cea89871e541eb9090896b070c0e08d61175617f425a81c31ac207045d585fd095e35ac57183af1ad2130c3ec81f712ea25dc48985931e82359c26ac5e70c4a13162cb8757034a16aa25dcc531aba12b42f185d30ba212ec6b083ff1abe17e42fe85f11ac62eac6b38597025e13146b6885906b913161d78d6907c6056c3ca86290fc21174261881b12ea25ec4bb896112b6225448f87bf02fe143c2e544c3875e210c6b444bb838e17f45d544b59ada216431944b38b263d02257c85f0c6512b61d58ae289531244849447190a218ca237c59b028e16e2236c5eb0d621efa168c62908d60b42221c6a50d91104e04d802a88171f9440644058b8a146a200c47d080201540de41b590c206d2200c47d0596025c0cb802a87ff11dc84943fd80560efe0cc81b6875f2b8c1d6c5fb0757) (ReplayFast.packedGroup 6 0x16fe2dc87be8b5b165c2df85ad1ea205fc44a81370ab6259c6f24f518a1a14542ad895b0f793d3e1c2897b0db53d3635186a10bc13d2e4218bf49bd71a0c6f54f3b9c96210c7274f378f221e5459f4f338eb222ee3ec88bb10353c9e3c887951d013c8e3c88795180509ee154827a93030ce415e42818502260278dc5e70eae18844b84f198c0a231e2dc86da801b00344634f0b91761b6a0aac08702ca42c20a7c1550026053a77fc3e319f93bf63ab87ba9def1a941134ed580220222769c47b09953b46383881e9c13028c0154ded80ee00aa6f5c6811025235e23e819b0d9e0d541e2841d08420c1405188d6860f1b9418382989147228c2b54de98fc2118440d49758eb225d26f3c6910f01379628587bc9bc711844a742098ba6174423982089baf066c16d4dcd8f221eea6e1c20d04d136fe03b807f00551b0e35f86c30cd536ce10782669b631b743354daf8666132a477c35511631fbc210471191de22c2386c7110e1a19aa6d6c19901ca06da6bfc5050bc135e62fe81889adf1c2439f496d92da200a6b6c5a70c7f18fc3db4d598fbe23b2417c8850b96146c0ab8d58800320bc0004d6b91ca25926b4c15d0c72359e3cb85cb12f5359634186f91ac719643c14d618e961e0a6afc163011535761eb87ba9ab71fbc41c4d5980ce0632680c16503191d4e3cc8752868317441a04cf38c361572675c0470d1e13ca638c0db0055314e279868b0ab9039e0df80e381c6039c0154bc78d6e21ba5d5c08103092c0e040818c95c71e5c43a46c18d8219aa202c88511e21012483c39f120e0e92515c5df031928760b0818c94371c0c41c4a0b80b209a2504c4dd0eaa0bc2459c851116526462ed858092ef125c0dc400180022c0a4bac3ef0f7525c636a85aa92df140c86347b18f62200a4b5c62902b61e5c472897f103114de2b38537103125a631081310eba16aa4b0c7a7092e20e24afc0550111256642487d9129b1e444a64957892225424aac08912a7006c0a549518fde20ca451c4e511451f0e3aa87c2929f1c1c40e494d8e0a20624a5c557008e13ca481c2791205243e249890e92931e8c1ac87529283183440c428f851e108a49ec5f10c5d24ee3ec87911031106e20d861e927307dc2dc8604926b00f404449338042052a498c6830df224ae32c878090d70f8c43548f58a821562202c7570d6210120b7c16f11e900060008bc70756173c44e8de30b0a379486280df125524b62fd885b0c5d22e617b84e7117100062c98000925734040e08c70925315ac29b881c924f17c42384921a156253248fc1670055238e3c888758fb2206a2e4c1bd02eb06dc0cd849c800317245e38a1b143a05d47a08de70b2e17a443a817d02ee0eb46f483e307de37346e18c71038234040b681db058e375c48f800100de01ec042802b1bc6047c0db81b901be037422284971bca36cc6f6862709ee1c2c3c887e10013172c4bd88208003076c6eb816d058e0024000829511c5247e0b68eff00de01ec015819706ae04a243ac17502f62f1a0bacbc71e82379c2f483ad1bd205d448f89211bd6432c31a8de3107621446f686b10f2221d43df491f978e3d046f3812f18e1181e31f85a682eb2f1c7a08de70bd20eb46f48597123e05d44908deb219618c431a8de30b9e20ec4288ded0d6218a43c887bf12b6257413c855b215e143427b85a91bca181c40c8703124b14f42bc49219e82379c2f487570c4216ac857895d1241248e27b856a9243432c31a8de310761ac43e0478b8e1215aa3c2c78b0ca21e1248fc179178d24760b381288dc31b8438d49198fc2206a48ac0e10afd2426428890892232144324490f841a0f32432c21310c9241648287b692171b9414d4693809a1a4c0fe49098f4e138a482c5c50a310e5e3f1883084af0e5c12b83ca92030d541e248ff8e0e119c40f48fd8fb20b422e4c5c918e123ee01e80410b6d23e602d85e091ef13bc17848f582d200aa456c5f711591ebe42187ae880305b4200467b8cf6445243ac5ed10e91ed63cb87b48c83210c32040538cfe014a3e6c1d521c109f617f87cc840f072487241cb8396081a0e6c1cd04f909fe0e6827e8b5b165c2d641e38392078a2d5c5970b55169e2cb85a6903718a440d41b18c5606c240ec629103920663148818904318a4410456b8c4e15aa2b3c6270acd15a6313856891cb24ac47248f3925624222e5c9610b9523c64b0895e91cf25c447348ed92ee23b2477c8f31201192e4b4892d0c951846493861091db248c30848e7924a18422e5c91f0b95239649085ca85ef17cc17b48e182c206e240fc629103d18163ca86048123075c048415183a60542166c1cd0599237e0e9911290ef075443b48dd8d223c8a46dc1d721e1235e0ea90ba91a7075484c41fd83a207f20fdc1d103f513ce26b84f28ea7167c3a941298b4204a20fcc1d103f108960e98224844f074c113429583aa0a52111c1d3044508860e98220843f074c10f45b78b3616da2ddc59b0b75141626c8504853b075414e429783aa0a5a14dc1d505350a660ea82988013002479b436f83ae0dba1b8c1d706e10db60eb836c86d7075c1b548d183ae421a20fc165083d22762fc889c8d9f1224367469788fe1a5a467c1d311f9233614f88dc9197057c0c348c98bf218ca462c0e12189230e27d85e0918314f42ae48bf81ba)) (q (ReplayFast.packedGroup 6 0x206a2bec57f0afa140487241ed86aa07b40f591908dab1d5c36a85a68c8b1e9c322452180b6148428251c9874a0e7c3a68780a38f1e541f187bca38b066c8ca51c3833606da8e0c161031a0b1c25a51bf90be441a8dbc85d0ee2204a8d7c97903e6200a202d1a109ae199432981df080a46bc3c087830be246dc2db51af880a077c8d089a7233a135c8dd862b130e46bc4d591bd90b21c8a8d7c1a5235d223626b84db1119101620291b8a37717c417851a789b6198426c865b0b1a469c2bd51b989ae136c2c98556a36b135c26c865b0ca617e42ca852f0a620214363440583be10128d8c4d70cca194c2fb85b705e2051c3c144058ca619848d0870109ae136c202919d01862a0e2c98558880b46c432991a10cc2227438084d70e460ebc2fe883b10b226ac2db86310b06269c0c289a3002e007c033808b0672132422288e312f225ec857840509aa2682202c9e313d22a0c20251b1a342194c26b8665236221648da85f105e20eac3c191b7828e46728dac12b002e00a4315814d075e269c8d789aaa3671fd430f51b1802e00a4391910702992a0e2f285eb150546be4d1864113411ec63ab87b0a35b06042f051ab853a0aca8d4d06f204a1c9c83851a781c21c642bc51a58e3216028d1c4730999468642f8723211246728cfc9c50d6226fa8cec9870382260a8cdc33d09a5105620a861ea3330a5c15a51978fd2203a8cac7e90c3d1d7e130875ea32717d42db503b83ca0ce41374fbb9f760dd41be8fc29f773eec1c3903aa3230f141098215051a42d4210512983ca0e822a1c0d50a8615ea3d8c6210f6216aa78acf15225246447e0824b1e1946468948fb4a31f083424383cca31b16cc2794205908208128c5c48f12a11b0635e86c0a31320ec26948c78bde231c43543b38bde1e540ad886b07c6256c2de83b2a30f003c00880f8a30b0e6c0c451839d7a1c2c757427b813a09ea8c0c1d703aa10928bfc6a5044145c612e9170a2ef071461d5157850e0a148bb9157044945f60e08a04a2f711ec2645179838226f28bbc65b043600aa8bacccb038230728a9d1531a8545ce2318e64a2e31a9402c8224a2df22144334e358e0a38d287dc6a9044123a687d88e8a2db017c10f516b807a022a8b4c0590445459e02c821ea2cb0ce42645163867a13228b0c3570791457e19784c8a2bb1f1c3c0515b88ae114c2268d26a2b3088c8abc01f0cd54556234845d1a61454e22d8e90a2a31aa4111514f80aa03e2187c05f061e03e28a6c0590055452e37b866a81e302640784d99953e2b540e08aba8657028c46942c59b3210cc6c5400d858a003419551498d52237a8a3c6b3064a0f8480847d38c061f4a8a2c24304923cba0b8c18102e1003600681cc9f1745147c583911f6d45161bf837d1efd42ce24090b2a2871e444218818a2830cdc264513f8e9a0db2891c0570302448a89ec5f50ede0bc2471c83d11c544ee2958685008213ca050c11f014200aa6f1c7e11bc544e60b6847d03790a5e14b829d013a0af289bd04d201e1cc482551358d62278a899d13307a60f545dc513397e20f7c6c051318402119c7f2512f87da0f5c1f78baea1db1e44876512d8d660f841008fe6899f0cbc267512ba2523f047d582391e1944a6894822d048a3c72894cf3d045e3f9a893c5070d89443e3598c5c9afb1ac46be4f159e2a090c11b824f1e093c56887824904623c52887d10f1e0d449622c82011fd93c4e1d486b31e25448e01e808ca2430e9488fc12106e1447600880210299446e007801b029928fe51f8a410a9d446600e801f0a9d445e2c3862ea22b37ac36351138dca0a5a888c07d00e600aa887c23d1f4d19ce33985d1095d44360108152a2131d6c45451078be218ca791c6a10f55379640a8f231bc924663c8891881cb03a4072802aa20b1d5417b5103809201342db50ff8caa0054333814b0f060c8287ec69f0d8a43e6327871aa1ef18242b3460d8c1a159a87ac1bd0c3617742c050f38be243cc3a688d121e943c62f882f121e20c8287ac7830d1e16da879c32105e20484878c04b029543be41e87d921db1eec2dc8818a1d700dc11350e58a8600aa028c5f300a1438e02180470b6d229686688a50dc743340de81bb02d61b8a870c0d301b200aa86fc07b00de00aa86ec09901e5436630c8556a1af066c0dd50d58a02036c2bd50d38cbe1e1a866c19702ce06e248ec797076123560cb891c8987116c0ae84c3032a235406781b0a18711dc0dd50c18dfe203a85ec283083941ae424906a906b186441a491f82d6247a85dc1c11a9942ce06e81baa15706947cf50a18bce17ac610509590b242524b3c79512cd426e3ca87911961426624080dd0379425631985d10ba60d726b5cd6b0f7d424615e88770565423e421884916e515d6313857491571e54455508d90921b5a845c5f90b2a18da454c5e7115216aa844c5930c69421e0e08d1ea10b03b40dd44c382ba130a451c8a30361130e22d84c2a0cb1d6c09b4f5f8f2a3c6a3f6c7ed10713d5e87388809d0b1e543c88e849eab174c3194171823a05c27a8c6590f0d3c2e34881fc9a1f343c23584611a4d343e68784631c21246e287845d08d234422d6c6b10f5d143e232845908ce34da09bc5970b5a244c48d90af0ab604dc4ae817f0a1e1ef26f2c79717fd002627b800892cf210c7854895903e) (q (ReplayFast.packedGroup 6 0x4ace38191d6a09b0ebc56380b120994ac628090c4a21f06748874c5398a61562957c08106760634137826702c63bda93bc07d028606122c4c53d0b121572826c42d075e2ae243dd27712f623c44bc90af0f22179c3108757209a1eec0e1926902560fcc5bf887b16f207945bb51618cfe078a2a1c3ab0ba617442e785cd2112164c29e91d70a8620ac411861f22c20682956c5d30c8913b624390bc809f13b447d90e32206013a955c62120994aa60e28b7ca54f218c39152a5a54a070c55a92a5038a070c1d78b7ca54b10dc950c1c503864a82951c5850e814a86562929f875e2e3294ec0c30ac14a6e3c2905aa53318ac55b8abf157a2b043ca815d0bd61ac427b85971ad54a5e4bb862b17122e145bf86210d621e540ae86d50a1235aa94ac90d0ad54a4e0618116a3af161c8eb8924a523161c318528f8b2a3d02946c587251717f431852898a72159a277c4ef23750a4629f82910dd54a1e21a8cbc92431d04490856a8adf15bc2f041ab8b6e06ac19042b785060ada942c5770bc1282635885eb11e228242e2846c97cf0f741f483f517cd36763588d9ca2e711a48b952838d661ac46c8528196520f5c59b4d8d8d663632461c7a9118549fe3d3848b1ab5169e2f585a6a4fb1dec3b5866aa4f71bec1744d6d8bce35b2482c5f90b1618ba2d3c5a7122e42bc867895d120949e635985c0a4ef115c4715275910a1462939c6b110d549c62f8832089fb136427e4e3f87de0f8c71f526f85120ae28f4c20d23d149960f2832d1b860ad414386c2941323c444287c11412146224ac7a7092a20e28e9c4f723a547ce19691f2a1ab0cb49324a1b8c3a286a4b9c7a7106123ce2c690d48a37200c1e389730b8a23cc28d526d8b1a3d02935c863220d49a63ca83dd0f75499e34086c4a4cb08348f15263874a1a248e452618b82201c39d4045808a48126b1c64d1ac5497e1c88fc4a4bb194c3328782a4b700dc11252598cb619943d59158a367199433084db2365495e32a865d0d894956329865b0d89494e7a686c482a3099c0a8826ea4a3196c11151a58cb6136433084db2349493e32a865d0d8d493632a865d03a60744362826892e3179c4b8524b860609a2924c3cd078a1e8c1b7524792b609e440f52458d6648fa921c6df053949060358f5a8c23172c308523f8f221f842318872a22b04d488a4049809207ea91ec52d0d9548ee3b2873ca473021413652378f223b4243bc30910ed07f602481fca46b07941d25121a2420e82919c12106dd48c63d487a30de948be3c8922f21c901de505807704dd48be35985bea45b1d243c1864d0f5548ae10f822100c600da914d043035e3dca913c22300c60f22912c95b04f223fa911c5ef02b205fa393c727209d36ce054829c80df01bc6d9522183a20754159521f90a6203a90ec1e50565486e4299202a41f09bc13386a50df1361690783f707c636128fbc85923ed486620782b49b3b1acc6ce52178b7211b290ac1e5130135f63598d7ca0b30484210504d8bce19c2809d01320b21cb4826456d8ada187a909c33909a54846197917aa41f2edc1f08bfca41b17442e983c8a417193c32f87829ac31d2c3fa864f1ac146be3ec91aea4131e543c88d88a3ff193c32f878082d30f141e6816906dd25b63ef8c7112d946be8d788e29ab31d348f641799f2e05e47a14c718c563562346c28923fd07f634681fc81ab035463852078512108a902c69103f53cce3c88f32a4071f8c407520185060c628ffc213005547f623c909e9417282c13751fb8f0a3e528fcd03b03ca282e5058088a3ef11e426651f588c624628f9c1e51b8547c623c89509abb1e546ae51ef80b2022a8f6c6910f05434e32790d2a3d707441cf514188f645028adc4830ce537b647d818688a31ac43598aee889711442258e6c93cf456c4f38d3683eb17e42c581f4902f205c3df44f98bf2162c27c852f0a6a01046f651e9890e24028f3c5ef07ea1efa484c4951211138e42884e2878f1edc1e388028aff18c42e7857ea3cb1e543c88e78a3c70794133515989b216742f040b9817202fc01548cb8bee04fc46546078bce181a887c35b0253057c09448af8ba222ba824c1d703a60f2a2d2d05b1f2e169482449e788964562256c5e70959274e4f389e9005527464e989d100551ee6358910e8b831ee42e087c08c0f181c3e04d59832a3562581c16516051ec62f387b0a3c30e941cf874d06e120ce31985d11065477e24690929eab3d540de48338fc6126441947fd8bf21ff28eec1bd0ba618c28edc44d088e32c28ecc16d092606f28eac58d23aa475e2e78630a3ab038438a857ea3a70c848e7875509ba1f048688518a31b46345a684531669473631482790ab6182c87251c78b1a18c42e785d30af6186c0db518d888e113459f4bb58d661ac45da5159888e1134697513783a6456251fc7a7147d41468289136a1df1e4487751558bde471a8a2c45322a9343e123914491ff1e5c47f416782ce06da48dcd0f102a246a477c48b11dd23f641f88fc90d717bc43550a1908a47326ebc68f231908163ec820482e3015c0b849778bde42824b4c16d12ed1d3e2448dd6839317a44b440538392014a38fc74f0e3d19063148640a3a305841ff51cf8be216da2f9c5fd095d13ae2f984eaa39b1f8422690e4a39705946bc51918e0a183440e50e58f22) (ReplayFast.packedGroup 6 0x20ba8abc1d322ad04de2f6813683db07440f650ff804e43fa6b4c6291ad126464c888368dd714fc3754217890e463c1e6821701154af62478d5aa323207c2e29190a56f1c1471952978fb22072949c4ff0af5491e1ef87b480df0cd403743218bea0c8271fce3f17d60f5c5fb477b88d6238a325c64b0ed619ac3bd864a91171674445522387e649e26f3cde7073d47ae358873aa3ab167c3c3510f86c204a2870c1d723d5434637f8810a0cb16842cf8370a09b13c42db4e5581962d9a6ebc05102720bda2e3c5c70ad535ee3ab87b698e31e9c23f883694570ebc00249dd866a438408649d98eaa427207cc53d0a8203e231fc63f0b55104e2ec816308251d8619287ae8ce313fc2f0418f831e06c22adc7e10f250a3e146828f00550f1e359886e85b71c14661400589620f1c002867105b62fac86590890966304c4bb8851182e1ac460e87610eb61e4431f42db8ce20f1c00284b10c5612cc60b85970bce188c4ee8c1d0f22432c844859318261ac451582db17ee05744ec875510121edc6b6895b09ba156c2ab84f70a7a30524ecc4b1078e276451542db8fd21e441aa89d90eaa20246b684dd0aae158430d85410a7e030c8ea82da93b3276484e4a2b8ce212c41e3859313ba307400284b3182e188c2f38597032218ac60284630fc243944bc90af11ce14e40d286230b5213742ab89d98dfe00024ddc12f0b5526de37f80c32579259600a8027029519c60e0800589620f1c3158005170605642f790cb2112164c1d58cc110a23d042e785d10ba61ac46658cc50f22165c4b28cb30ce2329c4db83ef13b119c62f781590c560f8c234886b25761e4c4ad84f70c1e227c33849b7992e1fa43c889df13b608a495b8355190a0f2c383846b042a207c325897b0eaa4a5a4b2c7910c56065423187e121ca25ec4bf85cb019e13dc338c1b10ce2330a3eec08506761312002c4b1136e26ec5c18c9718b61f740ac85ef13ba332c3c887bf12ca0014865859319823d040358e551989277646c83c693b304c483249b789620f1c3158b8318b61f744db81590bde432c660806b21122144665879108da256c4b28279000a488c0958543198a165c6b584f509ee330c8eb90c50e06038440f846b190926ee4dd8bb307da2faa4ddc3ef07ee35ea4dbcb8307ee316a258c1c3096125b618480fb056524562c68914925f04d43a1d2670df2202a258c3af096116462fe8b02896316442f58507078e06b40e2892f0962130435888d9171e1e443a1881f12f625f447887470f6e1d0439e87550b06161437683ab1e822e1c84e85cf0a7a43142ae855701fa038406084f309421a1480e492f838a23645c7879108ae1d0c49749458096375a497d24708d9245e2c18f4089170f741fa8b7e860f1e9c24588ef06aa356c20e819f060e0f1246cc8512111228e2e7857a90e71744515425784da095c13347938f2221ca2c4c0c30dfe16223c7c4f70b0a24823a1c7030e0e1c145bd8b870de71634070857e8c97252437988108b230ebc2c845a7827a443a027c601028a013a1e7c1d703a60f3a225c457089516460e290cb03862e122a1c77d24e113b61aa84ec8a77123c28dc4710ba2138a26fc1d703aa1072262c591252510f63be8810878f10f482683c7075e306a1fcd0d108d90f1e1d7843d209a2e0c1fc8bf7078e10ec5f543f9887a413444e8c130d622e0c49785e70eae18843ca87b712ba42bc26243c786e610f4826889d18261eb484488630756174c2c98b83136e26ec49781ad074e150c60a83c70c8a30121e3c6b10c421d5c2c285a709ba245c26f85e70b2e1f7c638896d1146146c1e3853b128a1e4c3c787430c96092c46c83f88a870eac9568542925f0ebc21e904d0966305a475c979114742bc26a47dd8d66316a3edc31d00be0892387c15d08ca1c3a3e0c58509ee032c38489208ce30324862443da09a10f40e08cc88c0f010c0a6443d838210f2284c58509ee032c451443d82b241343d6862b075642242e988630ce210f41f183ef194e191464b443d8806227466086b1075617c466287570c42165c4ec89dd0b2617bc30387c109ba137c4ae90af03e6072448b88030fba1f6c2848d6b0f2624bc475843c8a13227466086b10a1213dc93092b319854afe183841c922f1bb42b080c3000119c644e8cc10d620eac2f88cc50c42164c2f781ad196631c41f183ef02f605f46538c970ce2150c48b8cc3219e16144334c718fbe1d5c31085970c0e1f0426e895b12ba31c40f9853910061bb42ab52bd83ca0cec15e52bb8bde0f8c3ca8d6aa573079414182b4a56f316c8f48c96a54b032408952a182ba06c294cc97b252f23c43db41d991c6076495548a388be1c24451478b89ee1e2a02ec06100b949ae3b68948a3ab10942438298a3a70cfc264504da54221ee8268815038a070c95284a70f5a49ac953887a9dfb179c77e487b971221ec95b504d83864a9482691d5252e2adc3ca83dd23a604ac0a38f1b1581474e55b83dd0bfa227455e86310bd61ac42c185872532474c55f5297875e47525e3c5eb178d475682681c5038618ac5c78b7f151e1e541ee815d113a164c1d58b851e82178c358846d1712256c4b185970ab61d1c94b84f7170e47548eb8b7b0e060c9c3a0504d83864a9482681c503864a945c78a8f0756174c32292b7885a2e0295ac6b11709)))) (q (q (ReplayFast.packedGroup 6 0x2daa176c84116a6183c019930316d20bb458e88fd08e611e459c8b6d10861c1c47f897d09ca21045a9860f23a22b6c01992f51b3d23f64208b5300661332176c4751b5d00ce560883b10822d4c42f8b6b10b22db40198b390c1e0bb48e88adb0c722c240ae846912fe033c0c881b10bfa131458e80cb25222d8a176caa505da2dac47e930316d21ac497948fd90822d4c42c8b6d0fb24c0c5b4803316720f8c2f787951076183c3df879312b611a4233827915b62c744ac819b1aea2d8a019cac100662cb4176843b16d50bb6420885f16a500ce4208b530c1e11cc104835512021074019816507921ea426482ef258d00ce307884116a611cc1aa841d120200cc01ac3a1119a1322019c84116a64c0c019864d0cb2217c3c04033954a21045a980330f4e217c3aa860f16d6267c9818b690bde183c4208b5308e624040ff8355083a20ec01a82ed0c1d225e2398355083a240417784c880671d549818b69154a17bc307884116a611cc48081ff06aa107441d889715b600cc42f8b6b006a0bb62768b08806b4c0c5b48b6d0f2209c458e803508d623f4383897b12fa23c437887b705da1ac406480cb16b642945b14b47807a054a4d0c3d30e1d267e0ed8ada8c1f21045a989a1133e411c8318b6d0c1e2d1c5b492ff107e2daa5a3c60f10df418c8c8460f95824c0c5b4930922be25ec47892fb15e621045a993070c1e2c745a3886f22f62ce25a3c5eb25e5183e9818b6926124bec5798b4720c62db43f084610c1e4c12984d2fb0d662bca983d30316d24bec5798b4720c62db43f08b0910822d4c1978b1d08c2183c3599305954a0fdc2f78792a2bf418c5b6930316d21e445a387e110822d4c584881b1bd211148af8b1ca60721040ef8b52a5f72c244208b53168e484c42f92faa6030f8c236506390822d4c84a8adb10b21c8c831521f8fc61bfc90f52ff8bf621848db87710eea1f3a97ec4810991418e8318aa4a5f72dac2198ac0a46f023c781519190862db2823cb2d168e10bc560460f968e183c2198b6a8faf2274279460f908217cc5a944bb84f246442de884116a61e448728de9103e183c3eb8b47208e2ce491b8adb23a211dc0cd8aa509761082823c84116a611cc82352378b7a227c0ae92d505ca06c28c8c84116a6214c42e8b6d246e2da24a7c7d9129d42a60cd90a8908321048c88adaa5eb160c2c7858716b62d8c0658922a323070c5604841a5f62ce44208b69109e0f743ca919125e942a624690a8a32321045b4884f15824bec59c879512b609e497e8b6d259e428458e8b47091a464297ecac125fa2dac2168b47092246460579190a5fb2b04428872323214bee56081db08562d1a97cc3270b594bde2fe80a181424b32420d2f9168e21040ed8b3890832b041718b6d08a602d45b5884115c625f427292f9168e17ec0e38aa502c218c48ef92f723854be621680b516d501960328222a5ef227406485830b0e2c745ad8b630e0e248a97ac46d25e722745ad5191838e2a923e7c80d04ee1f3c3508888a2e322140be8866a10b2b6c831c1c115811dd63ba8fbd8d0209da7c7c7d9107e20626d5c0bd018a00aa2adc4610ab514b602c852d0d96023c8b582d302ca45c26d2c82b062a1c726d1caa515e601ac5ad4d9f8bfa18da251c00b044a018c2f0417582ea128a43dcac515860736425887a8397072c1c8839306fa3e3a0e5c1cb06fe0e547de41cb9efa0e047c140078396001c0e640758c0213f401580750a6133d667a8af49aeb12048424cf59b3e2ee467a8d97038e318a67acd9f1772318c0e08d7519e915a62428672835f09e41f287050ad206bc8c84d9f875e2bd26c7c05521b9361e0b0818d238204040cb81b69aeb471c6d190891aea161444e8d9e9aeb21646d587050ac6217c6d487d9107622741d585930966367c2e985e31b4a13dc2cb843b12d636046c382091b1e070467a909908fa35d438e846120c5357e0c48d5f03094bc600d802101e54bbe08f81a0898b11d48af408381060cf4262485784de09a402c8226814302840dc435d82c2215c3cd835c814306340c48055007a02820fdc03f0d0e07ea14ac0a305294bb62d0859b02a54bae97590330e5240aa975c72d0e5641d2974c16100aa06326f6c5f7028a37b2973c74d06d54b960608116873b06540ae845b036101261ce80488da71b4c938503d802203ca3dec7570f790a4e00081c718d1084e2598afa83db11cc0f68355083a0f141cf83a1042a084c369877f0eda0a4c33541ed88e607b27e2cfc51f7a0e1c81e4fc586ea0df47e2456987ca09e42b452e38bde0fd43dd52e188fa133296fc859220d4b7610082eaa3271e248c98782a5b73ecc7e082371f5135fe01b8d7ea5b31f8c428880ca5af129c5f38e42a5ab1e5c1da52d3823e052a968c59b0b3e1e22967c4551da125060b08175259907d604381f48b8b1e541f0870e8ad315ac2b485c51281471e06f91c6a59b05840de4fef88ce08047f752cb8fde20c27bfcf9507263dfa399c733032e4702964c3c51bcf0f243d492c68747379c1d152c7831a132402c825904454b1642c84cca587051c93852c18a6e182441752279b6e19040978c68a21f0f1432c87a3244d279e3828e9091ef007401180ee8ee71dcc2fa88f690672144419444b8896279a6d9c19d221d059e0cb81668dd31ba46d9482f8bd6) (ReplayFast.packedGroup 6 0x115497c486f869a374c6398d0b03b6377c4778bd1026a2c1463d81c700022c3489c909510de36d40648e071bf636ec3f084f708c216144944c7391de3e5a1a6c8ef17a20d347ee42cf85020b3a1a6c8ef17a2056c6398e030f2a0f8c5868c731c062c142f58135238e37ec31384f7096638042cb86b11ad50b3e0ad834d059d23be1d78b0c833f11e493f88ef06aa24040cf92be9be3126406e92cc9a07051c1904c73875a2c32367c0c90d9d2f263aa92c2960b22745e483af16092f2644e8bc91a0600040e38c72917b03b445e4d03913a340a6f7c12f0c81340e5e48b0518e642c46819095238e37dc6f7888f1bea42244308df312b225e4857866f096637c2447c85f211104d68318135107618d4421888ea0c7073c91c859316153bfe8c78ab0826b073c09a8eff20c600027b9c83b21113bfe0e7883b1dfe42245854eff826a425477f883b0e4644540e091089dff212468541359076422409a9191000248e48ad8213212a12ec3f1883b1dfe440c31985d1072e444c40786dd0b0e03d438d86a91ee5440e41d88c9232200042f99095039e497c8e04f0b83822ac23a1d1031e1504d60e7883b0fc604d44648742a4bf2ac4913c1c115293bfe0e79191000242542f986971dfe489c54a5239907618d2913d08507c6481e0e08c6c9dff342477f8b92a38334243588d029ee73f9c7b982d71ff546460e79190a327074c0e88268a32320ec4278c790e4621e26bfc51f1afd463e0e18aca8b5718842d5518b82c6063281fc15b248d1d7e3af83a09e4b19643d4836f0791255601e89549df70cfc91c42df9e7e3c9416f8efa84873f9c1218fde8b5717942d54fdda07e31ea204c20108b210247ee4fe384023f8a188c31121f545ee0e18d0ca2d7088487d87a5072d457e110916d043e196c00786e29fc711647f15151804a00a40d0888aa27b422401950bf826642fa88ac84917a144264248c7aa17f188c88450b1838231ca852c10b18f13e5e7cb8bd0a10b070463c5063909a213c70150479786071c636503f8382342a7ffc83b0e453ede68481c318f13e5e0e08c7a9eff071468442fb85f64542221c5f705e1096e12d84429e5705948c74711865a0aca029c71100a536f64278a2a9b7316146dbc4f7125125864b4861d12c136d606e91d89b5f1e9c1e649298e1624a26aec3850b8522ee3ab8791117506a62fe81a89a97123405749498fca25224ddc6ff232d202e09785a88edf166c3b7913d0276202a20dc0dd114a438c47d810c8833106420d49918c4626ea41ac83513210c863bb83209a0f161c2ac4bbf90be18d231bc5fb10c218da5b6c33709a12dae03e818a96d3180c8e0469190aa462a169c15f05a515c62b8871c80931a44024841d07321d34885919296c7058497b4b5b8d2201225a9caf9108620fc67a80b515ed1b662f0852303191a760eb81d307890b660cd87ef0922108a003c69d0db20b640034b39908a1e4440f4b2d9ffe1454795489588aa1c2c422879111292c762fd86368b03126407688390c3218742c085dd037d14363ad8970895b1fdc0e6437b810e42c20bfc7910c5230ec5c991bf0bde341c2cb8623025e2c2467d84ad19fa056c1f189710eaa217c1af88c919fe340c36d897912f642bc1bd85cb0b5214340bf4b098eb60fbc4b844ad98762e4c8df8d07025e188c2f78791102a217c31a84af099a134c2c1820908f60c8c67f8cf91bd225e44be90af0e8e16ac3aa88130b0e1bb4256873e806b0d542398901006a107257dc1c70001008e00e802301e52bce0eb81d5084d2b6e0b283cd031a0624560c05922d52a960b081b6814b0294079499f933e354c3ae8d4c933f1d643ad8d4e92731ad45ae456da5022d52209c15f082512b638387091a950a4e3c884ac836706cc2b6420b8912082a109c21321122bea109c2131b7217ec1d58afa842720ec1498dbb133e21640008939042636da49cc939177e0fd444e8db50d6217b43ab86210b82257485789bb18d1267e1498dbb12722efc6de8213244d0a4e49c8bbf10be0a4a49cc3af15f523f63508f4d217e13cc2fa86ca90df037c89c48418f224a648fa477b8fc644521cacf7f072a497a339c3931f6d19261c08fc48c1f0484468847306dd12ee23c867285db00ac146920683fb05848e1403380664c0c4378b6880670bb4596930316d221045a9860f03fa2db423c867316d61d64019864916720f5c94d437f82ca0f220fec1fd06fe2daa0fec84116a6183c0fe847305da4c0c0198723154a1fa41af880f0d121e1c3a68421033642121bfc2ed165a10ec56041fd85da2cb49818b6900661c8c55283ef09762ce40fe8b6b0f0a1d6482d41fd806612ec1768b2d26062da41f785ef0c1e21045a987e906be203c3aa86891aba1e1c4ad874d04f240fc47f837d06fe2c747e38f9708ea42f40fe44bba606210c5b442eda6062da4307884116a623f423c8b6d10861dec5b5930316d20bb4552884116a6183c47e847316720f8c23c8b6d08ea2c7422280330976256c302875506bd1dee307884116a623f423c8b6d26062da41768aa508e62ce41f1815b08ee2b6c7938475163a11143ec883d0ef624e44bd8755070a491c1d88af3069644a458442ed90822d4c01984cd05da2bcc4208b530c1e474456d930316d2111423a847308f22c7459c8b6d0b8a0e144bd88e30be6)) (q (ReplayFast.packedGroup 6 0xf64437434d90ba0d3213bc3a906ba111424284770c8616441ef83e1179e0f4c5e08409069609dc1a6c34d08662de213bc85d0ee246dc13b87750ebe134a321c135178a37840ad9247070a25ec571810a8b23121422283a904020d7409a873317a6056c0ef85911c0a0ed42de895b0c851cce22283a904020d7409a87970db625ec1c283b502b61ccc0ef8bce8e670ea409a86db12f623c4321cbc7160910261ae83a9026a26c40ad83df0c86288c3ca8883142608042048445090a11dc1da8a271e9e285a204c88314260ea40ea81d303ae1ccc50b84091fc51cce4418a1307520d744d883df03aa074c0eb819b084e1fbc399488383aa074c06e8481066e0c5a399d131144d190e1d4835d13620f7c4308733066e284c10086428e670ea41ae886113620f7c0ea81d30c86080450980dd09020c5a321c1d3026a3faa1aec16121320d7432186cb1e26084c8e883a9074e08044418fe70e660f846ee488382c2459c3e9c5fd03191cce1008135224a3fcc2638637864a3f821aec10b0fee0584163860306ba193432c865b0cba1e743998b69115a16843c48f4d0fa10d760b086030c860d7431b86c886bb058484c83a70c0606348b3810b07520d743e986378ca619546c3863686bb0584321835d0c06426444188930e66198450a8a1f0e321c1c10086b51fe1224e09a866314261c64383820110c23fda441ca2714521cca3e9c7f710c21f4c13b879903c21e2243cc2671dee09ba3d9c2271a8d142e0d381a51ec10a56636829503b6118463742d588ba119c167cc6f117e31a214acc6d1b6a31a20bfc45d0f2e0b3c36d410b90de0a5416a810b02fe236405a8b05238e04d484483af10be000463c8c7518fa2de43828453058505fe05a8b05219604d41d585fd110605fc4289095125e00043d984b18d62415a0bfd1c702fe220c1d585fd016a2c1425887950f66142c43c8de08a171e54223850b1125220e1d585fd016a2f3c844885f15f521e6229850b8bd604d423686b112b61e4c1f282790fc218346ec417f8756146c00088bf04260ccc05a8b05238e06b42e985fd2386032443c8135131a071c467410b85aa0a540bf886f1562042c285851b895e174c1ff450b82160ccc58280b500022c2c63d85fd1a9618c4109858311de2c3a199c4910a35042e05a850b0666000408583d107ba1ecc6e38a25144621c42fe816125ee06340c49277093a01cc09e802b01c60efa199cb05212a217c2f986350b062c2c1f083e307522f145e9845d09a60c8c19985ad0425142e58280b51106425442f85f3095e164488385e3161604d45808b0f152a00cc22e86290fc21b6c0ad85970c461e4c4bc897f11ca42bc285880a91072c1405a813500022c2c2f5888310e22c04587918d0fc22db635887928f670f6c1ee8bce8b231e5c3ca8e0485ab05fc16a800115fe0ebc82342d582fe21bc42f908915fd0a5614a886f016a05fc09a82d519fa374451585f3240e2f0a16ac86f052a02d416a85910f6624561d78bce8f6721bc05a90848b2304d44478a2a85ab0b54258c88f00010b5605a8d090f2a2c1409a83dd08da256c16a8b930962236468644b182b604d43ca83dd08da256c13c83e50bd6114c161860d259e47343818d0519f213d448a42d584f20f9405a8d09160a21c42fe8d0d0c6218342c68d04852b21bc14a85f31dfe000214ad25f159505fe437817f052a0b542c8869710a21f8c01787b300021eb41098135064e2c1428386b1125e40cc2588344925f1f8c49747b3800230ec43887b2931b37f44c5c3270d621c243c7459198fa262c085898d0b222c3a4c6cc7d1316224c000498b90be422458742d593160b5434b8001016a3eda4c5c8b305a913f629a853309d213f216ac0b51c090a564848c7d144e28a414a82d5092636d45b1888285ab242463e917b052b242400085f317a607046868db5161d05fe4378295131626340bf80b518f2071c0e0800105aa36d4585486990b617ec434417f97a22db44c6898b026a342c00081c102fd342e5b681c71319183627b85850e0a18348a14bd196da262c6da8c7b10be4b825b6cb6d1b6a2ac25b6c98d187607145588001066e217c7694b0d825a188c584498d93162de44c68001152a36d40e18b92931b262c42f8a9508f62db24a4c22d20211dae3b5894893172c345e8898d13162b2c639c49316c52f462f98db50b22042c61d4b0d8be604d45868a2b17a12c362f9800103862ac214ac86f052a31cc5864c7b91060002639c7ad042631cc63d85f30bfa164486580010c620ea478984550b061d8263dcc7304262de463d80010386233e4678b0498f7223c639ca95042617cc00085fd160a18c42c188ee961b21bc58680b516152c364378295161a2f462f98591016a4292586c0b5179d233e5c988ef238e16145e5429590de233c05a82951efe2c141098455026a1c1c16148cf90de0a5400080b5111e05cc78582d5826a05fc6844295842604d4383829505aa000422a8b05038e02d41618c7885ab217c23e8f54852b084c14a8583125a1c1c09a8b050c6a161442f800108aa0b0c58591c71bf10b0e3c883f5242e2ce214ac0c904261c1c40a8135160a076c05a8295161a000442f847d0c6a15c4834900d08c20b0c16a8ddd206e3fdc35888cf20f92c36582813508aa23bc6ee8b0b0fc2471c6db8df891df) (q (ReplayFast.packedGroup 6 0xf7482b48e589ae005c01491cf2376233e3be814a881b10344f648ad885a21c421589f08cdb0014321866d13da10341d789a28cdb19b40024893a11226aa336c66d026d220e0e389c88cdb19b421589f48cdb42843c8870512f625f447887470cda10ac4f1466d909e11b426085850cd921760e289ac881b071c4e24275838e260a002c99b000a190c42e840d141e29a409b9089107646d413a86b314be290c2f58585178e258c867886700d605f242ec3af026e190c5348a71000a283c00b86610cb6194c00f89bd236a1b1c38b86b30e0a297c046806b1eb110364fd831793be0ebc8bc42758cc2196c6da871b12c109ce3ab8a64800b266c002817d875e26f2002c99b0c8629a4201800513f628ac424884314da29c4006c7e322a100163218a69000a290c1f1815b0f2a100c42e85ef133604dc3138661004a05f492a8a5f09ee003414e80dd04e610347718d6a801b04dc4cd864314d217bc42e800514860f8c0be8a5f09ee49540ad8627001a28c406e833504e60c5c0ff8275081b20ec7aa427587c6056c3ca85ef1ad60ecc76f840d1dcd09ce222849914e21f844218792801b29a45218795026e198432d801f057e089c38d800c82fb190c8da400d8e12189c92a8a5f200e3fc477784f70b0a0b5c2e59294800b21744cd82290c8629a420181370cc2009432d88830a0e161492a80051b6a28c414e871b0e12401c838827504e6000419d902f001a3de40808f5902fa414a002c9fb02b21424518800514e2222e4218a2a800b27ec0b98005109224245364509832a1422441ca5f0c8646d44cd485d9336190c53486b1236a297a063c4d7002e136c01288c90b1e218c2ac85570dfe031a267c483099d19ce7e2867307163f12321c64303be17ec1d5899a903b1f843ef8a8c8c87190c40e85fb0756260a40ec0b5085a1dd61d789a68ebf0ebc4c34733935e0ebc4c446a982b6359c36d46758fc21c1440e4643838e17ec1d5898689c3071c4f444a389ae005c01491cf23761ddc0a54137826e298c25184e1138114763f4837089c3071c4f244a38bfa0eac4ce43718336222a09bc13706e229fc3f484a31382222c4f2819b09c1128e321813686e327941b889c1026e128c52281db09c307044ff44a386e22704251813703823d044ff899d08ee435c08184c889470dc44e086a914fa0f8c3ca908d14f50dc63fb81370d5229f4332865323a227fc8d88a7b0f02128c8fb88eb06e1128e00b8029239600d40a943719502128c4714137826e29fc52a843313c904de09b8a81212a19d209bc6a914fa17cc4e0875f148a056c1f1885f0e6628e43ca80290cca0dc400b862913ca147488388c914f6053453984e1026d1d7e52a87750be61d7c4f24775938229544f2843314fe217c0e092e113fd1d7e2198a7e8e67295421789e483f7098c0fd46a9933a21848cd8a208ceb46844ff4643a3a210144ff451d89ae04ac09791cf14f5128e54084691489102630a85e084073acc3848e2a83c30784240889d04062c621e9c5f9095d0786240848503c2080c59141e183c2120441f88430a3a078405a8481108610220f0c20308fa120458983d30db625ec478879703c24c040ef84a28b23161c31a41e1840612040f08a970be62c8228ec1df1c7107861e986db12f623c43cb81e1040612041ec81df163d0f662f286b11af507860f08203006507861018481090a2c8c883883b0be212bc0f083d308fa120422287e107b2385c71c87970db617ac358897b0f2623c41eb83e30f6e383c5e48be287b30f4c3f081e1040611f4240844507b2128e240840984062c7a1ecd10710763d042c185f111c617ac3c886b112f61e4c47888850f6e1d548dd84dd0a32147427b8067143a2c4c1f1858717b90f4e23b848104062c521aec153001e40f21a6c83d07c622ea18ec83d1e650bae0a3867484070c7423b847d0902080c70884331901080e8e3831d05d611dc2408485088a0d741018f73069a077c44e8e2e869b056c2f683d307b20d3471d43d98b2e18a43cb8ae312f6172c27b834d1c650f4e25981df1c6d080e10184331c3d080e3ca83e310921b5c2f7815b088a1f64571843b0f2625ec35786b30d620e1410192d5098e084c0ff83d304d23bec0f28e0c87a735c49478d7286bb324441f879715c625ec47881df191a17bc1f1846d1176321c9478c8a863b1204242831d111e38f218ecf7308ee120418e888f1c390c7618e834d90c2422218ed1c70fc20bac23e8481063a1214240871d08fa385471c8e33256e12bc42f8ef50bc617e44b584f71c5d0c7622287910bde43944bd88f1070a422442f8e1702b60f8c1e3886b25aa11b46bb86af03fe3bec71842eb875e1204175888f17c50bae24083af08ee2f5c2198b7a853705ec0ec4277907a22ea101d107211638b20ccc20303321204109419984060e9c10980dd117e42cc84c833704ee185c0cc85d30bbe128c32b86a905360c7213bc0dd117e42cc19b8317063e0664485420388120d741d483a7057e080413b915f04063f941d4835d04ee0e9c20482bf22be080c100845908ce42546f090d701be37f438e87091fd1080e1ef83e104062f3a13bc3a904020d7409a8445090a11dc321859107be0f841e98bd317822f3c3cb86db12f625f41c286f104ee0edc0ab834d09a60c8c38382eb019206dc5bc861d0866) (ReplayFast.packedGroup 6 0x340e689f0800b00141a08137001a4684538888b13350d0609b800d0386129c6de8986800b0014330865b0a7611c4428871b05eb17441cb4005800a0bcc528885d026d0bce2028137801a1eb40028137002e1984014865b05ea0d0417989d707a6297426588e514ae05341a688c908190d361a0800505e626d44eb84cb10be0d32265c2f3000a003417a834107a629744eb89b514b6132c6f78a56899700141798137001a0bd41a083d314ba275c4da843b146a17bc26b91bb0eaa132c26b800505e6473c8dd839b068226d417a800d004a007c1fa83e307ee2944520899d1419132e38290ee87a7275c4da9095069b071c52842f385ea076c09b800d05ea0d041a685d303361e6c3d68025003e15ac1e9909508ee430c06480f305e6269c44e8633107618942dd89c9099626fa312c9f513c6132e38284ca8b7726ac38284cb1bde29d22d2c75721dd0bce26b91bb05e616ea1e9c56b07a6266a2b5c34d09c3174c1d543d3801a0d041e982f503361e6c312856b094e1eb443184d7002e19940148653220e053427087810b49138627089c28c4b0bd43f783708ad7212c4228a8c869b0bd4254834c87a70fd41ee89b2869b0bd40cd879b068200343d692590bc617c41e983ff212626f45368a4314ca29c4222834c899713dc49d897d09ca16142b543d3801a1eb417a92590be217e42f1819b0f360d0409b91df21261114265884b07a6291c4d98a4d07ea22ea1e9c445094e0f4c1ee884b002e00a4012801f1176270c0e389d28997189c4e38a85149228cc7428a77151a165c0ad870b09ee172c4bd8b3886830bd400687ad02c20d0431285fd0995189617a874506830bd40b0800d0f5a001433086530bfa45643c6862514a219b42388a3f14b646c41ee884b14ae3c6c09583410bfa05848ac87230c6220a49668101132d19b60028a5d0cb600343d681610bfa456433287ab0c4a294431885830cda294c4778a2d1b6a265a348c90d12f61832336d0cb132d18960b085fd22b21eb4332865b212a17cc52e87ab14b646c48e58a5702561902179c4d70b6e0e6c20e82f3099116ee26b80170052052c92e85ba8997076c92c43d394e2220c4fa435187a60d42251c95707a7177c25443a386aa0e8a17ac2f5062f27ec4e581c70e650bd61e98a0105ea28142f988e485eb135c1e98a012376473c3328653001a1eb43fb8783073600144fb89cb0c4a04dc17a84a3140d0bd6330865b08f2216418b841d09960bd438d44a390921eb43fb91b1135e17bc26b91bb0eaa136c3c887d912b225e44bd81f311e2200c3db86ed0d62155c2c789fc87a7272c25183d31409128e2d189cb000a27dc00687ad026e005c33080290cb617cc42f84bb029a2324503840d8e2e210c33643d3801a00144fb813723ee281c4758958862f21648fe400d87a6077c0068005062e27dc1e981370cc2196c3488717140e272c4fd8989108e1c1433086530946216c13ad1b904ea1032251c3af002e00a44d784a31126280218bc75f115a0c5c4cd48ad83be0f4a3cdc4db0b3a4652348c3d30cc2196c3cd885525961a4438d485d8386275a3afc1c30ebd207e3828847103d1d7e3af885c801b242c4568005132e00344c181c7130d242e45683d303be266a456c3ad07a5224e0a6812f1f45207612682471e0d206638287971031190e35a886687a7268c1e980c3081b135c26d8a8287a7001452c83d31406268c26d859d238a1984329870123710f4e4f683d3038227121e9c00514b217f41e98a0302c2076c3a2925887a727b40e1840514d106860cd90c2801b009400f81fd1a9603ca002c643001a00140d0885f2112268a0d0c643001a2a2421989ec801b00140d08fff0806212442183d313e200344fa43d3908620ec20183d3001a224a1e9c8431092271c546909522f906860028643026e005c0148025003e0f4c456840d0bde06844e988e525be27c426b91bb0eaa17c44fa879112b225ec47886310f6e163c89a41a1826e00141e98643115a005c33080290cb610cc485871703422a140a68a8710be1c140d28fa28343242c2198137000a0f4c32188ad081a17bc20184d70b3a00a4012801f239e46ec47281390eaa46cc546881d03421c1487683e307ee2924508899d88fa05b40de83c50992474c17c80f2921710cc00283d30c8622b42068403212a00348be48ad8be646c43bac3af006510364e189ad11ca10cc4e343d3881a0f4c3ba843313591dd62d186650c86194c1e987f70f021d5c3ef8017005210340a685e7000a04dc21988ad0eea21644fa870502f643b2456c7570c823e9442c89f487a7005c2d18029081a05340028643026e22b41e989c7025e269c8da925514ee1ac42c285931f350f4e00b85a3005210340a680050c86100c09b86610cb6217c006871707a619b692a890b025e27248cf866c92173e7c7d186b10e0a29e2456c9f110be1dd6464925513c644d42c290750b26261a206c0050be61dd40028433237a27d4320812b080a35e40b089ca84eb030c380400d8ad20032063c48511c10016321840d236a10340028643130e031c13a8871085a269a336c70520f910363218005026e19b4456840d085610b44f8440d881a213c92a84030c4e005c0148025003e1f8c4289151005e242c4f19135135a274427b8ef1131b056c95d490b90a2213c0e3919f1366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d2500c8c90c6a160c5098af889ab4254266883b10c2217c67a8af7143e48245728a01177a2ddc7688979215e13545db8f41113a160c5da87ae943f2be457287d90bde2ba438383e308ce1e4c82284510ffa1c72506c1db25c2217c2024a0788662baa502cb630bfa007c00b8005143a283431841b5940a0cf419c8a07142a092c160824b239604ac2f981b519ea2bdc50bc0330c822be250ac47f2589284e57285ad15dd281e197833d06722b945748a07159205748fb885915d6227431a8aef0b0e14245784a0786720cf4564832f15ca11941918b5315f223fc3cb897b11e222740ef8aef19ea4c042d68a930b064a2a502c339067a28142638a070e46092a508c61d2181281e50284c70e46281a507c03d00aa28362c5808a940f281c502848508fa11dc19e833916a62bac57c8ae902fe2a4a503c339140d0a9632c82a4940b0ce45028a07867a2b9a502c4cd067a0ce442f8aaf08762bda501c7e921a10e5e866816d037a0e5c79288de8497092c5494a01975a2ebc2338bbc84972b240e08aae84830904122824b1f69090680882411f8127fe31886350bf6218a410c5790af61c0c064818f10410d76978835c93fb17f450e41eb801e0cfc0f588788ecb44440c2418782c2061a39dcf8f0eca1cea4fdc5fb10c2445a4fbc161238647142a092e901e527d60a7889307412236248888c93d3028c07940fd81fa43722fac5f509e527962fa85e093c70c1408649c193822b3a4efd0fb208927461ca92330c9127160e981d50631254e00789529383070454c47eb818615720b4c2150799031e0b480c708661faa4c7c133025a305a499c0111265208e1d78b548fd7031c0b4898f0fde1fac21d8e488fd71fac3f78169212a46f468d81c117d11fae063843b02d31fac42c872302d22df406387ef08622e023f5c98f192e208c063416985c6031c4c787eb0fc61fbc4e08c95192e327c42c9095187e27443d3847f138a0fdc0b48c55041a31fc22f91070f0a32743ab906a938b263c4e08c9710b2031c3f192df138a327a4e8c9c1131e325c42c8c9f018e1f8c64983e325be271664e87570f0a212482d49c182e61f8c3f789c1029e1e144e28cbb098632e24e5c8592111271621880c693834b7c063898f10471fbc2188cb28eb704c466244c387de04c43ad8f94818f031c3f184c3131e4b1466444c38fc6031c3f78cbd131e33244e0882508fe120c2428caf191e313c1718ce50986032c31a8ac50b1a336a063c61d1046271406389c1131e1f8c3f789c8938b208c39188230fc6263c4e291bd10aa3aec09b8b56938b1f8c8de8d40933f1a1434182f090472744411885918e2272c4e289c10fc60b8c96f814f0f0a267c1f783d51d05267e09681c1133e3e524e8c9cb138a263c3f181c11a81272e4e0898f0fc61fbc84a89c9885e3a3a4e2c9c10fc61fbc2178c0e871b0e347dc48238fc6208c4e287230c6a164c55449c5931e1f8c3f789c51d1e42544e3c1c11a69271621789c09387070456f49c1931e1f8c72b89c1212a348a4e0c7e3194226d43f1898f237a395a4dfc013011526d60e08bf2931f263c4da87e30fde26f6726842b194126d63f7898f130526ce0e189b18bfa18c42c98ace935f0ebc56e49ad838a2e2a4d1c1c517160ebc56141ab8be206aa4cecc6f089231a24c7c437131d26462fe86310b262b7a4c7c7ef0fc626262149286930710e42168c949297161c29e894b118125d61d78ab092db1fdc08543c98bae17641e4494f8b3e166c4a749578b3e166c8ae494f90121e024a6d26310120e924a4cc6d18fa11a461d493ba2ee00021d4c26904560ea2485c5070d91241e2ec85cd0319167634f859c91d71d743ac8dfe9177371c3ab8dc48b3b167c2ce86811b611b7636e871a916b184c2cd8c529163173430f425384a60f2a456c64d0c9e1c62077c01f004a03ba2b9c5d50ae6187a339c1650795192632486728c771a0c3c34395872a0e241c3838b1f0509fe31d827e882b105c20a489382420532446c19b1161222e72a8b209107001444185870c6a2144006898e9107001426c84db0cc2196c38c85870af121fe4cd8327131d1ef62f387bc8b7718842dd485d9086253241ec1651b5d202e2f4880a8cf319e43e5467f908e4b3a265c67f099520a62f48990840f0e44103479b907a24ea3afd1a500091cde8d380048e67223400246d5867247e210ec69d043919b658192ae8c7f03fc4b646258bce18fa03bc00f00ed16ee2f386d48b0317bc4ba456b907a46ba29dc84f2445147e22b9172899700e443f431380c6147a126c6f52462090e10c83cc847b12740f084a4846f0c4c8a442359f8208f47d44233846608d439b824d04963c7211ac2331e2e3f7c1278fe6846708cc1218235046e3cf2121c2331e5e08f48084233846608ec11c8f348457090c11592db046608ec7da42438996090c11f82471fc1132e7d48fa7049a3eaa115c22b04622522206c26704d201fc362440595d62abc1e9c43315ed0cae186832a872f05b4924434d8ca222d21a0c84d08aa253a179c32d257109d638a858082fb164c8ee41379ffe28aa002c137000a0bcc0e181c102fa266a0fcc0170cc21994012865b0ca611cc4808355236210743c083a104ea44dc27681f884eb0d548f49129053107360f28906801b19843298274800b0bcc4ef8005026e) (ReplayFast.packedGroup 6 0x3ad460b85ef0ae63a2c0e080331a7a471c6da90cb1d5a389475286b10b0a22cc75c869122e2156a2b9c5730c3a10e46174a3990c64222509c8f110d711b444e8c208c3b071c2b9c0531d6a305c2f785731ce60f8c75b861d14263ae443187d91472389423387930d6221aa51cc0531ce600cc0e08d3d147222fc7454a39918e1ac48458ea49427014c75a85730c3a284a270c4e10951284e0298e73182e07040198d3d238e3ab44b18e250e1225a444e8ea492d3189c3ca83e30d62161423684f712b626341f290f692c712644b1457380a618742b9494d8382291a435c8c91d49187630e884f109a3b2a30eceb510923ada2b9c969129a076c2b9861d03b612b44354969929a014c0198a4714563ad24a6c053129a302c0e38e8a8f1f1ac43c7461d838e30ba2bbc49702da1e9c2c7896912c206f430b861d0aee00bc31685e0929b014c526486b838e2e8a3b0c6b30ec11efe4a682b48cdb079433646f38fb211ac2c0c5ef07ee48ba268c85908f21342104c0431125063e30c861b0841014e02980f9907644f2029c775031e1604029820903be03e46a642098b02014c8fb82090de603e61ff85d301f11bce793889d174635446a28d4f1a564c044ad88f104f21a443cd92b31a9108262c0805303b6082452a4581831e1dd42c046c7912e284a2c0c89d03be014c8fb86c71712338466f8ce3199e17bc35887910de61e6c4bd88f10b0221ac3db8c9d19561d5401a46f38e061c148eb8cd68d8f06b40ef85730322227402991f712ee1b1c0e08c2f17fa30c461086b102ba11a431c87d90f2625fc1f080cf179a00cc0da81b10186164c95246c780a60704617843b17de082610480f9875600ca029c05301f217f439185f3237a18c44308e9d113a3a7c2c185871d363a4c31487d90f223a5c3588a3881f3063c0298c0b19723a7436380f91ccd1b1e44e8e9303be3a6c358879510d6256c13c80332112216474f88ff1f1e1bcc70d40f99d3a227474981df1d361ac42f781c11a66425423e8e9f0f2203e470d87070f3625ec47887bf1bb60fdc36340f9838203e46994a1388e6284a52dc47d0991295e8b7869094ab296c68f496381ba05f2200c58523d5089e23e869d0801014e1138053081915ce85d8c2c881b10cc085422780a631da0c7c88f006503e66da803280a71dd402988591192077c07c8227185a484c0c7422780a6216446481df01f2422490984d3011e368c0c781b514aa3d0a0c7cd850d96367482b40f9942a014e07c818f03be089c6718c311d023b342f783e30f2a22742b98ec31d8e4c0435886270b0a13dc1fc8963131a369c86781e50a32014c76c422781f2063c0ef889d0806089c2068ba3185a30844bb86b1006648fc061833d0b26361426481170226079431f84a4881b29740e08d2b1a9a295c6a2422781f2063c0ef889d0fc2100c5318c2d1bca2ff461089770db61174358897b0f2623c46c287b703ca0ce43aa9121074a27d426486510cb2446c24082270819298e44e87e10066030c19e919b238e164c2648113088a07840648da50e0e298c53283e3118e405439c904e94cb39ec6dc8e7c94c73b046dc8ec494bb337c6558ccf14af1ac44634a5587be39fa0c7c033067a077c264847d088a030c2c9888f022603240c78a55038210cc6174a558866353a0c7cb89189629740ac8195031d0cfe35983f70ab503e607c833f0066223c52a433f9c8239845f786db0f2e25ec478889d03be396c9808e5e81f300cc844885f029e00cc52b833d14b2030c2018785067e164c44e81170226015407c4a5d99c647d466f40f989920e5423d80cd01f2156252dcc4b0876353a52cc86109a5295e2018c9d17de0cfc8434a55885e10c46704a538c321562526c43308563ada379c7030e0a1bcc74b4a4981961e2a523c1db1a7929160478f428e171c2c3cd4a438dee0a1c15c4a4181da00124dec553057921b60e08d3c8c17182c4de44018bfa3404200803d239506be38281af10d928fe0408a1c8ae7070401991c71aa10fe62c283f707f215ca26ac4d51b5108c61188f1687830f041e18d7e94731a4438284f7258126f6304853692d71c7480a492988d6032c49446438a6e18244b545738bda01ac32144cb9aae070461b43cf879e3b243848e3c879f1c1c71a439788ee132219fc2cb0c3611f40b68db5238e00141d585930ba20f3c45280c10ab2010408b833f072d061e2fe8186814b01842ea861f0ae60292029c0530995263e8e78553127923ae4c18a38917723ac45d4989886e26224c1c98313791d6e4c7875b170528e67248e570866325a51ac1150076044a1c1cf911f7e0e0c81c4a338e921eaa518d16d22ce0432516c7e9084928a626c84db0af20012513c015004e0534870418383064bb48d6412d826604b46054a2581c61b8a349c5f70d25288e92483cd024222ba3a1c3df22611a4e349874305e10e360978be886f30044886437786ee0e347c6437786ee0de47c04a219086328a495c64d12551b1e0da84c88d0f1a1c36347138e261e9495e483d88fe20f217ac2f50c65287e0c4815f23c1284e104816512020d546f34a0f8f4e05b41e68961046e06f2506c1470309280601b916889ab1ac46d041b5836a0cbc19e8339141a13542fe8a1d02c235e43918631098e4b345028a0f0045135684a832309aa11142638a0103be)) (q (ReplayFast.packedGroup 6 0x10823a0c5f109ae001439982f11012445a306c7050e82250c1f282790c191916275864500c21fcc0e18911117119160e181dd109e1fcc03084eb08de191447284219e82160c2f883af113a4a4421048e580c217c423884eb0fe622e61d78ae08fe701843f484eb0be2166c0578d4b03fa3d040d9859313ed13ee193867f0e0e49ea275c1c709d5106e444841a89d70184275877d03ba13ec7a085830be20bc426e82f707564a445508aa30bd61ac427b92750d2113ee030892709662aaa275c06111ca17c42cd87f31192163c275805105ee139c45c893312a625943b488090aae438c015853f023a13ea210cad708422b623f9c7f30be20eac37047f383ba12cc3f983e907ea2a623f9c8fd03ba018425981c71542213c358852f1556214449790568a5f213c3c8846d12b623c413c8691214219fc5518a9d117a2a5a27dc66b09f63d3429744ef89de4a022beca290af90a463f98290930726244c14957892e283a13bc5e704ed0bd642882f4929f1a244a746838d06255a1ccc3991ab1202e311880a9527014c66248fd8f5a077236cc6010db114b632688fc851f137c14742c390860b0a12ec25d0a590f6642483d891570f8c4554a8d83a6457a4d3c1311611018625980610e350dc644e8aa080c310e403084b3134d039e56f81c11551018688381dd0f5a129c1b881dd0f5a129c8838f410be24a442c9886300c2039a26ac6b309a9109e44e92911afd039e3f7819b03b6039c2548491037643cc0b589e9084d039e0ed80e6950f0f741fa8b9892df1ea44b746f58fe249aa322c3dd07d23462277c3dd07d22c92210ca090d210186322849103361fbc2cd80610d32039c45842eb82c20baa1b8c74510c501862cd819b0fde187c29f854109222bcc1b885f100ea247c01586b900c2431c88c835b8efe13ba073c48d03361fbc1b88af3091a352c0cd85f10b361fbc210861f00ea150448f80e702820d6c46a4421a1e61fbc24784208137267c362407582924132027c59b1192139c027858f1172026c03a443d827e36ca20dc6f508790cd624c8335083529361938b22948f216c88347db85061f6a4eec709254526be17392bc8de3216c37848b1a5e2425a338c6990fe642d41b486708edf387c3848e98825300ac09f81288de3066c3f4876e85d31bdc8d541dd85d227740ee81c7108e20ec3918c348dc3071c37042e9886a071c0ee82e9165e12d61d78bf085d3077417484b508562d2225ac3af038e077452342e98386071c25a81dd15e222c454989af150e17f431885830fd21d3c0cd81fd02c2061c0648b1f149a2cec38388ff12fa1bc43a382e90e7e09c43768425230a4272458c7e9154e2e9454691c703b6432c0cd8be118522ffc611870711fe161427b897d0756139494488b095e32bc40ee89dd15f7129c9534a87888a02bc5434af1838e07744ee8aa715d3129c51c4a939a9626ba546caa7117e2e921fec16107fa03a60b080e8830f169c0fe819b01ae46040c34a1d81ae061e0b082c7238e00140c344b583ba27740e38c35075e2dc2074ca5503ca287407486ff00e643744f482ba830f12d40158143030d2a261aa82dd078a48341e4828b006e44da543c45508ae3452542c14303de0e7a0eec0b503b92a0e770922b1fbd0dfe3cf837e95030c0c1334a7f82c601b40c643fd80e60ff20eec1dd075a1c6a53ed291163529de0e38a9c83bb10e453b83ad13ba077421a8b3083bb2dcc42384a703ba269e0e18ade8f87079489487c3073d26962c3892483bb169c4d389a516e6082c6a581fd02c2077459e8b210192050c38388ff01d225f45b384e5113a27fc5af8a7b8b06248a53cc32d243903ae07592b080cb178401b80648e230794141871094ef10e41d687748abf0aec2af855d0b1e033253ac19b091a429a481c90310cd29ce2c9929c94e311542298bd494cb0a340b283550b4e0f2c015916905121ab4204842493bb277443889dd05c6070c21c8a650e8a354a336c5fd0cd9299621584391d41298e37e914a94bb10e408547db8fb6480252ac14316d529361938b1e9493168c3fb875d23f5277617181c713ba291e2158c0c93bb0b8c0e389dd03862e92509c585149127762708aa6929b161c460464582da1912436c49904ea43340028a2484eb126413a80ed0bbe06f2435c5490c3d197e32c865e85cf1c5400282e690671c3407a47a5a1d219e20dbc617036d1dd60e38aa88e3710ac21c8b4a8dc3070c548465f8cbe1c6a2e1c1e700f621e22ccc42b0872303a074cdad01d200aa2b9c5cd0d3101be0f28bab010201bc93b813d01722772271c2010b860f1a07cc7910cfd01a63ba857300d221ac07c8c2d109e0f743ca81c3174616645ef84e3186223fc509897a89c7138c2158c0a8b3330b40e18ba307ba20cc6188599181622fc01944e38336214424884e3213e17442eb87a5222e1b82435c0690ae603e45fe8c2d03862e8c4598c310066432c8e38db51842309c5ef867b8b0a23ba2ccd0a112f623c43c8884f10d503e60e3806981f2014c2cc8c170ae600cc75a8e7302b61fdc034461d90a218d2034c1c11a7a432c8e38ea521123ab442880691d7116660298eb5182e15cc2cc88431d7222cc43645998c3a014c4a68c1680d31e4431485ef0d62161427b869111e222142e5846d0f6e219c28c859907de01a433d461d80a6) (q (ReplayFast.packedGroup 6 0x3ec6c7482d905a283a364cd2d107e34ba00cc0191da914b629580410d9222d4891852c947b07045dd4a3b8d123ef2514c74923d9287627380f6941f187c20a80a711a51bae41886eb0a9d27a63f190c093cf2c5c0308ab291f3015c47c49e5807e48123adc75b17d50416082803b23dd0dae890836a9323264454b40fd80be03f24ecc64d0f0d26ce2cd89e48ecf31946478201195d027e3b3809e93632d544248b56908b2d6441f8b56882f211413740b78e96105c37340b382de0f2a001c0b3000602da003d101000d1f2601887c882030154080808a9357037424c8f5485b70b6c66549a99352476c65f8453194926a66598ccb08ba329a4d0c9a10892115465f49a199061134648499795660c9c55d46df8dbe1c143838c88932b28ac663499394562e2a4c8cb1900d62b924c5cad5162e032c5a8498998c609dc6324965957e032c5594953a56a2e2a36fcc910e123372056c6df0dd202b414e494b998e1d5c54946438c862a7a47ecaad1576071454748ef958e1c1c55942e18dd20b82472d1bb0aa23d02373c6e70fe923565158b9c918b17c494848b980c22cda44ac14b25a64162422c03b141520be0e08adc902f070469f42438f52090a3f9c41505711ed63cb88ff05022682027c04f027e01423bac1650bfa131423992c88e8311ac3b0471b9e82164c59446e1875e306233dc5ef0d66156a322c6910d6249d2321caed00d62d3a31ec7070e0a388a306c9e71d11182e38289688b8725ec1c287b4801f003c2e145ed850627a22dcc791161916b62178b4a8b331614297c5ed0f2e1c1427b86428a3b0c9496e450d88e6132227ec32f25f9138e1f084e289831e4438284c109ee182a260c7910c521ac434884f7105d10e6358862488430fb42104435890235d407690f488570f5c21041698f5205a21abc79502b60d5a1c7c21523c50dc60f2864486af113c1d842f38eaa1d5c961806883bb1e4476885b9078d071e35b879283870fcc3c940e9827a0d5c46a4011802213f2030c1c300c10296456894a80c3071c1d78061014a03a42158ad280c3071c1d781dd086a029407481c7136217f4318858306e201841f983dd159247a4568406194ba077405280e9038e10e42fe86310b0610d44d8837100c22b2437f82f280c302940ee8439038e17f4318858311fa018403486230bce1e4442283290d66205c0d286ed13b225c21b8cacd08aa0c9c2d6889d15ad071e05280e906e2071c2158b9a86e30dc40ee88fd00c201a42f380a501d21e444228439086a100c0e390cb173e43241c7846d0f6e16642608755172a427433f87070dda48ea1c7d0cb173e1e444ad88f104f21a4433f8ba1172a163431885cf11890dc605286e101d30dc41d780e9071e10ac44e8b42871f03a403088fd06e201a40ee85970bfa18c42c188ef0d620e3c28683dd0856265c4ca8c73166914360ee83710bfa03a43c8884508da256c47882790d2242849488b44871f160c2fe87910c522c54850897b105e13dc53e435d89261a743a040e986e217f431881fd071e22740cd84390fd2018421a837102c2076c0fe8d4b03ba17f405784450a1a0d748c086310b062c643b080e915dd0d7659587fd06b9143631885830f2221144778b1307ba11b4478869114f903a62d384391a9607f428e85fd01d10d761ae863c86e314340e3852f06e2432c2158c068a5f071c286806111fa01a40ee85e7087210d40ed83712196471c45f8bed17f2307c5ed83dd112a29744db8bb48a1b07743c888450a1a471c0e3860d0a5e36d433d846d07ba13042758bfa8cf7256c47882790d224284604452f83ba14340e3860d238e10ac29744eb8b0a13aa306d1c70f22211445f81db14e2183423683dd09822f545fd85850b5918363c8895b11e209e4348867f17b914be604867b17ad14360ee84390a1a071c297842b153914be3a78a9b07ba14ba275c6b10c19029605283af09d5061e3f4818689d7029421c88d909d610ac052843911b21c6c0e38c108e37077442781dd014a22fc8e390cb0756174c8e180c9038e2f94612898b1855029621c80a50e3621c42158a768e834b345208b628e3702942158b4c8c8b27d491a40a588721c6c43880a50e36352c57040a5814a1c6c5268745064e2b32052c4390fd210d40ee88fd094e1c6c2fe887116662b844d589a90b4e1d3c0b0819b03fa1914052874101d303a452e474196460d1c57c916d0d66080476d8fe10bc20d34791471b838e10e4370833315551b0e2c989fe8b330fcc5cb8a87172247a45cd450d838e10d454c44398872143447e881515f510e621c88fd0a1a2054574450d8b320ebc286871a8b3314340e38598887310e43ba450d83861b0c21c850d1a962642286c43508721b0c28681db1aae02c4691450d8d8610e421a84a70a1a1d144c8450d96e6355c5458e630a1a2502361c1c30872071c61b8aa909c22e9a322cb3f1a5e391c52581fd0a1b169c50e44fd8a82314a277c6c30b1e36fc27e44eb838e2ea2210c62302661432030c1c30c8a10d4210806109d60774422846f0be2129c1d78741164e264c56790a112f63d0444e85831656282447784ef18e62c42322c1c300c213ac23784350c8a21c46924645886a0184275846f0be21c8c4288f41147628f46c38b32884313ac3f9806108de26cc0e181dd0c8a0fa427587f3109e) (ReplayFast.packedGroup 6 0x3de2447d21907412106421923e90071acc42047df913a1b2a3dec5e713962dac2198c0115b230da0f9c88f139607cc65785bb975e33a20f9c9cb172e426c25980530c421d5c3ef87bd0b76257426e81f310061bb4539488f96fe2e3425980530eae179c4b389cb171d0e36447843119c904b6096838c8c6f323466882010d6a18da5f4cbe9181d2bc65788aaa975f210c5d74c8b957230345478ac3175e2ada5b4ce4b1d2a04cc5b446b7969a1e4435b90bf1e7642aa35bc2290d6d31ee0e08aa6838f2dd45c28463038d31c641f8aaa989f2dcc59e8b6f15522d2c8478bae97d310ec5f44c4b88662c9a623c5f100e92c9e21d8b26966b070469b450f8a1e246c70f470f953a2cd45a68b490e1e2c5261ac6b3115530c656981c1153930be41f8b8e985b32441008cb0972f2e5c672883f19cd2e5e4218b96985732ec5c08cbd197e320c3878ca4985332ec65e8277197d10d665d8cbf194a32543598b9b0eb217044ad82790f3618e442e8703188610d465b4c2795661184563455b8bde156a0bfcce9195e32840bf8b8c984b32bc65284311925308e5628ab908622ad2610cc2108b2119c65f4c21990611746484c1f834a3e1260bc61b0ab20ac42ab463b869a18ea606cac710862b0a5dccbb910862ef2605c843155530261928ab2919726fc4654bf597ea10ec5c745a58bce1692603c1c11a492ff642188fe97f7339c6488c51196217142de895b0f79170e41f85c295332a6421d8aa88f7b426c35987bc937b15444de49c38382270c5708acd15a220fc1404a9195562aa454d883f152126265628ab715662b0c3878ac692a3328464f8277194508864c48c6680c7153c4a8400b8442087c00586ab2236018c8634a219442327a573caaf15ee10ec5734a91952e170c5484bf9962611ac5684281a07e119c1408ae28b8705742e18638978f11ac2348c808e1f40fc233838512f6238a0e3c5eb038d07de0fb879712f623c41c2870f191a2f1c6434b5b807a22524d7c5f7107b26bc41e4a89864a2c4a426c84d1092210c6ab49afa2162d6c2db483da216110a3afc0ef0ebd1bd60b287a700ca20f2176c363221d0a7e6be8d810d6a3972024c29f00910a2e45789ae83e3137c176414986aa0f140a4801f24a1052616e828b05120d5437a81f1073e0e840a481410efe08720f8c2dd0512137c0f781f102de2a225f9c55704f615620c5c13911b626fc0c546b78d6e36325f8c22907c208048b58fea937f006c4df4bef8f2a0f625f6c03f007a0e925f3c1a50c492f866ee866f17892f7e2178d228a3b147447f4bdd83b62cda3eac1d70fa92f6e2198b3c97af2d245eacb4d03b22d2a5e8ce691cd6076473646d98d960d3479186d89273114449c4bcf898e3faa5e6d14717931d8459f4bbb8e4240a22d6c5ad166210cc59345ad887616b2327c64f233106de8b681b724552ede77c8f6504a23daa579c1d70caa074433387810741299632c892b2241287e2cd8698858b018416249f780c23a1c2198ea89343446c43c482d834a0762308c0c30c211d0e57a8b3b0e862c7a185c30b105913ee22a84fa921f05b4487479997ce38fa275d2d715e50be603089a084b3210c275410584b2041207ec2f901f91a4e2378692813f1e6404f43fd947e0ff2450c4ed14c91cee6a589f6849b1a7412646fb8232287a0c1c03d03051ae641f873a81c703b400280e2808707bc1d280430565184653182bc83bb119c0ee451d8df614721ced16d043e05ac35c40098bca0022050c161014100260ae87970b2e18a41ce80088acb31440308d4283d701ec0f5439d82ba165c0ca85e509ee172c30888a10aca0e725dacebf00c233a22dac3f70b692ebe35988c6975b1d5c80b4bab8b2e18844734ba78f2a0f8c78d4ba5a28e45fc7ef442b8f2a10aa41ac4990e2a03b441a4ba38c9a3d425d0c84f12d12e7e05a8ac2908b01846cc444b889621125cdc7d90fc232f23adc5a300c204bc3ad4b9983822c223edd20f0fb52e5e4248ce88ce71e7c3394b9599ca018475d4b9199b601847584b6d9a8201846274b6b96d630cc41f8c34909b2db46a9444b908e21345b942b788960ada5c4cae1107e2b7a5b6c83f1aa92dae4248843186d2da635a8f0096cf41248a680b291f723ec0288b5381122d1602b805b218d20860e28c4c89eb13d42c6882094af1ac42c28a5696870eb44314b39913a3262595ca4d16a92c960308c4296332d040308ab8961b2b540308aac961334e40308c4696072d3c57dc06115792bbe6518aef171d271e4e38c0e8d3717ac34d46a98c521aa23d8c7b10fbe32fa579ce3f1c850bce3d682f295e30704570482f954e20bc56148d58e1225a23fac8d5183118f63589030840718f4101451f8fea04ea15bc2b722a639e215bc51f056d2bbe0a784c295d332842618b8c9493327c6728b8b02622922572c89d1ac92b663f0845d245d2b5e2f58b6c944b099c10a809a8fb746ec13782670a4a1a9407b47a1a19a2892389c59325c90ade8a28d2885231c4c24789c5257a1f6c3d08a630522298c33581e9056d26b61d789ac954717f46804aa180c22afa545c06106522aba543c061156901be037866c94fb01845474a7780c22b1a538c1c1198d29760348a92949b01845614a4ba306389a520cb5d00d62a9a507ccd100d62e2a45ac061021631e42568c3a81f7)))) (q (q (ReplayFast.packedGroup 6 0x10d62df879a87a72a3c1e78477099a21844c443cf87be2ab45628ac70b862aca0bcc049212a47dc42c84cf02f20f4c1e7440583822b421e9c1c1186210cc56f43cfa3ee0bc654e8433155105e655b8859151e0f7c559820100162b1442481df1585002e7f5800b22ce05e2113c1df1715040623387070a3901260ef8101009210120fbca0715ed040602481010e822b0a080c1f724220124080847d08fe0bc40298227079e10cc56f85fd08c50f3e080847f088a472c0958bd4844f040423f847d2396089c1e78ac485e307dc9088aa30bfa05942cd910705e228042638524879f04ac1e941018bfa4b141e78101086a10cc56f846396e6118c59087fb0ec110d65a58101258a472c0958b4d164e0b04320805282030f3c9628101044d0f3e34e8a0482032b1455692c51546472c01e812b086a118c0ec80531e820bc40a3858302020f3a21ac4cd10764b148e5812b0bfa1acc2188ca30582014c3108757113a18943c68ada87a72ab45638c270f0607642874227a39604ac65f8c83197a275c11386411886014c23587b483ef07dc55783d3009207dc575434d99de33dc2198c3883ef012421a8741086a17f402481f70352058484a812b24b20d34222848103c206dc24186b315122f6c7368bd10de9143e48b8052890705841f082011dba1b643b3434d835227f401e816116c613249668097003a0cbc07987fd011507de0fb8ad1009207dc21a8483088a0f8456991bd109a10cc5ef8d57069a1f8435980530bce1e4a241c4c9065e120c69384331a59120e96283e10a1e10cc68b8d5708b2120a287cd111a6e143c241c70713be44c221acac30092120c84a8b97086a2ada37ac053122e1eba21ac1610bfa425492c83e10dea12040f08c09036e080421a46f587c22d8c4ea89f3249e117437a448383ee2ab223cca8d1fc910d65e78a8283ef10d467a81f7086a06d402481ad06c213242418ae7069a2bdc0d28a1683ef10d40da8049035a134c41d83610992120c6318c6518ae319c62c920908621b6c62a897b069a23c402983d903ed10d6024843508f21d065b786cd88662d2223ccac3086b012423c832f0992134c2228483107610d43668b3d0e82014c57a8b3e8d9b10d423c832f09a620ec2648483088a012436680530e830d342d646cd87c2179c3668b4b16e61acc42046cd88662bd45a64435956e11e419784c90906134c41d844500920f8421a86cd069a308a366c0530bce1b349228ce88d9b2bd45634435865e134c41d84c9090611140248cbd086a30a41a6805288f301243a08fff237a11e441e8f410b061b3241ec1ad00a62f6c7368e6b12362bd223cc1ad237a12942fe883d00a6166c9158478907b20f422d843311c62dca41ec1ad0a1e06945eb4741835a01243a08ca51902117c8de87c11962014c3dac9170ec11d060d683e1237a12943e08c2100a60bc437ac6b320850d8626484d310b21292024c4c523a20d842cd85f7009211cc160867d0a1a340437a8145036a3d04178858302021d04556877595be10ec56747418e822b0c5b7843b165d1d061e787750e822c4421d8b208eeb2ccc21d8b72879f1dd43a083cf18fd1e0e3a08ab28eeb328c1e7c6b307da48a2080c0f50b160402024c36123a201241e78cf718720d3421d8cec879f47440248add23a201241b085f70b361314178922b079d1d9e3598fe68a4b17dc1a6883d045501261b0804915ce0d362fb8147188e01446af41f7913a3172024d1f706c217dc2cd84c503ee0124883922b098e0d3459d42f19e8217dc178434d8bee2dc458f87071fde4a4438e4049898a0d848fb81f70bee166c0248f41220e48ac2c1883b098e11e436642f1869a1b2c91e8525133e28343c182f08d9b2c4c3a08b3e88f3259423c4049898a0d848fb81f70bee166c7a091072456160c26380490d9a32043a08cb08d9b0f844b28c91178e1acc7f28fbf208608bc91e8f3883ef17dc2cd84c909a620ec7a0922b03ee1b3459d8b71163e1ed41928201165e051c60f46cd995a2274365863683ef160c22281f70d9a2f2458946cd87c211e41008325150511e61f08b23164218e44bd88f124f21d641798b1083ef11140fb8c810ec232c20fbcc0907c22a0c3b38c2d0fb222740fb43cf95a244b4566404980924b0c4d74361879e1b1c551877523960d845a343cfa3a20f3c56e83cf00a6474426285e708f206d48fb884d15922b8457c889d0d9a2b6257ccd1703ba34b256cc7910c461d5c5f34ac9987a31040ee8c5088f30f3c26284d31076132423c91d115922b6402947c18bce2e5c3e08bc715ea32bc0ee8c8e95eb179c57a48e38bce0f8413b88e295eb1acc26a47c196d633a21e7c4c5079e2bd40da8723113a17f441d92910f812bd6269883b113a17f49488af50f832c7c5ae8b6512720c943e043cf80a6474426283cf036a47dc1918723113a17f426386cb252218c407a85830d6648a41f08b3f16262fe43d7496587c208042328fe4879f179c8e884c909a6111423c883b113a17f494886310b060f3c57b8af903b213540d287b8879f03d43658bcd12ca06941e749658f7225946048f70979b1b2c5e68b2296d72fec1f08cb095b3179c56f8ae115a22b34359846709a9259e3f7828d0845238e0ee8b2089ab1e443ab929911c50f3e07a81d9079e1d8468b43cf91161c7436584d5079e) (ReplayFast.packedGroup 6 0x4742f04223980e2fd20c7c0cd0aae0ac462941858eae15aa094c18f17e61072044c0ab00160ce426884c50992134c2228477107604a415081e7113a022411181848113166c2f882cb1ac648b40448b45062609b2044c0890f650b2e2f8859b21e249c400d811d12aa43ac1364185956a014c3c2818502be0f3409889528543002c19c84c908ee131413488571ac61aac35682cb029e0e54150412980160ce4269883b099211dc22280ab09a21abc094801b113a3594878805304460612150c9c1156904a60058339099211dc05582230d5e002c19c84d31076134426484c5088a02ac0948263113a1ecc6b286a10d460a84165d0f124e2047486342a180a606160af8ac312ee13520afcaef19cd04a643c889d126a359416540ab80160ce426885fd23a213143af839d079e06148c9815f03d2079c0558d6302521e12055c00b067206148c985fd073a13448e884c50ebe0f3c0af81e7015610ec2648445054249c402981a504950a8626891d1098a1d7c26484450256092c029813f005636ac472926e84972ccc0ec8b2e82bf0ce48c985fd073a131443c826910ae01f435586ad030635e40af83b2830b002c19c84c509a247443af85fd073a0f3c12581d103d2079c131828d030a06340af802b02a60a241d18d63227e42da125c00b067213442fe824b098a47443af839d079e21e4150808702be05c492682ed0ec90f3e0f285a724ee21e4043924d076700ac176c2891b560aca055c00b0bfa0e7419c84d123a213143af82ed0156464c6b1878510ae07a40f38129873204a21cec073231504a614690b7051204a2055c00b06720bb48c984d123a213143af83b303ce227420283cf02c6057c0158289015606140a98dab073902ae005833909a24744262875f05da464c1d981e7113a10141e7816302be00ac144828d0bba0f4c2fe818324e210d414482b1252200442a380f5015510d66d582b8879f0ce4269883b099211142fe84d11af2063409592ed00e60f3c1e6c3cd03b21e5c65644059962328c6738cd507ae1d64358905487a70ce4269883b0992111426885df0bae1e34457887306f604ac03983cd079f014c7a091bb027e36ac47285450fe50f361e6887503b225e464f8cd1215e1d742d543cd8c4232c46518ce707ae1d744b843b384d2215c13786ab0d5a060c16542ed80162b9419c84d123a213143af85fd05da07440f38263030a06340b1815f0056054c14483a39e8246ec2a9839d91ca0ae2176c5fd04960ce4150816310f205c4165c39515690a862fe8d7906f6063403981830d464a44282424b8bbe175c791837b0ca2494a11ec4ff215908de8b2800a83ef0e9409083a083bb002c19c850c82f3051c37d414987ee0f7c59d40e783ba300204bc053116e2eb202fc22d1e2101267ea9057048a3d6a005c00b00be06d402484c908fa092a02fc0970016017c41d81790092133423e82a10479025e02f8179158a20fc563405f82f2002c02481f72422039c0ed847d02da0b2c26681bd012e077c30b861b00be17443c686310b060524113823716962c841ce8b6e846f08dc2198b14846f10cc3ec8b490e0e0fdc2f786b30d721ffc8764227953a2a5c1ce8aa682932d342198b7281cf07dc02480e7009205e40fb800b2422052457882370382077c113423788662a72111c43b138105260fb80490016484423984cd10c2052454c81c10ee9052623982ed029200d448083a31256446c111422795ba2b343c883f70bde089a0fbc1790016012490881f703b608da1cec4610ec108de0ef82f080bf0f3411b805f11be019407984ff0c5a15e2178cab9158e2a3c5598ac307ee19ea0fbc1df03ed089e3598707086907de5568ac5158e2a3c56186f3156505e650a800a82030fdc1f58c9e8017002c08081f70092002c0da84c908ee092a080caaf001701240058101044e0cbc264848102f210141784179844e0cbc2648481088a134c41d8a590202002c0bc804905e2313c3a085ef073a256c1e3439d84f207045718ae0844f040400581790092077c62784330e1d04060058179009213140808227073a20ec266847703821b221cec101167a2c4c59f8707138611dc266886116760fdc3c88462844f01240bc800b098a0404113883b099a11dc150c1c11711089e024817900161314080822710c2133423b89c2844f01240bc800b098a04041ef89c308ee0e7426482a10e8644c42f786b316420f1c45582270fb2256c02982791e8221742c58b1a85430f7c5918b7104021acc1d9834b034e10741508f62820308f40808a9a847b31c4554410183be04020eecc3317c630dc0e3c3e103b904060e381a101920402113c08f13221b2c79e41019556040454b41dd840223fc23381dd1aba25ea0e3ca9107c22a9a005c17900920f4c0e3800b196232bc3ec883f044e0cbc52c84c9195a11142c04227996232bc41f8ca51902077c44e8cad0f720fdc2ad400b809205e41e981c700160cbc52c8c8b158d002e60483cf0016077c5cb400b9842002c4308c2b044e16ec672400b87be133400582010479089e1ef845d0402089c005445d99222ebc646422787be0804140847919ce131c5d241c797022e345bf8b8f08ba1f8461786db12f623c41c28227065e29642648b8b09020f8444e81c6844f2dec271822687a705e402484c507a62ada231c5ef0d66)) (q (ReplayFast.packedGroup 6 0x2ac05b8bbf0be6217c464858300ae133490986cb044e11f40a4893920ad02de02480770156146c00540ab80162b74566885f01ee1114266407780ee002c2f9885f11922aac02b921316c2023c3658939248101de024800b0ad21a5c4298add00ae456c5688bf11599012600580b50092002c56185f318f5012603b800b0092484405580ef038202dc2f98a96816f01dc00580b708d603de5df885f0b061d8402b40ef801617cc42f82f100ad02de0058ac70be6070455540ab8016217c8d1404980160124053c32f10be134a024c077035a002c2f9885f1192134c02b84cd24261b2c04784a5232e0ab449c804880ef002c42984d32436015c19c85f31192023c05a877b0d2e0abc5db81a7151e01dc55b409391ee03bc419407780ae0f7c90986cb00ee415c2288b5c811308a41ef806b0402023c79c8f170f9a0c448b682de80ef015c90983df00d6291202bc1b509a500667f58f21048a3eba005c00b06722964044885900ae002c19c807714b6024c0f292110ebe029c2cd85f1188e3d0444e835b14161f6c9269253003205ba053c0770126484400583390992029c02b81e50495029e00583390a1a01da02bc00b067201dc52d809303ca015c8e581650bfa029c0a38143027a0dec26484d324220e74579847f04121d7c134802b126202f41d09291242a42441ac8a631e9a2b7c38e888b16e62c843838ed680ef002c04981e5067202dc03b80f7212a134c264848102f2166c2f88c471e82227494887db249a02ac50580050032247c7a640f780160ce42698077016e002c04983610be203dc623877f02e105e60f28a650156215c0e682a1134101de05b8077012502de005809303ca0ce426480b723a20bac0b0848114ca0dec05540b780160ce404984d303ca02dc0bc8312816f002c19c809309a621642fe839d098a1d7c1e740a78b4e11cc1aa82dd03f21a744808a850d19024e04980a700ae2d2c2178b30814f002c19c8a5900160ce4286809300160ce41cb84d100ae131426484d3088a20ec5b78b7315be2cf45908b311e6e23fc0c883d702ba25ec4bf88f1019e11b40d88b5f0ffa222a049c057158901f60bf8cbc80af01f4883800b0126079419c805714b601f42f8859b10b22184623835b22ca11cc23d81790ebe3d0444e80b7249a282c0b79252812701f4883800b0672015c52d921110c2216403e85f10b36015c00583390ebe077405390ff046e060c499809303d2079c0b7817a83570b8414e417b913a4a444aa925302f5060e0d586590f46473c2f8859b00a24a4450e88fb02f70f0413640938be2024c4aa8a2504dd029e0ee886110b201f42f8805700160ce455191cb02ca0e740a2813f02aa13247a0924d005602dc12a80a7027228a41e540a79e8217c42cd91bb0aa2151494880bd0572029c30f86e70cb21e8c2828182816f216403e859b00160ce405e89bd056626048dd80b7015901f6005833909a6002c19c805714b64844430817b00f9010e0f28339074a07dc88e89f50c0e010c921921480fb002c03e81e503ba015c19c84c90497092c8ff919924c6446c44e8935241d092e1d283a113ea0ef41dd83b9007a095a0bdc8590ebe01f44308af3001607940ee805300ae0ce42fe91cb073a04f40aa84c9025611141048269126205ec1d092911b560d6490a82b30dce02b412581d90d99092e5b8871d08661d5c3b78ef2841313240b285fd10c20f0c1dc83a123fe46644a7842682f7002c19c84c9088a015c8e5812b00fa04f42fe839d10b21d7c4308af3107607740298dab242a1bb40bd81d9158505ee3d88ce680fb002c19c84d310c21e1442c883b03ba014c02b800b06721324222807d1896057c56185e70c82135413b817b113a254a03ec8610f0a216441d80530c422a8c8e5816502aa01f40958153049604843ae843b0c9209541e5878d041221d40ec897919a242bc2d5420999ce10e466a41dd83ba015e02b8089a426002a02bc0890412002c0f2840502f217c42cd833910c2311c1ad84351e8222743ed86d524a6015c49a417182e210d207bc00b188e21840f281792376448417b865901ee1b520b8c35b0be2166c0f283391e8222743ed86d502e2494a21ac59b03ca0e7c8f08051024a494c36a41798be205e2202c00b06721014269441783ca27d4021803d15011016005820903ca022419c886114ca10142648481113a02aa202c20901120d821d9cb8b171e0ecc0ec43d3994a32ec1f18c2887672dd45c0845b16fd0d86189800b03ca2184532833906c213241d1911b113a24d46a3920f0606010c4fa43a383ca1efc0e6924a86272184579800b03ca0ce42fe92770df60d841ce813d252200140158dab050a29e2048c64901220e52096c313086604b472581d91c9d0c4e612895116fa0f8c64f40938b36014417b893324163584977829d01264662104c089041216b455a4209887610c455c40ab90ae1b14933864e8113002c19c8a590156022403bc00b03ca0ce444e80770be2311c36a809b0d421a945a9826680ef002c0f28339041240ec03b8417126a498c90a420983ca0734498911b03ee24d4303871110f101fe0f28339041240ec03f82cb10ae11d414190bd05db224c3df42cb8c9a24ac4fa91c88413079419c84d1039a446c150887908ea42f4104871085431afc2fc852300fe27d40a686831466) (q (ReplayFast.packedGroup 6 0x11dc25984d308fa030c2c9811301ae045c44e801100ae00fc046817910763a0c0448e44811f18a43cb881b12f2068c473408380fe002c19e800922c6121424083af14b211dc25984d308fa030c2c9811301ae045c44e801100ae00fc046817910763b3c0448e6280ff002c19e800922c6121424083af14b211dc25984d308fa030c2c9811301ae045c44e801100ae00fc046817900a6111403f843b025901fe00584b3067a002452c9163090a12041d7847709a611f406185930226035c08b889d0022015c01f808d02f21e14029883b088a057c1e6807f0262029c64f407f80160cf40049163090a12041d78a5908ee12cc269847d0186164c08980d7022e22740088057007e02340bc883b171602245be406f8d6a240c33a40098012002c19e8a588027004c01481210165015e17482bc80870644950400980160cf48c4808f00160cf40778057001212cc264804308f6020c061889d0b26044c08b807f2121010e25280430186164c53c83090225010e061889d0b26044c08b863f01b2010a004c0570012023c005833d0a1a13140378cf5018622742c98a310d96044c08b822b00ff0154021c1ef0119002600480ef011e002c19e84b30992014c222804308f611cc02b808300fe132c05587910c52188c2cb89c703261f8448c897912f625f447388f10e8e01dc29c8be30e0e1d8419286b30b061cf437687ea8107002c19e81708087002400584b300a6188c19e84c9011e466c0778057008612940418e85012e07941d1812b082e1d5431286af04d20c0c0618a78812f002c25980530996025c055ca3d0699025e04b81c11a6a2ebc69640978016300460783e10f79020e252844500fe0e8c095843317a207647af83e3182101fe03f843315ea07640978bb080ff01fc2198b3480ff10cc608404380ae002c25980530bce0cf42648445001203bc047847500de010c265807f15f233da03fca3d0382039a021c053105a010a037c00b067a132423a919b096607940f5807f0596215c49889f50399010e029806f00862ea461a8d2e80df48246c48bbd07c61b5a021c00b067a07046018be507c2451c1928096801303bc047800b067a03dc6728c4d19ce18ac3ec84b30992014c222800908f611cc6468cbb015606544bc897f1756033c29c8057171605640d880c9019633642c690a311e604542bf8a35011a0a9445687810085002600584b300a618842cb844519ce1f64626862b195a2b8c3cb815d12f225ec857838500de32ec0ca90cb1756334429c80090bca336427a8d6880df32b400584b300a6466c19e8475191a01bc5c5903f0bd2318c3e181e503d6103c176406f995a002c4f589ed067a020c2fe806f0d9629fc631821f0c6d03de077808f00160cf425984c9088a04040a4847b00ae03dc0b8c1e5008647fc8cc9263223a030c8d540f7801612cc02985e701ee33a45c68cbd18ca0cfc64740f7801612cc029875701ee05c4633829b044105c6029800b067a0fdc13b8c91064a1acc04b901081ef179c07b8b81171e200c5ba41498202002c19e84c9088a023c2598af300a6466c0778737094a052403783a3082e04ac3aa817107a605ec6748f19195d05ee84d81d91e360f8c658417187662e320a4c00b0966014c0a4805702e20f4c1fb81f282e32e3c57a8b8c8203002c19e84c9088a12cc029808f233603bc23a8473020205240f2866d03d601fc16588570df2499c447414998ae08841f180f68203179c3e08ac881ef0ebc5bb40ef801621648cd408f80160cf4269800b011e03bc6908c9f038212d2077c08f00160cf426484450966014c42c883b014e03bc6918057136903be00584b310762164029833d099211140478057014e20b411140a78bce328465184d50d661ac462a87dd1931023e005833d0992216441d8089011e10ec6a981c1075e30ca047c00b0966014c02b814f171629241c683d5197611cc6564089801612cc0298785067a1324044843b085610bc02b814f09862fa42398c008113002c25980530bce0cf426484450f0a015c0a7815f15d20c741c481d880af0ebc00540499f160e1c1c483751ef9002e00580b5001617cc047817b009220ec05384af0bf2015c26692e109fa11140f08aa7167602245ae40a7801617cc417808f801603dc0bd808f009220ec08084af0be2134c02b92e100a6303405387550c4603bc79b8149025e1acc45440a7814e204a080c10101ee05c40244101801603dc0248c0d038203ba07bd21f001503be2f98c0a811f012441d800b01ee17cc0778339020205ec606817f0306015c8df88c900a6053c31d808f148204bc5b48f01085e0a7a0c1c17f0016012407b80ef067204040bd8c0d0be620ec02b91bf11920fdc029814f0c7604bc7c986b7085e35f20bfc00b0be62a9c024810101de0ce400585f3177203dc0bd8c0d10763d2c1f691bf1192014c0a7863b085e1ada0bdc00b009220ec4dd410181de0ce400585f301ee012441d856909761a5c90d92e7055a015c8df814f020227047c5912f22660fac5ff4101951e04047c58ab482e3210c57040f78016012441d880d0fca0d7c96c85f3102603bc19c82ad055e274451091bf1192053c365829f0a1503be8c48048814f0ab405340b79bd6096a055cde31975029e20591208093002c05a804880ef17bc2da40498016029c03b80490016) (ReplayFast.packedGroup 6 0x1e04002866109b20034049873301ce2694862801f01da4254380827b1056033c15782d920423fe42038a50803f199407b865302021e0400286610cb60034049873301ce232441a90950e02499c52f801f019e0abc31e40258e021cca00fc0f713da01845344017820203dc00b8029004a007c4f889ed0eae274a080c12701760c5c0858737233a042c39b85f30201049e093800510be1642093c005238e0402049c0050cca19a426c8653134a43141738092821700142c3861c81ef03dc002858d0e6e215458e41098a223d2207bc0f70203261c030899a81ef27ec00240ef85720002073c00509ae136c68340d78ee2280a067c87f0177002400040358576000606780610002077c067803512da21bc06b843b1b8e372405d81a50c81035e4b680d7006a033c030800125be0184000885910de04d43c288bb0382069c21d843315fa2f047b68dc109a204246cf40d792da00d4067886f0876035c2198cfb03b6370206bc86f00c2000421d84331b82371c67d91d101cd00d606780d70176168c01a840d01ce042c3fb8af301de1c8c3ca85fd00c202ec58285e70b2e042c000885901ee37845f791d112b63434948815d0aea37f207bc7950bfa02ec582810b0eae179c09a80f70d6213543db844512b609e4948810b000a2d8c4ac8d0481ef11a441640ef8bfa018400080bb160a042c6e591f71baa1e441ec88f125221a446e740e780c200040738bc31b9603bc3c687911baa21648f840ef821602ec33790af12ba0f6458240e781762c140858bef01ce1e5403080bb160a179c2cb810b000204d44ad895d04f242bc31c879b17c219bc5c9870307fe475c0ab85751795039e03080bb02160004077895d215e2f8433780e681df042c05d8757026a18145e280e7a3ee2f4a06bc035019e374406b840d1bb9035e58580d71a12070448a40d780c2000423b8b0b23a6066201ac0cf006a035c0738ddd021610cc06740e780c2000450a810b0fee02ec2d18af301ce11f42068de114322d8c6f78bc481cf042c2198cfe81af00d406781c10216033c07380cf02160ebc2198bc4806b033c030800101ae11cc48084df06aa067c16e88d702161fdc36384c9006a23341cf80ef09661d7c0f6834281df47fc88e829881af033c03088970001033e4ba8b7901ae00048bb80d70002033c55880ef18da113c22382ce81df035c00080cf1562076c6da899c81af033c55880d7187603bc63e829501de31f455880d718760b5406740ef81ae425461d40d7819e2ac40d680ef18da2524232845b18d2035c63740ef819e111407792c518f903be55880cf08d6450463440d7866e1342067c0d703be033a06bc0cf156204d463c810b160a02ec35885eb09aa272c63e40cf81ae31e405d859702161d5c0678c750c4e00045588135075e2de41fa827718fa2c1427b86b1131a1704636895d215e07242168c6b060e31ba06bc5fb07562ac2067cab1019e0ebc5bc40cf9562471c49d40cb8bf64a4205dc0bb019e17c41d580cb0002018455840cb8216032c57e843b1561032e0858b051e82160c0658ab1152a035c073c4331601035e0859095161e1f6435885eb026a235c0d08aff07c614bc3c98b0708ce03b410940cf81761eb445a800109662b2c5589227019712cc96f8b0f1e82160c58285f1026a13049488b06817702ec0308c768177014c00040898646022404740b3826e2662041ce8d00c232ea03fca6f0e0a298203eca3700c2273a010cc5d18be318c12c8c668027004c2cd85f702ca230a009c65908de0ebc010807d016602ec03f8021075e004c04181650bee166c21e80cb090e0d1a065c7e90f52196c0f885030bc102ee03f8021075e0d2400940b391960dba03ec7a902ca17dc2cd807c80ff00841d787a90cb2020c0b285f708de02ec0598d0100fe357a05dc021075e17dc3d48ada8167183c6af40218f5219640b2846f042a05a41e580210c1e19f2010c0130042097c55140218c9a059405980130dfe1ea486385030d4e0cb410a83cb02d2197432d86590cae11bc05d923306de06a401084a1053a1f8c42886ea81771ea40b28215079605a432e865b087a103c6d582ba81671ea40b28215079619642fb846f01663cac919811881670ebc1a28012815702ec49f40a799e2018461c4037a5d640dc83e873920f1004e0b285f70b36004c34980371e9a0ea2009c7a90cb205942fb846f0b361bfc009909d0c8e48cc03ec0370795004e041859b0bee05943d485e10a0600dc7a686ff0cba196c32b846f00260af415a809d005610f414b80c302ca17dc1e58dc300f9004e2cd85f702ca1ea42f08503006e197432d846f135e0f2c0538013015604fc6d540ab82ca166c2fb87a90bc2140c32e865b0b6e15346d581270c3e201449e4013817a36ac2a980130b6d029e2fb81650b3600dc3d483cb02d21bfc15c840f0272046204bc097204a40b4392902e812f025c39787292069025e5dd9026811f46a4396873520f50226395873920ed020e0b28dec80ff2b041e5407d9bae062a005c16514460f12004c0090016217c8cd4009801612cc0298597067a002452c84d31076458c222847d090211dc24283af018622742c980110226045c02b80d7007e063c046853902f201fc03e86230106025c04787e11d420224726409780fe002c19e800922c6121424083af14b2))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc0308a6a87072c642198b5686f32ae4216837781762aea1bac431087632ca1b7c0bb14fa2a7a02ac05500550db60ed8ab686d302ec40a8369016a112a1b4c0bb108e210c5aa43518c2e18542cf85a108461094244836c86530ca41928c8485cf00bc5f541b984a22072052c58723ae3d040524149a19a03940a4415f805e325a081c02f1651014e0298e52817f00bc05d8e0a805f018455a8061005e30fc1d792a8805f01841b78061017e2df40178c93150e057c84483ad219620ec081415f80c21c0c3828ca305ea0d444c14103993e25a464c40bf80c20ebc55a402f80c22ad41b4816d002a0184253802f1946076c173844d02be36d40dc81bd18fe186c06f83270e0e1c7405f901f020623ac1b8c2090ab900be0b684a9005e129c42888ea86d3018459c8061092e124c63f836906df326c8e38a8686d301846518327156a09641d68c9e832b059c0ca409183ee02420f7c35903dd002642d8008801f089c007436590862b5a18bc3e9062d071e42181c686c316143c54039807245820f6c1d503d90d7e513801486b31f5400a435383ae1d3408041b5a4ee06d21a6c8430981072e2fc81ca83b317f40b080af088a07621a4cea300c233321a2c06919710cee030833a86873a9c0308cd0867f334c0308ea8867b0e54324814f024243c219dc43b1a39005e02a801686730fcc1f88b8a866f264c5ba41d99122076219ac061091502464e8809106ca1922198c76d25850cbe05d832d908a23f2073c0e715250c76104856082d305a4212431780c20f4465641ed8d3e07b202fc79f00bd0c4e03083e907ce2e2a188c6850a590c1e77485e085e30ddc1c1408d8a0e0232096c12d10710bb68118511205508fe11f8f3485d72d045ac8461162d00be063802e849f090412782491f65093e127824083bf49fc0ef42e9827e00aa173cc9500c23922170c44100c210fa16fccc3064e3222026d089011e074416f804d007e0aec141871285bf20ac0af408f811e422216ec6770f950b565168423091244fa047c0bb1686432c047809784120aea047c4b30199022604b80890e62023a073ccc71992039c66542cf8eaa0092165c5732521035e4bd838503e5000606b8000857b1fac000400f801e000202bc05700010aee53980008573305c00042b5a17a0002159d09100010016002800083d707ac00041e983d200020efc1df00010ac64f48000855f17b400042ad86e20002155d235000107360e68000836b06d400041b183620002154c55f00010a9e8948000854729d400042a19486000214fc589000106660cc8000853726ec0004299a152000214bd20100010a564db8000852313b4000428fa1aa00020bdc17b00010a368f98000817302e40004289a2ae0002143c6f700010a16158800085070ab400041e783ce0002139c2ab000109b61548000818b0314000425f854e000212dc2a30001095e143800084ab0a1400040bd817a00020f2c1e500010936198800084970af400042458dfa000211bc2b30001089e19d800084470cb400042218506000205fc0bf0001087e1448000843b1f0c0004213a1a20002104c6ff000107e61c780008187030c00041f388a62472050c0e3093a0282071c16114aa06241ce813d01c607c61df802a83df067c3e840c18182057a003d0db000d07b63728100800b00146d540e5800a0392031c00500c507ae00281f083d3001430840a1800a02820f0c00516cd077e002829083bb00143d041cd800a106a027c005009d072e00284ee8393001419a41b5800a0ff20d8c0051141068e0028c7283430014338419f800a0da20ccc0050499065600290de81ab001406a4191800a2d8a0c7c00524f9062e002891e830b00141474183800a1b4a0bfc0050c9505ee002926482f3001427c40b9800a02e20b7c00502dd05c600286c082d30014146415f800a22920a4c0050dc504de002870c826b00144444131800a153a096c00506a5049e002821c8217001485a4101800a19aa015c005005503de0978ba681cf18840c240b3800a259a054c2290f721ad4668407d86e60e543248121029601f48dd800506e600541ca86490242058c1bc802a80fb00141b98015072a192409081630056024446887f100fa02cc00285d90c3e104c054803481670e541b98649012223443f8807d0bb204ea03ec005002a104414681631129017e30187d08033006403e823900bd01f67a1822f1f8d00a603089cc804f284400040158176005451b81d503ae276c01389f9087610bc5358a4f033628b2013c0bb002a276c0138a67038202cc4dc4027817600544ed8a37016a10ec5354015817601f400a80611309005625981d1004e00540eb81530052072a067d2210001024e15a80008053199c32a8789016a1e1a012ca030001007e32690f8802f00140ea8e08801b3c7c7f482451f5900260028813147617ec3e74005801223140024009801a0024030866501ee194c08087810cb6005c4f6884f003e1b1489a907e803f00344828004801b1ccc012800900c2129c33280f70ca604043c0800509b200a400680e7134a024c15482af0e2a20ac16c8017132e220c810844913ad0026080801f001229b200fc01f00130024012c6610ca60404012401f803e03dc1398a68803f007c014c101000a198432987330b0e1c0400489fe803f199407b86530202) (ReplayFast.packedGroup 6 0x161c29e91d72522029418088a28293227405d80c3149a0524196928d02a90526030889d01760c8c06280c304122c0c563898504b22afc8eb80a505fe05220aac061065a293455085fd2516160c53b834d1579008e38e801d0cba495c1af80230a0a1eac2fe81751282178420e82b702a9063e3be818f02ca0d7c0b7418f868e0f041e587a9031e261403080e28783074c10a818e874f14ac89d83210d950df605d886286f30c042b843758a0e2512164c0c30495092606f80dd21fa215438e421785c60184563805f161a018405a8ac50fb2115c2fe8369252222749458abf1606160c38284f7252e24a44be89e709ca159c3048217156e35a42f280331a0610dc1c9421780c2059420f82c90f3e00f410b837880bf018456383690bfa0dd41d3899713ce0df44be84e50e8e4a4444e824925162afc58180c90b0627741a68aa5259a07f44a086af1586185c1e082c90ce604e402f437d80c20d0407c8b9f15890dd66a58061158e17f4948889d25162afc5818583069a2b0c05a824f86f22b12124c5fd252222749458abf14f62c0a054c0610bfa2c345458723107602a456382e308e2073a054c5fd25224a2c5508583035d0286050806101522aba11dc8eb13060dd2118c23b046108d6127837c846344ac11a82311e1108d612482348133052c221815280ab00ec04c8054877f3e847d187211f3d0dd61ba89c9199104d632c8651026a084a1ddcf5703c50e9e071806111dd0e4e017871a821304247a3905d0a2a4182084c1091e8a145c82f41098a2604221c7d01d0a224062066c89d0199027604e88f4870705142fb839c853b0a7446987ec848f07045d9423ba256091c11d4381904e4a121bfc82b21f63fb21becf3d1a1e3c221b0ca2b16110d5617789e2867f0cfc39787291fad0cfe7e887211fa50ba62cd91d4828b0514174431784520d1a189c22f1e7d0bae098883885a30c4c66383ef17050b2e18b8cc707ae329a160ccdf00c23ad2157c061064e323a12ec2e30e39082e94586310c6a0cb42fd883b0fe90766519874913b1073e030887a80271de43b48013020106d60e78172836302d40b9c1730362018475e8f7306d106c60b981b1108e339a0d8c173198d068e46488990b0e24f46754173909e20ec84480e282d705ac7e483811f7105ae1c9837d208105567748eed0e423baa0a1cb910b0a0cfa076c0ed157610ec5ab40ed81c6013c438832c81c7013c050c32d16b2028405a928b16aa160c2fe9291113a2d441a68b4e81432aec5ab843b165202841df803281434a9c55d8b5708762ca40508b3701c6017c4ff85fd1a020974339835508662d02071c0a1166e17f455d838f16ae10ec594811916b21f640278ad507360dfc071897905a22c5c243838281c717f455d8b5708762ca40508b371a0204641cd867300b21d540a1812b0f3e266485785ab08662c0c5a08155036102861d380e2809f2aec4cc804f006605ac5ac838f01da2d041dd817303460e9c36d897b11e2028457680e3016a2d542f383c6814317f405041a382e617f40b58b59157603b45a083bb13322cdc0d180e91a022c5c17581d910d24a2c5aa85830ec206d457641d9957603b41c1417381da2d040b583c481db2f7455d804f006605ac1c7817303b2216c5aa8b5901da17f40b080af1a9607f49458445162e03242c1876111fe2bb44be837b09ca2d3c948836116a103b60b98abb009e00cc0ec885b16aa05ac1c780ec83b31fa4391880d06de1d541e780b516a905ce0b58b591576013c0198b5708762ca40b98b550416038c55d804f006605ac5ac8b5702e60f4c5aa417383b237bc1b7416b809e00cc55d82e316aa05ac5ab83c30eae1d141b7866f215e2574251883b0c0a2f720b5c2e316aa214439183d0809f013c0b58b58809f013c15781db1681013e1b4881515762cdc0278b410db60eec4bd83cd11e205cc16092c306dd013e40a804f079a0b2c1dfcd03254d0b2e88383d310c50b061b488150eaa1ddc5aa88630c0a1c8c1b7404f966e1e5c1b48abb13322ca421d8b570de21fa414c8b550ada2c5c5fe83bf12f61d54478860508da0dbc0278b02855f205455d83bb02e60b041b7416b87aa0b64248819b0fde12a416590d702d60aba0b9c17307890f5655d8b4107864b643be83ba87a717ec1b7838f16ae2d643ec9291113a2d445a78599166e076c19640e38b2e2cdc55d838f16ae10ec5948b590fb226642fe9291113a4a2c5a88b4f0b061c1440c84f70bca25ec4be8d69110a139456a892313fa0324033894110ce038c35a8aec878b0e3c1e280b501da2d521e8c03306de214496c8755079e2cdc459832c879f20a4857895d22aa1ac44648b02879b1df41df43c596ae10cc55d43c387062aea1dfca4716aa49c455d836911ca42745a083bb028e03b21ddc42f165103b655d836f065a0efc5ac80ed07762c621dfc85125b222cc88388c90eaa2cdc0198b4f0f2a04bc311843881db0cb41b787e1102a22745a783bf16a24a442c3853d0b9e15ec076820901490efe3c886290bde161427b87050d2214dc478860902ef11b40bb85ca87770ccc0cd81db0fd22d6459b889d05962d3c3058b5087671f1c50e43a990a2480a1d1c64306de2c0c030806b155d0e5e0098786871f0da45ac4251826220c211dc23b04a23c121c6c08704d50e0e03083828713)) (q (ReplayFast.packedGroup 6 0x39bc05d883b08663aa44288eab118e0a5494140a781762d3a03ac0bb0be2218c03a886c814b02ec60981c11981026610283db02b6035a03fc0bb00c2006c01f8b0900fe2e1404c8745011502864b08617070102663d687f706fa1c8a03fc061199e0fd403f8cd50e0a169203fc06100fe32a40ed808b885a32d203fc0bb07ea1d5c2f3806110961e540ad9269085a256c65a85bd111a0d2c1d8844f00df321c45f8b02807f02ec2598b02803702ec1a4400b8176002c0308aed017600fc00d88150c52002c03083af0b262ecc49681b51b2e1e442f7806f19e212cc8e390cb1b2a364c6c8859709ee1a44478817680df02ec0058061075e091a01fc0bb00362054361401b8176002c0308d9b0176002c0308aed0176002c03083af176600e416284e107f5002e005801b18ce00e642882b0803702ec62d803916ee0ebc54585fd102a01bc44e9291003500e60378c63007e00e4557406f816a002a01fc0bb18b600fc63182e3108e319a01fc0bb109e316a01cc0392196317201cc0bb18b60fd43c8846d11e21a4401f8c5e801702ec62d8c6500720b8c631800b095a255c61c405b864e35ba01fd1c7038a029a01cc0bb0d862aba005c0bb0072319462d87ad07ba002c4318c6708a609dc8838c6080173194005803f18721384557403f817612b462d400b8176002c1628c5b085a319201dc03b007e092a01cc0bb18ae01846c14027a03a3cc428a9018804319244688394803b14f494940018032214400040198412024c00080350186016a009c013198e0fdc5c1401380c20ce2005cd8b00c23162003c64d0cb20e5a000c0bb056206d41048813006a068c3fb82090016001c00c880f0c2a204c01382b1000200d406280bd0186024c05d898f119233ac86c8723065e00740df895f06f20084045803905f2088c1d18f031eba004c78840398176101c306401d817605b40c589a90cba018485c807f0116008200ccf991f963ff40099066800f00743918209003a0ac401a881303462324005898f19d602ec06181b1012601bc01a87f70042022c01c80190fee3e841df8679016e24dc7c38007045e08a491b403981761fdc7e68fd905ba1c8449b8fd5220202dc1668faf1ede001c17e831680330e44009906d0072229c88082cd1ef603f417e80fb1fea0064003408b9fb642040098fa280430084806406f85fe1c72010cfb11f12400c80582070cee1b443b1401d8002002c10480350186024c00e802100de1f8c24b839f23c241940cb869902e901be10480350186024c02dc0bb10b6016a02ace6f1cea39c412c8e78804300040058209006a030c05d832d0bfa0ea408c849e803b00040058209012600d400e820901760ea425080bb113a088c06280c3065a17f46af401d841200d406180bb0206082401a80930186002c0008851014a05d40d4804911b60cf200dc02100c2366c6c88d9704b2364a009c7a5040d000610480930026000401a80c301760ea402d40138fd2002c1048035018a0054009801b02d204946bc87e90026067410480350b421a640618093017605d41964013804a082401a80c30176004c1968209006a0054002800b0bfa058c0c440138fd2066c16a400b8026007410480350126002c00a80c525da20040a980bd0186082405d83a9148e0e4c9458723014a154c2a48099238a04e40c8838304fa3eec0a4860d085e0b6a00ec0130016082401a8093003a001405e80c5031601bc05a805480df05540a68025074204d41ad81cd12de0daa02ac209075202ec002812b0bfa27f4945814703220e7444e80a500ce01542c1844503fa2a9430b888711f21d543c6814902e6022c1a180830582365c7578ebd0bca01ba045c1732506008c5498c5b1966332c6618cc10bce01ba011c0690c46189200ec2090752004c0058035018a030c04980bb003a075c331866706b205543be877102c227f444e80a50116088c0c780228027082401a80130536216c1d480c3012602ec02dc14901c5004e0058209006a03141a68553002605548dd814c8027082401a800b069a154c0498013044602d444e86cb018a02f406185fd01e20604045801d00b6028404c821307421a5409a87e708120dac1de8126814303c41048035018a024c009822301862274045805b03021c8c2fe80b50d96002c1a680bd25de0ea405d8139100a21ac2eb81e1093e0adc050830681e31c8c2fe8209006a002c1a68549017a4bbc0c6890702c6187c002880506b1004e09e87e50fce08241d480bb094200d40618093068e002c06280bd069a154c00981d70272447c002812723761a54432860704ca21ca009c209006a002c1a68553027a1f9c061809301e203d40628105031e00540a98801002602621a6cf412516181a0c7c209075202ec01a80c301260d1c06280bd031e0a9a09ec209006a030c049800b01e203d41d480bb094202f497780c50426055409c928b10d60f2408240f184120ea4052400b8412024c1d480a50412047c0908a2d023a006c01a80c3012602ec44e817501e2002c1a6810584120ea405d82b7093e02d401a80c301261c740a4820313163dd2005c209006a024c0618175075202ec44e811f024228b41af84a1065a047409e87d3020a002a1afc0c302ea02ec44e811d069b088c4df87d3065905d600d816721ba059c17e90cc82ab233c0a640a5913a) (q (ReplayFast.packedGroup 6 0x1664008409b81762caa01dc76b02da124c146828f121e088c0cc82430ba200ec0bd809b0df20ab2078c0bb19b2018475740e5817628e206bc0bb1a7e331c0e0820b0b1a2d52060c0bb13fd022e115800a809f02ec060808b00c2013c69f81c101c6164c105404f8176018445f804e818302ec3f7808b00c20a8c69f81c1041602de2c98b54811702ec663808b189a02dc05d8a4d198d02de05d89ad198d02be1d78b8a811722fc526407f81760b8c663807f109200e4664407f81762aec05d801b188a0b8c4ca40758b0a13dc35885eb14261c2448683e5110a250c28c840109ba1bb415d401b8176004402b82e300b6006c6648cc70d62212403f8c8500ea2e0c0458cc30b0a1c240278969194e2584259857721fa197c00f894b0f0241ca045c0bb00b6471c027407f8176016c00d89db0932064405d805b003609d4661849900ae33241718cc7109200445c1804f1b6a037465381bd037625a42ef8a1a803702ec02d808b01760b8c02b805b014a3aec00886b1003602bc60d85fd02c201fc73b80b7238e37c451f8b911c52002c36581b708b21c241008ff106fe3fca05bc0bb00b6013a057c0bb00b602bc2e983ab009d02be05d82e300ae016c0528ebb00221ac400d8403015e471c25982c721120eac2c98b91028601a42e8862709ee165c4c68e77092e36d44b0817d053a0924802840720c102be05d805700b62d5a052c4330035022e41d808a80eb02ec02d83af009d016e02d884f003610b405d807500b6018402b8011195e05b424b8ac5238e36d44b081bd17220abc38180c90f1d01fe24b816d00fd01d60308057014a01d402d8ac5017600443588ce10b2e471c5c8862709ee263494f40758176015c00d8403047602ec02d83dd014a018402b80110be23d042c18a09128e1ac44f78075055e323c4ee9291172101d688382e300ae01d2052c42d0035022e844804e80af214484480bb009e2144171805b125e1c8c459884f00220cd4258401b80360ccc045401b8116015c030801b09c22b12050c3f506ad022e05d8b1900ae016c008801b00c232f403091c7116621c417a8cb7194a2e043818ba080af02ec00d804f09c22364747401b8176006c02b8b1880ff17f439188e101424b3202bc0bb0036004416c888d06961d14026806100b6212c0ed8335156e0dbc3ca815b24e6256c2de83b1089e08844f3404d8176013a00dc4e10176004417191c70106006c5278e8909ee21243588585075e01fc732816d1b6a125c4b082c7037a1c0c064892106460134060805680ff02ec17180830f2a006c3588849238e3a246598a4f180a25a445583f90e1229746c58e190be2072200dc0bb238e018465b82e30106212c00d8961194a01fc3848963190501fe4b483af1701006e05d91c700c232dc2c282e301061ac44ea884b0e060ebc84484b30b2601345c0882b068a47741fa80c10eae0cac00d926080df089c005403f817600fa02dc2e300c22b0c05d805b09c2020a02dc42d00c20b8c672885121122b0a01fc3290015006e3768034802302ec58180bb002202940308cd500360b8c1a1401b817602944278361003606b4052806119a6471c03f401b814a213c008806119aa4b6442883a91356471c45987550c6618d439186ed190e006c65483350bc6160c02d8795100e1eea008c0bb014a01840378011016a022c65a83430fc2113405b803f199e179c14a80ae816f02ec0528061011601bc05a8011196a0d0c850897b11e2211c01783e9052612cc66740af908e018400587b90385022e57d80a4802302ec008806f014a01840af808b170a071458481db19520a6405d806f016a0d0c05281c516120fa440a8061190e0c9c38381c700162af48e3822712d5022e05d8011014a01840af806f016a0d0c1f487910fd24a2c2c1808b1612076c0cd8d4b015e2a946548c8701921c1c33f84fb12f625f4138838509ca28b41a8834b036607cc2e3801a811702ec052808b00dd004605d80a500c202dc5c28011038a2c22008c0bb00de02d41a180a5108e018405b8b8503b632a40ad83db0f2e066c4f087e9157a22fc8e38c87003619fc0e3897b12fa002c47883850e8e18140f987550696204451686ed04e209ec02d84fb0b0603247a0810f0022065205bc0bb014a018405b8d4b190e076c654819b154a169c4f0806f102a02d42fe818725160d0c2b883dd038e1c1c005927701ca3b9439d40b7817601bc0528b090117211c05a834314562c0a037c03f014a018406b80bb014a018466780f1011610dc01780b71612076c654806f040a25ec1c28979215e02641a585e90c4240fc10e800a81e302940308cd281170294030808b19a5035e5c280bb075e2c0a004c77106b2002205bc1c5014b02ec58180b7017633045cc80bb1606164c0528ea9198227fc27084331d0d029605d8b03014a3304078883b10a2216c75583430f2217bc0e08d39238e006c01f8ea50c4604bc4d38e51012e13742d4891304f223fc06b8e6e81e302ec8448b0281af02ec38587911d5237a43a78e86814f17ec31840a581762d3c05d80a51c42035c69c80f1075e029c84440f1817639447108cc1117e10bc74340a5816a02ec7108b4f0176029469c8cc1117e27da06bc0bb1982070405bc3af1825029605d80a5075e2d3a053c0bb014a34e41a18c131982029c45f8db51d0e) (ReplayFast.packedGroup 6 0x4b641d4868912121e9c1718377039a0ba40e0836f0bfa0594003856f0db900ce01780330077013419740338bfa00bc076818903c2038c171804f06ee01340e6820508e2072416287ef0b4e18cc0d28051001649dc0f2839d03d600ac222848f1056087c0bd816900760d2c0218913255600cc2cd87c480871e540ae889f0b7a010c1db80c904860b9416b823d0ffa02648049267200d01460178377034a038c0f082e3009e17f423882c501da062402681cd03920bcc16a8795040a1acc1f092790046256c9618147066216f43bf85c5051605ea01dc02f040a1bb40028034805f016c132806101422b1c3f0844d06d226142168429158a00bc0548869009e42843c8897b11e202ec124805100be05b41b783f500ee4b8c8f3836500161d54357801103ca00ec15582ad054e07dc88e911b17da05e4079826b077206f205dc4b900b60994214802f00c210b456280a910d2013c0508ac7038a0dbc23780330bce05943f0844d06d248fc1b286b300220dec00540a980b60994214802f00c210b456280a1158e1f842268369156e1b6c3cb897b070a02f4124815d09720cbc1da80bb08de07fc02780330bce48fc1b280a90d5e00440f2838c817b028402f836f00c22b1c55b836900b6099402880330bd2165c35483db0db625ec47887970195028602d826500c210b401c8ac480b7018425f84b9017a01440ed8033156e016c1238157158e0b8c44687450666013c1a5836f158a1e54050834f1df9055e02d8247017a0144019859700c2076c55b84b9097e18a440a879711fe017c4bd836f11e2056c2f485cb01972274008846d09ee013c0658abe80b702f402880330b2e01840ed8ab70956352c8ef88bd06de055c55f85e90c4e016c5638797103e25ec2e5889d09ee004205ec4bd097e0184124832f0bfa02ec0e784710c622b1c2c180bd035e4a4455f40bd865e02ec02786b1024d02a6197800b0d6602a204cc6af0d6207d4008405180c20144127805104ca0184523804f109e249c563805f089a1f84850836f12f617bc1fa88f106ca3734882801080a30184028848d1a960dbc02d8ac7017a1fa456282b5069602641b640bd8546014202dc7ef054501460cd85f100c226142cd80bd0fde016c17187450922223430f8a1f0f8a0bdc27380510b1e22c438f853f07362d6c0e5889a817b049c02f836f048e0184563845511de08bc161804f148e2b141a0897d09ca1d1c05e8583018102f60308985148e2b143ec83690e7e1bb405e8abf0b32248c3678ab6817b1dcc0cd85f10b3625340d090e3017a062a16fc5f900210b7628482db9192004216cc30d060208da10bc20906f906ce0d98061189106fe66e8061037d02ee05d821680ab02ec02a40a9817602a202fc0bb00bd0b5605d89b0802702ec00940e78176039a168c0bb05a10b2e05d82ca841702ec10541b5817606d2166c0bb05cd03b605d80ec858b02ec1e140e38176038a0b9c0bb02e50b0605d838882bf02ec0af42bb81762ed215bc0bb066d0a7605d833a853302ec16f429581761592149c0bb05b50a3e05d8b90851b02ec5b6427d81761d6a13dc0bb0fe909de05d82b684eb02ec3cc4271817613aa101c0bb0405099605d8b18849302ec58642478176279a121c0bb131508ee05d89a8846702ec45c422f8176265a111c0bb0475087605d8a2a840f02ec8f2420581762662100c0bb145d07f605d89f883e702ec73c41e181762cda0ebc0bb1681073605d8ad4839302ec5ab41c78176330a0e1c0bb1d5906fe05d8eb2837702ec71141b7817630520d9c0bb1a7506c605d8b50835b02ec73841a981762fda0d1c0bb1839066605d8cb2832f02ec60241958176329a0c8c0bb1705063e05d8cc8831b02ec665418981762ca20c3c0bb17d5060605d8e2482fb02ec709417b81762c5a0bbc0bb17b105d605d8c8482c702ec6224161817634a20aac0bb1a61053605d8d12829302ec68e414581762e720a1c0bb093504fe05d8e58827b02ec715413981763a4209ac233001503fe05d88a90f2245d42b240fd827e0514002893e81f716cc3c440f18bfe17d2032c1d3245605bc03240b78176172204dc2e31092013a043c5330021020e05d8cb700c23a22037c0870021013e037804f01e202dc03080fd171501be027928d01e1013e05b80611346013c05b8061191a1c2405b8061189a03ec0378585024d01be05b804f0ac601bc06491dd01061c7425c904e810702ec05b801b092217e40418471085a2e52037c09b01ea02dc0278061191a0c9c2b1871d20523ddc07f8f5321964a2c507806e824f227400840fb816e01842c98ac281af163c00840b7817602dc05d804f01ae03ec52580f116aa331c865871d002216140d380c31ed1046605d81ad0382082a07dc61d01f5043e865801a8207422c00840fb817603ec0818d3f020b03d40604103817629c460c40fb8176208a06bc0d70176471c5aa40f5913a006a027c0bb01ea2d5405d80f50dc202ec07a8cc7009e258c40b40f5949a018402780f5189a432c02d40f580c2268a057c89d00b5013e04d80fb00c202bc05d804f010603ec0308ce70fc2026c0b9810301e207146268db5219603d4656410381f6018407ec09b238e208207dc0bb013605cc0278083198e3af41d78c1901f603c48e380d681f702ec3f081c11a7e36d48658e7501eb)))) (q (q (ReplayFast.packedGroup 6 0x5dc028806b116605cc021406b801e0184095812f0a860602021c05100c2003c459813d0e9e00a4027816d009e1e44030800f02ee17bc09386b100ee18c47a08043004601ac3aa800b055a07940a280c5010505b6030800f116604f401481770bde019c0938a5700864a440b340438b9e295c0b380df218900a60b6800f0fa60d74014804282f31acc00541698c3220420b3c00f01510576023818482b71a7c485415992161a8c34f8924820f041c0384157828a04fa049c0930aaa08da07ac407010102f60af800f017d02ae18883a6814b23e4046408385660442040c12700ee029404080f5017a013c05585ef14ae020c29e807501810556061831c829f052400340f5815603d4005806b024d03d60a28067000f01dc00340e981ba4762068d0110e5a412a052c0f50156029406881c1015503460e2819881570134055407989ee16142f5864480bf037402f40078186001a03ac0c306e101b6171886900e9010e0b2806d00f203a402180d10055051e3478140822f051c0708110800f045c00341138226001a042c085000d030e06180068293093400341478b1a001a03dc07b000d0386070800681bb03740034145844e001a06cc0d9000d036e06d800681bf037c00340d181a2001a036c06d000d01e603c800681a7034c003414386e60cf2059c4df0165018e26f80628283141c279413f8a0e1b2a008c535002104e629880108237139c008410f89d20042072c52700210216042801081ab1aec00840c98a560042057c529002102ae0cb8061170102965928154811f06dc0308b86810304e40308cbe805300a4100401d8442109200dc05100c2003c0a6843b05220522007c01b003a0184026800f011e0202007c00f012f10cc0284081812e06da007c00f003a018404081c10149020600380610b1a0462007c081001d023e14f80068103001c00d801d053e06ca007c01b00c2023c05580af02aa020400740af800e01440a180070156163406040ab800e007403080ab075e06da055c01b003a025e0e081b2811f0134047805108760704166408f80a2006c14e40818b0e4a4495680c08037020400e80610132070c44e801b037e06d404780831bc625e48578097014b01340db4097901613740038593012e0302047c1db001d00b6030802c8103471c003402d827e10bc09c401d800e164c00e892d0059007600e8075828e001a006c00d00ea3c3c11c8fc280eb08b41894055919241e42c28010805b013c2c983af0ac60afc00e871d00c2080c0078209012e02bc06180ab057a046c309853f0066015400586b300ea13a40b7802c80eb004436580578b0a41c2016c213015e17e427388c300d200b40bf827d029e3e7200ec0f500720144030801d00ae10cc0aa4057913a003c2b182bf24fe0b8c027801121fa1ac42c280070b26030c0d38f66803b0b8c027803900a2212444e801100ea001a00cc081000d003e030800f0032015c00e80a5009e01a4003808f00a203dc026827a811f0ebc86580110072013c030808e814b001c1d780a4817b0eb400340a5803217ec1d5832e803b015c00c800f00c22274008804d014a013c171801d0382068c47f897d09ca0cbc08c8a130b1a06da00ec2e3057e01840fe8145052a291c028829d05021f643bb8321001616648dd804b028207940d980070b1a0354113857d054a00740f4408f811e051414a922524e5029644e800f0f5a013402b8019011e0044030814511aa06cc936832e811f0704072832e80af06d4171804f1092014441d82b08033001c15f8061113a164c25983ad21120eac0878011020a01a40278173017a17342e98207011e025c1048623058e006406184dd19e635b416781aa80ab082411382c8801f2274064800700c2029402b81f3036a004415f80b5238e013c02a81ad0bd61ac41038691064a13dc2c288f1110a002c34d87b708da1464033875509ba27f400791bb055a09c2052c0510192001c44e80a5028f164c060414385c6013c424821c819303241d782328193018406481c1035104de39a8725202904460888006822b0e8444983a4821b2cb428885171e51040e80290010a263cb2072c2b700c209ea05ec85b017902be0e881d50001014600383ad000e039444e801b051a014403080070b260462028c2c1031e01345c681c5051a001c8e3828f015e323c6da8963117e037465782bb1736211c2cc824d0022165408a8051022502be0c7804d171a001c0e2828d238e0a3c15f80af05760abc08183ad009d040e3d6825906fa040a057c18f009a2e340e280af05190426002894c820f079411140ed84ae03b2079c601002103b6143809280ff01fc0c340e384de002c065c2350372090411f8f0c819331040308160811709a404540bd8d62013a05dc109010d02e69658143106d02c625b90568153322403081ba81431b7c0308202813312cc003407f82be07040a440778b26001a038c24b10ee08da02fc10d000d016e1aa800680a3041c0b380b900e2006c060404d875e001a021c16703e100ee44e807e80673d04066402f85061582003c02f06ee001c0e4803308760622019c02f0076001c019802f01c602c41624007805e038c019804d039a081448892d9075221443f1890903ae1a244b9817b000e1dac09b81b105ba0564438836e800f00bc02680e310a218d43f1803312e6) (ReplayFast.packedGroup 6 0x21c78a400980c200ac00b822b00ee00ac044802d00e6002400b8061008e196410c8093045203c403c805924b60184076820904420a2409182e30a3d011e03b8073002e08a400480f1005a018407681d3033e011c02c8101044a167c2f0807f02dd011e2ee85d50d5a011a016c02b002e0184065400980ee00ac044801700c201a4004855500b5002600b802b005a01a410d822900ee01cc02480af00120232024c077005601cc00b8229005a19640308069043201e435586ad0bc2024c0308289023a0494024407980c21684144809280d30184115402d8056005c030802d0455011e2f0852101c215fa016c06100ee00ac03980ed03a6022404b807902e6085c01b402b805a01dc496802b018100b603b8017045204fc07286308057005c114802b00ee01cc010c0210c6100ae171813f021d005e03b807300c203b401580470632271418f82970016020c1338041019244ec00b802d00d207dc048804a80d3166c2d9806901161af46b1807d073d022e0808a1d0766027a041c02b00c2022a023c07700e6026402380410fad011e04180470fad020e03b8061049608dc1368309022101261cf804880fb04947a68352805b16bc2d8806a805701dc0308087012e020c01681d300ee01cc03080ed0016084410781010b3e01f4050809304aa00ac04d811f0ff1028603080ed03a60844080859f049608dc12a822101364bbc09d409b80d60d4c178839f0095020e0308083012f0c0c049408380ee01840418087808e010411b83050221020e0e981dc80ff0954049407d80c21d443a5816b0742012a016c1d300ee01cc03080ed088a01f4005820d042201e4016810b054501f603e8211001501f622281d300ee01cc03080ed020201e4005820d041e09dc110841d02160d9c0ae823680f304c409640738d161a14044406f802a1c2401240498092012a02dc05b046d01ae1ca83a500950036050800c80d3051c3be800e80cb067c098837c80c301dc019405d910221f4873910104fe078a01dc087021a040a000c0010075004e000801280a70004073403f800200fa025c00102bd0116000829880870004149403980021f22016c0010475000e0008002804b00040e340238002065200ec00103210066000818c802b00040ba40118002058a002c005028a003c0088d63000a1af40448223018603bc460822104b9004600880c30ac100460028011028a0072008c0190d3e1a8c4928659000a005432b8171001e0984008800102be0144027822305960e2c21b884924fe0a4c1be9082803300cc00c402185be17c40a0401d8186092a00cc00102be0e54000800502be00640258649002a04840a5815301fa01cc13540198cb2085401040058002030c2b0910b02be008c1ca8023000a00743ce800b001e030c2b0910b006a006432c864d002a4b443c485af09e2046c2ae8541004a08c447c80a505a600aa012c2ef00c9008e06185610cb2193400780fb01861584025801d0c9a03c4002865703dd0016000801d02be030c2b0910b0c9a005406a8005127e012c1ba80f125da3d340b7807c800b0004351801d0f3a057c061856122161964326800f0aba15041ca878909e226cc0028048803b0004005800f00a2057c6b1804f0eb20fb435987df20a900662b0910b0495004680981370e4e403a007c0b500ee0824061807502d200440a4800e802301dc0aa820900ea05a406188c1016a00e4050871d009a00440a2800f801e001a008c00102be0b44027800b0d66414c31d813f0235003e000815f049627940fd801905a24142004c0f30bee0502002c015024a05bc89f4001800a00040408039012d00160008081032602640048061044600b421786290fc2014c2cb8623009a061c002891311da14e403b8074800b0184004809900020204217805304460824414880b0eaa13740b480770aad000604c8009001e0184035807f00a200e41048025053606d43aa885b009e01a48698ba30c46000405e813d0e3204cc215879112e2008c0be89a708420e1c35786b102ee002c16f80d700de00440b28089067e176c1294001813201fc028829b10b601a4311804f001200945d190d30eaa00e43f4820900d60054030822100860ad400e8001090e185c30d819d03b20aa403c8273000a011438b820f0636017416f85fd0d6209f413a80fe80ff01ac004800f00c2013421d80bf0136061a035c04d0012003c030806b018e00e4028843b017e0a8c03f406b813200240078061036a01ac0c080bd027a05dc21d80510536216c2dc804e80d70264110806b00a2009414d800110b62372035c061001210ec0c3806b0105026e021808383820a72036c06d00a101e6075810880db026c0da40298a7a2304122855900820502004c0770011006e24780b280133d040048029003608240aa80c302920334125401b8c6200247a085fb00d2013c31a883b00c2014408c820b086603dc040801b02c100a6026800f00c205340e081768013003c030802900ee030c09381050ac200e44a6806d0012137409e816700f2013a036c14901ba044a014c0770052003c0308f4100d6014430e80b50c6a4a2c093863102e6013c40485d300da037406f817d014205dc4b4816680db02dc0a48113018a0a1408a406b8fee01dc0824043891a0ad2014c06d01d200a421981db010100a60148061001e)) (q (ReplayFast.packedGroup 5 0x52011c0cf0056091414381310fde356c0118129004e0ae412f8422804f08dc071815b03da0d8c0a840238fde033c0158245050e04c46ad80630a96018411b80e30d3e16740f6912708321f1c3a94011819e00ac1228287003a100c159806114a60bac030840300a2088c21681e5002200fc0ad845f004d006606180cf005609141438007003a01440938009003208dc03082b914a6108c1758081009210b400a801108be088c0f2803f071e406a00cc0c30226049c061800901463d04014914e800f030c004800700560914143801d019e049c317806d05c6173402786b1004608dc03082b914a61a6400c82508047049c171804f0d62001c31785cd0186007403680090056097c011830b0a9614f400cc01900b241d42c2804480470b8c061801d00da033c0158245050e04c40938009006e094405c813f224e01cc0fc80c6800f20ac003401d841200aa003c8250186002401580070a7a24942ac85d5003a018411b401f8366071404740078186002400f823700c215642a08006803f091441280c30012007c04e8007800e453c089401f824e030c004854b003a166c0a08041230e044200ec4150159006e030802e8033007c32f869f03da1b7401a856080270b8c0604009814e006c027804d0292030c02d86ed041201b401d80670012008c030825f0572294c01e86990026108c2128445091e0e6410b91bb05b6016402986b10161004e12f820900da01440278081044610b40f2801d004a002c2f786b30026010c10b801914ae0b6a021d0571ff620ac2039042804700240a480c305b2044a004c05b041201b402882450292030c06782a1009a013c00d8009006e294c1be849503be0bac0408223085a007401183e3008601c40894043809e07940bc80468077016c104806d048a052406180cf0542006c088811700be034c01d8009006e294c1be81df05d60c3c083813480770c3418a82d900c20ae405d8a530076108c07a403d8c26156200dc0a7007a006c13187de8037030c01e80610ab214f452982b900b6097c104806d0292014408880d900ca07940f3804b044610dc211801b004a010c18a821700a90196343813f0d460b7c09c403d8292030c067805b050e1a04104823704aa053c0398065009a00f43e38f41116e24ac8938084807b01ac0a1803d009601a45a2818280e7013449e862f05b617ec09f912700f624ac034c9f500d5016e0618149005700ac2b0403580c200d202cc2ed2065012634f82631215011e0689052805b140406d857a80570184125401780ea082403086e9006900260a48008800b1a1405580c9000a242a004c07700c2005c01580090082) (q (ReplayFast.packedGroup 3 0x1ad4000800d0fee01d40078169002e0dcc3aa87710806013c29d895b04f200647b3800311d20b8200cc58501520ea407c81be801b002409380070022001406181450002002c35a801b00a2003400ac585009a041400f400da0de3d9c7e786ef000610dc01883ba8003002c35a800100de009438e8056800b001c0a280c30ac21a140088007024e0024005813f02b6242c00d86a5000a0b8c0064011818625340088007024e1a040a281588023001c061853d0ab225343458011005a00cc8eb814500160bec118401180820082003c0c3003a0304061801d020a030c00e8051024e002400380190222008c0408011085a) (ReplayFast.packedGroup 2 0x1dc0008003000e049c0ab8209002500060088007024e002400281450001001600182090022049c00a8003000e049c061814504120144005801b04b61ad47e790051ece00c401c8095086e10b402e40038022001c09380c30012158400281450016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35072 : (runProg 6 (evenMask 217) (s35072,get4 s35072 0) p35072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u30 Z3177 30),Z7613,(R u1 Z3 1)⟩,⟨Z941,Z4232,Z941,Z941⟩,⟨Z1439,Z5000,Z1439,Z1439⟩,⟨(R u107 Z2277 107),(R Z5497 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z184,Z3375,Z7850,Z184⟩,⟨Z1068,Z4672,Z1068,Z1068⟩,⟨Z1606,(R Z5103 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z5697,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z386,Z3641,Z386,Z386⟩,⟨Z1184,(R (R Z4802 u8 8) u22 22),Z1184,Z1184⟩,⟨(R u107 Z1828 107),(R Z5212 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2782 u120 120),Z6759,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,Z3886,Z593,Z593⟩,⟨(R u30 Z1314 30),(R Z4910 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2048 u111 111),Z5349,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2993,Z7194,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,Z7665,(R u65 Z28 65)⟩,⟨Z984,(R Z4344 u22 22),Z984,Z984⟩,⟨(R Z1515 u94 94),Z5023,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),Z5542,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R Z4742 u8 8),Z1124,Z1124⟩,⟨Z1622,(R Z5125 u78 78),Z1622,Z1622⟩,⟨(R u113 Z2603 113),Z5750,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,(R Z4824 u8 8),Z1200,Z1200⟩,⟨Z1867,Z5244,Z1867,Z1867⟩,⟨(R u56 Z2841 56),Z6805,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4028 u8 8),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4930,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5388,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z7289,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3268,Z7710,(R u65 Z65 65)⟩,⟨Z1001,Z4472,Z1001,Z1001⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5061 u78 78),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u49 Z2495 49),Z5592,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3522,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1149,(R (R Z4762 u8 8) u78 78),Z1149,Z1149⟩,⟨(R u16 Z1642 16),(R Z5148 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2669,Z5804,Z2669,Z2669⟩⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,⟨(R Z1249 u120 120),(R Z4849 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5275,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2865 56),(R Z6846 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z778 16),Z4096,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1403,(R Z4953 u22 22),Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R Z5432 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3078,(R Z7448 u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u112 Z3309 112),Z7803,(R u65 Z127 65)⟩,⟨Z1028,Z4562,Z1028,Z1028⟩,⟨Z1587,(R Z5082 u78 78),Z1587,Z1587⟩,⟨(R u113 Z2516 113),Z5642,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z336,Z3598,Z336,Z336⟩,⟨Z1165,(R Z4783 u8 8),Z1165,Z1165⟩,⟨(R Z1754 u38 38),(R Z5181 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2718 113),(R Z6454 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3861,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1292,(R Z4875 u8 8),Z1292,Z1292⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z5317 u22 22),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2970,Z6912,Z2970,Z2970⟩⟩,⟨⟨Z907,(R Z4154 u78 78),Z907,Z907⟩,⟨Z1422,Z4976,Z1422,Z1422⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5463 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u45 Z3121 45),Z7507,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3195,Z7627,(R u1 Z9 1)⟩,⟨Z960,(R Z4255 u22 22),Z960,Z960⟩,⟨(R u30 Z1471 30),Z5005,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2306 45),Z5509,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z189,Z3385,Z189,Z189⟩,⟨Z1076,Z4724,Z1076,Z1076⟩,⟨Z1610,(R Z5108 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2553 113),Z5710,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3658,Z395,Z395⟩,⟨Z1188,(R (R Z4807 u8 8) u22 22),Z1188,Z1188⟩,⟨Z1838,(R Z5219 u22 22),Z1838,Z1838⟩,⟨(R u56 Z2797 56),(R Z6783 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z3984 u8 8),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u30 Z1319 30),(R Z4915 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u102 Z2079 102),Z5362,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2997,Z7226,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3244,Z7675,(R u65 Z32 65)⟩,⟨Z989,(R Z4368 u22 22),Z989,Z989⟩,⟨(R u30 Z1520 30),Z5039,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5549,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R Z4749 u8 8),Z1131,Z1131⟩,⟨(R u30 Z1626 30),(R Z5129 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2614 113),Z5759,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨(R u56 Z1219 56),(R Z4828 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1878,Z5248,Z1878,Z1878⟩,⟨(R u56 Z2846 56),Z6811,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4046 u8 8),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1361,Z4936,Z1361,Z1361⟩,⟨Z2177,Z5415,Z2177,Z2177⟩,⟨(R u107 Z3045 107),(R Z7401 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z3275 56),(R Z7753 u92 92),(R u65 Z69 65)⟩,⟨Z1005,Z4508,Z1005,Z1005⟩,⟨Z1574,(R Z5066 u78 78),Z1574,Z1574⟩,⟨(R u49 Z2502 49),Z5598,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z300,Z3553,Z300,Z300⟩,⟨Z1153,(R Z4768 u8 8),Z1153,Z1153⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5155 u78 78),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2677 u120 120),Z5852,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z505,Z3829,Z505,Z505⟩,⟨(R Z1253 u120 120),(R Z4856 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u102 Z1973 102),Z5292,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4120,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1409 u92 92),(R Z4957 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5442 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3092,Z7466,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z156,Z3319,Z7816,Z156⟩,⟨(R Z1037 u92 92),Z4580,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1591,(R (R Z5088 u22 22) u78 78),Z1591,Z1591⟩,⟨(R u113 Z2520 113),Z5660,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z344,Z3603,Z344,Z344⟩,⟨Z1172,(R Z4787 u8 8),Z1172,Z1172⟩,⟨(R u102 Z1770 102),(R Z5192 u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2726 113),Z6610,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3866,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1301,(R Z4891 u8 8),Z1301,Z1301⟩,⟨Z2020,(R Z5324 u22 22),Z2020,Z2020⟩,⟨Z2978,Z7024,Z2978,Z2978⟩⟩,⟨⟨Z922,(R Z4168 u78 78),Z922,Z922⟩,⟨Z1426,Z4980,Z1426,Z1426⟩,⟨(R u43 Z2246 43),(R Z5470 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3141 109),(R Z7528 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3209 u94 94) u110 110),(R Z7647 u92 92),(R u65 Z20 65)⟩,⟨Z969,Z4308,Z969,Z969⟩,⟨Z1504,Z5011,Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z5521,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z193,Z3417,Z193,Z193⟩,⟨Z1083,(R Z4734 u8 8),Z1083,Z1083⟩,⟨Z1614,(R Z5114 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2557 113),Z5716,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z3686,Z402,Z402⟩,⟨Z1192,(R Z4813 u8 8),Z1192,Z1192⟩,⟨Z1849,Z5224,Z1849,Z1849⟩,⟨Z2830,Z6792,Z2830,Z2830⟩⟩,⟨⟨(R u45 Z622 45),(R Z3997 u8 8),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1324 30),Z4921,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u102 Z2088 102),Z5373,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u43 Z3005 43),(R Z7249 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u111 111),Z7680,(R u1 Z41 1)⟩,⟨Z993,Z4384,Z993,Z993⟩,⟨(R u30 Z1526 30),Z5046,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z5557,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3496,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R (R (R Z4753 u8 8) u22 22) u78 78),Z1140,Z1140⟩,⟨(R u16 Z1631 16),(R Z5137 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2645 56),Z5772,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨Z1230,(R Z4836 u8 8),Z1230,Z1230⟩,⟨Z1885,Z5258,Z1885,Z1885⟩,⟨(R u56 Z2853 56),Z6821,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,(R Z4062 u22 22),Z750,Z750⟩,⟨Z1383,Z4941,Z1383,Z1383⟩,⟨Z2196,(R Z5420 u22 22),Z2196,Z2196⟩,⟨Z3065,Z7422,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z88,(R u112 Z3293 112),(R Z7759 u92 92),Z88⟩,⟨Z1009,Z4516,Z1009,Z1009⟩,⟨Z1578,(R Z5072 u78 78),Z1578,Z1578⟩,⟨(R u113 Z2508 113),Z5608,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3572,Z328,Z328⟩,⟨Z1157,(R Z4772 u8 8),Z1157,Z1157⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5162 u78 78),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2682 49),Z6005,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z3843,Z509,Z509⟩,⟨Z1276,(R Z4861 u8 8),Z1276,Z1276⟩,⟨(R u102 Z1981 102),Z5302,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2937 113),Z6870,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4142 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1414,(R Z4964 u22 22),Z1414,Z1414⟩,⟨(R u107 Z2229 107),(R Z5451 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3102 u92 92),Z7475,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z174,Z3326,Z7834,Z174⟩,⟨Z1042,Z4588,Z1042,Z1042⟩,⟨Z1595,(R (R Z5092 u22 22) u78 78),Z1595,Z1595⟩,⟨(R u49 Z2524 49),Z5665,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z348,Z3610,Z348,Z348⟩,⟨Z1176,(R Z4792 u8 8),Z1176,Z1176⟩,⟨(R u102 Z1775 102),Z5198,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R (R Z2759 u22 22) u38 38),Z6685,(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z559,Z3875,Z559,Z559⟩,⟨Z1306,(R Z4902 u8 8),Z1306,Z1306⟩,⟨Z2032,Z5331,Z2032,Z2032⟩,⟨Z2985,Z7113,Z2985,Z2985⟩⟩,⟨⟨Z927,(R Z4184 u78 78),Z927,Z927⟩,⟨Z1430,Z4988,Z1430,Z1430⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5475 u22 22),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u109 Z3150 109),Z7558,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3232,Z7660,(R u65 Z24 65)⟩,⟨Z980,(R Z4328 u22 22),Z980,Z980⟩,⟨Z1509,Z5018,Z1509,Z1509⟩,⟨(R u109 Z2325 109),Z5532,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3434,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R Z4738 u8 8),Z1091,Z1091⟩,⟨Z1618,(R Z5118 u78 78),Z1618,Z1618⟩,⟨(R u49 Z2576 49),Z5737,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3713,Z406,Z406⟩,⟨Z1196,(R Z4817 u8 8),Z1196,Z1196⟩,⟨Z1858,Z5235,Z1858,Z1858⟩,⟨(R Z2835 u120 120),Z6798,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4010 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1342,Z4925,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5380,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3028 107),Z7271,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3263 u111 111),(R Z7689 u92 92),(R u1 Z45 1)⟩,⟨Z997,Z4444,Z997,Z997⟩,⟨(R u30 Z1535 30),(R Z5057 u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u49 Z2490 49),Z5584,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3503,Z276,Z276⟩,⟨(R Z1145 u94 94),(R (R Z4757 u8 8) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u30 (R u16 Z1637 16) 30),(R Z5142 u78 78),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨Z2652,Z5778,Z2652,Z2652⟩⟩,⟨⟨Z484,Z3811,Z484,Z484⟩,⟨Z1238,(R Z4843 u8 8),Z1238,Z1238⟩,⟨Z1890,Z5268,Z1890,Z1890⟩,⟨(R u56 Z2859 56),(R Z6840 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4082,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1397,Z4949,Z1397,Z1397⟩,⟨(R Z2204 u110 110),(R Z5428 u22 22),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3074,Z7436,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u112 Z3300 112),(R Z7763 u92 92),(R u65 Z117 65)⟩,⟨Z1021,Z4544,Z1021,Z1021⟩,⟨Z1583,(R Z5077 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2512 113),Z5616,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z3581,Z332,Z332⟩,⟨Z1161,(R Z4777 u8 8),Z1161,Z1161⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2694 49),(R Z6309 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3854,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1284,(R Z4867 u8 8),Z1284,Z1284⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5313 u22 22),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2959,Z6875,Z2959,Z2959⟩⟩,⟨⟨Z898,(R Z4149 u78 78),Z898,Z898⟩,⟨Z1418,Z4969,Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R Z5457 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),Z7485,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z178,Z3339,Z7841,Z178⟩,⟨(R Z1063 u22 22),Z4620,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1602,(R (R Z5099 u22 22) u78 78),Z1602,Z1602⟩,⟨(R u49 Z2529 49),Z5671,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z352,Z3633,Z352,Z352⟩,⟨Z1180,(R Z4798 u8 8),Z1180,Z1180⟩,⟨(R u107 Z1815 107),(R Z5208 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u102 Z2777 102),Z6730,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u16 Z576 16),Z3882,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1310,(R (R Z4906 u22 22) u78 78),Z1310,Z1310⟩,⟨(R Z2043 u111 111),Z5339,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2989,Z7164,Z2989,Z2989⟩⟩,⟨⟨Z932,Z4214,Z932,Z932⟩,⟨Z1434,Z4993,Z1434,Z1434⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5491 u22 22),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u30 Z3165 30),Z7576,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3179,Z7617,(R u1 Z4 1)⟩,⟨Z957,Z4244,Z957,Z957⟩,⟨Z1466,Z5001,Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R Z5506 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z185,Z3376,Z7852,Z185⟩,⟨Z1070,Z4684,Z1070,Z1070⟩,⟨Z1607,(R Z5104 u78 78),Z1607,Z1607⟩,⟨(R u113 Z2550 113),Z5705,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z389,Z3652,Z389,Z389⟩,⟨Z1185,(R (R Z4803 u8 8) u22 22),Z1185,Z1185⟩,⟨(R u107 Z1830 107),(R Z5213 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2787,Z6763,Z2787,Z2787⟩⟩,⟨⟨Z606,(R Z3976 u8 8),Z606,Z606⟩,⟨Z1315,(R Z4911 u78 78),Z1315,Z1315⟩,⟨Z2049,Z5353,Z2049,Z2049⟩,⟨Z2994,Z7200,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3239,Z7672,(R u65 Z29 65)⟩,⟨Z985,(R Z4358 u22 22),Z985,Z985⟩,⟨(R Z1516 u94 94),Z5026,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2336 45),Z5544,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R Z4744 u8 8),Z1125,Z1125⟩,⟨Z1623,(R Z5126 u78 78),Z1623,Z1623⟩,⟨(R u113 Z2604 113),Z5754,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,(R Z4825 u8 8),Z1201,Z1201⟩,⟨Z1873,Z5245,Z1873,Z1873⟩,⟨(R u56 Z2842 56),Z6806,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),(R Z4040 u8 8),(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4931,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2155,Z5400,Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z7291,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z3269 56),(R Z7743 u92 92),(R u65 Z66 65)⟩,⟨Z1002,Z4476,Z1002,Z1002⟩,⟨(R u30 (R Z1545 u22 22) 30),(R Z5062 u78 78),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u49 Z2496 49),Z5595,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3540,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1150,(R (R Z4765 u8 8) u78 78),Z1150,Z1150⟩,⟨Z1643,(R Z5150 u78 78),Z1643,Z1643⟩,⟨Z2670,Z5806,Z2670,Z2670⟩⟩,⟨⟨Z499,Z3826,Z499,Z499⟩,⟨(R Z1250 u120 120),(R Z4850 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u109 Z1931 109),Z5276,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2866 56),(R Z6847 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z780 16),Z4100,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1404,(R Z4954 u22 22),Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R Z5433 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3080,(R Z7450 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3312 u120 120),Z7805,(R u65 Z128 65)⟩,⟨Z1031,Z4564,Z1031,Z1031⟩,⟨Z1588,(R Z5085 u78 78),Z1588,Z1588⟩,⟨(R u113 Z2517 113),Z5652,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z3599,Z340,Z340⟩,⟨Z1166,(R (R Z4784 u8 8) u22 22),Z1166,Z1166⟩,⟨Z1755,(R Z5182 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2719 113),(R Z6549 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3862,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1293,(R Z4883 u8 8),Z1293,Z1293⟩,⟨Z1996,(R Z5318 u22 22),Z1996,Z1996⟩,⟨Z2971,(R Z6949 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R Z908 u22 22),(R Z4156 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1423,Z4977,Z1423,Z1423⟩,⟨Z2242,(R Z5464 u22 22),Z2242,Z2242⟩,⟨(R u109 Z3134 109),Z7514,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3205 u110 110),Z7629,(R u1 Z12 1)⟩,⟨Z962,Z4260,Z962,Z962⟩,⟨(R u30 Z1474 30),Z5006,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2307 45),Z5511,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z1077,Z4730,Z1077,Z1077⟩,⟨Z1611,(R Z5109 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2554 113),Z5711,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3680,Z398,Z398⟩,⟨Z1189,(R (R Z4810 u8 8) u22 22),Z1189,Z1189⟩,⟨Z1840,(R Z5220 u22 22),Z1840,Z1840⟩,⟨Z2807,Z6787,Z2807,Z2807⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z3990 u8 8) u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1320 30),(R Z4918 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u112 Z2080 112),Z5363,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2998,(R Z7238 u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3246,Z7677,(R u65 Z34 65)⟩,⟨Z990,Z4372,Z990,Z990⟩,⟨(R u30 Z1522 30),Z5041,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5550,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3491,Z244,Z244⟩,⟨Z1133,(R Z4750 u8 8),Z1133,Z1133⟩,⟨(R u30 (R u16 Z1628 16) 30),(R Z5132 u78 78),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R u113 Z2616 113),Z5760,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4829 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1879,Z5252,Z1879,Z1879⟩,⟨(R u56 Z2847 56),Z6812,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4048 u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1362,(R Z4937 u22 22),Z1362,Z1362⟩,⟨Z2178,Z5416,Z2178,Z2178⟩,⟨Z3047,Z7406,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3277,(R Z7754 u92 92),(R u65 Z70 65)⟩,⟨Z1006,Z4510,Z1006,Z1006⟩,⟨Z1575,(R Z5067 u78 78),Z1575,Z1575⟩,⟨(R u49 Z2505 49),Z5605,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3555,Z320,Z320⟩,⟨Z1154,(R (R Z4769 u8 8) u22 22),Z1154,Z1154⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5156 u78 78),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2679 u120 120),Z5860,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3830,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1254,(R Z4857 u8 8),Z1254,Z1254⟩,⟨(R u102 Z1975 102),Z5297,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2924 113),Z6863,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4124 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1410 u92 92),(R Z4959 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5443 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3095,Z7467,Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z161,Z3320,Z7817,Z161⟩,⟨(R Z1039 u92 92),Z4582,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1592,(R (R Z5089 u22 22) u78 78),Z1592,Z1592⟩,⟨(R u113 Z2521 113),Z5661,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z345,Z3604,Z345,Z345⟩,⟨Z1173,(R Z4788 u8 8),Z1173,Z1173⟩,⟨Z1771,(R Z5193 u22 22),Z1771,Z1771⟩,⟨Z2731,Z6614,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3868,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1302,(R Z4892 u8 8),Z1302,Z1302⟩,⟨Z2021,(R Z5325 u22 22),Z2021,Z2021⟩,⟨Z2979,Z7030,Z2979,Z2979⟩⟩,⟨⟨Z923,(R Z4178 u78 78),Z923,Z923⟩,⟨Z1427,Z4981,Z1427,Z1427⟩,⟨(R u43 Z2250 43),(R Z5471 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),(R Z7530 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3210 u94 94) u110 110),(R Z7648 u92 92),(R u65 Z21 65)⟩,⟨Z970,(R Z4314 u22 22),Z970,Z970⟩,⟨Z1505,Z5012,Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z5522,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3418,Z194,Z194⟩,⟨Z1088,(R Z4735 u8 8),Z1088,Z1088⟩,⟨Z1615,(R Z5115 u78 78),Z1615,Z1615⟩,⟨(R u113 Z2558 113),Z5719,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3707,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1193,(R Z4814 u8 8),Z1193,Z1193⟩,⟨Z1850,Z5225,Z1850,Z1850⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨(R u45 Z628 45),(R Z3998 u8 8),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1325 30),(R Z4922 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u112 (R u102 Z2090 102) 112),Z5375,(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,⟨(R u43 Z3007 43),(R Z7252 u92 92),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3260 u111 111),Z7681,(R u1 Z42 1)⟩,⟨Z994,Z4416,Z994,Z994⟩,⟨(R u30 Z1529 30),Z5054,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5569,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3498,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1142 u94 94),(R (R Z4754 u8 8) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1632,(R Z5138 u78 78),Z1632,Z1632⟩,⟨(R u56 Z2646 56),Z5773,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨Z1232,(R Z4837 u8 8),Z1232,Z1232⟩,⟨Z1886,Z5262,Z1886,Z1886⟩,⟨(R u56 Z2855 56),Z6823,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z764,Z4076,Z764,Z764⟩,⟨Z1384,Z4942,Z1384,Z1384⟩,⟨Z2201,(R Z5421 u22 22),Z2201,Z2201⟩,⟨Z3067,(R Z7424 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3294,(R Z7760 u92 92),(R u1 Z100 1)⟩,⟨Z1016,Z4520,Z1016,Z1016⟩,⟨Z1579,(R (R Z5073 u22 22) u78 78),Z1579,Z1579⟩,⟨(R u113 Z2509 113),Z5611,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3575,Z329,Z329⟩,⟨Z1158,(R Z4773 u8 8),Z1158,Z1158⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5163 u78 78),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2686 49),Z6006,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3845,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1278,(R Z4862 u8 8),Z1278,Z1278⟩,⟨(R u102 Z1982 102),Z5310,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2942,Z6871,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4144 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1415,(R Z4965 u22 22),Z1415,Z1415⟩,⟨(R u107 Z2230 107),(R Z5452 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3103 u92 92),Z7476,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z175,Z3328,Z7835,Z175⟩,⟨Z1056,Z4596,Z1056,Z1056⟩,⟨Z1599,(R (R Z5093 u22 22) u78 78),Z1599,Z1599⟩,⟨(R u49 Z2526 49),Z5666,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z349,Z3613,Z349,Z349⟩,⟨Z1177,(R Z4793 u8 8),Z1177,Z1177⟩,⟨Z1781,Z5199,Z1781,Z1781⟩,⟨(R u102 Z2768 102),Z6702,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,⟨Z1307,(R Z4903 u8 8),Z1307,Z1307⟩,⟨Z2035,Z5334,Z2035,Z2035⟩,⟨Z2986,(R Z7132 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z929,(R Z4186 u78 78),Z929,Z929⟩,⟨Z1431,Z4989,Z1431,Z1431⟩,⟨(R u107 Z2270 107),(R Z5478 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),Z7560,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3234,Z7661,(R u65 Z25 65)⟩,⟨Z981,(R Z4330 u22 22),Z981,Z981⟩,⟨Z1510,Z5019,Z1510,Z1510⟩,⟨(R u109 Z2326 109),Z5536,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3437,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R Z4739 u8 8),Z1093,Z1093⟩,⟨Z1619,(R Z5120 u78 78),Z1619,Z1619⟩,⟨(R u49 Z2579 49),Z5740,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1197,(R Z4819 u8 8),Z1197,Z1197⟩,⟨Z1862,Z5236,Z1862,Z1862⟩,⟨(R Z2836 u120 120),Z6800,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4012 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1343,Z4926,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5381,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3031 107),Z7278,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3264,(R Z7694 u92 92),(R u65 Z62 65)⟩,⟨Z998,Z4466,Z998,Z998⟩,⟨(R u30 Z1538 30),(R (R Z5058 u22 22) u78 78),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u49 Z2491 49),Z5585,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3517,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1146 u94 94),(R (R Z4758 u8 8) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u30 Z1638 30),(R Z5145 u78 78),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨Z2662,Z5786,Z2662,Z2662⟩⟩,⟨⟨Z485,Z3813,Z485,Z485⟩,⟨Z1239,(R Z4846 u8 8),Z1239,Z1239⟩,⟨(R u45 Z1904 45),Z5270,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2861 56),(R Z6842 u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4083,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1398,Z4950,Z1398,Z1398⟩,⟨Z2205,(R Z5429 u22 22),Z2205,Z2205⟩,⟨Z3075,Z7441,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u112 Z3302 112),(R Z7768 u92 92),(R u65 Z118 65)⟩,⟨Z1022,Z4548,Z1022,Z1022⟩,⟨Z1584,(R Z5078 u78 78),Z1584,Z1584⟩,⟨(R u113 Z2513 113),Z5619,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z333,Z3582,Z333,Z333⟩,⟨Z1162,(R Z4778 u8 8),Z1162,Z1162⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2700 49),Z6354,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3858,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1286,(R Z4870 u8 8),Z1286,Z1286⟩,⟨(R u102 Z1992 102),(R Z5314 u22 22),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2962,Z6877,Z2962,Z2962⟩⟩,⟨⟨(R Z904 u22 22),(R Z4150 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1419,Z4970,Z1419,Z1419⟩,⟨(R u107 Z2238 107),(R Z5458 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3111 45),Z7487,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z179,Z3341,Z7843,Z179⟩,⟨(R Z1064 u22 22),Z4652,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1603,(R (R Z5100 u22 22) u78 78),Z1603,Z1603⟩,⟨(R u49 Z2530 49),Z5674,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3635,Z380,Z380⟩,⟨Z1181,(R (R Z4799 u8 8) u22 22),Z1181,Z1181⟩,⟨(R u107 Z1818 107),(R Z5209 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2778,(R Z6738 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z577 16),Z3883,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1311,(R Z4907 u78 78),Z1311,Z1311⟩,⟨(R Z2044 u111 111),Z5342,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2990,Z7169,Z2990,Z2990⟩⟩,⟨⟨Z933,Z4216,Z933,Z933⟩,⟨Z1435,Z4995,Z1435,Z1435⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5492 u22 22),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R u30 Z3171 30),(R Z7592 u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3185,Z7618,(R u1 Z5 1)⟩,⟨Z958,Z4248,Z958,Z958⟩,⟨(R u30 Z1467 30),Z5002,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2297 45),(R Z5507 u22 22),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z186,Z3378,Z186,Z186⟩,⟨Z1071,Z4688,Z1071,Z1071⟩,⟨Z1608,(R Z5105 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2551 113),Z5707,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3654,Z391,Z391⟩,⟨Z1186,(R (R Z4804 u8 8) u22 22),Z1186,Z1186⟩,⟨Z1833,(R Z5215 u22 22),Z1833,Z1833⟩,⟨(R u56 Z2795 56),Z6779,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z3978 u8 8) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1316,(R Z4912 u78 78),Z1316,Z1316⟩,⟨(R u56 Z2055 56),Z5357,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2995,Z7203,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3241,Z7673,(R u65 Z30 65)⟩,⟨Z986,(R Z4360 u22 22),Z986,Z986⟩,⟨(R Z1517 u94 94),Z5028,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2339 45),Z5545,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R Z4745 u8 8),Z1127,Z1127⟩,⟨Z1624,(R Z5127 u78 78),Z1624,Z1624⟩,⟨(R u113 Z2605 113),Z5755,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1208 56),(R Z4826 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1875,Z5246,Z1875,Z1875⟩,⟨(R u56 Z2843 56),(R Z6808 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R Z4042 u8 8),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4934,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2175,Z5405,Z2175,Z2175⟩,⟨(R u107 Z3042 107),Z7292,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3271,(R Z7745 u92 92),(R u65 Z67 65)⟩,⟨Z1003,Z4488,Z1003,Z1003⟩,⟨Z1572,(R Z5063 u78 78),Z1572,Z1572⟩,⟨(R u49 Z2497 49),Z5596,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3545,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1151,(R (R Z4766 u8 8) u78 78),Z1151,Z1151⟩,⟨(R u16 Z1644 16),(R Z5151 u78 78),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2675 u120 120),Z5840,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z500,Z3827,Z500,Z500⟩,⟨(R Z1251 u120 120),(R Z4852 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1970 102),Z5279,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2893,Z6856,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z783 16),Z4112,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1407 u92 92),(R Z4955 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5437 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3083,(R Z7451 u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z7809,(R u65 Z130 65)⟩,⟨Z1034,Z4568,Z1034,Z1034⟩,⟨Z1589,(R Z5086 u78 78),Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z5653,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z341,Z3601,Z341,Z341⟩,⟨Z1167,(R Z4785 u8 8),Z1167,Z1167⟩,⟨(R Z1756 u38 38),(R Z5190 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2720 113),(R Z6558 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3863,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1296,(R Z4886 u8 8),Z1296,Z1296⟩,⟨Z2012,(R Z5320 u22 22),Z2012,Z2012⟩,⟨Z2972,(R Z7000 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z920,(R Z4164 u78 78),Z920,Z920⟩,⟨Z1424,Z4978,Z1424,Z1424⟩,⟨(R u43 Z2244 43),(R Z5466 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),(R Z7523 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u94 94) u110 110),Z7631,(R u1 Z18 1)⟩,⟨Z967,Z4272,Z967,Z967⟩,⟨Z1477,Z5009,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z5512,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z191,Z3413,Z191,Z191⟩,⟨Z1078,Z4732,Z1078,Z1078⟩,⟨Z1612,(R Z5112 u78 78),Z1612,Z1612⟩,⟨(R u113 Z2555 113),Z5714,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3683,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1190,(R (R Z4811 u8 8) u22 22),Z1190,Z1190⟩,⟨Z1841,(R Z5221 u22 22),Z1841,Z1841⟩,⟨Z2827,Z6788,Z2827,Z2827⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z3992 u8 8) u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1321,(R Z4919 u78 78),Z1321,Z1321⟩,⟨(R u112 Z2084 112),Z5364,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2999,Z7240,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3252,Z7678,Z35⟩,⟨Z991,Z4380,Z991,Z991⟩,⟨(R u30 Z1523 30),Z5044,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u112 Z2478 112),Z5553,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z247,Z3493,Z247,Z247⟩,⟨Z1134,(R (R Z4751 u8 8) u78 78),Z1134,Z1134⟩,⟨(R u30 Z1629 30),(R Z5135 u78 78),(R u30 Z1629 30),(R u30 Z1629 30)⟩,⟨(R u113 Z2617 113),Z5768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3765,Z471,Z471⟩,⟨Z1228,(R Z4832 u8 8),Z1228,Z1228⟩,⟨Z1882,Z5256,Z1882,Z1882⟩,⟨(R u56 Z2850 56),Z6813,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z724,(R Z4052 u78 78),Z724,Z724⟩,⟨Z1365,Z4938,Z1365,Z1365⟩,⟨Z2179,(R Z5418 u22 22),Z2179,Z2179⟩,⟨Z3052,Z7408,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z3279 56),(R Z7755 u92 92),(R u65 Z71 65)⟩,⟨Z1007,Z4512,Z1007,Z1007⟩,⟨Z1576,(R Z5070 u78 78),Z1576,Z1576⟩,⟨(R u113 Z2506 113),Z5606,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3557,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1155,(R Z4770 u8 8),Z1155,Z1155⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5158 u78 78),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R Z2680 u120 120),Z5861,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3831,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1255,(R Z4858 u8 8),Z1255,Z1255⟩,⟨(R u102 Z1976 102),Z5300,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2928 113),Z6866,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4134 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1411 u92 92),(R Z4960 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5444 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3100 u92 92),Z7473,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z172,Z3322,Z7829,Z172⟩,⟨(R Z1040 u92 92),Z4584,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1593,(R (R Z5090 u22 22) u78 78),Z1593,Z1593⟩,⟨Z2522,Z5662,Z2522,Z2522⟩⟩,⟨⟨Z346,Z3606,Z346,Z346⟩,⟨Z1174,(R Z4789 u8 8),Z1174,Z1174⟩,⟨Z1772,Z5195,Z1772,Z1772⟩,⟨Z2734,Z6618,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3873,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1304,(R Z4893 u8 8),Z1304,Z1304⟩,⟨Z2026,(R Z5326 u22 22),Z2026,Z2026⟩,⟨Z2982,Z7036,Z2982,Z2982⟩⟩,⟨⟨Z924,(R Z4180 u78 78),Z924,Z924⟩,⟨Z1428,Z4982,Z1428,Z1428⟩,⟨(R u43 Z2251 43),(R Z5472 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),Z7541,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z7649 u92 92),(R u65 Z22 65)⟩,⟨Z971,(R Z4316 u22 22),Z971,Z971⟩,⟨Z1506,Z5014,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z5529,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3432,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1089,(R (R Z4736 u8 8) u22 22),Z1089,Z1089⟩,⟨Z1616,(R Z5116 u78 78),Z1616,Z1616⟩,⟨Z2574,Z5722,Z2574,Z2574⟩⟩,⟨⟨(R Z404 u80 80),Z3708,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1194,(R Z4815 u8 8),Z1194,Z1194⟩,⟨Z1853,Z5232,Z1853,Z1853⟩,⟨Z2833,Z6794,Z2833,Z2833⟩⟩,⟨⟨(R u45 Z634 45),(R Z4006 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1326 30),Z4923,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u112 Z2093 112),Z5376,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u43 Z3009 43),(R Z7255 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3261 u111 111),Z7682,(R u1 Z43 1)⟩,⟨Z995,Z4428,Z995,Z995⟩,⟨(R u30 Z1531 30),Z5055,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5570,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3500,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1143 u94 94),(R (R Z4755 u8 8) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1633 16),(R Z5139 u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2647 56),Z5776,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z480,Z3797,Z480,Z480⟩,⟨Z1233,(R Z4838 u8 8),Z1233,Z1233⟩,⟨Z1888,Z5266,Z1888,Z1888⟩,⟨(R u56 Z2856 56),Z6824,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z767,Z4080,Z767,Z767⟩,⟨Z1385,Z4943,Z1385,Z1385⟩,⟨(R Z2202 u110 110),(R Z5422 u22 22),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3070,Z7429,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u112 Z3296 112),(R Z7761 u92 92),(R u65 Z115 65)⟩,⟨Z1018,Z4528,Z1018,Z1018⟩,⟨Z1581,(R Z5075 u78 78),Z1581,Z1581⟩,⟨(R u113 Z2510 113),Z5614,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z330,Z3578,Z330,Z330⟩,⟨Z1159,(R Z4774 u8 8),Z1159,Z1159⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2687 49),Z6007,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3847,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1281,(R Z4865 u8 8),Z1281,Z1281⟩,⟨(R u102 Z1988 102),Z5311,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1416,Z4967,Z1416,Z1416⟩,⟨(R u107 Z2232 107),(R Z5453 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3104 u92 92),Z7482,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z176,Z3335,Z7836,Z176⟩,⟨Z1057,Z4600,Z1057,Z1057⟩,⟨Z1600,(R (R Z5095 u22 22) u78 78),Z1600,Z1600⟩,⟨(R u49 Z2527 49),Z5669,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z350,Z3620,Z350,Z350⟩,⟨Z1178,(R Z4796 u8 8),Z1178,Z1178⟩,⟨Z1784,Z5205,Z1784,Z1784⟩,⟨Z2769,Z6705,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z570 16),Z3880,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u30 Z1308 30),(R Z4904 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2038,Z5337,Z2038,Z2038⟩,⟨Z2987,Z7149,Z2987,Z2987⟩⟩,⟨⟨Z930,(R Z4188 u78 78),Z930,Z930⟩,⟨Z1432,Z4990,Z1432,Z1432⟩,⟨(R u107 Z2271 107),(R Z5479 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3153,Z7563,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3235,Z7662,(R u65 Z26 65)⟩,⟨Z982,(R Z4332 u22 22),Z982,Z982⟩,⟨(R Z1513 u94 94),Z5020,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),Z5540,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3439,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1094,(R Z4740 u8 8),Z1094,Z1094⟩,⟨Z1620,(R Z5121 u78 78),Z1620,Z1620⟩,⟨(R u49 Z2588 49),Z5741,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1198,(R Z4820 u8 8),Z1198,Z1198⟩,⟨Z1863,Z5237,Z1863,Z1863⟩,⟨(R Z2837 u120 120),Z6801,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4024 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1353,Z4927,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5384,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),Z7284,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3265,(R Z7695 u92 92),(R u65 Z63 65)⟩,⟨Z999,Z4468,Z999,Z999⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5059 u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u49 Z2492 49),Z5586,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3519,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1147 u94 94),(R (R Z4759 u8 8) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u30 (R u16 Z1639 16) 30),(R Z5146 u78 78),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨Z2663,Z5787,Z2663,Z2663⟩⟩,⟨⟨Z488,Z3814,Z488,Z488⟩,⟨Z1241,(R Z4847 u8 8),Z1241,Z1241⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5271,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2862 56),(R Z6843 u92 92),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4084,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1399,Z4951,Z1399,Z1399⟩,⟨(R Z2206 u110 110),(R Z5430 u22 22),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3076,Z7442,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3303,Z7797,(R u65 Z125 65)⟩,⟨Z1025,Z4552,Z1025,Z1025⟩,⟨Z1585,(R Z5079 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2514 113),Z5622,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z3585,Z334,Z334⟩,⟨Z1163,(R Z4781 u8 8),Z1163,Z1163⟩,⟨Z1731,(R Z5177 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2708 113),(R Z6362 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1287,(R Z4873 u8 8),Z1287,Z1287⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5315 u22 22),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2965,Z6880,Z2965,Z2965⟩⟩,⟨⟨(R Z905 u22 22),(R Z4151 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1420,Z4972,Z1420,Z1420⟩,⟨(R u107 Z2239 107),(R Z5461 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3113 45),Z7493,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z181,Z3372,Z7847,Z181⟩,⟨(R Z1065 u22 22),Z4664,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1604,(R (R Z5101 u22 22) u78 78),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z5687,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3637,Z382,Z382⟩,⟨Z1182,(R (R Z4800 u8 8) u22 22),Z1182,Z1182⟩,⟨(R u107 Z1819 107),(R Z5210 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u102 Z2779 102),Z6742,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u16 Z582 16),Z3884,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u30 Z1312 30),(R Z4908 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2046 u111 111),Z5343,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2991,Z7191,Z2991,Z2991⟩⟩,⟨⟨Z934,Z4220,Z934,Z934⟩,⟨Z1436,Z4996,Z1436,Z1436⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5493 u22 22),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u30 Z3173 30),Z7611,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3189,Z7624,(R u1 Z8 1)⟩,⟨Z959,Z4252,Z959,Z959⟩,⟨(R u30 Z1468 30),Z5003,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2300 45),(R Z5508 u22 22),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z187,Z3382,Z187,Z187⟩,⟨Z1072,Z4692,Z1072,Z1072⟩,⟨Z1609,(R Z5106 u78 78),Z1609,Z1609⟩,⟨(R u113 Z2552 113),Z5708,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3656,Z392,Z392⟩,⟨Z1187,(R (R Z4806 u8 8) u22 22),Z1187,Z1187⟩,⟨Z1837,(R Z5216 u22 22),Z1837,Z1837⟩,⟨(R u56 Z2796 56),Z6781,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3980 u8 8) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u30 Z1318 30),(R Z4914 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),Z5360,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨Z2996,Z7214,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3242,Z7674,(R u65 Z31 65)⟩,⟨Z988,(R Z4366 u22 22),Z988,Z988⟩,⟨Z1518,Z5036,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5548,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R Z4748 u8 8),Z1128,Z1128⟩,⟨Z1625,(R Z5128 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2613 113),Z5758,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3737,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1210 56),(R Z4827 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1877,Z5247,Z1877,Z1877⟩,⟨(R u56 Z2844 56),Z6810,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R Z4044 u8 8),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1360,Z4935,Z1360,Z1360⟩,⟨Z2176,Z5407,Z2176,Z2176⟩,⟨(R u107 Z3044 107),Z7399,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3273 56),(R Z7747 u92 92),(R u65 Z68 65)⟩,⟨Z1004,Z4492,Z1004,Z1004⟩,⟨Z1573,(R Z5064 u78 78),Z1573,Z1573⟩,⟨(R u49 Z2499 49),Z5597,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3546,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1152,(R (R Z4767 u8 8) u78 78),Z1152,Z1152⟩,⟨Z1660,(R Z5154 u78 78),Z1660,Z1660⟩,⟨(R Z2676 u120 120),Z5842,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z501,Z3828,Z501,Z501⟩,⟨(R Z1252 u120 120),(R Z4853 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 Z1972 102),Z5282,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2902 49),Z6857,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z789 16),Z4116,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),(R Z4956 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5440 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3089,(R Z7452 u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z141,Z3318,Z7814,Z141⟩,⟨(R Z1036 u92 92),Z4578,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1590,(R Z5087 u78 78),Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z5657,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3602,Z343,Z343⟩,⟨Z1168,(R Z4786 u8 8),Z1168,Z1168⟩,⟨(R u102 Z1768 102),(R Z5191 u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2725 113),Z6609,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3864,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1299,(R Z4887 u8 8),Z1299,Z1299⟩,⟨Z2017,(R Z5321 u22 22),Z2017,Z2017⟩,⟨Z2975,Z7022,Z2975,Z2975⟩⟩,⟨⟨Z921,(R Z4166 u78 78),Z921,Z921⟩,⟨Z1425,Z4979,Z1425,Z1425⟩,⟨(R u43 Z2245 43),(R Z5467 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3139 109),(R Z7526 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u94 94) u110 110),(R Z7646 u92 92),(R u65 Z19 65)⟩,⟨Z968,Z4276,Z968,Z968⟩,⟨Z1503,Z5010,Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5519,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z192,Z3415,Z192,Z192⟩,⟨Z1082,(R (R Z4733 u8 8) u78 78),Z1082,Z1082⟩,⟨Z1613,(R Z5113 u78 78),Z1613,Z1613⟩,⟨(R u113 Z2556 113),Z5715,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3684,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1191,(R (R Z4812 u8 8) u22 22),Z1191,Z1191⟩,⟨Z1847,Z5223,Z1847,Z1847⟩,⟨Z2828,Z6790,Z2828,Z2828⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z3996 u8 8),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1322,(R Z4920 u78 78),Z1322,Z1322⟩,⟨(R u112 (R u102 Z2086 102) 112),Z5370,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R u43 Z3002 43),Z7246,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,Z7679,(R u1 Z40 1)⟩,⟨Z992,Z4382,Z992,Z992⟩,⟨(R u30 Z1525 30),Z5045,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z5556,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3495,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1137,(R (R Z4752 u8 8) u78 78),Z1137,Z1137⟩,⟨Z1630,(R Z5136 u78 78),Z1630,Z1630⟩,⟨Z2628,Z5771,Z2628,Z2628⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨Z1229,(R Z4835 u8 8),Z1229,Z1229⟩,⟨Z1884,Z5257,Z1884,Z1884⟩,⟨(R u56 Z2852 56),(R Z6819 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4056,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1371,Z4940,Z1371,Z1371⟩,⟨Z2195,(R Z5419 u22 22),Z2195,Z2195⟩,⟨Z3063,Z7410,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z87,(R u56 Z3282 56),(R Z7756 u92 92),Z87⟩,⟨Z1008,Z4514,Z1008,Z1008⟩,⟨Z1577,(R Z5071 u78 78),Z1577,Z1577⟩,⟨(R u113 Z2507 113),Z5607,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z326,Z3559,Z326,Z326⟩,⟨Z1156,(R Z4771 u8 8),Z1156,Z1156⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5159 u78 78),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2681,Z5872,Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),Z3842,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1275,(R Z4859 u8 8),Z1275,Z1275⟩,⟨(R u102 Z1979 102),Z5301,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2934 113),Z6869,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4138 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1412,(R Z4963 u22 22),Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z5447 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3101 u92 92),Z7474,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨Z173,Z3324,Z7833,Z173⟩,⟨(R Z1041 u92 92),Z4586,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1594,(R (R Z5091 u22 22) u78 78),Z1594,Z1594⟩,⟨(R u49 Z2523 49),Z5663,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z347,Z3608,Z347,Z347⟩,⟨Z1175,(R Z4790 u8 8),Z1175,Z1175⟩,⟨(R u102 Z1774 102),Z5197,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u56 Z2745 56),Z6677,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3874,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1305,(R Z4901 u8 8),Z1305,Z1305⟩,⟨Z2028,Z5330,Z2028,Z2028⟩,⟨Z2984,Z7081,Z2984,Z2984⟩⟩,⟨⟨Z926,(R Z4182 u78 78),Z926,Z926⟩,⟨Z1429,Z4985,Z1429,Z1429⟩,⟨(R u43 Z2252 43),(R Z5474 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3147 109),Z7543,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3220,(R Z7650 u92 92),(R u65 Z23 65)⟩,⟨Z979,(R Z4326 u22 22),Z979,Z979⟩,⟨Z1507,Z5015,Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z5530,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3433,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1090,(R Z4737 u8 8),Z1090,Z1090⟩,⟨Z1617,(R Z5117 u78 78),Z1617,Z1617⟩,⟨Z2575,Z5732,Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),Z3712,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1195,(R Z4816 u8 8),Z1195,Z1195⟩,⟨Z1856,Z5233,Z1856,Z1856⟩,⟨(R Z2834 u120 120),(R Z6796 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4008 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1341,Z4924,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5379,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7256 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3262 u111 111),Z7686,(R u1 Z44 1)⟩,⟨Z996,Z4430,Z996,Z996⟩,⟨(R u30 Z1532 30),Z5056,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5574,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z3501,(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1144,(R (R Z4756 u8 8) u78 78),Z1144,Z1144⟩,⟨(R u30 Z1636 30),(R Z5141 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2648,Z5777,Z2648,Z2648⟩⟩,⟨⟨Z483,Z3810,Z483,Z483⟩,⟨Z1235,(R Z4839 u8 8),Z1235,Z1235⟩,⟨Z1889,Z5267,Z1889,Z1889⟩,⟨(R u56 Z2858 56),Z6833,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4081,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1386,Z4946,Z1386,Z1386⟩,⟨(R Z2203 u110 110),(R Z5425 u22 22),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3073,(R Z7434 u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3297,(R Z7762 u92 92),(R u65 Z116 65)⟩,⟨Z1019,Z4532,Z1019,Z1019⟩,⟨Z1582,(R Z5076 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2511 113),Z5615,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3579,Z331,Z331⟩,⟨Z1160,(R Z4775 u8 8),Z1160,Z1160⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),Z6158,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z3849,Z512,Z512⟩,⟨Z1283,(R Z4866 u8 8),Z1283,Z1283⟩,⟨(R (R u102 Z1990 102) u110 110),Z5312,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2958,Z6873,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4148 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1417,Z4968,Z1417,Z1417⟩,⟨(R u107 Z2233 107),(R Z5454 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7483,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z177,Z3337,Z7837,Z177⟩,⟨Z1062,Z4616,Z1062,Z1062⟩,⟨Z1601,(R (R Z5096 u22 22) u78 78),Z1601,Z1601⟩,⟨(R u49 Z2528 49),Z5670,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z351,Z3632,Z351,Z351⟩,⟨Z1179,(R Z4797 u8 8),Z1179,Z1179⟩,⟨(R u43 Z1789 43),Z5206,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u102 Z2770 102),Z6725,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u16 Z571 16),Z3881,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1309,(R Z4905 u78 78),Z1309,Z1309⟩,⟨Z2041,Z5338,Z2041,Z2041⟩,⟨Z2988,Z7160,Z2988,Z2988⟩⟩,⟨⟨Z931,Z4212,Z931,Z931⟩,⟨Z1433,Z4992,Z1433,Z1433⟩,⟨(R u107 Z2272 107),(R Z5480 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3158,Z7565,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3236,Z7664,(R u65 Z27 65)⟩,⟨Z983,(R Z4336 u22 22),Z983,Z983⟩,⟨(R Z1514 u94 94),Z5022,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5541,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R Z4741 u8 8),Z1122,Z1122⟩,⟨Z1621,(R Z5124 u78 78),Z1621,Z1621⟩,⟨(R u113 Z2602 113),Z5742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1199,(R Z4823 u8 8),Z1199,Z1199⟩,⟨Z1866,Z5241,Z1866,Z1866⟩,⟨(R Z2838 u120 120),Z6803,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4026 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4928,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5387,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3035 107),Z7286,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z3266 56),(R Z7696 u92 92),(R u65 Z64 65)⟩,⟨Z1000,Z4470,Z1000,Z1000⟩,⟨(R u30 (R Z1541 u22 22) 30),(R Z5060 u78 78),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u49 Z2494 49),Z5588,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z285,Z3521,Z285,Z285⟩,⟨Z1148,(R (R Z4761 u8 8) u78 78),Z1148,Z1148⟩,⟨(R u30 (R u16 Z1641 16) 30),(R Z5147 u78 78),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2664,Z5788,Z2664,Z2664⟩⟩,⟨⟨Z489,Z3816,Z489,Z489⟩,⟨Z1244,(R Z4848 u8 8),Z1244,Z1244⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5274,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2864 56),(R Z6845 u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z776 u111 111),Z4088,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1400,(R Z4952 u22 22),Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R Z5431 u22 22),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3077,(R Z7445 u92 92),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z3306 112),Z7798,(R u65 Z126 65)⟩,⟨Z1027,Z4556,Z1027,Z1027⟩,⟨Z1586,(R Z5081 u78 78),Z1586,Z1586⟩,⟨(R u113 Z2515 113),Z5640,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3586,Z335,Z335⟩,⟨Z1164,(R Z4782 u8 8),Z1164,Z1164⟩,⟨Z1745,(R Z5180 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2714 113),Z6429,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3860,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1290,(R Z4874 u8 8),Z1290,Z1290⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5316 u22 22),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2968,Z6883,Z2968,Z2968⟩⟩,⟨⟨(R Z906 u22 22),(R Z4152 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1421,Z4973,Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R Z5462 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),(R Z7502 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z183,Z3373,Z7848,Z183⟩,⟨(R Z1067 u22 22),Z4668,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1605,(R Z5102 u78 78),Z1605,Z1605⟩,⟨(R u49 Z2532 49),Z5695,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z385,Z3639,Z385,Z385⟩,⟨Z1183,(R (R Z4801 u8 8) u22 22),Z1183,Z1183⟩,⟨(R u107 Z1827 107),(R Z5211 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u102 Z2780 102),Z6758,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z589,Z3885,Z589,Z589⟩,⟨(R u30 Z1313 30),(R Z4909 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2047 u111 111),Z5346,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2992,(R Z7192 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z936,Z4228,Z936,Z936⟩,⟨Z1437,Z4999,Z1437,Z1437⟩,⟨(R u107 Z2276 107),(R Z5496 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u30 Z3176 30),Z7612,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35072 ok35072)
