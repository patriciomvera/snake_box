import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s39428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 134148203708472) (lf 57349)) (node (lf 10805780625) (lf 102264245534736) (lf 10805780625) (lf 10805780625)) (node (lf 1126004372998013082) (lf 9298167921729048674362) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389402717) (lf 855777391849848844) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 8265096191712208519192) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 14161281036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 7010564466812788293646) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062946280693907620) (lf 7822257249148155150376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815690) (lf 1062965522482430002) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788191944442740780) (lf 6272640672762163413028) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 16308986035) (lf 954865381221548078) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 8560081958509419560968) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 1062940778772791334) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1062957271447273532) (lf 1204363)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 138551351017536) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 97860561813516) (lf 778271) (lf 778271))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 792726454291169416) (lf 864777994169073694) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120437257) (lf 116008006647822) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8781587005880947834894) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049810471) (lf 113260972589096) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 1044951125180874820) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648378493627318318) (lf 8781415881189735350308) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307680295) (lf 15033172014) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 7674728314962298044424) (lf 1777815) (lf 1777815)) (node (lf 16980599019) (lf 9002803834970951778346) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 7084306412609045069848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144299327646) (lf 138552156323916) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 1062977062656868364) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 3539279) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 8265042151815214858270) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013001) (lf 1062965521542905892) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915945) (lf 91270203015206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 82814444134824463330082835) (lf 878307491057238046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189333009) (lf 1116987273641312300) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750363153) (lf 6272532570977943535624) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250566740) (lf 1044925280483246116) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10738679956) (lf 1135043453861691427) (lf 10738679956) (lf 10738679956)) (node (lf 1107989974220062870) (lf 7527172402059630149686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 81367618715660) (lf 8120901705) (lf 8120901705)) (node (lf 139104664527069) (lf 8560145027595900534826) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 8707601871202370748430) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403964941) (lf 774711497971826728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 950373881993625642) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 114359947362360) (lf 8255266859) (lf 8255266859))) (node (node (lf 14295441557) (lf 878307491996762156) (lf 14295441557) (lf 14295441557)) (node (lf 864788446778294416) (lf 9150503889449974857772) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322158224) (lf 738665109706276872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9298276040563618513108) (lf 792724797640802342) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014166282383) (lf 9150341744470226436112) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399027) (lf 7527136375461634375738) (lf 34638710399027) (lf 34638710399027)) (node (lf 680011) (lf 882795691481792524) (lf 680011) (lf 680011)) (node (lf 8389599297) (lf 1098975073886765104) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 936856480001851448) (lf 155655)) (node (lf 15100813457) (lf 7600923328666862616592) (lf 15100813457) (lf 15100813457)) (node (lf 68723570860077) (lf 8265042170506912530496) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305045) (lf 1062942977795899404) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3391803) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128457) (lf 9150593950447406153752) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 116010288283660) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1044913185855307790) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189349415) (lf 7379562412976084877352) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806735) (lf 116011630624824) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 7010510435711887654948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573011789929414664) (lf 13087752250) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12013838485) (lf 927847081589604398) (lf 12013838485) (lf 12013838485)) (node (lf 9003002017000365523092) (lf 936823494652919816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 8560226090190170095654) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597587) (lf 3227925) (lf 1062977062656868412) (lf 1597587)) (node (lf 10773096719422698307588) (lf 9298167898639304491024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638576082975) (lf 8265096218100487585864) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890896033) (lf 114354578456588) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915957384) (lf 6863008537417445982238) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135164195684672269221896) (lf 1062965520066510862) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1062930883168108564) (lf 16577781927) (lf 16577781927))) (node (node (lf 97317584773257) (lf 900827137522073616) (lf 97317584773257) (lf 97317584773257)) (node (lf 34637770711055) (lf 123156577386536) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 1062977069569114216) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 131407344877774) (lf 8560081973902582349860) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959676955) (lf 15033172035) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407757334) (lf 16912449582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (node (lf 2056379) (lf 8707664936990316838954) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 6862963498122637312024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 123159127523406) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 792721504877281294) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483274) (lf 3473749) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8633913990596238000266) (lf 8265069173412979130398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 116009617260582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1071947981517602854) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 7527091331768779194412) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858316945) (lf 639585917903945736) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576213) (lf 7231979450987862016036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14765211796) (lf 83572547584016) (lf 14765211796) (lf 14765211796)) (node (lf 31339772715033) (lf 9298077847537477845046) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368585) (lf 96767761055756) (lf 14564368585) (lf 14564368585)) (node (lf 139105000063196) (lf 801737494722134064) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 102264782405656) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 116009215262728) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7674593210272011567118) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3228003) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538393350157) (lf 94569274638376) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1098994318964588586) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 114359947362364) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 102265520603182) (lf 1237015) (lf 1237015)) (node (lf 105564995911824) (lf 116559775957036) (lf 105564995911824) (lf 105564995911824)) (node (lf 679955) (lf 6494001586253917896712) (lf 679955) (lf 679955)) (node (lf 7986798647) (lf 8560081975002093977638) (lf 7986798647) (lf 7986798647))) (node (node (lf 855771900802187414) (lf 7600833256674315042832) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576115755) (lf 7822320309438543102010) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 1071946878649925644) (lf 1810635) (lf 1810635)) (node (lf 211114554818624) (lf 936846584397135922) (lf 211114554818624) (lf 211114554818624))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1099008059235991608) (lf 1138821)) (node (lf 123708011454617) (lf 9298023783451228373008) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423205656265465914) (lf 9298077853035035983936) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832804045) (lf 96760781733900) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499205) (lf 3244349) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402149) (lf 9298275989428408090648) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 116011630624780) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 936826793187835918) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398541) (lf 3228021) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637904994343) (lf 9150449844055423057960) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 134154579509304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 6494019616045590200356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (node (lf 11946721428) (lf 1135012667535654958) (lf 11946721428) (lf 11946721428)) (node (lf 680007) (lf 855758700152324104) (lf 680007) (lf 680007)) (node (lf 136905708437736) (lf 6567833617236861780010) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 1099008059235991612) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 6198817661073102192664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405471) (lf 9298167929425630068808) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709823844512) (lf 107756703416332) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 32438747488267) (lf 9297978755151535980574) (lf 32438747488267) (lf 32438747488267)) (node (lf 128106595147973) (lf 116010289201200) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 765702107344224292) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 792721505079378056) (lf 13087408144) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 87970057125896) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 7010564478907416199204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1532059) (lf 1135030259721961539) (lf 1532059) (lf 1532059)) (node (lf 100617327796375) (lf 7527109351664846848054) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 738668406630367244) (lf 1777753) (lf 1777753)) (node (lf 8389615725) (lf 1098971775351849002) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 819738698689396760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 123159530176596) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1044923084010487822) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3539287) (lf 17043571204107) (lf 17043571204107)) (node (lf 33538393350187) (lf 116558836432926) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 1062965521677123622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 1044928582776586282) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46730922074117) (lf 819747502097350696) (lf 46730922074117) (lf 46730922074117)) (node (lf 11215841098488869093392) (lf 9150404810258172526636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 765699906710355976) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028053) (lf 8560226089090658467876) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399830) (lf 8264852992934283558928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023593) (lf 9298113876334496874550) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 127554087092236) (lf 16711950553) (lf 16711950553)) (node (lf 16846282943) (lf 936845484885475376) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 13745036271621) (lf 3326257) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 8265006119719660945432) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 116007603994632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 765690006005432334) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3228009) (lf 113810124955783) (lf 113810124955783)) (node (lf 59927477723173) (lf 954855485616799784) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323595) (lf 950367285326413872) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 134151156957244) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 138549404860462) (lf 10268893331) (lf 10268893331)) (node (lf 11289668611578869858322) (lf 138550008840236) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728659) (lf 8560036922513145774088) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 91263492096038) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829785) (lf 864770297587679248) (lf 10805829785) (lf 10805829785)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 91263491948556) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8707718984583891894322) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1062953972912341052) (lf 1138823)) (node (lf 319523) (lf 7600977371862391160848) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 9298113881832055013440) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 1044931877552914444) (lf 1810637) (lf 1810637))) (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 7600833264370896437278) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503777927) (lf 134154579509260) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 7674701296663068655630) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61027123601455) (lf 9150485872852442087464) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967751) (lf 129756532932668) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 7010528450110397169700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 720660063086346376) (lf 13691805772) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 13825065006) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1062924286098374664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905574121688) (lf 7674638261661448142890) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 2483134469) (lf 2483134469)) (node (lf 11342749829) (lf 8264852997332330070040) (lf 11342749829) (lf 11342749829)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 130849266171916) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 9150422816960100646942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 116012436684880) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 1044925284241702948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936845490254913672) (lf 10939990040) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 26941189365801) (lf 864785690750468140) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412305) (lf 882780298318807048) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 1062939679261130788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 16912449571) (lf 12550627475) (lf 12550627475)) (node (lf 855784546461073558) (lf 9297996782744185028662) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 1044913185854963724) (lf 5973385241) (lf 5973385241)) (node (lf 8389500989) (lf 1044928579018129450) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 10134560903) (lf 10134560903)) (node (lf 819747502366670982) (lf 6863008534118911098904) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953567392) (lf 138552693194836) (lf 12953567392) (lf 12953567392)) (node (lf 1892515) (lf 738668407972724750) (lf 1892515) (lf 1892515))) (node (node (lf 43433863553039) (lf 3318163) (lf 43433863553039) (lf 43433863553039)) (node (lf 24741897609229) (lf 9298167906335885885470) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 116009885696042) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1062946279820984368) (lf 1925227) (lf 1925227))) (node (node (lf 14295408787) (lf 11275624488) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766697) (lf 7822320301741961707564) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322191048) (lf 87970057519112) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114389) (lf 765703200144965670) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 7527028265980833103888) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511308769138242404392) (lf 136351656640566) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711884953) (lf 801730896981164044) (lf 16711884953) (lf 16711884953)) (node (lf 16779165886) (lf 936845484885508144) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 40134926016521) (lf 3277107) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713432342661) (lf 936823495659749384) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 792711603501269006) (lf 7852564549) (lf 7852564549))) (node (node (lf 927828394321764490) (lf 3178861) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304007577771) (lf 7527091329569755938856) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 116010422566962) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1062963872007028816) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 878307492667850806) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 12214255662) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 7674611221371986198536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 855775192826740774) (lf 2023607) (lf 2023607))) (node (node (lf 88521357598865) (lf 1116971880478523408) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001260109995) (lf 116560715481146) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 792726996127137804) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 114354578489400) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 936853181466918968) (lf 90117)) (node (lf 12953329817) (lf 9150422809263519252496) (lf 12953329817) (lf 12953329817)) (node (lf 1126002723126591642) (lf 136351925076026) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 882798990016725004) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869320014209030) (lf 3178809) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 116009482878988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 78069352562702) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 3342701) (lf 26939175854093) (lf 26939175854093)) (node (lf 129754184655018) (lf 102265856147496) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472097464516) (lf 1071972721737187378) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 6494001601647080685604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 878307492936286266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 133602945163411) (lf 1008908577555300398) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834406084) (lf 7674647250169005228040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 1071947978161750054) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3522833) (lf 1071964470836232252) (lf 1335435)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 35738356146207) (lf 9298276011418640646208) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 936846584397053964) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915957412) (lf 1008893184392413214) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259970569) (lf 116008006680590) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 765699907515662356) (lf 16577847527) (lf 16577847527))) (node (node (lf 97317584773263) (lf 3342721) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637770743823) (lf 9298086847040151207976) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416656582) (lf 1062965523690389572) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13503516619794991923246) (lf 792723698129174564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 1117015860944044078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 8560172030501967134728) (lf 1728711) (lf 1728711)) (node (lf 16980598971) (lf 801734196187250730) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 9298276018015710412876) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1099008059235991564) (lf 942187) (lf 942187))) (node (node (lf 9887652990688889487364) (lf 3211601) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837764100167843978) (lf 109961766567966) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 950352991003951142) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 936839992696242214) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622097) (lf 6863008545114027376684) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396576851988690042896) (lf 6493893499862860808200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104933028083) (lf 1062939679261163556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 120957017735316) (lf 1135043453861691459) (lf 120957017735316) (lf 120957017735316)) (node (lf 35737953558569) (lf 109963377180726) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 81367887151116) (lf 5973286937) (lf 5973286937)) (node (lf 1139548161054703836) (lf 8707718980185845383210) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 138555109113976) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 747675607227482126) (lf 1990819) (lf 1990819))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 6862963506918730334248) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921925) (lf 1044951123436044330) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 127554087092280) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220741) (lf 11544059948) (lf 1220741) (lf 1220741)) (node (lf 105564995944616) (lf 113261241024556) (lf 105564995944616) (lf 105564995944616)) (node (lf 1008921229187940496) (lf 7231862342004387381256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 792724797909237798) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 9297915697060171284496) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399019) (lf 7822284280641524072506) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 936838887815544844) (lf 614427) (lf 614427)) (node (lf 8389402689) (lf 8560226095687728234544) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 1044942872669356088) (lf 155659)) (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 68723839311917) (lf 109964048269376) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305037) (lf 1071950177184858124) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 9298167903037351002136) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 116010422517772) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1062927584633225230) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637904994347) (lf 7822284270745919422504) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 127557509644344) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 7231871364596804927524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16443138213) (lf 1008911876090232878) (lf 16443138213) (lf 16443138213)) (node (lf 729159) (lf 1044909887320424456) (lf 729159) (lf 729159)) (node (lf 136905775554793) (lf 8707800042780114944038) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 1071984262045827132) (lf 7158066364012550996100)) (node (lf 10773348923201055662114) (lf 136349106503696) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 34638307647519) (lf 116561655005256) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709622460577) (lf 129749620293644) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 1044931881915941000) (lf 7084369466302363254814) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99135754527527676485877768) (lf 1098994317085540366) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 882786895388966932) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817673) (lf 1008895936393117712) (lf 114909770817673) (lf 114909770817673)) (node (lf 61027123585063) (lf 9150593959243499175976) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071970524325265550) (lf 1099005866588143720) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1990771) (lf 8707655926492527198244) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 105015642841255) (lf 1135043453861691438) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 93462515351594) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 7822194189957278826520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738222010417) (lf 9150593980134220103758) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 87970460139534) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1053944578863022218) (lf 113260301500446) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 116009617293350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 792727003643379754) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 1135014319085289502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 7822239236948668891180) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 7674485120582419595272) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980549875) (lf 7674701308757696561188) (lf 16980549875) (lf 16980549875))) (node (node (lf 14765260948) (lf 6346391609265000529936) (lf 14765260948) (lf 14765260948)) (node (lf 66524279136297) (lf 113261912113206) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 10737877004) (lf 16711885013) (lf 16711885013)) (node (lf 1139548161054703836) (lf 96761050234928) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 9150422813661565763608) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042054213) (lf 950350789967396872) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315726437) (lf 8560036925811680657422) (lf 7315726437) (lf 7315726437))) (node (node (lf 113809185431687) (lf 3342691) (lf 113809185431687) (lf 113809185431687)) (node (lf 59927477755949) (lf 864783491727212584) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 950357389721616432) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 127554087092284) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 107214866432046) (lf 2080579607) (lf 2080579607)) (node (lf 864788446778294416) (lf 9298113870836938735660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1745107) (lf 747672308692598792) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 8707655927592038826022) (lf 16712130803) (lf 16712130803))) (node (node (lf 855771900802187406) (lf 7822194185559232315408) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550665754) (lf 8265042167208377647162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 1098968476816801804) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 1044932977064640562) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 882809985133166652) (lf 1204357)) (node (lf 123708011454609) (lf 7527172381168909221904) (lf 123708011454609) (lf 123708011454609)) (node (lf 1423205656064114732) (lf 113262583201856) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980353237) (lf 96761050169356) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325701) (lf 3277117) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 7084306415907579953182) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 116012436029452) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1044913185855340558) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189316623) (lf 9298023796645367906344) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 116011630624828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 6567806592340562624548) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520954912905) (lf 13423108168) (lf 88520954912905) (lf 88520954912905)) (node (lf 16376021156) (lf 954873077803057198) (lf 16376021156) (lf 16376021156)) (node (lf 679959) (lf 882780298319200264) (lf 679959) (lf 679959)) (node (lf 136905708437720) (lf 792726996664057898) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 8560172060188781084734) (lf 2483101701)) (node (lf 11611218085) (lf 6346391613663047041048) (lf 11611218085) (lf 11611218085)) (node (lf 12953575611) (lf 136352864600136) (lf 12953575611) (lf 12953575611)) (node (lf 123709823778976) (lf 114354578489356) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 10403045515) (lf 3375437) (lf 10403045515) (lf 10403045515)) (node (lf 58827831894059) (lf 7084387480700872769566) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035271) (lf 14161281080) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 90170691354660) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 936836693155233928) (lf 107212584632344) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 91277957943850287122169870) (lf 9298275998224501112872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 765686706262343688) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 90163980468260) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 16644333688) (lf 10671579283) (lf 10671579283)) (node (lf 135801968418983) (lf 8264979114614571089974) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 765690004797243404) (lf 6510288981) (lf 6510288981)) (node (lf 8389615677) (lf 855777391849996330) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 927825091356901400) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 9150593983432754987092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1062937482520002574) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941055131661) (lf 9298113863140357341214) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1098994318696153126) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 1062942981286101034) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243006692703223812) (lf 878301994170105896) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11215908654132681342992) (lf 7822257251347178405932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724066449) (lf 792721504474628104) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980582645) (lf 8707800041680603316260) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524816023577) (lf 123157516910646) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 129753110380556) (lf 15101272217) (lf 15101272217)) (node (lf 16577847487) (lf 1062946276330897456) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 22541666164741) (lf 3162419) (lf 22541666164741) (lf 22541666164741)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 116007604027400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7010528438015769264142) (lf 7852630117) (lf 7852630117))) (node (node (lf 711647915559436422) (lf 3260777) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59926403915789) (lf 11274666024) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1044951123838697520) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 936856485370658884) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671562903) (lf 138551552344110) (lf 10671562903) (lf 10671562903)) (node (lf 11289920815357227327522) (lf 864791188308672558) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1744981) (lf 6494019600652427411464) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 855775192826708006) (lf 2023667) (lf 2023667))) (node (node (lf 10805829777) (lf 918813493921431568) (lf 10805829777) (lf 10805829777)) (node (lf 138001528610995) (lf 9150503897146556252218) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728667) (lf 936839987327189004) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 8707800049377184710706) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1071961172301299772) (lf 1204359)) (node (lf 352291) (lf 8265060158517142978576) (lf 352291) (lf 352291)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (node (lf 2072797) (lf 1062946276330831884) (lf 2072797) (lf 2072797))) (node (node (lf 110512261177481) (lf 3375425) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 94568603549726) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 950352989393338382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8707718964792682594318) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605734408) (lf 3187075) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61026184060943) (lf 112161460944936) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 130856044576828) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413527748780) (lf 7674611236765148987428) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 972865490711134356) (lf 13825761358) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638441930803) (lf 1008922871206674478) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 1071931485487333384) (lf 1777875) (lf 1777875)) (node (lf 8389615675) (lf 8560081977201117233194) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 4630618117) (lf 4630618117)) (node (lf 15369314469) (lf 86871619387416) (lf 15369314469) (lf 15369314469)) (node (lf 12819325111) (lf 123158993305676) (lf 12819325111) (lf 12819325111)) (node (lf 942181) (lf 134148203708428) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 7600923336363444011038) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906181) (lf 950352990869733412) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757367775272) (lf 1062939682751217700) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3422724115) (lf 13087473688) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 927836086473179180) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 936823494652559368) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936103172250681444) (lf 855774093315112996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974220161190) (lf 7527136373262611120182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 1062927584632881164) (lf 6510288969) (lf 6510288969)) (node (lf 8389369917) (lf 1062942977796046890) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981128999074) (lf 7084369463003828371480) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953452704) (lf 9298276022413756923988) (lf 12953452704) (lf 12953452704)) (node (lf 1990891) (lf 738668408241160206) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3375457) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403964965) (lf 136350046027806) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 116009885728810) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 10737909816) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253525) (lf 13087604776) (lf 1253525) (lf 1253525)) (node (lf 97318390276241) (lf 109962706092076) (lf 97318390276241) (lf 97318390276241)) (node (lf 8265082710607389065360) (lf 936836692550746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 7010528451209908797478) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 7600815242275805528080) (lf 105014166282395) (lf 105014166282395)) (node (lf 11511308765289750265880) (lf 138550679928886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187708924056) (lf 90163711868940) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16510730430) (lf 1044931877553012784) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 112160387203096) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 1062965519663857672) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 792711603769704462) (lf 7852564517) (lf 7852564517))) (node (node (lf 927828394321764486) (lf 3195245) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 116010422599730) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1062977066146562152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159251) (lf 12215148598) (lf 12282159251) (lf 12282159251)) (node (lf 12282388627) (lf 864793387331960878) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 792708304966385672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 882796790993616934) (lf 16577781943) (lf 16577781943))) (node (node (lf 106113677910169) (lf 1134986279256440848) (lf 106113677910169) (lf 106113677910169)) (node (lf 855786745484361882) (lf 9298113878533520130106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1126020867216195738) (lf 801734195516096524) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3326211) (lf 127550328635448) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1044939574134423608) (lf 155653)) (node (lf 15100813465) (lf 7379562399781945344016) (lf 15100813465) (lf 15100813465)) (node (lf 35738222026797) (lf 138550948364346) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369941) (lf 936842186350477324) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605869320014209028) (lf 3211577) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 9150539907251877609496) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 116009617113100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 855761998687174670) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 3162479) (lf 44531361898509) (lf 44531361898509)) (node (lf 129753983303844) (lf 9150422822457658785832) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472298815684) (lf 1098994319501459506) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639725) (lf 6567788577942053109796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 133603213598867) (lf 12482723886) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117540287063797563540) (lf 74770817679368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121032761) (lf 7674701309857208188966) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597579) (lf 3391763) (lf 1044949469739221052) (lf 1597579)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 112163608428616) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321745) (lf 4026990604) (lf 6510321745) (lf 6510321745))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 10603577374) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 950373880114577422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 6494019607249497178132) (lf 16040911047) (lf 16040911047))) (node (node (lf 114909770817679) (lf 107212047761424) (lf 114909770817679) (lf 114909770817679)) (node (lf 61027123585067) (lf 116559507521576) (lf 61027123585067) (lf 61027123585067)) (node (lf 936862535504150670) (lf 1098994320709419076) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943823) (lf 792723698397610020) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080595987) (lf 15033172003) (lf 2080595987) (lf 2080595987)) (node (lf 93696104730989123407855654) (lf 1135030259721961518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 7010564482205951082538) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 92369177608216) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260921) (lf 116562057658446) (lf 35738356260921) (lf 35738356260921)) (node (lf 942147) (lf 666610814203101198) (lf 942147) (lf 942147))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1053944578930204834) (lf 112160789856286) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668906121) (lf 950356289538883622) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 1044926383753330726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 7084369473998944649260) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858317001) (lf 6567680476157833232392) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641320661) (lf 1071946878650122276) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 120957017735316) (lf 7084234350616960499728) (lf 120957017735316) (lf 120957017735316)) (node (lf 35737953558553) (lf 9298059833138968330294) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 90170691190796) (lf 8120901657) (lf 8120901657)) (node (lf 139105000128748) (lf 8707800044979138199594) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 9297978751853001097240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 14160748600) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 747675607495917582) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055082509) (lf 7084324435803647606824) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1062965521945559082) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 134151156957240) (lf 16040960235) (lf 16040960235))) (node (node (lf 1745045) (lf 13087637548) (lf 1745045) (lf 1745045)) (node (lf 97318323159184) (lf 9150512896649229615148) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 7674584199774221926408) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7231916401692590342182) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 774698303832293392) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 1044925280483049484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8120967233) (lf 8707800048277673082928) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1062957271447273528) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 105562780467216) (lf 106113677861009) (lf 106113677861009)) (node (lf 1423172670715281452) (lf 9298059838636526469184) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16980386013) (lf 1098971775351734284) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261111943) (lf 3178813) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 14160429068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 855761998687207438) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 3178869) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189349391) (lf 8265006128515753967656) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 129756532932664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 7674593222366639472676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16443138197) (lf 12885426222) (lf 16443138197) (lf 16443138197)) (node (lf 974937) (lf 1071931485487300616) (lf 974937) (lf 974937)) (node (lf 136905641238745) (lf 9002947947960004640806) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1089541) (lf 3408153) (lf 1099005860212703292) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 138548129792016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709823844560) (lf 134148203675660) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 950352989795991572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 1062930883168141332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559497) (lf 1008913528579162128) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049777679) (lf 9298167911833444024360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1071986467847127148) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 9002803831672416895012) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 1117015863829921888) (lf 1269907) (lf 1269907)) (node (lf 105015642841239) (lf 7084387493895012302902) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 9003074032256896827400) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 1044928579018096682) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 8264916047727113371672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575929) (lf 136353267253326) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 87970460172302) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 9150512888952648220702) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 950367284655325222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129425608) (lf 93469226237994) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1220629) (lf 92369915854888) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8264961094718503436332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858284177) (lf 666607515668217864) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662549) (lf 8560145024297365651492) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 6715326490739862650896) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 9298086854736732602422) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 10737909772) (lf 14564368537) (lf 14564368537)) (node (lf 139104597410012) (lf 855780690384846896) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13745036271623) (lf 3244337) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061863) (lf 7379562404179991855128) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734143692805) (lf 950352988990685192) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 6494019603950962294798) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926672416781) (lf 900812289283047464) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 116010288349232) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 129753110380604) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691192343) (lf 1335342) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 747672308961034248) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 801731996895559718) (lf 2040055) (lf 2040055))) (node (node (lf 855771900802154638) (lf 94567664025616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550600218) (lf 109963645616186) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 765703198936973324) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1062947375842558002) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 936853181466918972) (lf 1335429)) (node (lf 8265006124671624741008) (lf 8265042144118633463824) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1423205656265465900) (lf 8265096213702441074752) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810645) (lf 882802288551657484) (lf 1810645) (lf 1810645))) (node (node (lf 110512261111941) (lf 3326269) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289447) (lf 8264898036627138740254) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 127557509644300) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 1062927584633257998) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026184060967) (lf 7527172394363048755240) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 116012436029500) (lf 131405666967755) (lf 131405666967755)) (node (lf 1067481769849749676) (lf 765702100364902436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119307817394325) (lf 13423370312) (lf 119307817394325) (lf 119307817394325)) (node (lf 16376021140) (lf 13422362670) (lf 16376021140) (lf 16376021140)) (node (lf 581655) (lf 936823494652952584) (lf 581655) (lf 581655)) (node (lf 1121531563521933528) (lf 792726996932493354) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 9003074061943710777406) (lf 4630585349)) (node (lf 95119098552453) (lf 6862900447727854010392) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 138551887888456) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709555343520) (lf 127550328635404) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 90067113590792198824411146) (lf 8264979101420431556638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 14161281084) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004648) (lf 90170691387428) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 936845489248256136) (lf 1008889885857701912) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 91277957943850287122137102) (lf 819749693805674540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 792708304429219848) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 855774093315080228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 16643981379) (lf 10671579275) (lf 10671579275)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 78069352218636) (lf 5973385289) (lf 5973385289)) (node (lf 8389566573) (lf 882798990016872490) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 1008889885857529880) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691323553) (lf 9298167936022699835476) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416811) (lf 123155906297886) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 950356289807319082) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129196200) (lf 1071950180540858410) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1243039678052057092) (lf 900827139132686376) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11215908654132681310224) (lf 102266124582956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085556881) (lf 801728703729385480) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641205973) (lf 8707908128071660404772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777367054) (lf 756683905322778640) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279021593) (lf 9150593966940080570422) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 765702099425329164) (lf 16711885001) (lf 16711885001)) (node (lf 16779231470) (lf 1071953475719856176) (lf 16779231470) (lf 16779231470)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 9150449835259330035736) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 950367282642059272) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 7674611224670521081870) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59927477723149) (lf 6863008542915004121128) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 1062965522348212272) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1044942876427747396) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893319) (lf 837769597188259894) (lf 10268893319) (lf 10268893319)) (node (lf 11289920813158002606098) (lf 927841584031383598) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045637) (lf 765686707202113544) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1044926379994841126) (lf 16577880247) (lf 16577880247))) (node (node (lf 12953329823) (lf 1008885487811018768) (lf 12953329823) (lf 12953329823)) (node (lf 105015911211163) (lf 9298077849736501100602) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 1062940778772611084) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 9003074055346641010738) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 936856480001851452) (lf 1335431)) (node (lf 417827) (lf 112159850332176) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 9298167925027583557696) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1071953475719790604) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 819741997224280094) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 950356287928270862) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 7674728318260832927758) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637770743847) (lf 9150503887250951602216) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 134154579509308) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 8560054952304818077732) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772796967) (lf 14227767342) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 1098953083654209544) (lf 1777863) (lf 1777863)) (node (lf 2072827) (lf 8707655929791062081578) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 9297870665461944008728) (lf 11611185285) (lf 11611185285)) (node (lf 12819325087) (lf 9150593979034708475980) (lf 12819325087) (lf 12819325087)) (node (lf 827427) (lf 1062953972912341004) (lf 827427) (lf 827427))) (node (node (lf 909820593553129611) (lf 3440975) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 90068884532267569981440010) (lf 8265006123018195828766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595131529) (lf 950356289404665892) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757233557544) (lf 765703206855852070) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3422740499) (lf 1135014318682636312) (lf 3422740499) (lf 3422740499)) (node (lf 26941189365777) (lf 954857684640055340) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 720654014831771656) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724918087124272316500) (lf 882795691481989156) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805797013) (lf 16912449603) (lf 10805797013) (lf 10805797013)) (node (lf 1107989974220161174) (lf 105565330604086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 765693303332175884) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 1071950177185005610) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 1035920284480454790) (lf 7379517368183718068248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7010501416418004992014) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538124898317) (lf 138549069316126) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 950363986388828202) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 104464342564920) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295441557) (lf 837764099630121004) (lf 14295441557) (lf 14295441557)) (node (lf 106114751766673) (lf 7822338316140471222316) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 6125057697579801018376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 7231889380094826070054) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357582479) (lf 8264898028930557345808) (lf 88521357582479) (lf 88521357582479)) (node (lf 11511308769138242289688) (lf 9298276005921082507318) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 761931) (lf 90163980304396) (lf 761931) (lf 761931)) (node (lf 137455464202430) (lf 1062946276330930224) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 79790579942186610048679940) (lf 3326259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 9298077831044803428376) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 1098994316682887176) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 8560081961807954444302) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394254614662) (lf 3244397) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304007577765) (lf 9150404808059149271080) (lf 130304007577765) (lf 130304007577765)) (node (lf 990906280989769924) (lf 950367285460631602) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429720636300764741676) (lf 1099005863165591656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 13087719478) (lf 10671546503) (lf 10671546503)) (node (lf 16308953267) (lf 900822184887795758) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 792708305234821128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 936839987327369254) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910161) (lf 100065222246416) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372998078634) (lf 123157785346106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 93462246801420) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 129749620326456) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1062953972912341048) (lf 90119)) (node (lf 12953329809) (lf 7527136352371890192400) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311931) (lf 9298276008120105762874) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 1044928579017981964) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454791) (lf 3277113) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728186064937) (lf 123155503644696) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 116009885581324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 936826793187803150) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (node (lf 129754184655012) (lf 9297996775047603634216) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695823) (lf 14160461880) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 747687702123823140) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759285257) (lf 12483584058) (lf 31337759285257) (lf 31337759285257)) (node (lf 8929061901273685835922) (lf 1116994970222805038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 855758700152291336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8120901689) (lf 8560172046994641551398) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335443) (lf 3178773) (lf 1062963868517138492) (lf 1335443)) (node (lf 1351717) (lf 9150593946049359642640) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 113263120072776) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 107756703383564) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 1116979577059917854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 1044951121556996110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 792714902304587796) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559503) (lf 878307490117713936) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049810447) (lf 9298113868637915480104) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656526) (lf 1062965524495695952) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 7674638258362913259556) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595979) (lf 15033720928) (lf 2080595979) (lf 2080595979)) (node (lf 93696104730989123407855638) (lf 16643981358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 8707800026287440527368) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 8560090984400371990570) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 9150341748868272947224) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592317) (lf 9298113889528636407886) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 765699907113009166) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 9150503881753393463326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 950357389050527782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 1062940782262845478) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 7379517379178834346028) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573325) (lf 639585917635510280) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114419) (lf 1098968476816998436) (lf 16712114419) (lf 16712114419))) (node (node (lf 14765260954) (lf 8264825971336519286800) (lf 14765260954) (lf 14765260954)) (node (lf 66524816023607) (lf 112162400469046) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 93469226123276) (lf 15101272277) (lf 15101272277)) (node (lf 139105000128732) (lf 9003074050948594499626) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 8264979098121896673304) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 116007603634184) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 7010510423617259749390) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431691) (lf 3195235) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926672416805) (lf 7527046293573482151976) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1071972721200316458) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 107762877497404) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 107214597963822) (lf 14295408773) (lf 14295408773)) (node (lf 105564995944592) (lf 8265096202707324796972) (lf 105564995944592) (lf 105564995944592)) (node (lf 696403) (lf 8560027915313891016712) (lf 696403) (lf 696403)) (node (lf 7986896951) (lf 7674638259462424887334) (lf 7986896951) (lf 7986896951))) (node (node (lf 720663361889681550) (lf 7084324422609508073488) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 67624059232299) (lf 9298023806540972556346) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810643) (lf 1062939679260966924) (lf 1810643) (lf 1810643)) (node (lf 211114555015232) (lf 8707908134668730171440) (lf 211114555015232) (lf 211114555015232))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1062963868517138488) (lf 1106053)) (node (lf 123705863905425) (lf 9150449830861283524624) (lf 123705863905425) (lf 123705863905425)) (node (lf 11658900736126696767532) (lf 112163071557696) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1843421) (lf 801737494051029004) (lf 1843421) (lf 1843421))) (node (node (lf 92918464454789) (lf 3195197) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 138548666662936) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 14160461836) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 882783596854083598) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3195253) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060971) (lf 105564391079976) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 130856044576824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 8560036937906308562980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122774184073) (lf 12886237248) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443023509) (lf 1116998268757737518) (lf 16443023509) (lf 16443023509)) (node (lf 729111) (lf 1098953083654176776) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 9003074048749571244070) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 872488965) (lf 3424537) (lf 1071986461069115452) (lf 872488965)) (node (lf 10773348921001831055364) (lf 9298275985030361579536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691405495) (lf 9150593976835685220424) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013430876934635680) (lf 104457765879820) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 100066161770526) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 116009886548010) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 747687708834709540) (lf 1908841) (lf 1908841))) (node (node (lf 114910844690577) (lf 10939924496) (lf 114910844690577) (lf 114910844690577)) (node (lf 61027123585039) (lf 136350717116456) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 801730897652367396) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1117015865977405536) (lf 1269899) (lf 1269899)) (node (lf 135802505322675) (lf 7379535399074901999670) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108004269683425430) (lf 87970459795468) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2072701) (lf 1062942977796014122) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575921) (lf 138552290541646) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 936836692953399310) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 26941055131685) (lf 8265096195010743402526) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 950373881725190182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425576) (lf 93469226270762) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46730922074131) (lf 107213658374184) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 100067101294636) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573265) (lf 7674512142180183867400) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028069) (lf 8707718976887310499876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960965571011592206) (lf 7084261372214724771856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 114359947362316) (lf 15101272265) (lf 15101272265)) (node (lf 16846348479) (lf 882802288551723056) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 22541129293831) (lf 3309873) (lf 22541129293831) (lf 22541129293831)) (node (lf 26940786663433) (lf 7822284261949826400280) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 950357387037261832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 765690005736996878) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538124849165) (lf 918826688060964904) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 116010288382000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 130852622024764) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 1597486) (lf 3691241495) (lf 3691241495)) (node (lf 63225878470707) (lf 136350985551916) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990867) (lf 7674593206973476683784) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 8560090982201348735014) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771350710796430) (lf 9150359758868735950864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911276715) (lf 9298059835337991585850) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 792724797103849484) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 8560145031993947045938) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1044939574134423612) (lf 1597573)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 936845484885409804) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001391241) (lf 3162431) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 92369580261406) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 129756532932620) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1071934784022216718) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750796) (lf 3424633) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34637904994319) (lf 109962437656616) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 127557509644348) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930401964) (lf 765702100633337892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 119307817394313) (lf 13691543628) (lf 119307817394313) (lf 119307817394313)) (node (lf 16375906452) (lf 13690830894) (lf 16375906452) (lf 16375906452)) (node (lf 974871) (lf 1044909887320457224) (lf 974871) (lf 974871)) (node (lf 136905708339416) (lf 7231916403891613597738) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 125905692598437) (lf 7822131139562495524888) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 113263388508236) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 129749620326412) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532267570048622626) (lf 102265185058846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035269) (lf 116011631378500) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 936838893184614436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936845490254913678) (lf 1008913529116033048) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1450033) (lf 837764092583591980) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 74770817318920) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 936838887815708708) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 16644595832) (lf 12550660251) (lf 12550660251)) (node (lf 135802505322663) (lf 9150422830154240180278) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 936826793187459084) (lf 8120901717) (lf 8120901717)) (node (lf 8389566525) (lf 936842186350624810) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 10200924184) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953567408) (lf 136353669906516) (lf 12953567408) (lf 12953567408)) (node (lf 1892547) (lf 6272631653468280750094) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 3440987) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538124898341) (lf 9150593953745941037086) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 950357389318963242) (lf 15772262603) (lf 15772262603)) (node (lf 1117020815994978472) (lf 96767761154096) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1220755) (lf 1008898686447255592) (lf 1220755) (lf 1220755)) (node (lf 11215908654132547092496) (lf 105564659515436) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 87970057486344) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114405) (lf 6494019617145101828134) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 7084306408210998558736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617518104) (lf 9298167919530025418806) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564270233) (lf 792723697592205324) (lf 14564270233) (lf 14564270233)) (node (lf 16779231422) (lf 882802288551755824) (lf 16779231422) (lf 16779231422)))) (node (node (node (lf 40133852274697) (lf 3227955) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 950373879711924232) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 8560054940210190172174) (lf 7315693605) (lf 7315693605))) (node (node (lf 927820697673220230) (lf 3342697) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318390292645) (lf 7084369471799921393704) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960662733) (lf 1098994319367241776) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 1044949473497514064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282175639) (lf 878304194132918326) (lf 12282175639) (lf 12282175639)) (node (lf 11289920815357025861650) (lf 1008906378532012078) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 765686707470549000) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023655) (lf 1062940778772758566) (lf 2023655) (lf 2023655))) (node (node (lf 15100813471) (lf 9664053264) (lf 15100813471) (lf 15100813471)) (node (lf 138001528610987) (lf 113262180548666) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 1098969576328445964) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 107756703416376) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 1044942872669356092) (lf 1597575)) (node (lf 1351843) (lf 8265069165716397735952) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 136352327729216) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 1098975073886666764) (lf 778319) (lf 778319))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 837756396002197534) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874309) (lf 950357387439915022) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8707800029585975410702) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 9298077839840896450600) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 950373883738456132) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648378493627318350) (lf 8707628904894762926116) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 972865490711134344) (lf 14228414548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638441930791) (lf 1135023662652096558) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 7674701293364533772296) (lf 2023641) (lf 2023641)) (node (lf 16980599027) (lf 8781442906086034505770) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 6715371531134182948888) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 136353133035596) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 1062963868517138444) (lf 876647) (lf 876647))) (node (node (lf 24740152582155) (lf 3457359) (lf 24740152582155) (lf 24740152582155)) (node (lf 102815948431499) (lf 105563719991326) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668971721) (lf 116009483075620) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 91270202982438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422773267) (lf 878304192522305566) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622121) (lf 11543101484) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395921) (lf 6124958618387998687240) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936101522781798484) (lf 936838887815741476) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14832378005) (lf 16913031292) (lf 14832378005) (lf 14832378005)) (node (lf 1107986125593821334) (lf 9150449851752004452406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 792714901499052044) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245805) (lf 1098971775351881770) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10134610055) (lf 3260715) (lf 10134610055) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 7527091320773662916632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 8560027918612425900046) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3440993) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723179) (lf 9298275992726942973982) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 950367284923760682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 107762877497400) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 878304193461829676) (lf 10268876933) (lf 10268876933)) (node (lf 106114751733905) (lf 112161729380396) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 6493992579054663139336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443547861) (lf 8560054953404329705510) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282391) (lf 92368640737296) (lf 105014166282391) (lf 105014166282391)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 855774093314916364) (lf 761883) (lf 761883)) (node (lf 8389599329) (lf 1071953475719888944) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 113259898847256) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 116008006303756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 801718802756026382) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 96768634470564) (lf 7084387486198430908456) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062963875027697860) (lf 1044951123972915250) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824868412175078228012) (lf 1099008062188847212) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282224791) (lf 1116992774085738550) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 927843783054671918) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7674638242969750470664) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131113) (lf 1044926379994873894) (lf 8121131113) (lf 8121131113))) (node (node (lf 123708011454623) (lf 8264979093723850162192) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126004372998078618) (lf 9150593969139103825978) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 93462515236876) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 130849266171960) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118402686910905433e2b985771b4242be230804d0d22121247dc9011b121e0c33690cf1b062b9c6a7821f11de1fc444788fb121e1d0439d85730aee190c3958da108c20134348848709c236548578da70dfe0bd469d50af9b2a0e6469d90a7082210541ef82dd070e35e401086eb059123ce6b78ae71a9e362485782630536369433687830d2e43542b985771b4211840268691090a127435c88f30fee221c85383d8a1ab35bc857829b1b4a36243c1866d04c6365485383d9110a1fc448787b70e812d865b08d5aa15f24046c490b91b4219e486a8da50f061a5c13a90af21af21343f688ed0d6942be6c482750432134402a8d4b215e0d9286acae71a9e240485c8da10aee00fc34290d1a1a234ea5aecd3b1b4231dc6d384ff09da0bd45ae86150b11434e48d8858a1a3365433c845d1b12429c3db87810e82244448987f50fee2244453841508e60bd416e84e11b4e35e43758714a19f08645738d4f1202362409d872d073a0dd443987ed121a433c85c8da10cf215dc3c0873ca19f24046c4839d04321cb45738d4f02760dd443a87f1109e21cc3f6888304c60a6c6d2878309a20f6402a8d5b0886352c5b0c12306cd2b9e480821f00922b9c6d3868b04820a6c1c4838f1b4a36546c18dab0cda1edc5b050cd909e432e48e8874a1830874004804f06ea0e6412f4b618e5a08745b08d8895cf34ec8608d79009224046c48389071e36546c18dab05ea1ef410e872d0ce62b9c85c8b6184c60a3414d8d6f1b4a0e743c1873b121a1fb4426887309a22d26004837495cf36ac6c186f91202362410f8da109fe13b45738241051a0a6c6b78da5073a1e0c5a48b610ee20efc2d0879495cf24046c4821f0c92192c342823b1b4a2b9c13a8d6f21930974863c019058d430605782e121823652282c5a1078113fe28285e909fd430e26784932123418c0e44901a122368434882fd1b4e365469d82f71af208f405786dd059a43046a790c31b060e2c6d586731b561ef46a78037015e1b741668c77218e1bfc0658901102b236440a50c788c2138424184870b92431630a8586a18700dc23080af04360f9409d82bb10b21fb44068827019605542708573090d430636e821b07120e3c6c48d831b560f9433987bd0e5a0aec42c885d0fda1fd4446890d10ee103c39d83c706e5424669d82f71af202bc17e8da70dba086c6ca82cd0cea13b401d90c11b060f9415d909110b1430601d845d07120e2c6a78dab0aee032c23990bf902242f648a88a4a1231fb484850bb815e0b8406550b9843e01343488240a16f02bc69d50b586ce42ce22a8d5aa163245442250af8246356a856c6f501760b22848c80d019523a63fa88e90c8d422e6a58da9016a1bc4163471b8c12171c31747178e2e192c38d50898436015418f824ca0f3167c2ce908a98f3207c400c921106903ee307862d0b8e17442e7859d041608240fb820501f6200406790790a4a11942fa908918f22afc50680d5171931e63f090ad212203545618ad1158a31e456e50ad942e288c5168c79143942465ca8ba9173a2e5c63cc46918f1422656d8a2b01aa2e9a63ccda108fe1a3434487c29003183c10281f7041618b42e8880114762afc56d83d31b112006307820503ee0824105862d0b9e174407d859f0b3a429c4c78a0d14e6422c0b58b8d1002105c21487d70f522f92400c7251a96183c3168c791b3e07543e89089106a424c0d8880121220b2c40f8061210a0cdc08c40fb8b62167c8568d4b01f303e400c80faa15b31e485590ad1596274c06c8aa4a15b42b450b8a0d139228843f083d302d6122c516818d0f3a20ac3ea87d710021c7420b8835117207442f1850aa15b035c06a8b98a1572b6c51590a981ae3132852d0a9214a28742978a20a153285c6128533184d28fe1e883c707a628fa52dc3cb07aa296a853cd95089a3622852c53d0a6e30da850c77f2141428e0298697049942863da8c62a13f1294619509d85520a8434286cca1371b3414d867f0609426611e8163072d425e05d85faa12b1cbc34087609b1f1e143bf8d8ea127166c05980b70bf5424630780f301fa423e104854f0c65423605a86eb0595422e31587d50bea148a844c51d0a3e1f4431690878b3617ea458c90b116142166b78d7f061235e2841c5cf0aae18ba840c01f001e1a3424246d781d241d236ac6d70c921b5283fc34314ad41f619e8b569acf09c41328d66a0f7174431850798a8e41de26a8524a0eb06ac0f344b1897612c42d750738de21ca2838c3ef070e196c165506f8de60b1a836c40320d71eb43d58666a0d306d401544d18d2e093a265c4d10b3a132a833c4610b021a3424346ef8dde1bb42fd50658bae0672831c1ad035e00aa830c8dd0d7b247c46346bb8d7a18dc35d505f843e088415347cf8b5e1f3c2fd505d8bd218b282dc48f09aa15142925059891e14a282bc7a90fb141562a890538c1618b2828c6f10595413e30d81caa09b18842e2816b07a60754825c18d118720d4490882a83430b0c16381b10de61bd42fd4199834216840cc43fd9146247446143fb87fa17e41fd50498d021b32823c703208b1c2433350438e0a1c2c3335041836e07a281fc5a90b3e0274266503d884240e281dc1ab03d140e60b781d09bc3086c19283e3056d358e10b822c9a73358c01c80331a71358e6f0802f1ac5) (ReplayFast.packedGroup 6 0x17ea1a9c4d11afe0d4c3e2cd3b05d23652380c91b10e518f63ff883286a70d4c6c444738f8a17ac3e643539b2a0d4c6d584d11afe112c69d84730e0218e431e86791b4242e417d8d79120602bc15c88590fda22346ca8dab0fef1edc20a47019b2a0d4c6d587b70e011cfe03185ae8e0311cc3458d3b09a235fc6ca844b06a636ac380890d111e0bec1c48d791206353c10d80af006e1054446889111261fb43fa87f710b2244440982b90196190c270873f0ae615dc6d0848788c2121a486c4d11afe365422583531b5601340248da11a9e15dc20a88910fea24443c087408e030d4c6c18701111e01241ca4701843a11cc2688d7f1b2a112c17d8d7912062432239c473009a11842688d7f1b2a112c1a98dab1b4e1ef45ae823f0ce61c04270848721aa15cc2e490fd0712360c39690e30e7d43f663b90c48e0313446bf8d9508960d4c6d58da70f7a19cc20a8701112523fe3d2873488e736541a98dab1b4e1ef43398d3b1b4213b423987018fee23fc38050fb8d361b42239cda11a76369c1a98dab0ce613446bf8d9508961ef42398d4f0712360c396891321f31e0439d50ef8d361b3a453c8a721d7241c489447389da00ec22e87bd0ce615dc20a8473217a22425aecd9506a636ac85c888f1b4201246a7857716b924361f2890d0fde103a871c91111f71fd44488414911f13446bf821f04821a146d2828715d10d4e6ca8d3b21d60d4c2688d7f071e0e2c6a78d891b0600dc225821d02761034446888f11221fb43f887f510e621ac41488f3069e0f240a9435387be43ac26888fb1afe087c1a980b520a20b2c6d4865321ee35bc10c8699071636246c1844b04da43bc87150f780c209721a9cd3b09a235fc6a58103015a0e3c6a78d89006e112c061835321eb203c878c91d10d543ae47d84d11afe087c87583df21ea35bc878825d003201848288d4b063636a287ac4d11afe087c18a831321e736a46a580b520a143c62688d7f043e194c35382cb1b5202d418d8d4aa1df0e641ce8d6f21db096412d80190ca60b2a875cd3b09a235fc10f838f0716353c6c48d83006e112c10e813b081a223444788910fda1fc43fa887311de20a4479837702a60e641ce863b0c820f241e68d6f0d6a43a612d90e78d42369247dc4d11afe35e410d8903071636246c18d951a76112c1f288fa920735e42688d7f210a0c3448180611a95240e6bc84d11afe087c842830f04ba1a9c6d447fd8ffa240a871d0e3069d439648d884ca1c721b412588518fea2142475c6470ffa23aa24dc46300c61484352849aa1c31c4486fc6e721b71ba42fd490d89a224346bf50cf9af235fc842830b0756367a866c84d123621a2573c1810781243669d80af05a60ad2480c84f0e7b247442d44d19202087c268828d219235e44868d9f0e7a090400782590756360c57383e51b292b9e48084d1219235e4146890d1b3e087c39e8241001e09743538da90dbe09641d58d831a7602bc1cc90e315ce353c47988771b2a1fd416e885d0575243626890e321be433239ecae71a9e1a3c6d5890109a20a3485c86850996433c6c48da50f0619a432490c91af2438c6d0803f08ba087c12d825d009e01846a580b121b643746cf83ab1b0604ec396800d0e7a24343f550db87322b9c6a7868f1b562404268828d21721a1426590cf1b1236943c1866921c643346cf83ab21b54326146821f21c20904324864b2191438e1468901043e086c10e8d791b06438412086490c96096c1bc82c4a1c3003c008825d0ca60b1a86fc28d1202087c1ef90dd1af20b14161864b0022090286ec3e31b29436e6c1872d11e61cf4439890d92362432866cae71a9e2404268828d217236848668dab0aee19e46c48d95088a2d7434587b7082222443fa89110e821df43c18da521a31a8436750cd89a20a345738d4f1202362410f868f048200441c58d3b1b06365409d83e1073611141b888730fda223420682f505ba369c6bc908b8dd60b1a268c4d11b2923ce09d83708c8b0c748458d7889a319146cf88f31b5613441f0838b1b051346480864521a235e44798dab21b635bc4808d890c8a367c1cf88f31b561a3c10c8ae71a9e087c00880b50482352c131829b071601546d28d8309a204ec86648798fee21e286dc21f058641bc1c581b107fd422e19583292115436616386f11b5143466c486451b3e11146b78219063a0f8c47d8d3aa19b43341b848fb815e0b7420682b50fdf434c446464591e636ac47d8d951b4e19146bc82df0dba35bc10c8ae71a9e36241c58d8302760e741f2837110ee1fd442e90b7057519164798dab11f636543478d6f04322b9c6a789011b12087c868824104c60a6c1c58da51b0604ec1ce90d9015602d46a58d3b00aa00dc268884f0fe21fbc43a800d0c8a0dd286ccd4f1b0604ec34b821918ee0b1c161865d0dea1bc41ef83f51b520dc443a87f1109e092c268832d009e352c015814b0b56079429180fca1a3369c0268d3b1b4213fc27682f516bd23ee6ca88f31b561a3c480821f18ee23ec8688d7905ba34ea47dc90111e636ac853868f043e31dc47d8d7921a31bac38982c5058e1f043df83f5212d23ee8598d6f12022d846a5831f167123ce6b78ae71a9e240410f88f311f6369414d8685217209046d0802d0aee434247dcd950f6e36243c1866d04ea1a5c47d86b4a1ab)) (q (ReplayFast.packedGroup 6 0x444c896485b842e2134427891b123a210442d822b0c7244b286ec2b31aca099c16682171b3e0e7c6ca90e312362104478c8f1045123ee47d884481f742cc6ad812303c203ec10a4893908e103c447c90711251cae0a38225056635941c3872b0e5e36ac6ca867b21ba223a898c3f103c61102897c2170ce21e1411583d9108624744424231846234ea896c0b1063e0ae285bc3210d3242da895c6990e4144a611283ab04b51e2e1f187b9081d08c636c91231af20b341598d65042e00e405791291b4e1b946ca8da90462210448d885905760ae46c183df0642367c6b783ab1bc108c61668d890566359410b8231045219c41338da50f1635ba894c2b322461be418251278ee244962ea86cb0f29448e69d8d95059a0be46d387b90566359410b8677007236541188845122a22448538414a24308941d5838720e2195400c8260a23f085c133832b0495447605a82c6a2371a1c88cc61b0f8d445e30987c6a1c7213442c90e2a22b1a7c264490d921a03ca889d0d3108144461598d6505de3652887c7af0e221a1c3db8daaa21b4394420510b842e08c2884c61b0bf5441e24884cea20b09ac6b7510385de34ea871c31d07c60adc15a863f000e094237fc6dd0dfd4376423890712261edc39d50d9856e217448a88450455419e39481cd0a0e038a6f0c2250ca6196c130801b070d36866d48d9f1b071b7c6f049e7908643c41a74961844a2582398c2250e62258600c802104c219541c34731844a2584130801b00c20e1c6a5865b061a1cc24b0c6530d4e0b2c6d4830f1af123c61598d65007234ea447c2170cf608aa43ac0ad0206030a3fac859109a0adc15a863f000e09323f6c845122a22442064731859635e2268c0af0566359401c82171082134415c86390461134642082b31aca00e410b885d0fea21dc2688d6f0452099c6c444d190820acc6b280391b3e13446d287310f16360a3ccc6810da11e2e35082210566359410b8c77046208a4334867b0cfa098c6d58da10d9e1b443c584b10762019412f473190820acc6b28039042e0fa4118863b06e60e6c6c444d190820acc6b28039042e19c411843538096419a159c35304661cc46c489e71af213446bf879905660c2c43a8d9f219e365422589608f3336542688d7f1b12112c3f687310c7e18e41a982911b4a3624447826309a235fc1a7886d0fea1e1447886b48e630d4c3f682911b4a440c34a8da91b2a438c86e838b1b3e1cc41d583df10ea43623c8c7910b3e1e62881cd9506a61fb41488da51b12223c13184d11afe112c871838b1b5619b43c190dd1b3e0eac43a90fd869e1ad44368b41922a23c2398c7ed075621d41a98d89052236946d58783111e087c3538b4104c2006c1c387310f2121d63f689e71af213446bf821f10e943764f38d7909a235fc18590dd21b1438e2688d7f1b12112c4f38d791b060f9486c830b12c2367a86cc35309a235fc6c4844b13ce35e410d888f04c60adc881885896931b94389496186a608ec11c87ed13ce35e444784d11afe087c187830d1b52352c353806104c22d54217896120da06e60dd81b9005521d6187830d1b521fde6a586a70fe3018413047ed93ce13448428d6f1af2086c447835304c636243fb87ed1b060e74125884f0fe2216c43a8d9507ca353c32182b68fdb0d4c13189e71af2086c6b784d1210a1fdc6c48b491b3e0e7c125884d0fda22346bf8449111e0e2c86e90fc969313446c48d7f21b21fdc4f384d1210a35bc6bc888f06a6098c6ca838b1b562d246d386dd0f7a42dc3f6888d08292d261a984d105521a145a486e521c61c4c3e891010e292d266d484d11afe279c8428d8906a62d2444782631af235bc3fb86df216e440e3f68869069d42de10d884d10b2093400382b8969313442288d7e901f247440747f786a608cc6ca87f709a218fc6c489e7210a35e410d888f1afe112c5a482b721ba367c59c843716692d262688d7f1b12112c3fb83531ade279c8428d790436098c42c885b0fda1fc4441884f07b209240038b491b060e2c3c08daa8fef279c26890850c7e35e410d888f0fee1fb442c90b70571440630b87c68fef36246b7839d1b0636541c58dab111a13446bf844b111e1fda5a4c9e709a242146b78d790436223c1a982630c7e190415c885b10ba1fc43fa8d89109e21dc1ce8b49049143fe446840c8fd71fac00649e79b1213446bf89e721b3112c6ca49e7a1c6223c2688d7f043e43646cf90ff1ade440400c80b51a7604d46a5810313ca279c18d8da90de21a9c162842f04c1440686c8d9f21fe35bc871888f09a235fc10f82c3058e1bc46d48b57167e10bc18d91011a9543fe86c8d9f21c6362410f90ff073a360c1f782c321b2367c6c490ff073a360c1f7839921c6087c01083870cb60b1287fd0e3111e13446bf90ff016a34ec09a8d4b02060c4c4f250ffa1b2367c871888f09a235fc10f82c3058e1bc46d48315167210bc59a50d9a1b202d487f50d9a1c6223c2688d7f043e436459f510180c20b1c3298260a1ff34ec871888f09a235fc09a8d4b02060c5c4f250fd9b2a36ac3db840ea1b30c6486c50e384660d4a6a7c219073a0dca5aec84d123621a41a6490f8d161c4a486c1e11ab5240e0f280f2911f13443e2c7c51afd21ce48a88fc9067243c48e88ee902743341aa47ff8b92161a3e6c4f909e6) (q (ReplayFast.packedGroup 6 0x35e416788f11082246c42c82491b520c3c36f82b6849336241598d651b2a038c6bf8d79059e112c13c88f1108a2454448840f0f5e210c48e88ef1082246c42c84d105fe0922268c0e31afe0acc6b28d79059e089410b82bb056e02c484290cf0fed09266c482b31aca038c6bf82790db218e431f86dd1b4e1c4c343867f1b563694118c7830d69038e1598d651a7600e43fa823101c6085c12483df07de44446bc8229015e2104422891b122a2164408889105761b6436e8da709a2138406380ff216913466ca910f214e103a124cd9509a21fd44788841123621341248d79056635943958d6f0c6e352c11880e31ab611545b0472b844a365426887f511e2210448d8843123a23bc42682491af222146d48231075603ec3954885846221643fa8d89044a0acc6b282170dbe42dc40c8d6f1a960eac07d806104c2369434986710f0a1ad2124c7f50462038c11282b31aca085c16182c5004202d432d86f1070e44846a58da9073235bc19680550491216e05c85fa8e573694353826100361caa3fac2311b120acc6b28267050235bc07d8da4888b1a1c3e342318462444469d423184620de4222844304620f7c42d82630fe9216e222844304620f7c44287f59b2a1fb447846458baa16ba222cd9f01c6362411282b31aca19143fa8d95088a2d14572839f10b522166c4822505663594133885b850243a46b747f586f208c2322c23107be367c07182250566359410b826310b635e44428d6f0c8a24343fa488584c60a541598d651b4a19c442d8d790462038c1bc83df1b3e08941598d65042e221413086a71b521b7c19290d8910b367c6c480611a960c8c59c84451b29216e1188d9f01c6362411283f91b2a11141bc8b45073e35bc59c878b1b521f7419786a910b51e2e35386f1218e0982118cd9f04623654131822509a223c4420891b10b2362422282b3110a0a9c6d280e31aca1e2c6d38ae31af20f8c6c18b371b520c8c3538d4b00c209841cc912e8f17098c26888f1108a24544488d89088a31dc3c58d7898ef038c11282c505861bc405a8da91a960cbc59f4ae38dd60b12442c263052a35bc6ca822501c619146c4839f0566359410b84d111e2210448d884d21c6092c6bc86991b521bc416242319b3e038c6c48225056635944428267050208c46b78da51af2439c6a583231b2a13441f18b36910b367c07188851af2365426883e315c522166cf80e3044a0acc6b28885058a1bac69d82f31b4d221607182251109243648d884111e1221657082c3058a191400c865304ba35ba118c0e31b12089415982311ac9216e3f88d4a8463099c1628d6f0ca608c2268c2b3220635921eec67f0d420a5436742318586006412e40fb844a0eac350829504b5038e07191231af1038e6c482b31aca038c0c282cd18ee03ec6b7826721ba18dc4788d4b1082210c48d891d110a08c41ac82a709a236a434d90a707ae0f741cc877d0f0244c46d5890d0db21b743948da70fa2147c42d85fa921b03ec1598231054e0b346b78d891aca099c4788841123613446d480e3030a210c48e8885214e0f743c08dab0d021cbc1eb83990d3621641568225042e34ec18280af0dca0aec33383df00520e1a42dc6810f821c44308909489a31b7c85b4231859a36546c482b31aca03ec6b7826711e2210c48e888501c6061411883211b5211341ee877d0f021e146d58da50d0243ba118c2b31aca362413390dd214e42cc57540fb9b120acc6b28d95059a089410b823101f60a046d286a121ce44a46a58d9f01620c8c26840fb81c6061416688f11082210c48d891d10b2221407d82250566359410b8da104b6006c03086550d4e0e1c6a58da907be02c436f8327057908c61598d651b2a0b3410b826306b623c4420891b10b208c4353890d1b52352c40cc6df064e02c415c423181c606146ca8263059a0acc6b288f11086247444280fb1082246c40c8859052a36941ac8225042e098400d804f00c2019c6a580b10462367c42d83271b521cac1ef82bb0db21b743948da70a4a1354889472b856608941c3872f072e363c395485b81620acc6b28217056a0ae41ef86d90dbe11048338da8846302c420b832310b503ee6c4839907560f5c2228d9e81c7089407d8d6f01c6439c6d280610462448c6bc82cd1b120acc6b28d951b420d6c486826107320eac6cf8445225d24360308da1046223c4420891b10b2195412a86a71b521b7c6c18d9f226600844865133844a0acc6b28217070e0f7c15d80ab1219368611888f11082246c42c822504ba096435383ab1b41439e350829521ed08c66c4822505663594131828121ce0972071c0fb1ade08c48918d79044a352c0718323064e367c6d483ab0d4e44a4130826306b2019c39485250fa217a426a8d951b1211348898da70f921ee46105113859a36244788845122a2244226910f0829038e8918d79016203ec6b78231059a08941598d65042e3654889885b075623c4420891b10b2206415c82b50dbe0f7c6d486a70e5244a4130850706b2013c07181cd088123c61598d65042e23c242dc2cd0566359410b885aa22736241598d651b2a03ec6b791231af20b3410b826305023694350912910b7367c268c3e3056a216448d84d11a7503ee8918d79059a36241598d6504ce437407d8d4b0c6f015418f821710b6093431b863f0456) (ReplayFast.packedGroup 6 0x88412d4259844209622c4c56b0b1116162b5858489bf119426f448188c21202241c46109050b2e11182ca858b088c16242c984460b22163c223058d35961598d64870f08941c348a58b9e22928d9c1f5086946c63ce915c91ff1dcc47f50e78442439a856c2232159432617b90c8a0ab173c82a51af808e13f28d6cd790f2146ae3b68796a01b40442bb900ca35312442d751a78bd617e40e451a5839e178c28651a3891e1534267510f82da1fde2df861d031a443c3fb51a189aa140286ec16b21b9467e30d8dab8ea636aa8cec12b014d466e34087610caa1b3a8ccc16d075124363bb890ca32f1e748be45878c2a15ac0b28586a32b123c2d75193911220da452c60b0aa218ba439c6fd10e622928c8c6850da1463e45684a681d30394074802aa31b18840b581d0a3171d4c3c9518980f6412a8c3c82f031946163d0879f0ccd460e2f685f90f9522be48c88ae913f199c3a7876b0f1d20f641e889f08a5458e1e1916290ef245443b51818ee21e5a8bfc779088105862e68160a2fb10fc216457b8ace15ea8bdc6e5228545e63588b5aa243172c89051778ee21e4a8bac76d0f2540e61c99039072945ce41c887b91020ea23fcc87b001a23643fc41618eba05828b8c67f0ccd45be0b5818aa2db01d40c6516b8ace05342be503980920902450c621085640e208dc11b1047228441148b9924222e28b4c7a322cf1d4c3e35165869627b2845c223211544862b591208c2315ac3085163867e107c22951618b4216b43c9515f84d235ea8aec76d0fad1ffe2b586130eba1ffa890c751224105862b5861302c1456e30b87c8a2b309141d448679216219a8abc56b02c1059e0ab8163005505660b38158a2ab13542fd43bb8bee140a1dcc3b90b5a0eea8a9c16b11c545463bc913a8b0f1d742c3514f8a3a03e28a6c79d22971de421b87d69113247c44451498ace11a42bc487f924221fa8a3c5d30c6145160ad81b12279450e3b987770ccd352e0fa8d4aa2831f1c3e486e50d0e1c526a5cd4b087216b43eb50c58ad6431289fc15b227b186c0e248bf921622fa89dc79d0fad44e603b818ca22f1d7488b513789aa148a820c43d208105860b08586886b06ac21a51358ade17ea899c6a10da144c63cf87c6a25701dc0c451238b76150431351218c26161a41fc8a1107d447e30585550c5d444e2fc87c6a22320e41d3888192322202887c8df105f246441751038ede1dac333415982b200aa87cc61b21e71e8c3e34911922a2442878c43903d217e43eb50e982da109c86e50e383ea352a59bc61d0352189c46d892102d610a459b4d4b887240ea41acd4b106943762df861d035236a40e850d98f4e1e9433348ff8ade23fa867c3271fbd431e3d4843d0fb942de2b58586a16b1864859c54909aa13f2842c67f0e25160e2b58582a0cf082431842498dca09226d5c79d0f8d36a6461818a9b4f05ac5a240a9892616ba053c0a7001e02a26d0c79d1b1f18343e34d898d36360e33f86d09aff1abc3cb44a980ee12a26bcc7470eae199a6b7c61b0f91356e1bc83fe833717640cd4d4b9242236a59bc83503a110d621a817f03d11b5e0be86d683cf06d407281e691c716e42b38b36913f238c44f4d3b8ba22ce61058b3889a310ec2684c778c1e41ea5b0c48f099d2d16310841d0352074259cc60f0c61231e25688ad918e247c4564b378afa062c572c8c7123e20b2570c7a90eda279e21987d69227231c48f8836921b1a6c3ea48f18ad61d5437786668e9f1d0c3a78666912f238c41e48858c1a18c242cc8351242226a426c76d0eb221162e587928fef16fc313422d808208b23fac5c90c2a1612308c61108ea16123e2c3d30b8a0632399c07f109a246c40147318d561aa42d744d18f5210b63bc87d6876719b43bf86b4862f197c329805b04b909e633f86ce849319fc38a40e39b120acc6b280e31afe09e418b82a1085a092484282ff15c109261d98d4b062e35bc124842d09a2210448d890501c635fc11280b50596414436c8da9062a44aa1d9c3171ade36240718d7f062634ec22883b2862f092421684d1108e241c4898841123621640718d7f1b1208941598d65042e0c5c6cf83ab0e6237844b087330596352c6bc80b110320ae46d486390c861b743538da704c2096c00d806705561ca41c3867f0a4a1cbc26a8dab0e221ebc87c4317849210b42688843123a21ac6c482b31aca038c6bf8279044a112418b83990e620d3469d81031a961cce030872b05560962216c0e30f890ece6c482b31aca038c6bf82790fed0c5e1d980e31afe0c5c6bc830b1b1211241598d65059e09e42688843123a21ac1a688411236225c21681cd0fea018439947f581fe038c6bf80f30e67352c0818d3a8767038c6bf83171af20c2c1598d65059e092426888411236216420b8225042e006401280ab12c20ae41d986d90dba1b7c6d38da90d4e0974155867f0cce1ccc3eb43179b12038c6bf84490566359413c83170fea352c69d87f785ca040c26887ed06991fd61248d89056635940718d7f04f2089405a82c3059a279c26847eda1e2210a18bc24901c635fc1128319062e43ca124cd89056635940718d7f07be09246cf84491b2a0b8c3f684d08fe30e7c34c911e8e571a843f844d19b120acc6b280e31afe09e4478424987be36241598d6501c635fc13c821707de)))) (q (q (ReplayFast.packedGroup 6 0x2d2c94e4b4d8eae1e425a5c16b11be20bc5ad8077031205349474b478baa258c4b2928a966b2d5c0fa918715362d5c5708b3516d62d9c4f58b5916962d4c3008b43a53248a259acb5715c2081c4f6929b169a2d1c5a185fd0a822cd294ec5fd0c4d4a6e5ab8ae116aa2dc45b68b5b2452181494cc80111b6242a8c3c20703ea292c4f68a9b169e05ac2ea8ae10eda1e5c5aa86cb24522ba441c80750792461a94bc6c123094a563638790a527035408c529188d24072947d1a70fad2cd648b8b34a51b2004914528b8ee245d421b87970fae1f6c3ab92898d364362943c7d70fb645d43cb87a70f4a4a1634d86810ccd49a61cb823924d14a0e2fe8916a50310ac93fc0d503a949f686c87d4a4f710a40e94d5b885e06c43d18d5aa4f31b0c3648666a2f749dc3ce861b0f921a1c89d917b0fb149de3ce9118a4eb1a1c939c6e50ccd2cf648b8b3ca4e31de43938a4ca4df0044934526d86f249ae3d483fea4d318648485267a17e11ba913c0d7244e143a932c6cb0f2d293621b90d90fad292e5268a4b0b7e2d9a526c5b90b662932931c0751acd4986454884aa4bf01d43008d6693d7081c4f5525d8e4e1c94333525b8d12120a92cc7d50fae1c7420b92590a2122663cd8898a4b3230441f81d2a45748ac0e752579002074a92ac68d08fd494e3d487dca4a316a4267524f891e148a926c08b02ea48ca925c76b0e6949262fb8500a48f1a34242450b8916142a922c0eb0055490e30c90b509aa490624286890a0148fe0308260a47b20d4313523b8f3a48e63b687d4833f025c0cf52378b3a16ac0ce52358d8e199a919c5d903393bde34884869d8714fc3134eb79dee3b0c1358eb6a12b0e4484a8396a46322fc470522da45a15f2917c57b245b1af446e8626a45716542865229884e06a48dd52278bc6073a912c48f0abd41c62e39070a447016c15152218d361ca2463c4690c06231c2bd521f8c36071a48fc82f123d487630781c6a43716b40f452198baa46aa255c48b01ae12ac48f4ae595ca15f2255c8af0955485e2e78630a42b012c0e152138bea140a908c2550ef61ab2907c79d0f91483602380a0a417119c03584cca41306c43d191faa40f1d4c3c8520580ae0282901c43d24031ea43eb51d583621ea48ea51ff8fae1f5420b871d03aa143c8fec8bf107502a602f80a8a3f71f243e385fb0d0e1ba438a516b8e6e45aa8fcd0c1099947de26b8666a3eb1dd41be87348b33166445884aaa3e7119c27e51f1808602828f7c681209222b632a876082f712b44568578829705ec0a5491f907222f448f51ed8c1e476a8f5c5c90b0d1bbe377851f09bd47a62478524a3cf46143e351e589b213f28f1c16d079a0632323c6b50c8e23ba8f0c0470901477e3438712a3bb135c2fd4a5b8302296a8edc5d10c59476646d8801039d475e04d85d50d96468a45bc4690af613bc45b88c8a3ab1f5428a85faa31f180c234918f0af5474e2e890678c1e419a876c5d50d9643b4266414b86f6052a8e8c60d0c65473e2e88634a39b183c31947ed9ac61fb41ab51cb89a614328e4c5e30a19471e3388d62a38b05e40a551c38d4e09828e0c6ef0e5116262c490d5072d46fe3ce87d8a34b038c159839295cb2b940c44ae784a62b9a8b2c6090b8e18b2897c61502ca1d7488981c8a25b1fac41351238f3a1f52285c4d30a15443e1c48291077d43b62d48794a18316a43cb50a38096120a84dc4f10bf541f6341847ea0e318243184d678792443a59bc18115c701742d7447b88f6160a52dc17b0055248e277850b117222ca478c74511e1248684d86d4923f187c8d2491d8dca1c5248dc281225d246611090c08343088c0d049178b7e2cda48ac22520e10d161a2916492171874891422d8cfa08b2484c22115c5241e11190ec920b088c57148f7843244b23c5c2230f150f461e88a5a91e709bc6b348e7868641f246cc21d11e5235e13b90a283a718840e94375843a0dd21b9c21d06e50dde10e837686e308741b8424d84320932128c21904a1092e10c824a8573086c15c42b584360ad215dc21b05750ade10d82b6857b086c15e446f88ba11ba238c45d08e108ae10b822a8a1b187c286457d8ace15f22bcc5670af1075e31081d6839f18840e741d58c420752289c61f0a25144630f85108a17187c285450f8c3e143a117c217045d08a610b82288fe724543f94829922a20a2403c915100d191e48e8646914724744514843923a210a45bc90b116d208648588208ff724643fd48cd9232245a455c91f1155050648f8140916b247c45a489992422332432c92110c9123644c848c91ab226449148d391322422468c89911ed22a644c88a8903b236440e480991b22022443c907110d1fae48d87ea919f246c482464791ce191a2f2c8d70bc9233646985e4915723542f24599919e1662412c8d10b311fee4668598891b22ac2464141904a0502006c7fb00191fce3f9800ca37b1a5c127c219049d46ee0b781d18c4207428dcc5bf0c4f187431351b7835607c40b981e8a07b188481e51818bb246023fac56b0fe91cae110872a9033086c40c511d8446447287bc22121ed4236111908ca36b1a9c839506f844641ba828c22320a111fe230847e890b118424247358ade1cd20a5c5710295090610f824084bf088412f426184420982161c22305850976110825c84b7) (q (ReplayFast.packedGroup 6 0x4974780c52d135625244d0893b13124a0c4b74e55a6064c624a8c193013d23ee00e801f228518de31b88939f660b64717463785de0b5c700440f8d164c5c120439b8f3a186c3e4839b05f2115a1cdd14d22761dcc3bb879d0c361f248018e55236209e43e393350e161c3c3ae87d90dca4c5c24382cd0f5e110c1cd840f1ebe3d6c7ac8f011f0a3d72207c36d07f61f2416687af081e18dc78c8fb30ce209ac47d463787423c241f08f1704d625444a99042881f0db41fd8fc126563cda1cdc36d07f6453489d87730eee1e7430d87c9200639548d882790f8e4cd4385870f0eba1f643729317090e0b342d4859f0f5e110c20784c7073618dc7a58893123740cc7a648939e960b343d7891b07ca00144498f4892371a5c7a582cd206e246c338826b109623448098f0b893e1ada31bc6371e163e1e1f283e91ef13c2e7c3800511263c2a002c67100093e1e7bd8893893e2fb231bcf871efe18dc787440f86da0fec72a86e5059a1ebc449840f26563c2481983a11f0e18dc7bf5033a02e40cc31bc67d0009103e3388005123621048698701081e0fa47bc826b0c6e3a3472ec51d0e51103e207864306e60ddc00582b50e52147472e83a104d618dc7464e5d9ef20c8c732491b8ce2442c115804104d63dea207c2bb056e02c4394851d1d1a0c74732400587ca103c0028891111a42c4869910b00060aea449ce550dca0b343d7903707ca103c48d8891111a21dc86982bb056e002c05883710e5214744498e5ca06f3cec7838f4b87d23cde1d08f0992ea25dc8214e558442097c00f90429237190c31f83e5081e2244446887710a2434c1bb837300160ad4394825b0a3a224c7848e5d048a4222449c3a1064639521cdd003266a0b3422188931236190c81b8f3f1e960f94207889110ee0dcc1cd8f36a06f190c31c82cd0886001480e901500820fa488588410e02096c1b983a11ef90016321863907ca103c44890b110ee442c0028376912740dc8128f51008219f4885932b1125400e1ac84569f0b0f84207867100822244858910a92374cd4166844308ae0d6412d93331e96400c7c2839d12354cce10e83e92666217442f90b1111e103c80e8ff91e7e0a04116533585fa115a999c2bb056e02bc18e8df2a66326ac4ca853b13314cbe0129142a45b16cc916532d8f0a3892995d32b07d20f847dc532ba02e0f947e0532990462392993c1fb03d14a8e2d992a2a64b151c31653238dca4c861668714a63f461c367531d9b8e0b5c6e2531b85e63c5a98cc6f105893c0e13b8f02804f009c0149142a62f005400b9142a47f1a9c91f5315939214fc53d531383ea40ea988c50f261f177431345ab9c761dfc71a41798fb21f6c3bb90d881df16ac0bc817d01de14922f0c5e10ff503c607880ef81de00aa986c6570cba1ca2985c64b0e514c2613087770d4e1f72983c4170e3a415a982c1b103914c0e1fd83ff03760b1a980c83b117e20e431080d709161fec2f0850ca5ff17140c552fd8362071a97dd0430f914be62f585ed08014bde26e802a8c23172430847f98ff20dda834c6530d9940ee0d581c681d340ec07441ed8cfe0a92074c0e9207607b40f5817d20d14bd68a187daa5e706bc0d681cb811e021c01541c1838217b40e552b78a824ada4f3c7a913cd4bc635b92ef91a2212a976c1b703d54bae24b80eb0a494ba68c983eaa4c307d497451c5a4c211ba0d9c1b323894ba630d92e8a07705e481d52e983560712822c6e520894b9e30b92e58e1e1f22971c6710fd94b8635b807f25bf202447a52dd8a3a157a96dc4d30a1d4b668a187d6a5a7182c969521ba43618c4878c59f0b4243c290dc5ed0bd610e490d92d788721f5a253c8af0efe129a96ac5cf0aae18d22ccc61f09161662969c5550c654b462e2807723c54b3e32d8714a59b037c4f5c9eb03ad4b2e30288e2a5931e9c3ee52c5a16220427d2c425055e3e92961d2c3258e4b147ca82ef1bf14b1e16782e505c637fa962c2d705b2384a961d2bd1e4a375c16e8f10a57b4af46ea82e91e2d4b0616782e705c63eea95fc2d705b63f7295ec2d305a2377295dc14303053e867f08e1f05ba3e828a9c5fd22a54ad62de92b49b5305ac6d4918ca573012c24352b780ee1fda95ac5b70b8a2a02259c4bf096616ba959c69f0d3a16ba958c5fd0af94abe2d985b90b6a29da629ca850b7e314a8c3c681230d4ab62a284fc91f723ec11552ab82da062a954c4690af54a9e1ac83069c931cf44354d3d9b5e34f40868e48a54b06c493552a3906a4a72950c4d301be47fa94fc6a104c14a6e00880a0916f16d445b5299816a00aa947c52520e5461e33f8472a2db1bc4163490f8dd6243a30ecb57041618724f5d1fd0a2118765ab89eb229a18725b5c06b16cf090c1544b5987aa45b25a9c61b22d118765278b6d0c3a2da2525c53f122d18768cf8a4b169649dc30d879d0f921a1c10381f50e962a6c0b585fd0ace18744f6896312ca2d3c5b78b55167e1d949148917107214b429f85390ff62d7c5b1848909aa49742914b4ba4ee186c3ce87c90d0e06c42199057080244ec37282230b4a450c5a3c4650bf52cf603584ca966b1a3c3b049eb93d62db45b887df16dd27ae5278b5703ea292c59a8437168e2a6c5708b4b16d62d9c4f58b5916a618042a08b3c96971db410389ed16da2d2c2a08b5a9697) (ReplayFast.packedGroup 6 0x1bc488e43ff87120ffa9bfc2c3058a00449bf538d844a088c201538b8e6a199a9c4c6f70ccd405e02a901691af086446b510da21a08ba9c3c05b013d4e1632982c6a7074bbc35a538184460b2432e802aa6ff192c120537d85422ba29bdc12301f14de6350825a900f201c42e5377835246329bac685053a4dce0228240a6e32124404807ca6df01fc4048848a6db194c38a503785a640da9b5c6a104bd4da602d825e8fdf0f9415d87ef08254d9e353825aa6cb1e4c3674b8980c209624f8cb8901ae27c29b1c6db0df94d8602d825ca6bf016c12c535d80b64d6e350825ca6b3040406153578202014403e5355a1ca4ce29a9d10d0b2d4d46886933890eb205443a534f911a1edc209534d82b608529a5c25d003e199a9a4c79316214d1e1c483bca68b014c999534380b61a9c12e5341873e092a99fc053049d4cf636f82b8a6771a5435b533980aa0cb4999533780b600aa99ac5811f454cce34c824ca65f1c1c333532b816a414298dc38f03912c8629c8b20a613236c94ec5b3253939262ff923c869b02c41868e4906994c0e0ad81c0a5071a9c87b4597807208a21d2c5d90f2d0e8e1d28597074545ee2ea85d90149063e0c792baa2f300ec23790bf0189442e03380610a4943d637582f9223940de05790369cbb1b943538e5ca19b00e46b150458972435281bc6df061e0d44724ce49057140ce1a890f5018d405e1898351219a0932809c8a91015401610181c09fdf122c29a850c9fd716b43ea87d70d4e0ed41304fe99fd2309429a8c369fd314c429d8c269f831b943884fa78a4614ac09085629f4b172c30987510b053e8e25e8683008e12127c3c67f0d0e1e3a0a2c145016600aa7b7c61903913db67098f2505e63f727a5c3070589353e3968d4e9e93011c34184bd09053c16375868b05f61c526ecc12b09f907ee3ce8d6f0c3607ec1018458923705742c241fb83f61e7448d917b22761ddc2d4859f23622d2c7a487d91a96118400b84650cba0094327801f0e2a4cd480182791bb20d7404f872901e613342b185249bb3197401282cb05fd07ee3ce891b22f644ec32787d90e1e07ec5a58f4a83f71c3c3ce891b22f644ec3e380170c9e07ec2d6859f229a110c6ec82410716445c1c783fb08b2115c14c819d0c3a26244be8fa512dd3766387891b22f644ec01481fb0ee645347828dd916960e1a782c91b12ca45ea48dc1fb044a087c111891b1e093cc63098617090d246e789913b0eee46c41ac931f12353c4e111821f05fd3c166ec896292d30bfc574491b83f6088c11283fb043e08844ac8f6d1e263cbc7988f05063a246c4b44f6d9ede0884112826b05023db27b7c223044a0fec1108f6f1fd63fbc7d383e3063a25a2781c5a90b3e3c0a7c2c6890d1a11ca781c4cd098e04ac2af4d5f893e30926aecd5f04fa09c41448d5c9abf357c141826b1ad1357e7818d5e9c3f3cb41778e1e9ebf3d7c7a08e3505ca3f6a7afcf5f1c320b8c6f24f5f85de0ba47944f5d8c2e1c243e44f5b95d245e45b74f378086029278dc5250e5137666ec8f1b1f460bbc6fd4f1b85ae0b647104dd99e263cbc16e8dd89cab16a42cf854d098d388e7118f3f05b238ca711c2dd05ae378a4c0cfb71c0a0bbc78d497f872e051e0a3838692eb25d44bf8dff05b637724bfc2e1263525d671b8f4305b23eea4aec95d05ba0bbc78f495d9c120b5c6f3491b9e620f8c78943a19fd2388c17a8ff287370b8481341fb87361e743ec8f350dca07ec1118b4b059200948bd41fb86da0fec0fd898924ee0db41fd879d0fb244ec79a86e503f61d6c4c3914283f71e743ec8f350dca07ec1cd913b229a0f7c48d88fb1e964c241d0491b8c9e19448bd43a19f0e3d6c1f08f5883f71e746b7839b22761ddc2d2879d0fb246c437281fb230e1b3413c88fb0e2a185c22c845706be1ca426a905b1e9a17ea0fdc79d0fb21b940fd83a107360db489d87770ee646c48a6891b1e6e395438a83fb12ba0fa41f0932b1f561e144bf8981208925764ba89772089246e89d839b0f3a1f64372840f03f60e841b6914d1caa0fec48d932b1769246e1d08bb507d20f8478b826b15f518de13582711e4907ee22b86371e6a07ec3ce87d90dca0e6c1b6913b0eee16948d8914d1caa246c98b88fb0e2a3d7430b835f08b21ca426a85fb12ba1b3482d8f4d83b2257a4aec36d07f64cac802839d1769246e8c3868b1e9907ee3ce87d90dca0e6c1b687af0886115c72a81fb230e1a2c344891b1f8107ee89d879d0fb21b9447d836d07f60e6c3bb87730b4a46c422187150c2e1f1c3ae895d265609e4366835f08b21ca430e84d520b607ec2fd895f816603ca4aec95d12be41127aed31f04823d367e08f4d05ae405a7a5c2230de24cbc1644f358f3a35ba31bc79d0c6e35ba784cf091e6a3f0c16e8e3c9e6b0b7c17a8e009e1340647d982e11c5d18de22b839b22761e743ec86e50c6e3c241af840f15d209d41358f349e93082c44246378f3a1f641b6839b08ae1b9472a863722763c241af840f1e763c6416e8dde9e1344ec3bb879d0fb2115c372872906da0e6c2cf836508b23cdc38a8617264a080c89d879d0fb21b941cd836d08b239541fd8d4b1e113cde11d875b07253c263bb86e50e520db43b985a90b4a167c3ce92770c36161c3ad871511f613542fd81bd035e0e44079821f0a4a))) (q (ReplayFast.packedGroup 6 0x1dec8d454c386962ca2a60c68908fd52fe30d9304a97b1e74a5dc4410fad294e06a8a52a9731d6c3a5866694a7035c52954b7921a1b32a5ac8511021463e245918ea923173ca4854a3a1aa528c24154b38f52505c20084df8dea137a069c0d30fd5164e06b84d30c0e18840d4841d0f36074c2c888370b2622aaa58d01d09da38caa57c5330a1952b62d287d4a957183c10492fca953192439454a79a3a33dc1758d2ea94b173c247854b0991528e3448300a94305340e4549f903e0462a4ec81f022d2fee2348bfaa93708240e05499a4ba1f522c8c6210b21525e3bc87d48b23134c06b853323fa073c2c89495915620daa49c54f25d552462a5862ca12f425c0d0548f8136523633f86cca917134c042548991ae014c399548797420cfc59453e7872e1a1c9f354858eee1f72a41c5f7039152062a69058a8ff4144a2981af0bf551f61ad82fea8f7026c2675479917e2322a3bc261092a1a9c29554758c9e195c36754498c925122a39c6510cb21b32a38c64f0cae1b32a37d2b30d991cae150872b055551b632886590d9d51ae02b80f2a8d30d7ca30546786b2116a77bc04d1ded519637582ca9b17402c8f08d8aa8c73e1423f54618416116aa2fc90d263d5176343926ca8b7130c36a545981360aa2a2bc233072d25fe4bf8392a8ab096412d80650e61514e05d82caa59f193496754518dd60b22a27c59f0b420efaa0fc433283e18c2a26c233254d512e0d887a9080151263298710a88f167c2d083bc8927124c04684cca88b015c04f54438c96196c3b043af8b6e171454143ad875e0eb42d754418ef21f6aa1fc7a7059150f626991fe9133188444c543b8e6e48b25b5c6af16d549160739244857f0afc20054398a6647faa1bc8010ad150d624b852aa86718542fd54318866415aa17c42926ed50b621b8456a4474ea411992230141052e0d6814aa85710cc22c54298bea1f52a13c06b0fed49fe0b5927ea84b14c4609542388ce1abc59e542192f625f40155225899a4894265541f8b3e4802a0ec20302b60662a0dc29311cb016c051411b91ca14fc08d54198a4e14ac2478562a5931a1c7e092c90e2144462b4842b2221505e3d49097080150564ef8077162d42de2048a688b13162485b54138ac6148a2c4c5c90b11494e92e9252a823056c802540f843e0e42a06c53b142d4afe2e692bea81703540e95409a0c6487aa03c2af07d9501611d8396a8071be439b87caa8033f0c24053ff801e00440794b618b9e152c5b053fd868a0d2457451fd89a6035c0e791fd0a191f1620e816b26ee230c3e253e18c1e171c9f053fb8b8e161a7f8cf2b059e3e727e1c16303813ea60d781c687d308cc15043e387c63f0c7f883e520310f8e1f18fbb07c23ea21f1c3e907c63fb29fcc4630ada16ba9f2c2790cfe4db29d6c68f0f854d2e1128221077d4b1e26784c90d06121a042c5670c0622aa041c0830002021244cc1a911311cbe1cb83910e5e0e1a95fc15d21894aa62a691e882fb180c954414382fa050c01552bd84424d2a5acc5c516b1231e2da88c6a31f16d48c752818b8a4f92936c6eb275925460218950a45b17f491642cf859e4afa629d2b518a5478e96392bc8ad305bc940443b887649b2246c5c523c505062b4814088bf117c246508f8c1e423a2c0c68d0b014fde34d8278a64b182c992532782e64c9a7f5c0651fd5063e02c818ea7eb02d416153f38c324792116c5d122e9085e10b822c92130be448453f185f22412917c5b30bfa48ba9cdc60f27d1486e2e3939a9677081459d41ff83fe486a8edc60d23b51b5e0f986d6a7df0e0447f52f78a52149c24b92f6a7db084483853eb8ad61854377c5fb016e1bba9f4c2092105248e2698922a7cf0e5c1c8872f0ec14f963b283cd0f114f8e230861527c305942c253d78ada118c2ec876d0b5d4f0e7fe8e2509da3fda780c2070c36071c2fc93e1209e059498993d727a61184232865d0c9e4f0c3e487151e0213f29f0c65d0c9e4f0c96987150f914f7e04d8558a7bb14ac2ac53db8ea611ca9ecc1871dc14f5e10393d58c364bf29e9c20726054f4630c81c6a79f081c1af845aa79b081c9e153cba78e26fa9e2c71327894f2630d9113038d4f1e4cc86fb12c94f1630c8d80a4d706c4219926a9237185448d46098b8e18242c153c386ba116a787c76d0749360623084650a0535c614c82409abb17e43e448f39aba36044798f0f04f635c2711c46108c6175c26649819c4626029e0c22712ea0bc44ae53bf87ea17ea9d8c77927614eae30d84650ada4eaa9decfd71d1e0c347da491b8b9a246a9ddc79d08ca15b49dcc61b252306ac2fd51098f3a11942b681a322113da623084630132175c2644f298a5e4a426c0cd5d1b023ca41348f68a0730a6c81c53b7886e11629dac6150b094ece2ec856d08c61dc49d8c1770b5d4a8e95181d0a75f186c9d553ad85f21c529d5c7a3036217ea9d4c23306b20aaa9d3c75322314e963a993a38bb245d29d0cae1086e0e1a97fc3d325fd4e7e119839289bb039c26e8524a73b3f0438886e70fa94e6e30485848b03160424252358d8248d29ccc69b0dda199a9cbc5d10eda4a1a59dc60f228d27a64f28b3b01aa27a24f2c0df01ae27929cac4f521a92c2e5888b0b0e722c4a9c9c4bd09f925c64b889730ccd4e46350828d0d0a0904007825ca71f) (q (ReplayFast.packedGroup 6 0x267e387899f019e03545b3d05b1729267e5b38bb5170a2fb44cf856896cf241422f899f16ce29e24cfc83b10ce20dc35e9507133d2fe6006914d1696080c2de8ca501aa2fe46db8bb517e239242b44db783f6105c8a685bd08be200446d8627253a17fc8978c38994b07ec20b8b4b14ae2e140b581a9254644bc5ce4bf9801a07ec20b914d1696080c5fc845f03aa05ac5344bf9801a07ec5a5879d0c361f24387890508aa105c8a6824704061f9441c883b100220bc410886711b64a744cf8ca517f22ed49688bec994b44bc5414bf996ce01dc2468119169e0cf45bc4b6797862e545ad83cd067a0abc7c9499f89aa1514a8c924f17f22e7430e871d2a2d091e101800d0f1216f45a5914d24ee07ec39b841708aa091c4e489f7144228044fe816b26ee0f3406f81a90eca20e488f88a1119a220403589df16ce4a02123c1cd0f1200340fd80f908aa45345a582030b7a091c29c8bf714fe2f2c5cc81a9079a035488f81131cf1091e0e68789001a07ec07c84550f3a186c3e4914d1696080c2de82470e1e009c53f8bcb17322d8c1e6950a804f2d2c3ce861b0f921c3c4828703039a03e493b868701ae0ac42d280270bf6119427891431cea3a446db82dd12c5009e3ce861b0f921c0c93b8687004e23ec98b81fb082e45340d181af284205bc951912f1342267c8a14247839a03e4311855f048e2fdc53f8c37173217fc48b42478f3a16f406b82b1194a3a1c3b987771fde091c0d181a9221247ec4c390429fdf2f1c1e68a7a9d8720ec40088bf11b64c3c2864a51a86e236a3fdc4292a2d1d8e2fc85f529f207222eec1d30666219c41d445f835248a49bb81d301aa2942158c7d50fae1c7420b950f03a6177c2f186272462143a123c5390bfe189c46d8801117248aa006c7890fca1f7c6108a2d04062a3c0b5800d180a279c21984d10ec64a945ed836d079a44445d4400d8fbe1f946108203151e1e2451685bd08be200446d800d188201b62ff8ec2801b1f7c3f28c2104062a3c3c48a2d03521774627845f107220bc0b585bd001a01b41238c3518b201dc158445fa6ee10a45d442b1937e26ec5ac848d03122cc45ed814d0ef210dc3ed8ae724d21d7c93842478bfa245c5d4406d89aa06a42a2951918b254345d4400d8fbe1e2451687e51842080c54781a90bba313c26a816b137e26e44dd89bd039a14b42a08c3520b6493ca8c80cf0e3a1c9c62c81cf175220e44178b59166200345ed8779086e2934573847727e603ca006c16b0352073c41d88671072220441784290ace15042de86210eca0f3424687fb21d20ea403680710226053c123833308be0ac400645dd82d61f7c2de853901ae073c41d8801117e236c94e862718b217742ff8fef1882545461a551f8cce41ac89a53078a72035c983950f11b6073ca8ec5df0c4d4c1e06b8801117207549839226aa371de421b87daa457134c06b922aaa33186423a84fcaa2f0cf41578332aa2b0594308551381ae54460e7950f9076200445f88db2621543621492a289f711dc27d550b81aa0cf473c527b81aa49ea3c4c7e50fbe081c3c48c20aa0b1854a11c16526091e26a82820704021f943c48a73181e1e74a119117182d508e3f28bbd079a05ac2fe942321f252fc39b9509829a238aa11c5fd0fca1e745de85bd2a022f9441b81a9084e1af4951852d2a1129be22087d88f1344bc3ce85ff2a0a081c10087e5182e29cc5de816b079a446439b88e3029a52fc3f28bbd0eca29cc1e6816b182e16f4a808be5106e20e40d484270d7a23344178a6f254652cc3c4818d181614b4a115505840e1f943ef95051841541e30c9506aa0b1e7488b8201040e54143bc879d0fae105c26887e50b7a305c5398be5171a303c2fe9377122e20dc29686bd2a13186c88c87372a0f15e42be8467029a520ea4184fcaa0b081c3f287df184213443bc820704021f943ce87d522321d2c3ad950514e529be2ff85bd0a76189c46d88dd10021af4a628a6f26ee2f8aa82c5ff1322263c5f28b8d24ba509448b4da59b4a3d441348f88aa074acc3675501977a48a45f254ff8a6a304aa39d47320bd53f63448486a9f706c49c65049a73653ea3e1c90d291a41243e154fb8aaa4f442fb9240a9f3140c2c0c04b0b0153de2ce852496cf1abc5b383a891a7234c42b52438a92490a41ac83526ed53d603d87c4a9e705bc21081d4a9e3186c90f870f249153be442859f227553b61379344a8133f0ca0443fb844a088c1fd4f859f0a121aa75c165209d4bae97581b8a2b305bc2159158a2e71a243438582914305bc21588a1048a45caa74c8c1107e073aa73c6890e255396119835b060d538e3298712a9c32fb429a8bf6a9bf06c49e854dda28616ba8d7c6190bee46bc83154db8bee071aa6cc65f0e25447e0b5904b039d29960b5816f14c92fee019822e97df2fbc5fd8bf4914b2294307911f0aaa4f442e381390bee023c920d24109f9024e049815f03311c6e2aa871aa9af0db41f554d598f20462a69c34302314ff626a85490a010d161a293fd13bd53461b3823306d1533e03080f2a8f311a4a3c850b8a5e142aa66c3d31b514a4e1a192928c5f174c3175257a4ae226aa65ca7914fe14dc4e454c99172489a8e5c5312395531e2108bb4a8f351e4a5954c588d252caa57c4d3295d52ce2db86030af146a6a5985fa8ef7) (ReplayFast.packedGroup 6 0x9c62d879d0c46073407f82150c3207ec7ae87c90e0613544af87d50e4e1f1c006874b136626dc333495f8b3e16b42d285a911f61f4c3e7895f0a55009e0068c4d0a72061462d8623039a03fc10a85bf004d37862d992b0988f081ca6f417d8b6a05f25e6c6f528a525861d583ef12c237841654b4d8c364822591c537260105ee2da817a949b1de45264ae58b722b920e7c0ff09f618643118989130e199c5a6867f0d064b42069cc5b0eda073431180ff042a16fc0b580d31072200441788db039e17546238ec3086e1e5c3658b230c0246e4590950d23e52c8e591950d17993b0e2ea876d0fb61f5c3d390ed0e51311e2ea880111b61db406b85390562189c30087970d8a1afc282c9bb137e43620e7c0d31002236c62d85bf039e2dd4313929d0c02213462341cf9002236c29c8ec30c4e180461a40d398b61db40b584fb01a606a43c4922926ee073c20b80d70fb61f5c3d3850496eb1504613450596ea1ca434d86a70a0a1e5aa64d4e709f9034e0698bf702d6035c0e781d50bbe105c8dc87db11b61c74a644c5b8b7e05ac0e680ff0c320034a9881a92a66545426a911120b6091c2a28c5b019e1c740e7950b106e20ec44486bd10ce318c4d98c57174e1e6c21487fb16de1404a83870d0e6e1edc92e94d711fd5456a999531001a54e4a8a85391899545640088db2372545462d553982d654e2a99d531001a54cca9d880111b646e43008c62aa771e245d35539835242a40e755338a8230caa98c4fb001a300aa74c4950a554e962e587450ed61e4a761c54101ae3b0a9c6d1a722311bde26b86f681a714e45fb40d181a2034a860c54117d915ee2ce90c089f700342bd820109f64e349d28a2aa71b06c427d87a3271a15ec30c800d27563d743e4870322861f5438e89eb194a4e9462653098a7254b498444fb8af60804a998a2d2a6600342bd82032a621db42ec861903621ea45a394e909aa45542b5856f2a6e31642688bdb13762ea42fe925d0ad23e1c40088db12164a7461a852d09f553a6a99800d0af6080ca98876d0f5254dc38e89eb189d143e06b94e90a1d54de3d49238aa671f8ca99857b0402080c50655338fc654caa9ac4230686035419a55338c0200342bd82032a621db42ec861903621ea45a384d124722ef45c6898f0e3a15a44f588011826236c26a87250e4e242ca8f8c0b1f0e151427d553198c61f8c60f49eb8fae105c06b85390562163c2c591ff0bc627aaa97c29506d13b0e2458ec2aa5b14e48e4552b83623dbaa90c0df056153fe1768ddca8471dbc3cb5153a46a0aaa876c6bf0f2d15ee0e686230af6110c10a8619001a4c14a11814d21da1f8ca7f952122a62a3c5a98a8ca2a710840b585bf078a062c8a9882b0e6e200487c81d5189e037c5d4552189a22f645a98bdaa9ff31645a98c56a1db18649828163284643b41239242a81f2f2c06f8b78a463037ca07457b801a54ac10386190af645a460f457b8c324c140a6942309a21ea460f876d2472480420b90ed14e630843008c170af62e32876c619260a058c0d887a9271a508c5a390b509aa1c94921872708ee547a2bdc5bf02d61db460980df05620754a7f88371072302c35e882f0af64ac40c5818908ce1cdca90806b21d91436918850caa5706c430c8623039a08543d4843313ce50c420085a50eee1bc42fd84d50e5154a624a852494a3294494e543589aa50d2a93d4ff1815549691a835b0555548e2a48134aa432ef41e48b0e98b718042fe8c5aaa1b01d4a86510f8ee20e4c3c887930d0a16842ea83bf221e44caa8cc6192a2f52840c4550d87920632a85c01f004a118c0798524a39322e440080d703aa074c2ca91c8aa0305ac0ea4331855a1c7419854f9829a52faa1bc1630391508634582330e29500ea59940309dd503e21181d4a81710a45d6531789b202f2987c70f06094c1e384925c968f15b45a352ff83260aa259acb35072149ee93d8c0aa5a3140c27f84d50ac149ee2a08a0ca4d30894a07522b8e1e1f2a913c16b25fd47ee1a48b4ea3e714e45e551af813a4192888c4d50a8a5462884c14d24590eee30c83baa1d3416c3664fef8c3205348f9857a91df228c4774e8781ae39220a5c1570295392691385950a212ebe5be8569175d36de30c870d060e1a442814bf9a35e07225b3c1a9039e1e240678b668f1306a493d424789aa1514927400d8b7a1f943c4800d0c36091c506879d17f206c487c84d10f921a1c5de8db7181e17fc29f862711b620042b48b8c9b6f13445de816f0f3a263c4c8870322861f5438e93071826329626a87272a3d2fe600687e5048e1e743c48a0d0b7a2f940d48bf9181e17fc29f862711b62004a8087790fae105ca058b8c97f31e243f28247141a00346528c130a722fe2652cbe5141a06a43ce898f1322186c3e48f5d16d61c0c5ab91430faa1f5c38e8417171a035447382af0bb92fe63ce898f1322186c2de80d705621dcc3bb90470f912dae26a861b0e1e1f2423985010a8a1d8a4cfc0770231091e101800d0f122d2c8a6927703f61cdc20b8455048e27244fb8a0113fa05ac9bb81a90eca0f3441c88a1119a20bc44089df250212345b583a8848f00340fd8455082e49dc39b879d0c361f248a68b4b048e080c3c487e50b7a2fe4296853f0c4a15044cf9315172e2fc47f780d50352447c08781131c21))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfaa2fc79d28bd55e62fc81c6aaef1e0481655759ac235dc16c8d36857f00ac0dc82beaae710dc3bc85af2ae317c43eb556f8a7a11a40bd53a3874a1a049d1556d8a4203e2ab5c5d924c955a633386cf20d61d1c1c0924aa6f707849bd55678cee0bcc8664825862a1c8a2ccc48b0b8a166441287850c7a44e2ab2c79d0c3606ac0fb88850b36167c2d087d50dde41d21dec1f30dae50220f4c7710779050e0db81e903d6058c0a181c7016a4be2ab1c43103ea1162966c48b2599501e3cd8409280d55861199235054547768ee8666aabb183caae555f8c1e1744aaec1f70c61556e0fb8884aab315bc2d755578ade49720cdc17302b6066aaaac7c70f221e4c34e9184aaa705b41e6818a9abb186c6ae55518e1e4f6aaa7c79d0c36553c38187c8a5231e7430d91230fb216943bc92910881553e3ce8f5d2286448aaa6c7570cfe1e42aa5c76d0fb5552635090f6a71315b42b785ef0be24e22aa3c6830909551627384a108dd18d62e98634aa87194c36855418fc62db25c8c1770bae1dea5c7c6dd05752e2e5c88b8f17461f845c54b8f8fc61f7c5c74b9197562e943f28b90a6a34d44117553f803200440514dd59dae099476049758032004404f495d92ea257417a82df1ba902c6058881901c22074430553d8ce208ba943c39d250d54ee133822eaa73093400382b8a5570f14955553381be54c60b781d4a273170c89c4091827204dc0e381c1012202240a250498bfe14fc8dc471b8e364122a96c43903f554760f9907483df06ac0f7549d81ae117ca4e51478422451aa8cc2012605054e09d8152aa2f54549128562aa2b17542e88562aa1f136c29554ff93ee0d2c5c654e7a8ae2ca2a6bd44904f1515e59794538fbe2cc29d2c0b505954ca63ef8bd2822f4ca408b530185560a8c02d8260a56310f40db920120ae16b49c781eea50f4394380933f0c820dd2809d01308dd49ee68587811a55075e0d4816f084e075a904c20920e14726028802f020201fa451c66f11ae11bc451884ea35304346ac4c2b80ae028400880f685cf0b9c61551578f5246a2888c1f5222117362e69156a22306ac30a81650389430613693408117080c04593d306ca116a7f7c4370ef2172c9434f6d848a0cd2761c60f0c59125e2918527092e03ca743c6a706ba0d7c8b6801904b939262ec87929bcf09f48664dd7815a031a62dc05506260932622c05b051e02920f5c1ab03d50b9e1738c4505c60b9471b4c4585ce386c1778f6c85cf0bc417982e71c2530ae6158c451bae0bd47b64c4585d653fa615cf2b1bce0ba47a14be98de60b125e8c61b173f1e8c3e44b7f835607cc90f4b75a34e1f224cfc541133d2d9e29f923d0ad12cd63b283cb22b12c9e268877905961bcc3ea41cf8a7254b40e788db0a0927ae3d487d492e3128c237495f87de414237ad27b1835024e37a82c68117003489f815b0126066404590628ec72cd41ca418183020ef2312c1a9083a074a2c7c6c50d7e4362282c1d503a6163ca8e445f9172200474341cf9076543c45f858b0a21034e06b88011172472420b87db0e3a3922013c0ff09f6188c0e68619030a05ac10a80270eda034c3ce914d23621f1c91c87c9082e1d4438e86e513d6073c26a87270a0a117c29685412a16264c3a7450589aa416c2a2950b0e9e11ee00e802301e5117e0c28623039a03fc10a802701a61e7491c84fb0c321f1c3a887c90e3a110c387861d08be20ec400882110ce236c94e8b9d01aa0cf43fd811900ee2fa222fc185004e188c0e680ff042a034c8a691b1082e16fc8c6845f0bbe316c31341cf8e521a6c3cb85d516ea073c40088db253a31120e7c1d508be03545bf40d3830a188c0e680ff042a009c3b6816b0b7e034c26a81cf20b6091c2a291110baa033c393950b08f61f5c20b843703aa1e5c3c988371072200436587370d7a20bc46d85050c4a541c5e7950d164914162df91b9253a1804593950d17a111ee2f880a901e6008c9f9847721b1073e0e680ff0c46061410a802701a61db426a844302d616fc27d81cf0a5a1504860950b186a2e544c98b670c0220dc41c883b0d7a20bc433847b086e2f0ca868b17109a30ac7f785050faa44dc3d287a70b3a48d43cb450581aa1c7439287270ff635e4a2b861c88f703540e6876d09aa03fca8584430c321f5c3ed87a50e3a49743fd847b0ec618720e7c1cd01fe188c0c28215004e034c3b684d502d618640e781a912be105c21b93772546200446d91b90c0225c43ea85f10bf231642e5847b0f2e141434f852b0b961e5c9598f6f00be4aea4b8c1cf12be105c9bb880111b646e4300883b10ce05ac0d492a30c46073407f8185042a115401380d309aa110c30c871d0e4a1c9c5cf864d08f636dc4b8861d175f03543fd4b9f98b226fc4dd93a524b9257e0c2802701a61db430c87d70fb61c9c4af91b9253a1804282847b18b125c64b8847b173d257e01381cf0b7e236c46f8801105e50bc4af47638c321c3428187630d061e4223dc75508f5257e3b687d70bf205ac4af8b94839f073407f8623030a08540b585bf09f618640e78417086e3b0c31388db11be2004417918d175e068c03b95169d8718046024c5b82d616fc27d88db11be2004417918d175e068c4afc0772a31073e0c2802701a61db43eb87db0f4a1e9c39381ce88f7172c23d4027830a) (q (ReplayFast.packedGroup 6 0x12f495f80a6a2670a54899543ba87637346e382df1ba543ae33d84a305062dec423884b21d6234439d86410d71531e59d8562a98b1a5c86b4d71808a35c292dc04724b5210e421953c942713a40878a129d63531475882ef1d9d531616e82d91d69518e1c781c09da33b4416e8eeaa87750ec76982dd1dd950ee17a82e11d9d3b96a1d8ee50f0a3bf2a1dc7810efe3b8aa07c2d31d9d4a5e6e682d11b8d48f61668716a3f723bc35d51f98cb61c628f9c6b521b723b44678720a0bb173c2a5905d249d413e2ea91f89deb17543b892648f331dc42ec91810f321e4a662c76d22ea1e7491d87430f2e1f243729234878f10741e3883d245131e62f8923897b733b4675839d19892f6667787bd19ed2f0e3cf91f495f7185c3878b9e955f1db49004a618d96566a4fec5d522e9267e3b6912492fb1db490146358c2617ea107c20f0c6917363ac85cc92f71e2429f923c8ff70bb46cc4189933e1db45ec8189177a1fec59d8c788ff7267c2cf87fb17b625ec557955b178525ee0c48bbd14c22bec4fe899f0eda2f641e987730eee1fec5ed879d0b4a186c4bd897d22321f24a5c904317a62d3c8fd8bb5298e101442cc45310b2369a5e9c61b0362436c5e84afb933e167c3fd8bdb15f62f4c104888498f31f945e94c7780ee44e42288118833707c40cd4bcf8ea611cc88c954d252e1e425e3c14d21b9267e4cf8bc397a62bee57d8bd90ff6467c5ed4afb8312567a4cfc99f167629824cfc7fb17b6267c57d8aaf16f3186c81d4afb933e1fec5ed8189039a53bc9ea8440933f1fec5ed899f0ea62f643a5875b03122ef44bd897d03ee2abc0b5879d2276105c3ea925d0882503c0ea8839105e53e4913499f8ff636845ed47fb8ff62f1c4fe8bcf15f606245de897b12fa267c53087e30fc22f4c5ec81f723da1db49cb85d1155e14b420b8b790f2e05ac06a86cb03aa2f0c41d80771042534a4cfc7fb03122ef4102899e979f2f3c5e389fc979f2f3c5da8189177a1f8c3f087fb17a62f640fb820523da1db45578a610a5a48045bc816b00ea105c06a81d518f2534a5e7c7fb03122ef45e781f7133d2f3e0c48bbd07be25ec4be87e30fc22f4c5ec8441272d2f2e0b583cf20952f1e3fd8189177a08244cfc7e317a51fee0c48bbd0fc61f845e98c7717b106264cf8bdb2b4a2abca088a610ff62f4c0c489fd040e1f7c5ec8ae1279a11645da8b4f082e06a49bb8b791497464ca03499f831227f410394eb0c365694557941114c21fec5e9818913fa081c4bd897d179e17f44cf8bc314962f1ca048fc324ee2d2c3ce87c900361a1c3a58bb516f2245c2968531179603ac92e92f69497186c0c489fd040e25ec4be8c4727a2154c5da85f7035e0244a7884fd06be2d3c85c8b7905860abc7588ecf05de371a4cfcbcf0c361fec5e9818913fa081c24e899f178e4f440e085f71f86053492092770a5a50ea4cfc7fb17a606244fe820708d214ec827922e8ff706244fe82071a76183c8418bd917861fec5ed92d324122f1ca318bcf28d211a457d86d50d623bd23fdc18913fa081c3079083178634ec5ec95a5155e507cad38bb5179e4b4c84785670c0a1ce45e38bcb298a134c44c88c48313504453095a5155e05ac5258b7901aa105c2198bb526ee20ec410818917a6200446d9049178e009c4cf8bc3035225ec4be87fb17b221345e792a323e652662ea876d22ea1e5c3ab87470b1e52623fdc18917a65694557941114c2292c20b8433176a4ddc40088db20922f1c013883b10ce20e44178b7901aa05ac4bd897d0fbe2d645ed8afb2a9e519c38e87fb169d267e4cf833708b50626a088a612b4a2abc525841708662ed49bb8839105e05ac69d860f04162f6490b85c5178601dc0c49329829a0702525ca4b03f62f6a525d511179e18145258bd9265256a6105845894975694557941114c234ec5708bd308b22ed40138b7914962f1aa88c61512f625f4ad3932917b2172c3b6954b2a221f5c39385f911e243642c186830f1d569e1059070aa2356945578bcb01ae5044530816b1a762b84aa58bd3176a1c742df91f303525442ad2c1f52b4710e422c55a18baa4652acfc7e5177956762fb85ed0aa611e427e559b8baa133aaccc61929b6140a5bac61b16e9540e3429502aa73089411083b892e319bc4b841b7836e1ea421e8400a113002c003839d06ea190412748f78d321b7c19095388c7f439486990890c7e23daacbcfb91efe0c7c7495595ab2a3c3413b8da4ab2b089c1418da4a0eb07c483a50d7a1ae093269cc0351a71521612d93672909564e33f87108bc314ec94e4513907622fc41c86210916037c2f08512ab230d047b6558f983e1f7c610558da15a1bac42d82c8ab172e9c1a18a2aa17f26fc6a9c7e1136d2a7e1a48930868b0d145ab8b0f068e283254ecdc90202354a20dc65b070d1066a6384191552106c54e44198832107c54f40cba17e032aa71c4a322f105d60ba8ae2a98f1074a634bfb8c92538a5bdc67b17f52dce5bd8aa1084e2dcaac4c17702e6110284bc1b107ee425aac3c7531b41561603b87c4a09f0534827558389a22fa498c87d4ab031a7495984b1090a172c36a46458da21b3c3b88644859f560496082cf1f2956067928f4305aa3c5a825c0750b72412c9bb557f9dca1edc76d55778f0a55daabec27f04e63c1aabdcf7d04ce) (ReplayFast.packedGroup 6 0x15b42ec93b10eda110c1ef8461297a246c4d14c77810a24ea49ec7e3010a4eec49e817327ad021663b87e3010a4eec4df4c77810a557c4d5459388c226847d289be810b25246aa87e3133a26ac6d3883b104220e4417883703521e6c30f85d123da419c2968c7709a602142c94c77926231dc4cc90551329164e2c9884d1445362e29895109aab467c4df4c7782d6035c63b4d5180ee2652698c60f03622d1a5e1c4d1240656f25b7c4372b512da607b907482ff1dc40bf93f896cb17c42d746278dd6447208bc1170c4d2d8e006845896bf39dc3c28e6e88bf05ac22f4b5b8c1a18b25aad0df21092cfe22b845b023a2c8e0f0946a95371c5c37287130c921a24537d0b50e51293e024824094933b446e84a33820634c24f7cd511aaa0f946ac421984321a6447549ed8a6a2e624f4cd6104de3c1a4f2c2a1253e0aaa4e5c61722a91f0e3ce87c292cb1d2c5e1491f886e1de46c687d68b8307cc9e844ab8c1e507a254c4690951067e076951c81a701dc2e0816b09561e140cf408b8b8644aa002c0d3000a022caa78b56833f035c29b848b02d6247c89c408b81a6022c5b740978b3e2ce2045c08b167e025c0ccc5cf1671025e04581ff1536025c4f680d512ca2d6c2e08199149e01dc988860f0416507c5aa419996b6022c4b28211228e4fb43058b6916be11a44e5409781a6022c10992d325aa41c45af8b5b16d211a44f28a4f0ba6451c2f581990daa24341af8097033e3fac84e41998116084c96992d520e206648a385eb0ba62594069900b1eb60d7c04b819f1fd60aa20ccd5ad23c206624f2c0d30116084c96a8b5b20e22da49698b5f08d225944f28ae90daa3d6c03d8d8a93cb51a404549cb9dbe495423f86831dc92596045820b01a62dbc4b293b70311259604583cd1676293a41fc59f0fa9207e30591468c4b14dc255420f8a9e083a287c6e52952247222fc5c300ee12aa002c08b0a1e2d5c59f81ff16961e7430687af01a62ce4105927728c2167c31987c9066e4fc4891852d0dca1a1c38e891d0aaa151c07c83650e520704131890d0d4e0e341c782a700d6001422f9597082a224485889cb1b72165c72f445f8f0a2a6c4f7845f16c9001607c8625153627a47378e7f1d06001472c46259eea3a2418f8fac8a1f1e74045860d0a1e419c104859f25a64504891450f8116143c288c1f716f1143e0698b6f01162cec28785110b82293c4f68a9b07a601dc0b587c5031a2d5441584d1100206242b48b3e8a23022c306808b16b652445b1450f8116144454d89e516b641544f68b5f09a6022c59d8a4f02d6110c3ce853323fe16943bc8b4d16aa06a4287871d14dd144628889ed01ae2a6a288c9ed0b8214440c48a9b0eca207ca7945118a6e122c0458b3b0f3a1344a4b8b3f0e3a1444460883f1046534c03b8a330c4a29224b1c221043e0a8a40fc16f1645034e762808b0ba2557454d8b5701a6022c2e8932516be47b42a59067167608b43b687970d5e1cdc4f68a4f16b601dca4f875916d1034e4b1808b1676174483391ed0a5a1db44b289ed149e2d8c0b580d701a6207c4158c7716b641546c6943d16bd3db60f080f89d8b34ec0454eaf9d8a0a047574b718b5a40fc04e835320c92d9e103845a969f40e41c941fd8f3e4404967408b83fa2d9c5ab81fb082e2d2ca96914d169e15cc5b6818915362d548cf8b6f0116293c30e83cd26524372045cb6d03fa2d9c8cf8b6f16ae54b454d896512c6022a5b3cb6d03fa1f948cf8b6e83fb07f45b84b4f83fa2dc493b875d16d122f62ff8b66894f129c45e4971806a25c2106c35f28b1067e106819e83fb566caa0876d16da1f8c5ab95b9169e3db454d92d708721e9c3d2954b0d36258c4b290d9246a1a041b2917503fa43c27b6cb570eda1e5c2e5861d21e22a6a5a7cb6d2a822d3c3f18b57086e54e44b28fef0c3a11625a7d5b916da1f8c5ab8ae10c021db4aa095bb1eda21148ba861d0baa293c59f8b55169e2d6c48b957f0a820f244f6835f15d156ee59f842b169d3db65b687e316ae2b84aa08a4f1eda4ddc5aa4f6daa822db452787370c0220ec4338f6d0eb256ea7b6d5b9066e1db42ea8b3f12c625945a787971b1a5264365923916c62ba438e80df1ed956ee40088db237220dc35e85bf16d22d6c2bc85e1121614d42338b5f13da42d45b155b9ab761d64adc55bd803e00a40c193f8ab7355045b687e32b722d5aaddcb6d0fc62d5caa0876d108a56e630e845aab6f10dc1e04d8d8eda17542c787969aeb36346ba83271a8d55063d7954128222d5aadad57d1ad954ce2159532a513154c2804a998eda552c94487d6939727a44e580d9153156ce7b18e7b063e3e5263cd36718f25152ad8c6a50a421ca2ad7c1a91b5156b60258480aa1b05b4a8655ab84b64d9c35487daab3f096c9b387772245566e5b787df16d955be2348da2a93f180cab75257a4ae114a22fc0d708be527aaadc075262306a488f48e18b7e01d41a0853901b2046440f882111722384988554f96e21f845b75541aa822dc22ccc61f0a6e01dc2cc55118bfe189a794c49d29823ca26afc051094601fc96f86ba91df13a46af46b38cde127c23788ef0d6553e637291dea9e32e345d087e50fc62e9c91d8ba88103061c0188080a50f04ec94354ef80a61a5c13b824ea9d71be4a1d510da21a093295fcfa3053e))) (q (ReplayFast.packedGroup 6 0x78422a81230d92166c1b4829f0b4e067410a85a50bce3bcc4f546c99ea21b2422a812306d20a7c0f08215246e0a6c1b3937b0d8e1b2c92692331e9a03ccac48f6f016a02dc2b194bf060a3f0429146c983c211540918f51042a0da414d829f06ce248436490650b5a562402f952b01e602d4a5f939d0609248622a812306d20a6c1c8892108aa048c1b38f5107de3da409184552a56158c0f0821506d20a7c91b937b0a4617a4982492188aa048c1b4829f03c23d4410a923726f6248476a85e90c32504a76ac92103c2048c9ff84551ea245fc9bd8f0d1daa3dbc2b19429092d248622a812306ce1a6c99589209ea31154091836721ce07849ff937b0c1e3c34079805f1ea2167c2e885cf1eb611041df907912be3da634d89209eb7183c9824f5183c2048c9ff860f1e1a03cc02f806308aa4dec2d7917f03623c9e3e785170c593c3600c8023004a4242780d4971de7453c3164edf8bf61e748704ed588aa07842fc81b11da3525c2204ec98d024e7a762c60b0c1a3f02480c6df0642240275ec6df064202bc480d34512020ae21fbc3f7277d3a8614993429d13497491d495d8a8e1184232895c9d0b26444b78343126102c619380b096e710645b948a3806a228a4c2c041130939fe0179356856f0b4415b4e778b8a554a73ac0b5164539be3bc95829cd319d4aa24e678eda4e8a6f3c2e51bcd073e06b81ce8e37182c38d4d31804a34c2487c2fb121d2dee13f8b7a9cbf1b948424e59840e3f0a69cc06b1a7131160228c4498ef119463b44df8176137a049c0bb012539463019402994b1c946524e2386b2488a6dcc6f128fd351e2e294cc9a8b07cc09b4d41a4e2546a38dc2090e35229610488a49a7f06eca0b48b78c0622da698c02324dd31dea85808496d307cc0e04a4b8ede1a841d249a38852292a4cec2e7060e001201ec671007a4bc4114498d8c321854243498b815e032a4c2c67d238a085a063c0c7258a559a063c03909d6041406349839306261479382711ea1261613582651fc5260e7c48f6704fa3c324bbc531144125ce98a8a8692d73be42768ef288f314042b084790a05254e4a98ec9061e3af24a9c31506123b5215bc30f0dbe0f9415b493fa08216b486341d381be108c0e9453584664252042c93f010a25cc4a94085935614d404249678b3e448a042c085131116162c1838f0b0924fe4c2808512ce262c49f496792ce14d44b589b712ce021469d898292d702144c484d112ce02144b5853512ed25ae4c68085131625aa4c6c01f0cae0984012898501fa1084221899d0cc200a406f898b070e11047408e67073a3a124c5c53512cf259c4d5498592ce26dc042898b2abe26124c5c97d136d259e4db896712e702149d5898892cf259c4c887e3137d259e0428ae11311257630584fc8a6b1ea46984085810a14d44db494f842641c24a5c21325a524a6abc87d4924b05ac8254535924a14d44a989aa8a6b24944a7894b039a14d44ce8025003e26ac49d800d229a062407e896f079a037c72549258a6a0214330864f0c1e082c0b9921728e224943b08ee4924b14d4105860f242e252c4a789250f0a07344ce8461002e009400f8f011dbe03d40508e4b1aae035c2518928924b14d4042894b0416183c90b9471039a2674012801f1e0203d472880d701be24924aac9a10e7226fa4a9c7df137d253ea08853483d710e40f5494b929214d487185ad08724c343ed49418c1e485a499c5d72761249e2b0924091c326dc3f289aa8c130f1489c4535932202141ef84650cba195c3949291217d0f562e283d52ab505fe90d838f0c1105ce2e393e282d306a40b591fc810b02144c8817f128203fc0b9801f02d226744ae85390a6a0f7c32e80250cae0b2c499895301b209844a7417f87be14d40b98941129625740b4817f11c21db49fc80ff002e007c050899d0a72197432b895304c2158439487db124e03fc00b801f014235448d249278b961cdc3c682a705520acc22a93d9124d254e986951a929f009400f80f70cba195c2b087291cea39a41908ea091c31db407f8017003e02844ce802512aa03dc32b801f04ba197401282cb0a72198401495b7070e253c06c8d411a8e34fc6a2839d064223844a9494f92e6253c92f896692ab01dc03a895482ff05cc3b6930d02fd05a63b681730baa4fe40b4817f8052007ca8d87db0872060a0b4c76d0baa4fe44a0817312f226744ae894b0e3a24ec0b4817f129216fc29c81a92a2505fe29c817f137e256c92f818892f31754932495d8a6a26aa4a5d30d2475250649889411e024f3432e83df004a0b2c4a582070cba193c38c876d02e614d433080292b46116421b93a1279656f42ea93310ab23f1481383e51fe5252e9868207247217e49e84941810a2642493c9ab245a268248dc00511674f044ae4173a822252c4598535010a2674012801f124e246c4a0817316d1246e4c6853908c206a40b784272546246c4c5494b8bb202142b6846328224ec44bc493d813a1b2c71148b3810a4f4c4c848998a5e22622c8c16b0b2114d60428d3b13210216042893b167614d244cc6070ace11a42da88991166231427787b50af114d64d5893d18ee1f8c1ef853512961764221856d08c61db49d894bc8a6b24f463b87e3083a06a429a89a3254605a49eb4535933a14b429a8539132a3da449849a388c6) (q (ReplayFast.packedGroup 6 0x335c2068cd50b4a169c66183bf19cb09b41ce8af699c30474a224cdd80b600ac04f811d0179278e0ad8b18881b010465d840d0466010465d840d05fa339466d8c871f4a31b42f985f10bde179c81c8ce90f961ef481f8b190712335c2018b0707c233747f989e3195e04bc670850109d62c7a81fc041197640e466c8fa518da16942cd82730516330c67186a10d0a4d9281cc0411976337e2f985e7263510360208cbb0be6179c98d8fa5008232ec2b585a30b3633a458c840d04c60a3414d8cc319b2338c336878319be3bdc85784cf09ea336c6728c8705ea001266fcce30d2e31b402980411976337c25186b911da4394127839d20170e2466b440d808232ec0248ce918da168c2d2859b2172090466f8cd90d0a338c3ca84cd0f060a2c2064fa59632010465d8fa500ae0a6408f8951195d3e9666c804119760a642f885a50bce166c58c838f19d23e946b893750c921a2c671879519b61f2c67287830f7a402c5994fa5808232ec58c838f19d2011410f85f30be217bc2b6856b0ae2179c17e80bd19b61f2c672802b0f7a016c7d28cc319ca321c66c8041197617bc2d285a70bce337c28184ed07120efc66b839d1791402e13a936119853e9677b90af1f1312e42804c5b8d2e316a58cc5f30bce0722451c0070185223e18a94ec844f1a6c11348478946228a020c04119b1089e2b7856d0cfe49ca020c04119aa336c17182270c3b0bfc002404199b6010466182210ade15b430e8ce70d4e3a8463688470dca199c33f86870d12338c6748cdf0f061edc875484799b6089c7c4900a8cf71b94394461d8e3a165e2f894ac8a870144083807e881b128c58c40419f4a099c2b5859710922024020867d0cf619c466f8ce919c63e8c6438c6d0072014c7f9807f00fa12740c38581195901066438597108e221c1338cdb207e33a40208399089a1e041ec4041a072099c7d28597109221048728701108e150c66f804119b6089c2b8856f102a0bbc30e8cd7070e0f7c447840ca07f089c1338fa50b2e21048728701109220542a18cdf008240e466d82ef0c3a40fc66b440d889a103281fc5f30bce0e340e4461d873a40fc6569089018603fc2f9856b0bce071c0ad904105fe3354225861ca083065422a8c9b06d2015414f91bd19c540fe2f985e7294140e62cb854319be01044248809102a3e94133824318da014c7f9807f195e31b42508ce11fe60104113856b19b60bbc81c812f032a288c64d84691bad40e617f937c8a87212c4688849101220547d28267044e15ac64380390a86336c177903918da014c7f9807f093a120427080cca07315ac7d18ce30d2e40e47f7849d0d6d3fbe2f7856b0bce3fba81cc56b0972120427a900b860a00127f9c1011fe5150e7d28267008e012c6368cad00a6061c2a18e7f1fe7043464d8caf032a33527f7d2410901165e1338c870b2e0bbc66d4fe3873a06227d2c5a52ae13e767c48cc105be32ea7c4c2f105ae33922a1c2690066061c9b8953a87fb11bc1fe85428e471a6499c88d30e453dd62848f69a672215440e80e09e030b4471b4d1f9a3e3c046fc82df1c253c0617a82e11f29347e70d8f9d05ba3f72459c38f1165146e2768d1e89b713ac691437d8a8230920cac1e102464dec22a837d229e145c0ca84410f5227ac2d685a509b63d342fd8629042a06fc780851a9e1b08fc1824f01a35e0da228dc6290c32158a26dc1e108aa0654091837d229e11044f585a50b5a167c3d4937b0a2e015c26d8215036217ec0df819c89b7078422a819502460df48a7844113d616949bd862903623c021dbc56b2865065609181e106fa453ca4b845502460da49bd837d0a360784091914f076a136c9088195043e08ec86c43b5803e00940794195a6f60df428d84db1ed2065415383b5076e2d920cacf6909b60784091837d0bd64ffc22a862b042a06541538f0d299d3da61be81e102464ffc22a937b00ae3da40cb81e102464dec22a93ff06fa015c7b485f10a364ec27b4c2150a9602827a8c5b522913c9e05a94ce9de718649204edf8b521f4c29144978fc230ca1bec12303c24ffc22a937b1de608540ad837d0bd617d43e88f0d092d0df663b837d29f606c40ad8edf06ce0da4a95823307220fbc7934edf8faa167c2d685a91dbe17a42914f27872e1c9c39293eb297235e49f3830486fb056c220917f2b123b44393872526564d2c1b3836904660e5c1c8837d0cce1a1c1824ef389b64dec22a812303c2183c1b383690c5a08cc83c87d1212651aca6782a6942712845094edfa7fe0674786946a9dab02d407949219c5224847154ec98c321402606cc0d08d23062490c4e71c4d1b2600d802101e5136e22a812306d20a6c1b3937b03c21b2449084db08823b241828ed50bea525a76ac67f088206f40df815b042a41e476a85f1292d3b569928ede9d9302d459344db92421b240de845502460da414d836726f61ea4764830508060e3476a84d509b643e4ac94ed58f5206f40df8ed49d93078409180b501e6017c031845506ce0b041f787a929f64dec36481bf037a2d1c49083691de617bc7808215032a3b24a6e4f0180be018c83c8f269de71ea476ac5fb0b4a27aa490c6c9037a06fc22a812326f6078428f87d10bf6166c779934c8d9311540918369053e0784364859b0bce169c2f8819d042a248478084409243) (ReplayFast.packedGroup 6 0x3cac16f8f109f7f0b3c96082f11fe1347e68f80049f433e847df8e1105d638aa7dfc2f505d23f4a7d0cfcb1c4a0bb47fe4f51a87e1f22780c2c70172487a769c6031ea138364828be90f911e7e33e93508e93184c3cf87490f8d187e30f948a9c133e847048e3b05a63efa704c2e905a2383268fcd1f1da638241698f009c133b4c7dd82e91c113b4e17582ed05aa37fa3bac3131eb118d62b586348707198c3ba802b07061cd275cd4eb1da50f063b8916107813abe3b883c096434acc36941e9a2c207a2559c4690a7648ba45bc4d3116d22b632488ac92cf1a14367495992b23abc75f495992b23b8c1338eb892b309ac13a8eb2910b259c442483f907e51520dad14108b210cc21c8359036a50444ac8af3152e2c0c5988a4501aa06a48958ab3163525668a48359165106d68a4914106b2504422c8439152e1ebc2198af312b2256c5818a45036a2ca45978601122e15045909499162d45261ac914128220d745228d3b22922cba73fc469162d0ee64048e7e836b514c594418187721a9c0c040f780ae03e407b81b5264e25d28b8c73126c145262e28af303fe50ac9db8a971606062406a81a9079a447c4a09414a28f05940e0514186b20d744ef512ba7a217e42f692e4a203185c91550f193be14fc58d418184b609743bc8180a1d750545224fb1965207eca2b41e78bea1f4429541c387021cd20b3c1f303561b5c0f3816703852dce2eb91a2956741240b591d895570b1c04982c5037617ea531cb4b0589031e17980c6883310645b98a63084a10ac5594a63a8162aaa51fcaf7147e298a7d6cfb10efe3eb2531c3cf0786298a871d4b921c3461488c50d7a46a1e42868c0570a3a048458850c78cea00ec2374b11816a03da57bcaf7148228fc5234af7a18e2bdc1e68b10a18f0f1451f8afc9fdf14742ae4d638d160bf46b884f51ac530962d78c25024617cc9e84d6385fa42bc85c829b099d32e633882831ac530962d78c25024617cc2f38127023e48542b592c71fdd309609181270b5e309465c4cb78c924db2634c277064242fa612c5af218e049c2f785e709fa047c264812318d232dc25084e91849431e0918c80a1831d0c39a50bf805e5222858d04b17414256111895f271541d683a8ba09e63172c2d744b18d361f4c3e886830962079448193ff016617ec3e68f311f8112c634184b10b5e1b342e5848529824ffc0f187cca12716bc481c05f120542266bc9174a0f31a1414d86cea0eb2e343f28ba6a0cb185c27e4dcf8baa13224b5c96b1b9d412e5c687e31751314e62992b50b6616e45445041884a2a8a778ceed0f6a3bc266dcd9d0f6a36623aaccdb1ad9160e2e585830eaa1e3a733c7a52a963c3c73393988b071a0c3408582a07f17e42f585cb108a1e5c34d88f0a073004c051500b8cd61b6c8f94ff380aa1a5c18990d69f4b1db42e8822d0d021e5a66dccdb1efd34ae18f83271f05349e7b1832d1fbd33a617f8ce7a58600120f6c68b03d9338e18082cf00091e66a64871682ef1e943d385f102ee17648c08d8d246a4acc3cc4cdd9afa09dc7ed4cdb85063c1a28dc5d922ed136e26d851b1a4d3366081831b06a1335e1768d1899ab34a469787831a19092e18a824a995b0bec00246fd8db613b437e456d844615bc2b68cac99871ef46954cbb8bde15ac2f38ef7215e12dc2804caf844615bc2b686eb0d16199a656c6eb22e1316e1388c5a99371e1493d4c8786224302636c6a704ba2d7600c905090eb21d44244b578ade15b49424b518d26127435c4b0d8ad6168c2cd94fd2982011c26744db89d2136a118c6950cda0a1c1184ae98ade15b493a49e3851e4d82125c26d073a1a64125423f847e00124f0c273120124663de8c72881b0c3c99e423d832632d203ec8a9102e0332020c91900fa103466a8cd913c20104136935d198501062f985e70392010465d821f081a335466d8c8705d201f448c8cd913c60c0c4f0822719ce24640208cbb00fa011411e8c87081a335410f85f30bce056c0e3820719c2337464d8cc302060cb44ea49e199b224640208cbb00fa011411e8c87081a33542d2859b19c60a1c58c838f19d21e543c18caf032633841038c9b020627824f1c40d19aa010465d937515d20a1c671491980fa103466a8cdb190e0ba40208cbb0be6179c119828f053a07246718cc319b2010465d85a50b4e166c1c7838919d21e5466b83bf0f060e745a8407d881a335466d8c8705d2010465d807d110708cc002407d990e31b4017840d19aa043411e844319b60ba40208cbb0b4a166c4f1830319b20a1458c838f071233a466b807d19c61e543c18caf040e278203ec40d19aa0a140208cbb047e087c586877d044e339c03e8cc30d42103466a8285161a1df439686d1093a2464401888300fe0f64027839926d52466380891900fe2024437835680fb103466a807d21ca223a03ec053081a335414280411976200c441807d07b2061c1ce900b19592c362068cd527ee43446738cc3111e0c545ae4a93911e0c541378b5c93c7103466a8ae9050a336211ec40d19aa336c64382e9008232ec4f1823d16ae112c66c49e3881a335466d8c8705d2010465d821f0be616942f3859b13c62c641c7838919b2071c2258b5704663e9466e8c6d021a0a144eb820903e62c34549800d269133762f985ef0ada15c466e4fa599b2)))) (q (q (ReplayFast.packedGroup 6 0xa147b85545945a28943ef8a2aa67b078410a4b33aa8a2cac3f18b32942335dc6cd8d6d06120d3c436886910a223de86988f6941f283c51787e51451283e3f0933c9417284450787df1415554e506834129fd553eaa78d97050a3feaaa7c289050e36129abd357161d43f603090fd08b555163f087e5165939160c38e44a1fb07d4079430f861e43f28a0d141061e0c3474b5541aa8235841448f40aa8309f413d8d9693d327a413d82651ad954ee80c8e699cd23bb2999c3152665547e18a831b1cc9547634a86991efd43f634a878508a243f2a63d4c701414d463548260a42b118c90a4985894626123cfd3511f0100ce019879e904b1b6c4125513830e054a6b7d1851add54460838350aa171b9417c89050f522aaaa76c2f706c903de096851d21520da421c80f6a9c742a455086a32405538625e84fea9bb0bdc3789328a98700bc08094c2a99b014408480e0a9930a7c9ae54c3a67252d4062549580ae5252a5ec4c3232152b699584d1247d528688b8ef6a91712dc86a540d8986522a4bbd40d06fb14fc1be48d392ee2872412c88f11a6209296fd1c925be1adaa4fc68b05fa35c2a44c0ad2911499e01d811109d2499c0665489820a5222065c03b019611ba03ec03b05da13b403e87aaa92b048405151918d360a748c8540da81a2872a44c49f2911522e0968562a91313a43379178a90f19ac27694e2a9030e3c9e45359815a4d62a3fc39f2379428e221833f29fd2d7634190a303912aee35e8ed2954314748394a6da90e306a520ca252986306a504cb5d23850dae166836a93e3183490749c5938a29b403c8a40939f273c4f880d501be28224e7c9cf157603645504a77938e01e453b54718dd62f34a34c85b059549ce3b6951524e550a60d4949496db317ca148b6c8c9b193432d8712a8b353ac77654539c4a50fe79982d91f554dee776937b1d6950f671294339e660bcc7fe54298df630ea8fcc64d23f14bae2a484d525d64552a0bcc210df6303aa09cc0b08d2303a983cf451c720b647de51a986822ca2584d1a91b99281658489d700f62812584c07700ea2c22777ceef06423b3a89bc6170a9246849839136a81708dc002540381aa2e829fccd7d020239ea75fc6df00a61a64190824d849a234c3904eb38bf21f52424d32d1c690ee61dc88489aaf1f8462f44d980221362253d479094e142a259c4b30d99297e6ab8ebf04d23aca52eca5d08d2297a9b1c6d51fb54d5e1a18af2a5ef086442b44d989b249024bdc5ff12f54a1eac58c1e904b1a6441251539e224bda863c66b26c528fe2218a3e818f02b406350c1824e4b7273ac7792b6d32e60198cb88f5713b486341c38f56070a3b5c76b218139a608e8e74806b00d47344de78ce2379a698c0191a6142a6093914e9e5313847944d3d8c9256020a1c3fb02852f4e9ab9152967f02d459f41698a6605a25e5c273250d07f60fe8472953b01acaca47ad8f5a2f4a29bc41d1795117e29b845e946734f454e810714651c8e284832d0e4506ee0dd84d92a3d2b363f08a2c954f42a455380d915994fb61ad8004a7cf118c23292149d073ffc7d583271d053b163b685d11f0e3b129f1d24529014f6603a8d56a7af172c3c753cb8f261e443b786d0a7830d0c5ce51dd8fc628b2588c0630a422c42835d06b23b94efe61d87e318814e8e22191d918a14e860c48ba1048a2ca29cfc52501094e2e86f8712a22717b4889516ba2d60e4a9bec68b26014dee1798dcc81071aec96f8082a6e3006413051f7aa1e1572859c617216511de27f850108ee47da8b5d16b07214db62a39136a6d7182c18285030a02154485753658a8230d29abc221043e0a829a6cec1063e3b3a997c70d265d4d263a593eea6870534559533d8fc6289a998c54723414ca6163801104814c9e3ec93158f4e4e92988c69b261643ba986d1230e0a450a867ce7b219e3e52978c43d20ad349e6938e7aa5d30c0c0024301a5d23b6a167c301059d4ba62288ed68d671a5435949979332265c92e52e59e96338a95dc65525754b8686c9238a5ab497407c52cf89a20622963d4e117f94b062ea878ea577196c39452b5894a45da942d28515a94a7e2aa9052a4b3134c06f92590b2a47fa30fc1d30c3e20da948c7e3151d4a163f18adca4f71f8c60246598cb2197c39452758eda49ce7c3939ca4e350642af526f8bd2497e2fa87c695f72bec002524d81ae122c29b9258a46f1a6c3cb523397d248e2915c207276d488e2f585f509f936ae30b8daa90cb2194199521b8d0a1a3c3ca52158a5602128fec14d011547ce95881b6a3b331643f18c169eab06a421492e9285d2dce30781f70c65034e29b80d2813302645b94e419c823d547a082f51bc93d5617882f31c6939067208f5505de40a28e2c065257546be26f83f68b0b43542c251a5a5e6071a8d1c015003a17642ea80a092d34b0c4b44f2d9f560c7c7414e1f9c3e39e418f8f609c3f0c241868e629bd737ac70f82e305ca38ea70fce1f1fc137ae7a38f2d05d237aa8bbc0530d2e4b828a4c66d0efe3fca8a0cfbd063639c2895cdbf1a6a061c7084ff18f46100a6afc0351abd3f4e2f485ed01793e5e72c82409c2b3f5c70a82dd1f2d3efe6bb8fbd1e57223c7ac4f1f9a6e38e44478df0903b20744374f1188c611942918084859f00141678fbf1e220b441758f1e9e23) (q (ReplayFast.packedGroup 6 0xacc25d860f0b56419c104859f125116ae25d8b3b0b560114adf9445013e016c8c794fe89773c0c5b384ba9e0716ac68f84bb008a087c22d8b3f040607d49f380a7013e017402d918f12061e442ea868f0f2e21348818ef72a1e3c0a2d5c21f0b562d9c25d908f0412183c04291a48b57011485290fd0f9e3cd42d550fd803e0214788854b298d16ae85294610c1e0a3c0228d1f043e08ec1198b21000a18b47d0904508a257440bf8c0f183e510c06085aaa14b0a3c68f84bb08b62cfc8c781f51b86240e5528ba1001a2e9a25dd5c11b86563cae98451277e41149e142b382ea267425d82b316ce570448191d320b9240eae08dc32b36563c19f9074856712ec0ba8d1f133a0acca3082b32b82370caa2951b2b922e24ac194e68567429415987cf8ba246aa159c9030f9e0aca852d5c120bb553cacd4e3b9e6a56b225dc175133a370c25d8b671c753fde017807e9d5738e418a8df09c772674ae084bb28c205d468f95452b9202d487e82a8897705d44ce84bb1b8727cc599c38f0f2112ee79a84bb1a3e2ccc83382090c1e167c09892fd262a1f52599c99d2b1e08cc002833b20e92c862ce859f0ab71ab493e44bb8ab605d44ce84bb13b2413a481c5d513e648943b6835386a61e3a25dc55b02ea267415990d51a3e1f3c2e8955d09751f3e91c85f50f521e9c9d294188ab7267411d8d1f0ab6267410f81750422417426f80850c1e173c316955d12822cec25d8ef7095e15ac37e91a703921f543ec81b122fd1bf60de85fb0f4e436497a914324221f3c8e286ac8ab705d44ce90d5042257041198005097607dcaca42b3a1aa42942ae9025203a38cc81382b30946573a25dcd1f0552574479395c8868728345668a2a84233cd4aa2958f068641d20bac99d097608445b3899d097608449ba82cd1e920a740228685043e05d478888730dfa156c35f92e08dfb1b54367849d098a1bf4959487380b2027c0c8845a8dfb323c68c8d131a2a19d4933421184221bf49ed8f49053a1a1442689f3029a0e3c43984c522e921ce9e585d12b9a303c60b8c0b1566306a37ec29d28b61b549cd945f2ba5084614e8045043e08449ed855b098656da2adc29d008a1a1436880a3014e1a7402c85d91c92337c9594211a8b61b5443984c51d8505d6261949527ce028c053845b00ba01640cb82110ab6543c29585ef02ea440c59044bb89762d9c48184bb01fe267459989f302ca3bdcae595d50df92cce34286d50d9e4e6c350869d23de517caad8b329adf059477b46fd9c4a3e846c28fff1ffa4f0c7fb802f019a19d440b87fd0df9275e4eb81872bb5275e7568dc309da3aaa2c2c5cb0c2a1612481c4bb16ce275c36186cb133a0a4425d80ff0d0a087c71d939b0a9a12dc04289031ade1144ac749d789762d9c4eb518faa3e3e0c1898e9693af12ec07f899d0522435448184510d0a087c4eb86c113224b824ebc4bb01fe267414890d51206114434286af0d9a303c605869d1c7614b44eb814d23de423c9048c13231e305a8f7d1232b1d275e0e08b750412563a481cd851c4a3e847ff93c31ee21fee017888f296a033225dd57913ae47bc4ce8d1f08ae1fec77b84bb197657844269503104a57242c39544904b02d448147fb93ae116c22b9579093a47bc3fd88252bba0a144ef5579933a43544eb91ef0d0a115c22d88250da2277c3508a06904b5724aa48824940f55e414295d8904b57247b68507104a556c69b8d991b36364c6b684ed062a2bba4ebd1ef133a577c503849d13b21fec4eb810d1c4a57562288285161d281e4ce90d523de275cae495492ba927ce8d3923893b3213477b49d793ae34dc6cc8d851b2611442768a0693af275c22893c313b20cfc4f955dfa3de267468f86d510e64174aef95e19dee12dc8b255df8daa173cae595d12b92043405a8c8f1b9a07dcabf950290e7517cad647fb9a6e36646cd87fb1b261eac36d84ed0cea21caaeece251ffa01f47fb49d793ae281c14293c2abb33dc49e1826f13b147be4ce829123de1b2c86a95d508ae116ca3085632bb2141c8528f6d1c66409c80e95c909da2872aedcd371b3213b46c955d9a1aa158caec8a1d142e289429d8e33204e13b480e55d9904a575e69b811105655756ae595d1104a044c08685070aba38caae8ca1d141a11449e155cb9a6e36646c28d9308a213b46074825821a38e471b88251be15726ae48d37020635228f7c99d1a3e47bc71d94612b825514a188233000a4fd4ae487faa3df267468f95d128c2115ca188bcd2b9649c268fc3031a3d38eeae095d30c1e18b48b285cf23de08cc0028fa11c7611443c08c1eaba7563c22893bf1c4a3ff42758ff8aba32674ae0899d046600147d087fb08a22834a0b95c2ab9f043403e55cd88a24f0c9df47fb8ff634daae5c23308664fd2ae4c107021a36d2ae3c10d1b35571628b83f72749570e0868e36ab8311cc1c78b74a887087c1c7944321224c1400c82c89c7738ec1769030ab7f2cec0cc80a6a9ff53fc57955bb974e2e843ef8ba8ab6f3c44adb92390eda17c42c795b98146029c2ec8174ab6f1b542628ec32b5b539caa2834b2b1d566e5988b0f0fc22cbaacac45b0602505c60f90290f0a3ff2ac7d58f1835562e4289332ab0756046cb82711ad95606144826f1efd55fe02f80f4aab7556cabccd6d2ae309b46c2555b84de) (ReplayFast.packedGroup 6 0x139c7bd417b94da0cfc60785ff0a5a1bc40bd85d50a9a48843cb417b981e161486a8c0b182e4f0c2348287050a40843da817a94831db43eb8d8d207e469c6059343182d281e68f80cd07961bc43d889b515c24b9499582cb179a02e422b845b0fa210dc9b38203076e25d477b95c9140e277a4daca4120961c7c1a08db88f631ec42e8955d23da474c8a78d3b0eda26743cb829d29165724ae847b1936a2d9c68f89b5133a42c43d8829d0f22518c14e879101362a7c378821f025608cc6bc80050e4e0cec60d94172a4e409a467cc350fc630b23d8ca9f136a2674378821f0f6204c409a8201119e1e4415486a71af1233e54f86f1043e1a6c3639235291641cc54c90d90ade145445281bf2b9a303c4678a72936b26744da90a595c20acc68f505d81f2555c37749b5936a347a805c30d25ba3d567db83091ef926d64da899c9b7328948ee8a0c936b36e4378876d0f2e1e441d285d50b96545492a95d1022626d4ae54db98d960a7486a85632ba2044cae543cb819a347c1e58c2b0c1e141c6dc820920ce423c0e3859b0b3e137c2fc8d51914a1f5a615d4e71c7635445b39544879703344ce821f1a3e0f2c307946118560824833908f0382071c97e859d0b4202148da804925e6418c995806887970f2c7a3cb671c750f2e1e5899c9d4f0b3416243cbaa8a0f2cadd4e7f8c924c2a6dcd59b06860d2c1a08b8c9aa30d04add4c2b86864a1c592823311cd2c965c687e11751283e34290ee94172ccc4ebcd312a560b2a4dac0450142006411982c6922b081c09848cf93ae4f0a452c3f71b7120d629d901c8f6308cc9c7478b941e282a3bace6f0f151b6e07c920326551b4e77582711d81141e3078b390416166c97e81c70bf236e2186c30d1ce20c2473243cb867a220a186c30d0ee9044e089810d1c650dbe34d86850da50ace1199318849b0a8c353930082eb3c1c72d8f4122923d1a066c36f133a05d428382b31e6a41541269461019909368639362819b3f747ef8b3b019a415413188a5068609347ed89b50d2a402c6198c4d151a036403b8e7b185635f2126c2631fba3f7c36d8685053a0a443668d7d1ec61ddc486805313d6093468f832d1d4d0dbe283899d056605d44ce8f351e06546c0c4836f29ce3f2c22d83cb0792080c546436f9fbe3c0ca18951b04c63f740c48f030db63f2c5b3845b08ae080c0fa8903106a3f6c33586950f0a0dbc6318c03151a2b6c3d88f54906b0a447b1832d073a347c73d8fc9016a1b2448a4507933a05d441a85070ba247b469d8b3b119e48e43b6821f1f9645d43cb838f29164ed47eb895b164a0f3c4c88c171b1a504a592c93b14f62a0c6c6846914f1256e4ad8b1b164a363473f48cf8a0e17448e98b3b24721db43d387a50f2e087c365829d246a35f44988d511275141e7ee93db0a0e370a359c045270d141e2838b6708b607d491c85f50e36233a283cfdf24722a7c283871f119e3f6c91c85f50eda3f7c10f8fcb1b1a1e5c359828b0b3a3e9c6be48cf8bf217d42f5821f0d0a163c86c90d50d3e3f5c46785230a56158c09281c6919f15647ec8fe909ce30ea38fcb0f16521f8c59845078f4a1e9c3be86db043e098c91a8fdb0cd61a5435a88ed119e1c7c28386b29d4f4c5473d46b39fb61df410f8d8d166643542ac8ea71fae3f6401f84e70d652a7e4c889bf0fc626aa41ac175133a2a7c7ed883520ba2cec7e594610f0a429459750c796765184acd8fcb214b1e1460f83cf1519417678194310c8d20d67ed8fdd1e6a20d27d0c4a31fad20d641a89b58f0a3f2a41acc3f18c61bec44146479f962d9c22d84570f0a28ac10181f5082e30fc62e8c030a7e2a3456d85ff106a46e21b7c21d136a191c1b78c029e073cd471dd58f0d9e31743f18c62953f2a7c59d81751fba2674a308fcb1c2627ec61f8a7b07a6303a54fc1751fba2a7c4ce4d57987e30ec3ef8c4094b7296c1df4a9f9c2627ec61f8c3b0fbe3cd462049fb89da13ac7eb948b1fb127e605694c28ff70e2c7e4424d8d320932066d36d0b3a4c92064c0c90006033239fd2890b0103d607a957f0e7d1bf610492d2842306ac9e8417582ea267410886fd05670acc6e146fd88b62d9c10581f52b82551448186fd06820014390c23329cd1c6e1da92148dfb551419e8902842305d430c899d043e360410890550e421bf42e887910f2e1a3c88184d711f2140a37ec72120aa1fec38d823b0df91c6e59d905520ba011438d80a68dfb41542cb8721167618646c0821f114a27e42fa85f9234e14049e8862b03ee24a437e82a900ba47c24fcc5970c32360468f821f0faa1f642cf91432aba135c1fb917e8e4341543fd861926623604159872091fb0eec47cc84d215d1c863429055043e1b5436688a5053a1c823fdc61908e62dd43e4858124251c86329890d25ea17e49e88f6d2b920d0a108c175133a13841088dc31e6a563c2288fa11ff63ffc7fe90c70cd61b6c34a88f911fa233c5a08721067e1ad4367c7e51aad08460ba899d04220ace34286191b02087c91c858f056508464ce868502ea18642708f352b1e11447d08fff04221b3c71d86d5121a17d494442119e6a563c2288e25053a0a441088d851ee203fc3fd49298f521e9c86c92f504aa11022d5ca9f132112ee4fc89fb0fbe27d2159c6190bea469c281804902ca12120bac99d02ea))) (q (ReplayFast.packedGroup 6 0x34ac7c08f071f063dfcab386772a3a4e0a197c305019a3c0c8e292a71e6a539cadd951b03120914a318f83242a3de41978e64a8c7115476051c59e060c140028a41288656eca1893f52389510e5e8861b1c1951065468a8f0fbe2a1aa0bcccb1a0e4fe61ce8cfa907f546c41f4f1b8d4e4a0c9b3825d086e1de403387d70bea1bb478d53eba5ca06d29e5cf3529ce546c9bc92e49ff355ec7fc53bf88aa552a9dac45506454cc69988d94a74b11540da538788aa4d8a9c2c18f23294db622a8fc903694d8e79981b4a6af0e9490282a69e673cccada8f709e674d5c134957d1e654d5e6b082671b094d367888f030d8a1afc97093439376269c3f1898ea50b2ccc0e4520d8c32072469885f30341442e26a910a94c315ec5304d919aee0c746c84e8da41a3a32852cd77214a366a7e4cfc9250a3fec1338f40a6633cfc1348f7c9a93365469b81051a9148de906901f1d1b12946c948f991f2408447c923686470c8c74650c3843e1184348804d21aa3bdc4c685c902ca430a906c49f0942365a796cf2d1ee10ca6194920ca6174d9c12e92b58032134482840c78eaa19ac06390251e7e4cc47be466b9b6a399474990a31cb5031e3aa930b0cd6031c6ee8f071ac2041401792b4818f4cc47c080c71be14cc68518697197234da993d2331d814c2e8148f41018e38d2335c66b0ce23d0a97ad34d1c9909ae75a8ec104d63baa979c04119460c7c6654fb39dd63564760869719710c8e1918e65063a39c2191c32906463d62746ce8d1ef20c7c7d94b378ee217c404f80a70baa2cda977cf171e0e0c7c72d5285a50a3f22972d2e51e8235841458f32a5cb4b9413f82811b2d4b967fd82831b094a1e8158fb9064e3a4a942c27504d63cca48dc91b1be1489671c8dff064e36d212cc25b04b219240078240a03738e46f883211bfd281e80d9225140e3e02933c17b1ddf3a5c0ca8eee9abf23e48138d5f1c6d48de2748e36a44b406caed8277205213b471a4d2ba44a34aa919cdcd21463ad2910c90704b2096c16089eb0c9223ea695c91b1a564884851c6970ce21ad497790cc8eab428c3aa52259a5609ac910d02b065a3a4a90ad057264d484674a8db505e6396a906cf3b203247be1798e2ea3bb096412d80192709471648d8d2b05e640bc1968e94a35f1f544f58be88fb3415c5f487d8a35b54dc9194a4194823e02851d0a304d609dc6b041eb83ea07aa8d5d1030f2d4696a3b82610bea1aa43ea4cb98ce20a0c9c18cb8a32335dc6cd83271a9142961908d6ca1473d046cb82691efd3cc62b58f30a037407c6c982771ef53bbe7778ec09d2f406c74b8f83063a3ef280dcfb320360c847bc50a18b2e51043ed859f28a93f267bf8f0705023dc274bc32b064a3d626afc4e9204134ae7a2832d1cb529066f882f31e0d246e71c832d1b690c16182891a9417409c79f82f31c6527ee6f881051cc924569bc935b00322c9a47cd4b109d6139c718417b82f63e0c7ac83271cc905ee0bd8d2b05670c8474b417b9f7a0cb473840cd819a05ec159899d1fba27ec87e876d15c2282c7ed8a411c26347c99590511cf6006400887970baa45ec48a88f894833f6c3b6877d04c625e47e5879108ae1e5c21c84370b960624857838b1fae3f241ce8f63051e48fc6be8e7b0946357c5ca80d51585282e4fd80cd056626745058a411a3d282e852899c93f703340bd82b3133a3f7479a89fb1c26347c3788a0b214245fa4fdc2b3019a05ec4ce876d13f530ae54f925c93f7347c7098f351fba30ac34d868520e6428c4fd917fa77e303a851c6191b020f2a47cc8f9014e3f5c8518d7ca1fb080c22d50c7803e35e2851c0ad0202521a065c4ed0195428627689d91fad422626882ca8c8f1c7c858824503110ace0bd80cd1e6a26747818fdd0566283c7ed90a11fc20e2c935864720a2347a323c38f1a62191a159cfdd133a3c0c68f8cef21123f6c8508fe1071649ac15950898de21a6c34290730d9a115c22d848f0fa610e421b843304060b2c9958bcd0032008429281830965412e1348d7c9b6f4fe47094d458f6a13b46214ce3832e06442d74c2b843e088c6714b238f1a16ba520c68521f61a6c10f8ae10de241cc16580252931281e2768df0936b1d1442247b189be46bca3443438226575a0bdcf3502f509f6154826588ae2c8c22d4237846e09941388f40846f3c1c13e8f7e82f703340bd861906864ff411b8d1f0de22674839869b141516169428abe868708dc1a18d1f0eda1744992923720e5141e34d86a30f2d0d0e68f86f1133a087c30c8d81046e0d0c3b68ae1058a0b2c5e68d311b6e0f2c394869b16650d0e4da823306850f2e30c84d50e4e497486c856f1aa10d0e6dc88e7216108de11b86fd1e8d08de11b899d1a3e141c1a18233067d0d0e943834311ce2c9211bcc2b1a3e1bc44ce821f0c32360471d95450796001411b914313ce4cac1658bcd2b9200646988fa90a061404147829d25fe12e490643cbaa8a0cf4add417b819a0f2c0bd87b11a76474c19fc33f2146554a19fd35713bd05ee1e580cd140e2d9c68f899d0f6229b4825876d153e1c7c19f8c2102f6303c4ce86f12096087c3b68a410fa2161409b8135040229cc2df8bbd1a8a1c9c55f8c1301be14c41584bbd843e46b410f9191098a42222c2d32b250613440d88bbd27d6091477b8f811efa) (q (ReplayFast.packedGroup 6 0x3374138826f1b2d34ae695826f2ae134ae6be82731f9531b66718ed696bb27a48258f249667014c7fb49d98eda3c3c4ec40cd819a0d92520c68521de1b5474b817b048e10e407c4a0f808a52f4261856101465254a1a4a078dee1f224f9cd591b9a043c77448f99d6a3b041338eda8eab172c2ea90ae8def17ac909426b8eaa04a413545ed8bda492223bcdf11ada043c7be406580ca19121e5c50324e10cbe1c7917486534bf47d441e98c324ff2066d3a51f61010e066804303d20a341828329065e0d6c1e5432f808603340f4828d060a0ca4197835907971dd48d6432f808603340f48295051a0c14194879104424f6c54f876d0f2e175419791b508ee18641e5868d25a111de2ea85cb24aa23e2197c0cd008607a4146830506520a543c893db0eda1e5c2ea89f3247216042f585f50a0623e2194cf0306b21dd473791af286207ae3549371058507a602180cd03d207ac37b832906ba081c9c88b3303810ca6066804303d207ac37b95c1153e1db419792390fae1a9c9b39129140e04bc23b8328940f07041c7910e865f17ac2fa85f9065e071a37bcf0306ba081c9db825883d707a402180cd060a1bdc9ed81eb06c61c7c4ad9239244217ac2fc8b27038e0064094935b25c9256e353930a8def3c0c0f5ce87140d07a602180cd03d61bdc1b48a0712b64d9c1c4838f086e07a237bc1eb1e06010c0668a070d4e4d9c12e877900ca1bdc3bc8437268d281e2cb90a11ef220fa0f5c043019a0c141b481eb15c2241c636951a93fb292c4ecc7970baa029a0f5c0cd00860da479a94e703d64b944ebcea10cb7546c9af41eb8086033418294c926b64de495a93ca818f1a143c8404383d6031c02180cd0cb60a6c3c8838f12b71db437b465b83d6031c02180cd0cb61db437b838f22ea1e442ea88fd8d0a43ea37bd1a7038219de22a87d68cb707ac06391c501990ffe6bb8d9905c234da0f5c0c7008603340f5835d06be081c85c95c129ce1164acc84371aae50440c493c3079251020f5c0c70086033432d81eb06b20a6c00295c12b76551433b8d570c324c4c37b88fd263248340d887a908660ffa47ed3b52876001233bc0c11c6e38d499686fb18c507ae32d80c700860334ae094ed03d6186498995bb0cee115419186f781f2453c8d046778086570406680c70cb653b4a7395bb03d6186498993d10bee11642809411086e453ca20818907923cb20f5c0432b82196c50794e7019a53b40638d572b7607ac8d390050382352c22a832325ba4ffc67090c31abd07ae06694ed1ade03346af8a070ac6157c86084c125e607ac19187d3086e4e1232dc0c70086033432d826306b20a6400295c12a8a56eca1886770182355c37b84550fb23a5a37bc6191b02087c0e093d12b3201242fc81af20c61a443ea82c30dee23ea33bce391be2246c69b8ebf27ea37fa32dc0c700865704a8d818929ce03341b295bb05ee3a5c1229462818f010c0668f030cee1db44ad80c705361e443cb838f0b9617540e090af025e13fc6af917e818f010c78180c70cee2a7c4ad876d13ae11de30c84770c321e443cb838f0baa23f40e44477a7fa087c342869b21f61ca42a9865b08ed275e33b871f12b6031c7818043019a45fc4ec8d5f025e04b40e08a07071e1a144fe90fa92b7010ca6880cc91f345fca8a8d5e8cef570402140c79e06010c06695c12472552c2f585f50bf2071c063832f825e1404194d17f13b2357a063c19529e20d9c17b817a808703341978329008619dc953835d018d19de33b8304818f010c063861926260c14197832927b63d245708203179a34ac2808af3165229145988a97160614b43008916818f010c182832f019a0ca4063835d0ced031e0218305065e033419480c706b219de5709318818f010c182832f019a0ca43be86f104460d941668ae10eda2f3499590510cee4db478787d712ea031a33bc3650d361ca447c86772a7d23e6012876d26c6080c22a87d715323ccc2c7903f12b61a0c8758d9280870c1419780cd06524f6c378804311f218649fe87290d36275c1ad80932632140409792fc93af1c7c7a481290ea923e6182832f019a0ca49ed917f008623e438f835b000a4c647378a41155e0fbc0c489d7073a50f24ebcfed1c420bcc797404386520c1419780cd27b61db454f86f106d22d7430c89d70d8e010a7a4c6192429010e1538791074a1e5c02185cb0baa028484092d08d8f1db437882230d361b1c1e58728818f469c1a980c696bb0ca40668305065e0da437893db153e1db45ae917e86a754541a9951696bb0c141118b5d054e1e5c2e595150baa47846af4b5da46a1b2c4da856320fa357a194c0cd060a0cbc3788f0306524a9c1ae8f3529ce2d747a48ff913ad4856a6f8fa99f5241427fccf3308b2064c6954f49819a3c0c19492a71e6a539c6ab88f99f923ccca068f4911f23fe25aed2a726da10cc5ae8f330daa4c445e6932b0cef503425a852486533c0c182832f000a510c98c938f148256ec219832924210cbe066832f0cee471691c954b1ef317ac2fc8455038d34ae7e48f33014e130ca704b5d86ba11549b68f330382566499a92be8cef0c1419793db04460334a788a9f0eda48e48d789eb0bd617d42fc87a70f4a4c5416681c70cee0da438f8129025e1d549988501269a45fc5ae88f88cef246c3be8263246a) (ReplayFast.packedGroup 6 0x254e3b68233120701147fb48d7a472011410f829d0146283c7888d8c8f1f18dc1d9817b00862d54345821f16ba1db491c939d0bd617d42fc86e711ae240c54f855b25c22c847b793d109221e3c092858109f9240e3d2821f120634ac38f48d782f648e41d988d692072a7c91a48d791ae3bbc5ae48d79d2e53c2409ccdd11ae3d8a3fdc61b0d3b45ec0e04637a47605ea2d5c74f21c114a67eb84e91fb10ece0bd8b55041a010a1aac61724be4192106c2fd0d16165c91d92390bd617e49c5417b96aa087c021817b06aa1a741d985ab0c6e083422d811d02560c349f395bb0f3a448c2d487730eee14a4823911717322e5c5ce8f29172918de0218b5502f60d541d985ab0d3a50443fd95bb061a254c31b47fb808a1a2c120821f22461c148d088fb08c2021472a80a48b570ecc5aa8355008a05ec021868b043e2d7471d8f59023a04843ce912304823c442d487730eee450c04d9117208e1ba47d383011826303c6058f29182d0ece0bd8b550b560eccadd881311050ece48183b28b5705ec1d98b5506aa0114021868b043e09042d595bb2a8a18dc8d4834128ad16aea968f2b1e3d0ece34e8b5506aa01140bd80430d16087c5ae8e3b23c246fc3ce94971eb20014120881304c60ecc2d5840e87673d8c7ca8fdf1f961b7c1d981891fc20e743fd4f599c76087c75fd1a111c323844c84a119c6a38cc996853f18b91a761aa8b5500860a7413c86d528b612f4a2f890d2446535a1aac17b0d3a111446b8ebf01fe2844221835506ad3afe34e817b05523afa78fc96f23413afe0bd8a110d3a111446b8b55043e010c7d88af329ce10e47954a118d3a05ec22288d70552443a222cf631f2a3f7c6be8cdd1d7d0d5e46b83570889235e66e88d68d3b05ec5088b6716aa05ec5088d2b0d3a03fc10f804316ba38ec887879d121a427478f854d024a021418091a106aa001234eca1101fe05ec0218f631f2a3f7c31b8d7d1c2602bc520826312024d14166885510122ccc24e948d0ca61a7489190849483517cadd4a1194822844add901b214a0434aa24a119422240e5aa817b08ae10e422d821f0086240c795c30d10260ed48d08004948305ec52082631eb12846520826302f63d6492490db021a35dc6c282d308a2284278fd1230ee616a42cf879d043e3c442649047294135b6ae38e389483010c5aa945f1c76535c52095ba91af56046b6435786ae284443688511e3e3e0c7de902b0612235a78fd0371e550d56409835510da214478f82d31f7d34ae6958d6d1ee20a147b14343868635f4709810f1fb1436e71c8df11bfe3afc69b4f59a2823d8a1d9cf631fbe3f6c34c90db0765254e08e89529ddf17e42f591a7038e056c99e48138c6e406c1698f58888b384c4098df0881f186c8319091243e4bfc99e417b80862d54345821f05fa11140bd81271e22103c1af8241001e00440bc843901fa3b7c37484d50e29103e8e2817b80862d54222949f05fa1a2c10f93e702f653c41af90b92b7647ec8df9123164211542d4840f099a04cc381950f0ab111165aa80430d16087c95a844526161154777896f02f13b7e2918edf092a49f2985cb55088a07041c793c9261511165aa8043293e0bf4345821f27ce05ec4fb95bb00ce448c222930d8e06450a95ac04305fa0d9a8f3c1f503812d565aa8ce89eb33d6418a8fbc8ab7450c2ad51419f2a3f7c75f8d7c96ab479c5aa835f2281468e3ce93d516f23b425aad1e7008645041ac8b5523464ad4985ceef2b75468e8f3914106b24c2a5aad1e722820d642cb804327ce05ec98595bb2472468c2f585f916a94c2e00291bf257f115490952b5a47255343738712a4cf552c8df8e3a888b49c4933861b0bea1112953c74303f9499e38a86e924e149265068a2b0fca28928d1c76d054e55343cb91a31641479e8f38ce8a46728446be51e7a3ce499c57952159e8238d416c8fb89127224c79d51e7a3ce33a2909ceb11b9947ee33f82790ca6517c38951e7a3f6479c9df88f884cf332c65f82671a0d47ee7e491e7008619fca3686d504f251d4329945f210a535c0bc890d270e17ac2fa945b272537566ea8eb4a3cf450467451e180ae2d7618694f08c6f3d8c7ca83211fbd08de11b8f630c6e3f6a4f4cb5d13d23d8a8a0d141238b3bbca7851a18e164c328cec74f23cd45ee0e481ab042945060bd94f0a21f2c3c59487e5165d43be261919ca1d701949bc41eb83d646ba867cc33186a1f7c61650c38d424c7a840c95b2862546c4834b0996123b5a825d141219d40feaa78fdb1f960a2c6be5015aa823c946be82831fb53fe60f08f269b033f5c2518fda9adf0a44261804511c935266c08d5880cf35bc6a440658d424d6c03380649723011402d86b31722028a322c6850c893fde8bd87969d571de4acf4a4ba302292c1304db7ab9236da409ceab102634dc4478e389f53040c7264f798b5a0e924b8c4a323f625c21cdcfb7073638ca79fd4e326553cbe91987851db538be3ce92e6863b38bc18e8dff021e3eda717d015021e38ba781c31f1bfd3ba631f88409d0f0cb4a624e21a03206547764d819b9a04047264d6f821238cc0808e908213043c0848db49abf36440ca8d58869b3a4418f8fb6820f041c1a64ae380b22b8a186c30d2b65349e8c78d2698db33bc6364cb98f0a32e26a5d12329cd1fb63f68f3e99bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x553409b86e5029236ac132c2330e25063e2e68e128293010c09b86e5062205249fb818f0e22539c3458236831f010c188813702924fdc5b3952d229a06240c7823715e6277c5978b2916362a5c2de88bc831f04dc13c8b672a5a31dc02186e5043e1a2c782894d01f21c9c871414996ce0c4413c8043026e1b940a487112a8a1a2c0f6810b19d202d41324149826e453472a824d008604dc372869b0e520c44a46867f1caa07ec3e9827916ce54b463b914d0f3a116c15084c5011a027430d814908f63d3482e4149891e14942f79195031e060c0a48390929b0c3408589f6862309e409b80430eda2b845b38e8712c62534787823715e62ca45228b031636277c87885bf12f63f647be8a9720160c44189843925ae4c5474c494d8eda1b94ac9894d1b113a1e5b38279008604dc372954d08ae1c4448e843918ee3954151869b1e2616aa72ac043026e25a6372942092c71b943458711240e1db447e894d8baa462a25fc5250f820b162ce917484f3010c09b84bf16ce258c162845704f21b9421c914f129a08dc4b48d8329cd253672a868b0e1e360c120830d008a204c57942c5826e2d9c2af85150e4e4b744b18043097e09e437284570fa610cc7438237129a2bcc18682c520a20094a738e97a08615bc748c61b1bd53a1e09b8b670abe146439392dd0ac6258c02186e5043e1a2c7828711123a0c344fb896f1b6e410c0228873098255626f5c7d11149360e3878a6292c7360c5b38043026e12fc13c845705520a8c4b184390fa210cc8a78deb1cab243c18695ba9bd7453c021868b008a13dc38787c7071e4c64186874b12de49742b0808d2121360e5b38043026e12fc13c855f0a2a1c9c2b186e508ae0aa4151896308721f4c3e88437008a1304046809d0d1656f438886670c36418c89a42798dca1a6c13c948d0e52130c28e905b28420a8225fc137097e3c3c6c18b671bd6395490c85609cab147482d80a7102636dc4ef4deb8086481c9394dd7aa9a1c426c1c4bf1e1e1db402181370dca25e422d82a905461e444b1812b008a15840508727218d12fe3b68043026e1b9433f869b0e5214746eb8d8320b612fc8c58710929b088c186894c9baf375c09b80430dca1a6c39485190a2a14743b6897908ae158c0f384f71bd633a42b688a49bd7010c09b8ae1043e0a741138db728e20c344fb4dd7826e010c372869b0e5215249e682489bab1db4960417b82f614a433583131efe37c4a448f7c9b2b0a8c3cb83a5008a175490242179efe3a4c7dc8ee9042d36460ca89f29a7b115466e4d27a97207f23dfc7bf210d3376a4081c097f30c746c84b9da57e0c8a5cccdf1191e36d4a858f0296bb40946ca84a3203919a63348fa11af91cd68c287352085290690980048ab737c471a8d37108e38c210bcf41042e407a085c10b0ab62d724a9c9531c251b4e08e86d31dad246e1698e328cd3204c7b18e131fb642fc6be45299c623dec79e90a3203d111630c948282f714a4709417588c611949cf410b821636d209bc04302f604dca18908d02f6010c3758669026e50c416282fb04464f9c8d08d2702ea0a8c33f91430faa1e9491a95ba82eb19a4693817b00861bac09b9431058a0bec0ba823715e505d63348d2727ce05ec02186eb026e50c416282fb0446290491c858f05962bcc00c801113d243f405241378b2e05ec021813705f63c144878617041904de021817b044604dc05a908b211a1ea491c8ebf1c7504de334804302f61bac11193e7026e05d471d877d0eda48e44f587a5246a53c4482918f12360b344a9417584c64f9c3758223224646848a18005230e05d209bd3e70cd2165c021817b0dd6088c5cc871f1c7608dcac989e90eda48e433f858f0bd617d486c869f0a562e74222869f026e13f467180471a7a01640524b9dab72011c2b084fc973319a491d945f046e443a0bacf5f0d0e05d43bf8dea972f1bac111914313d642325aece7b020a3f62334c04302f61bac17c866928620b123c7d0f527ce1bac111914313d64fc2334c04302f61bac17c859727e21ea48d68aab0c3638ea106c6eb041a24120bacf5f0cd21a1c6f5878f02ea3d8c7ef8e7b00aa3a1a0bac2e502e9042e709810b1c652d5634390f88c6f0bec34586369643006494d4953846e3d8c79290a31fb5235e7d48ed68f1f384c6f891491b691c6e9938eea8a2f4ebc28b84de8c6f1bac99445cd9e4a14a473d8fd70072085c9628dd68ab704440818e90885f10bc1624445825637521d9c61917f10d5e65f8cef05ca323a106c7a31555044e10683571fb2044c6ca4357821e04446be420d9c26044c69b417b80862d5410f868b02f60ecc10686370b2e48e42f585f90dce0d5c9c58953003e01742ad4357a47217d42f5876d293e1a2c14e884d08b63e8c9ce8dd9141e13f2106c3b3088605ec0218b550d16165c91d9239041a17ac2fc938b059a1734222881306ae48cc08690da8b9b05ec0218b55076608345b3817b24721e9402186e70bea0eccaa5843916aa087c2e6871b246917360218b5502f648ec3458597247217ac2fc938b059a083469585cd15e6429480d810d13bd0d5e1ab88130b9b3d8c7ca8fdf1afa3af470943b382f6010c5aa868b043e0ecc31b878f008a2d748f085970eda48e49ce85eb0bea17e49c58953053a235c0908f1109fa163c7d185cd0149) (ReplayFast.packedGroup 6 0x490204ac76d23621e3484940878f3a098c0a48043026e1b940438095031e33a41a681b90d361c9c3518cb70db61f5c166810b249228744fb877d0c3605ec58687b08373063c6748223008604dc372879d069a025404381b926564e3c05a81e312fa0774a3582a483c7052402192490622044c3b9920328d50776021856d026e4e3c385932b0dca1ca428f8b1104461ebc3b691b103ba0fbc2588deb04ce1f0439a41b9808604dc3728729031e33a41118095010e05240ba810b058a49220c7c095010e1e7402181370dca087c345818f010a450c3eb81b90c2e1c3c3e3838f03c63db466e41e3a41a25320dccf05129a3db45bc80f8831f010c10f80950f3a04dc3728727031e185c26a87c7070a41920c7c1370e4e010c345821f012a021c3ce81491e0a247411a818f2492253418881130cc21dcc14e8057081e1f5a0c7c0431e0a04dc3938095010e2534290851f0372486404a8043026e1b9410f868b1e0a247411a87af2946063a0dcc043026e1b940438095043e1a2c782894d23621ebc36582270962063e13385aa812b021c3ce8149008604dc372818f19d20d34111855f25ba158c393851503ba49246db8095011a186c3e3868715d22474a3885fb062219840dc41dd844646c43658dd50f822ba46f5418f810e1e740a48043026e1b9410f868b031e247430b84f103ba0214394856122861a6c3eb831d243241d4924830d11ce03e467781e30bf507763ce81370086247430b87c702921b94393851d15d22aac186907512de4a9c744418f843e021c0a48043026e1b9438782fb0abe4b742b18727061a41d44b786cb0e9e3752043c137010e010c0c786c6810f07740a4818f20ea1e7402181370dca087c1c180850e521a6c35284250a1e185c3e3838f0552021c1d944258e1e0bec21284b50136132c26785c91ded12d67f48c2d187614bc62444259eaa3f621c1c043043e1e7409b86e50e4e0e0c30b90b30f8e0e1623094b8870704dc021879d0292063c83a81dd0e4e0e0c28f80e701d61a2c10f891d046a0c442b786610056186c0d685fa8707087c0ba8135061a023c78282fb195e185c975931883bb1e7402181370dca0774394869b07060d349ef82a4870704dc02186e503ba1ca434d8149031e41d43ce86a30fae0c74186812105510c763ce8f050c2e13c43e38cdf1bd507760a4818f20ea1e7402181370dca1c9c2a485150a3a1534186948d04463c14152812b03ba1f5c3b98f010623238482141dd8086052483a830d026e1b94780814911c2010c09b814920ea0c341118e96831f03fc3ce8263008604dc372877d236207741888ce9063a1ca434d82a5010e026c1a6818f265602d421e80fc869b33a430b870f000a0d5c555418f8d2632dc92d82cd031e14a433590171efe37c44778f7c863b0c44674822303ba46c43ce87af008604dc372872723ae0c74073851f26564e3c4af83f50e1e1c2c3b586351d125304133431d82ea0b163a7926f058a1492188c79d008604dc150896881db039c07680eb23ae1c9c345821f23621db43ce87af0dca247486a823504ce1d3c7448735248a0e0c1c2844084cf26642c98995135611a441a41dda3621e7402181370dca077467482670e521a6c152809b0ab2185c38784f1114a0d5c002426783ba04dc393851519d204dc1518043236215b474841dd8f3a010c09b86e503ba1ca434d82670543185c8b34267a43215620eec0430d16087c09b86e50e4e152428e8f05061a25bc2d5414984ce052409b804306220d9417e81dd019a4fdc7e441dd80860524133831106ca0bf417c82a1026e1b942128dd703ba4db47878fc92432277c57980a7064611dc18e8d5e83bb04dc0218d890d3619ec82d84d5091e1754386876d05fa0d343eb84590bd62d9427e81dd08c211ec54c434d88aa0d32212c0430292099c1b282fd05f20a8409b9273084a4db47e4921915e6158428e8322884b1a6c6c485450cf50c461508149008604dc3728359000a1c5c72f871329f21934324864f0ca21a2c33d90d709aa56ec25a87990bd60c4429290f528a655dc90984550fae224c97c8c030ef210940c443118542010c0a483590e2e04dc37287130c9219ec26a80050d16193432794f90ca2435cadd84b50f3217ac2d489e706221f5a25ac51d09ee2e74a8593190b4a279a150c2670292010c0fd845505420d9417e834d91f206d2150c2a102920d061ac8005008607ec5a58311a7e24afa150c1491a7a07ea13ec34d1ef9099e021813702920d7454d814903f611540218267026d09e638b87130a9252a2133c26706ba00143728a632425099e1ae835f0d163e5a0a4c27d19d22d9c0a48279026e010c22b845b0fa610cc99590510216277c11b89e904ce362425a8ce312e909f62e68043121e05245b38279026e1b9422b845b08721f4c63b827d008a0a84add894d2a8a55b467094e7068231b2150c9d90d362ef213ecd2b0686277a0a4c14904f204dc18885cd16ce5514085827d0542258e59f8ce884fb010c10f868b02260a7402b827d08ae116c7a680250fa23db492e856f0f9a4fca363c2a305421a6ca4745cd8292010c09b86e50e1e360c00292c304f254b45b3879d0292185c3e3813700861b946c1821f18ee1b944a680f90e4e52e2188c14904f204dc22b843916ce31dc18882a3098b1b1c67443118086)) (q (ReplayFast.packedGroup 6 0x1d3c3c840878292021c0c7809506d2076a04ac18f0292021c1b481370086021c6c486e5012a564c34d867f0292063c6dc8e3b26860774394851d18561354330817b1531077608584c31b6d063e0c781db010e052404a871f00860d8c17e826a83b7052404a8e3b0eda021c38f8043046e204c487890300ae0c34858418f82920254043871f008604dc372869b2b26362472f818f05fa19ec82d811f1e65063e09b8043010e362437280952b26052434d871f0e5234ac25e90b4812b021c0a4809506d2010c0a48087012a063c8cf945f04d6443a0c7c2fd06c5039e0ba8729113e1d3c0c740958f3a021c0a48043026e1b94073919f28be443c11b88130d16011412091170e1e0bec77b809525ba015ca2280a30bae56c4263417b8eda1b9434d8d89044e1ca42ea8521232a12c46e7882503ca33a463b8bbc81cf021c0a4919f28be443c40986d3010e05248cf945f221e08dc021868b1026011412082fb012b0c3483a40878292021c71d876d2686010c09b86e5012a039c87a90b102f6076c1b38db905fa077414f8057243255341d2935723e21c4400b83b283b7010c87a86e506b6048c00287130d16484a0bdc6e5024e147418e40e7812a05240438e3b0eda1df41318043026e1b94073817b1b72019ca4f829f0f225534a7c8711059a0be4858827d2b2e4bbc4fd861921462e620bdc6e506b61c5c38986491f0e19ec2ce907681cf02540a480871c761df41318043026e1b94073927309ee13c427a836721620b3417c82fd17320c8c97992ef0fa217ec6dc817b042e19c4866884b11a2076c3948b510ac1076e09b8149010e38ec04a804301ce49cc27b934321620d9c17c832325e613c43e885fb1b7205ec3868c2b0e8e1e420bdc043053e1a6c6a4867b0a321db40ed82150bb24ec48ea844081cf1b941ad8278812b05240438e3b0eda02540bd80e703c636e46ca811283c7021c0a480e7012a38ec3be8263026e078c67482a5271e0474166871a83c7021c02181370dca1a2c13240e7808604dc04a8149010e38ec3b693430dca19fc34d82270d961ca424d8c2b0cc21e9454c80e703c633a441280b5164642520f1c0e7010e05240bd829d022636e2073c0430cfe05240438e3b268604dc34d86e5012a1ca4615866115321e94ac98e5f0eda039c0f18ce90e8e42520f1c6cb046a26d4921417b812a05240438e3b2686010c09b86e50a3a021439486490caa558438940958292021c71d876d008604dc372809502f61c4c324868b1f0e33a42ce8093251d05ee1668149010e38ec3be8263008642c418682fb02f6078c4a9866b03da3c1c6f88de7007221d20bdc043010e0524858830d05f602540ba8e3b026e1b942629592812b05240438e3b008604dc372817b012a010c04381491c7649cc27884f70eda04dc372870d21620c341628313063b158439485d50a0d0c4e9a18c2a858b15bc3d28d50812b05240438e3b008604dc372809502f7553438940958292021c09b817b025602548588f49061902560bd812b059a02540a480871c761df41318043026e1b94388868b0e3507b6189866a83c73f6c7bf83131d2505ee166809501fe021c1318043026e1b9415281ed121e1c4418684e109ea156c064830d101a2054437817b06a219a20bdcf7f1f7218fc7494095810e010c09b86e50d36564c2a48728810f021c1318149026e010c04a817b21ea0b141b382cd05fa1c3c86081e300ae0c747758f2f1d810c760a4813700860d9c387879d032a3d343eb85a50c361bba0f1c367059a078c8d881950efa3ecc75a42c5810e05ec08f8123012a3374153417b812a021c1318149008605ec1b382cd05f20bf438782c5240e41d49248f2d2b2e09f4977878513f6428c5088c3e858b010c043814902f60d9c38782f9012a1e7409b85630abe1454162809d243241d4979861b0ff617ec0de92f4858b010c043814902f60d9c17e8095054d0a869dc821484cf1c3c2b1870b0eda0d4ca8b8dd5224211842438743002a410a0bdc087008604dc372835b000a05eca4f81291e02484a0bdc17b02ea021c1ad80950f3a010c09b86e504ce088c8b693190126004405c86350542185c38481bb2482421c35284ce8543021c1ad8267026e4c640218b551239099e0a4826720ea05ec0998175010e0d6c04a879d026e010c19192f32b2e09f43e982a10d12247430b84f30f9a1f1c0ed93af035e1104153905f009a0e2c52d42a189963a346058c330fca30b2133c79d008604dc043835b02f61db4150891d0a1e1a1c7c3818fa4de53da0bdc137008605ec043835b0a1e185c097818f196a542a0c7c095010e04b4097813700860d6c0bd850f09c213d47268eeb1d9e3b046ac8ee7063e211a0bdc087025e0d6c2a48043026e247434393c8812b021c0a4813700860a7c34d867b02f643d428e818f012a078e83a924903bb11dc6c88bf8812b010c043818f026e1a6c33d817b0a421e748d881950c361f1c0e381af0be602520c7c087008605ec87a829b06b6048c520417b810e010c09b869b0cf60a7c33f879d029205ec1b3870f03ba0be40c741dd8292010c09b86e500ce05d492481b9125e46720dcc5e9097d063e34d85630a2a1b2c83a924925e60c8c6a487d30966077c10a93af2b1105ee34d867f0dca0d6c124861709aa416c2a487c7291a05d43a8919d002a) (q (ReplayFast.packedGroup 6 0x551471d83592a3650c438b81eb01064a1a0dcd4371de5019e0438167052a15ec021954d02be4f9c073800f044207b490c92392a96194c0f387130ac20d640338db88107138403384f50105057e0b38043010e1a9c33d80e7037238ec1ac871720b6135437287130c9e1dd48ef800f2a8a0a3411080671a92146422a81db04a61de43eb85f9017a50141c9815906f60ec4015957302be176a0edd44b03b509f60d8840083b719348ef897e8373010c37280870d4e059c33d829501ce003c110954d0af61db43898fc10f2e0e941ac84d51b7230ac2928d490f4a13dc10a81ab210d059e073800f010e010c6db81b903b61e2c25d951b2862412c0b381eb05f60aaa0edc1b927ce021c110804324721b9c3d292351b860aaa0dccdb701ce003c6dc8db701ce003caa284570086553404386e501ce1c4c57084370371039e073800f010e010c0ed90c304fa03366db836906ca033417e92e484fb492411bd14d2b3d076e073800f010e088402181db046e0d9c924879d1fd6019c6a4826727ce4682133c70f0abe158c247879d04421a9c28a83110ade1dcc2d785d7054108de04381db051a0d0211ac45503f5020e741919101061e144b841db81ce003c0438221008636dc4fb92491696076c9f3904b234224120edc043010e039c0078db7249245345a582210dca1a9c39491c31412007c674868b24ba349c6db9249229a2d2c0dcd3a902cf1a84148826119d20064a3241498d4e0792073c0870086039c11091b103ca567c3ce86e50d4e1ca41d5825d2a9a1dac00f8e8881cf05240438221008606e40ed817524761b94353872901ce08d40b341db829206e400780870442010c0ed83670e1e1c2c38295172a2a11848d541db801e021c11080431b6e48ec37286a70e52099c953877519d21a2c4988e888373003c043822100861a8433f952f05221b2c11b8ce90dca089c394827d037205d48ce4149810e010c0a4920704421a8433f935b26f2007c52641498086021c00792072a9a0884350829505221b2c22b8ce90dd615b44b0827d02ea076c0a4427d8ac6185c387820c84f3235c6e640958442553404a910313f909ae0078db71b71096e4698a24846f4f9c04380430cfe1a8411092e0846b1d3c937417784421a8433f858f0da1059e09b8524801f059c0078087008605dc11b836329e2079417c82fd046a38ec38f923927ce08847418d8d2a9a0a048999286846f165c1ae951b107e079412d85eb0bf219249c542359e8a396c1938f1682ef059c007808716ce53c482581e502ee38ea0f2ceab224505de043891521422584021863727ce08848d6923b247207b490c92210e3e05dc12b92e51e6e0e420b3c0870d4e010c00781670cf609740f282350a92442a11ac043010e0d8c17e8ea10dca08d438f959325c908d6021808706c60bf4353825d003e1b949b387791d4208843ce870b20861f5c2b7912900ca076c972910e83cb1a9c9b3867b06ba453478d85490e2d059e043800f00861b940b386a70e524d84a91416792b633a434586e51f821a9c9b389652579020e11a9022801f059c1ad800506be021c1498295051a098c07f8221008607949f394f1001e08dc0418553099629843448e3b261a448a11bc6eb058e024c05c82371c761c243c74237aa9a1e4488187130f821efc3cb408389c24644a299307242a1e144b8823509ea13cc4c08527213e12946138791010614242c08e44846b3a3c1938fb4801f059c1af81e529e20d6c002808705260a541468263008608d48c89453242a48943c2800f093a1aec47a88092392063e73882d91cb5003e021808702ce0d6c0f293e7046a32dc38b8221031e1a242419185001e525c1304235996e1bac48482c709a24dc20c7c16706b6010c65b871706be0794a788005010e0a4c14a828d04424644a2992150f0a063c84f9267130204bc8d1418fa7ce02542bd86e92a1e063c25a898083cb059c1ad8005010e0a4c14a828d00861b9435387290eea514c90a878503ca152482d84d5130214942bd909f2ae907960b3835b00861c5c48e879d223505ee7188f3d203e3f5c01c92e282cf07940bd93e7010e08840218b671c761db491c954d03da17ac49486a10f2e16840b34217aa3650c49f380870442010c0f682612b760064a32904a83db553497041e582f64f9c0438221008648ec3ce91232342525c3548b6703bb41d4130904b0032422a0bdc087008605ec35386e503ba38ecaa68fc10e52152426a81350a4a0a5c2bd41dd8d4e1b9422b84370e52470c02d95230e22564c9be417b80861b9404386a716ce1ca43ce822103ba23840bd87750e160bec18891430ade1f5c0f687c1114a51c428a84d1026a016c8e1417b8f3a010c3728087044205ec38581e525b105ee021808719d21a9c372822102f507963e98b6703ba010c37280870d4e1ca43ce8feb04420c443a481e483db1b94353872924de23fc95483ab291a09320f2c56f19d20a3c09881350a9a14642d782010bb5078ea098c1683bb021c35380430dca08848d8954d03ba1dd44b081db003e0094844826083bb010caa686e5010e1a9c39491d70f5e0774330846102ea25bc2a493bd132e164c234899483bb010caa686e5010e1a9c11085aa83b7440c3a78734831f413c2bd93dc82f71a2c693866682934a9c3a790d6826f16742d48f86812b) (ReplayFast.packedGroup 6 0x4702187c349078d045e2ff80c1022d0c362b3860511550c061228f66852f109c0d480d5052e501a17dc429280d0aae0d489a3285d0a962148baa854310dca9c928a852f464c0eb427989a650e2135c41d10b1099e23485b50916129a129c4690c06094a132c9131da5097698c87d88233036429983cd091a20ac418887f1172208406692db062a046212cc0312a25094e2458922849b134c44c42178b2a44e20f5cd7f08bd07963f08c0283bb4d2c99b8a5a83b7026c54741838df62b120bdc05b014905de2aa84fe82cf181c0d4859082bf29cc1e68188829306141e883c9177d03f6325906881db4e3c97640cd8eca466204dc7e11519025639890f6811f0f4457b408788464132033c2fb2171010e33f891d0d3643a433d400f810e003c0338043023e0a4c04a8368810703e4a6780b70a45010e0418095011e021c007806721ce010c972871e808702540418e3b0eda023c043800f00ce439c02182630f2e55342cd939d09c2026c9339239032a17ac2fc938b059a0d6c6dc89f309ea3ad47758d59130a3b9a04dc043012a020c71d808700ce553400790e70f221db411086e50d4e3974a7c872906b630ac6dc87a513e606543eb4083810e003c0418095011e003c021806721ea021c04d80cd0f3a525c3bc87d71cba0654520835b13e64922066c08700ce003c8739206812b021c0078095019a021c007806700c2010c1ac8bfb04c2546c21b87790dca3974394851f0fae17ac3cc40cda29a026e043800f00c20332047c087001e019c021808f051a0bf41b0868b0482048c7e1408f851a43dc329868b05fa1c4c14682fd04b243dc3458241002242e40308365196e048c859843501f9019e043800f0086019c04d90f7062e192432b80ed0292023c9418713172e0bfa0a4d0f70d5201849ad92831206079471d40eda1ee2e24030845b023a25444b180450d662394439819716321dea04dc087001e019c941806121ee4d6c35480ed202a026c6a540ed810e003c033928300c24d6c87b86a9207e370c6a54095a506546c5c4408f810e003c0338083a5060792033c087001e010c041808f051e258c71d8067012a33a2066d23f0291025684680ed1e4d019e11080670242189ca568f112341023e0478083001e021c0218ce9211a025406640eda95a4bc2066ce3b295a50c204ac00f0086023c674908d010e189c030870b09a252b45cb865704c1023e0218087001e0334148868b0106098c030816702be38ecaa2845b08ae0d0c21b80ed1eda098432994490e2613d412382cd219e02540478d8082bf059c0418087001e0184021815f24921e741a18e5d02ed057e043800f00c2115c076815e82cf020c7a38087001e01843ce816702ef448ca4b935082cf020c5b3808700861a2c00782210dca1a9c91f88e112ca199a0afc43702934d4489140ed886e48fa073d23716b9033617d8626811f35b40868dff1c6a38c40478e24812b365c6be8d771b3636146c9808f8cde0c3a041c087001e010c04a828f011e020c066809b8eda48e44f5931519d1020e0438095011e010c041923a811f010c04380952a9a0a5c3c8828f04c6003c11080ff00ce048404d808f023a1bac3138b3f06020b344c88c0b22063bac3cb85cb248e305c0bd846d08d6127c3f68fd8812b003c02180e70086021c00780950292018414887911496057c6dc80ed0eda09843cb838b288e4cf4584415f810e003c030829114961e44021809502920e3c3fd414980c2115c22d8ff919d20a4490380ed086e098204ac043001e0254073c72b09a24234674409596ce021c02182910eda1e5c3aa809501ce03b6aa6865304c9039e3b680432a9a4e74043822101ce2a7c0f640e78dca29ba04ac087001e010c91d86e50d4e397439490b301d9019e1478ce8801f021c0078067012a0a4c1b48067010e025414989d6812b0254033800f010e039c9b0935f0d4e1aac0a4815f1716412c2cb8b2712ea24cca9f415f810e019c07393610d521a9c02d935b26be003c8c0890312ea2c9c6744149810e019c07393610d4e196a073c067010e025402d800f0086033407395bb2a8a38ec8258597042e546ca18845708b61bac16586ab0d52469421c810b00421f546718561030613045b240e7810e019c02d82971496010c0078095019a48e490c85eb0bf247c40e440cd851e0a5c372824d09a20334a168e3a819b09348c08ef516420b2c6744095810e019c04a82931d42079204ac08700ce02540a49360812b02540438221008603349f380e70f3a468489194970d520772073c0cd00ce021c14782972246546c3549300819b019c043828f052e02540078043049a1e747f584d1052e0a3c126914d249233a4085890504ce09e204ac08700ce016c0078043019a4d8418b935b0cae0252066c08700ce0a5c903408380b60a5c5258791051e088437286a7049a1d3c77a80170141019e00780870086039c033808302be0f74066408382be020c9f38067001e021c021836906ca0bf4850923908aa05dc9f5415f8106019c073800f010e09ac840904b1b6e27da041c06701ce003c021808327ee033606695448107019c04386a704ba007c9b38043001e08840af867b01060da20afc067010e1a9c12e801f26ce010c37280e704421ca41358083aa9a3502033c06702be021c0b3829504c6039c00780432b76)))) (q (q (ReplayFast.packedGroup 6 0x551c6c492d080f3004c8d9807915ba004c9db820300f213440068a29151630045d280d507aa2cb41ac942c80f3004c8d987df15aa1f7c009877d09a210dc22c845717fa2e84aa2820306b206a421494410a2a3ec2009c1890026082c0da80790a46519cadf83c927b101e60da8013057e34ec1058b3b2b4e250429194672b7e500436a807915190afe009820b27a217e42fb85f329be183c69d95a708b2116c8e68b390a8e167c3ea8deb26d60bf41d9867a836b004c0da82bf1392082c4a0852313ee123450b42bf9676004a0dac013041650aa0a7c7b7001d006e0a8814f0fe5004e0c481b515c2569400d84bf2822213417f8a2915b22a2c62a816f0b72148441c882f2a1a2cb41818359046630c400982be85ff2b84ad29411109a1db418b8acf13a22a8c4a18945147218140b68341158201dc2468a950a460d64119834d00261cbc0a681bf02c62b9417f8e230e6e2f34360897f058a4b821a0c94512862a8c4e8876d0baa25e4a4c8c79152a03e456483c9048a0364731431795c2569425f9411109a05bc18b83410a4220dc41c88890d7a20bc440848f06062ca41ac823300261cbc0a6808b05fe2fac61482ad0f3606a42dc86050afa1edc1f643038a465044ad2876d0baa25e429392192b7a1e4c36289571af252641a492e108aa41cc3728302891f0f24a86858d0b7245645cd4341862e05bc57095a5097e504442689f5144618141a08a15001e1edc24689dd06b208cc00985210e5e20dc0a686bd0965123613183c900f609140538d6b120e4d9c5c48d74868327d4495892d0eda17544bc949918f2277407c8a1f0792091406f8e62862f5044543401b831206d43be82cd0886006c0078415112a23543f342bfa3fa1cba00dc1b515c2504442695a50c020afc00787b90f6e006c18b848d091e2a5c1a08ad0891f05b41e492b7158512363b685d512f256f454b894724c6526429c8aca862f16fc4268ae1062e12342918027091e12c41a08b8116862e4a258caf115da117c577448f909a15a445e88011872236c1a0890b162912360b685bf0792543425892b710564a345be43178eda2b844bc83170a462bcc581802721e2245a18bc5bf2a1a12c4415928d1709006ea0895a50036274c4268a2315c20c5c1a0d411109a0d64a338233069a004c397814d037e058c91682ff289a388c242852d179a1bac27e9592862f277c2df83c902da28041a08a1680371db42ea89790a4e4864ade879318f21b1449789f713be4b846bc83c9048a1b947bb40138036004c05089e4857f1804a0895a5139228ec52b95a5085603542b4883b1002219c46d890b14f21db42ea89790a4e4864ade8a450d8a24e42949590836b0c5c8889411036a0c5c30a800f057e12345ff8a27135e2f546308a8915ae26b45d181a924521e6c3dd8839105e05942608c3d0b1216443a6875f189649742478b2b079212ea247c16506b208cc397801b00261b244f291a501420a8c3fa84b720b112360c481b515b606d4a088a8d091a16fc24744c182ca2f547b78611035a30bc39785c30466543459542bf82ca49a430a856b036249ac3d48433289654aca1b838106fe2d1c160858922ae0afc3af88fb24a506d618b9111031206d456a84c1062e0594aa2816d079a1d94add842b0ad220e4417888116b20e9c1b6872107211306a089440836b50440c487df28822b74006845b2a8a06d4add43178312569418b8adb2b4a0c5c62e941128821234629848f94562e9c01388bd187d1236ad2845b14562b6c5d381b5896206d218bc317031111ae0068ab0862f504462984c128820c5c5148ad9174a123c2b4814d107220bc246950d00d614d45964317a8221304a20816d079a314c18b84bf001e1edc3dd84c515aa2e845128c510352249406a88e3223e156ca734317886611ac5d0900308564e8418b44c1a8221f7ca2083cd0ada13040068adc8983519c260456d88662d8c2354521a6ee14840ea455b829a01ac29ac53527511526310942926ed14be360942288c7118c23084c68a531c7497045278ede175487644bf897e2ad425f8b8308562eca291c1b508b514865c189ff01aa2ad228fc24508563dca28cc5ff0bfa30e203cca7b150629e403c86b12add14560b58b5911860742287ca6b001a28d227dc075282913163ef8bfc8983188ca2b87df07a20624a20954515ba31642138924897f12fc556842916ed12fe2139040897754342c688a0892b1ee46d64491892212542ae430789ea0c1a259c5b90af912c62df84a78ad2230ca86449b804a00640088021057d11ae570846b15a9123e56c8a8b0ad2230c73b43fb89f6537a15fc3fb057d06767bc819c8917188c867448785da3f6223bc01b207111ae56e87df15b5117e2f090611da510d63ab8396884b42bc2c08392881f14e46094401844a087c1c943d198061f7c60243c7844a194410f86630ec20e4a1d9c655115a25fa08bc53f022d03b649f80ed036d099e29782668763465c36742538a5e094a066c3cd019905261e78148875700bc9ac41bb851e1aca011c02303750e1613b917687070b844c5437b84ee42fa1b0cd631ded0d761388ff286b71b2c53043538b5a56243eb434d8eae4a521a4c75715310d0e8ec8c14868346249144327a63246b218ec75927ad0c5ead58f7285f706a417d431393124362188c61922aa) (q (ReplayFast.packedGroup 6 0x1024007452998c61ac461a45238ca25362290d21b149d0ed650583b505e20bd46f144fb9fce3f6c17a8e1889cb0bc417a8dda898b45b418244c1aa4e306a25fc111206d12a6353867a88cb005c5fd87130cbe1b9497044639e420bbc705446186924fc41a0442d81724f421dacf5305de38fa1a4c34926f5060e0c18adc86fb128c1bd4295852a43aa189c3d117f9096e189825b0a6614e461d43139892234c29f8c3685ff06c4601425f8b3e16a426684f5099d085e7cd8e0705d23ee2107c223043e3c4c67341f18f4653ea0cec01704464a620b9c7a317d1038e1778f1c810b4b0c22a8340804b005c239954d0c1a1744aaa4017804a005c89789be804b00943ef89ab02e6005a012c0e3136d005e07180251aa6005a012c025002f005c4df402583e200944cc819d12ba0212012c9910c9e005c270865d0e2219840718761004a004c00293c720620b1c7e382dd1c8507c600b80e312aa26da0cec017135626fc07187df136d05d60d581f7243900a620b842d0831007e3069490802f038c0428461002e19740148665004a195c327801f02ea26dc4cc90b527562dac4988989270200140ce89ab277625bc1be83b501aa0abc0068e46833b4eac4c48461010a42d449880e3136e151c82a8b3b033a2dcc4ca893b132256144a4419d810a19743278013041647342a387151aba48720bac4e102ea02144d589a10c1a52444ca84690c9e195c07186cd136e16dc0428461002e007c8478b3b1262028449d853d00ee368c3bf87852966232446588b10c7a085c254417581c61974327862311c2004c38a8f3481c705d407189ab0fc63552071c99101c62d9c327865d01c60bfc0098715002e0d7c12084e482eb02142e8932501c6021432e864f0a9e17448ed81751e221c443b6820f239e2f0c091932b1a3d038e071819d1275038e4988461010a097c18994a5132a01dc0f889910c1e25bc25f907b03ee47b44a4852d01aa108c07143138ba206740428017003e027c050854b0d96118a12fc93113560c4c29f85411332097c4ca4313935607c44c883130fc6164a189c9ab03e2264494e88db10020c4c4df93ab1312369c9dd8948862726ac0f887e31321097e042846108ca186495641f18026001469d919f03e22b8412f845522ba003c33286570c9e0c4c20489be84bf007c0148013004a005c5709381233e001432e86570c9e568ca7593b712de0ed413087131ca63b1c18f8eb883e3004c32e802503e20b1c68f41f1a33e004c32e864f0e25067698181f104060672102c44f001d06769d98661005206749d583870981067663b8205098a06749d98563127a0da425f89910cae007c12f800f0c8e11347b0419d82b6118404293b3002e119401486570c9e007c30c952b09fa1cbc2a2823301461b440ce44c58cba193c9e2865d0c9e1c6427284c518ed139632e8025058e0c12262c64f002e090449e8562833b17640ce44c182b61d4c1ca44bf92de3a140098005067a24c225dcbe317be11a45f044b18eae486c1cb448f8f5206c495290970805123630a88f1218910d611d843487ab4eac1ea43ed835607c489f43d5886207d40a1926087834f0451143b3953a36948828d6486b30d646d882f51cc10d6617882ef1b750d261a482f105de374a1a4cdc505ea3aea1a0ceb1263a484a009d3cd00250cd62f494da839708cc1c0837f0396549218bd3e3010a153478842ff88c242d404242bfa8921ca2009c013233e0afa0c0c18112ee289215fc01305fe082c4a0852328c20d6436a860d229a0afc90742ff859a110c00987af001e105444a88d50fce004c8a6879d0c361f2417f820b1282518429194670daa0afe17e82be85ff004c3ce861b0f921c1488c875b0e9607eca9683170692274c17f84551e260df432b890d06824684353872715960cd4552437d9292438a1a4c2cd0886004c3d7800f082a225446a82ff001a1fa21a0c47b00f2468217fc0130f3a186c3e4914d08b6148ca3382fd05fd0cd606c83350f0a329c7358e7d28e20c245af43359942387ca388b5e862f2d2c00940cb8cea032a181c00d14610bfea2f82bfab3e2562150d18525f506d6898897e83030df415f407988f60ed496a401380262dbc03c40e3a9aa540203cc181002646cc56a8013030201e48d9843722962b6c4a489d3128e399c51d81b501c5060616684430302003c20a889511aa01e43f34265804e310a0c0c3030302004c17f8771001e1edc3dc91b3086e2b84aa581b52a72115c426871d066e09945d08bfd01aa1e24214883b10ce0cd41218e750782168496482a1076a3a6a132cae1125a27d44ff8a1b1446247c214937704ca2852181c18105fe004c21b8ae1282206d48ae95392006299c52a893712e6363452180a70852158c53b8d9e83030c0c17f800f0f76004c8d9831715c20d041a480e3830a004c21b954b22ba54e480181810bd617e4a1b8b37123e25dc2b184fb01c50d2663b896f131214b448b4341836a0bfa18bc30305fe003c3dd8013126224bc4fb8ae1036a247c5008977122d0c0e17f8303109a2b84a088a8314d2295c2d981b512f629ea181d41113910bfe03c8c5d00264edc10184d1288216fcaa295bb07a2009c4bd8d56857f30b429e8c3a836b186400984372a96457480181810bf206d208ac4e5022906d6a1b884d1ede0e348ba87910baa) (ReplayFast.packedGroup 6 0x14007840917fa311c5b6871701b62b549e98a87174210ac06e8c5d079a10cc80340dd81b62b545d0842b01ba006c009807318be0014007840917fa311c5b687171cb24f4c54383990eae2d9c1af8b29274209041e48f771e72477416b8fae81bb006c0078013000a01cc62f840917fa311c38b8b6d0f6e10cc81a40db801e006c103807318be004c00289a708122ff472c843101d101ce0398c3b0036004c00289a7169645345fe8ba103120abc30d92771e6a383465b8687123a19a462e800f28222a1c1e68dfd05d203041778f93144a3c541af802c80e7006ca08801b2a5a2a1c56a816b01b62ff40d480730c2e006c009800508ae2d9c20b8a2503a220ec4338ba11c1a0abc19e80d5175e39b438e93ff01f2091c616920500ee35ca06dca8700e6185c00d8013000a1e8c8b483d50362356c6238c5d15aa062451283cd17420cf406a8ced1cf2272c07c4073803650440398bfd0c2e006c0098a8701b603740b68119225e4984698913d18a22b5437781a3222616e421391bb0ea620e462e882f11021d941e6818d074e003c1f286fa8233006c009800500e62ff45d082af0c2e383406e8a8702a2046400741518732006c00989a703fa25fc016829b0c9231741e68fac8233006c00980050ea60e3c62e83cd1e2a0bbc6fe40dd803645340c440db846a006a039cb4b0037036c62e871b000a006c0398ad516fe28940d5800f0f3a186c60d89a707da50dc543844707623cd488c92e7222e197c0c4870b0e0a53f43a58c3b18a216ac3b2816d0c6e2e842b38c490abe166434d8119167a30b206dd19f003501ce06d8073001e006c3ce871b000a306c4d382050d8e3cd49738bfd0e16197c61d81a90e3a445c3a58c510b562e8462480df0c3e0f9c2ee40dba4ee006a039cc1b08462e8200dcc5f1836006c543951902b6289400787b91c76101c22685d903361db45fe8ad509621e4ca9589eb273a1d1ca0180791d15006e62f8c1b0e421ca40c4841f02da317c395871b1836269c4d289a917fa06c43d48ba10e622b540e58e3b109a31442dc860502fa2ca49d08a6d094e0614a9994f3207a312406e80db034a01cc44e91630f6e48e4471872526ce1c9c0a8801b0b2220440618df680e705b44178881031a0e8c1d480730ece1fe20c2c7a9107220ec440886707460db42018331247105f656a871b000a2e843d4818902da1cac0c2823305820e041f7817d086a51f4512821501aa392c03c923882fb213462885b9031205340b1838d22de267c415882d185a200435e817d0ad254cc61d8a2524863122160c391072605340b28737259631420e5c7310e3600145fe87a90e52062420f8c5f0e5606144d392a52896126c160851f1c76072c10a8edc8a3f2b545d081891652521428f47318a1e2ff220fcc1b083e2e82394cc5f0e52306a395cc1b078a0624394c4d117fa1c86203800e8e37306c38d8c5f0816003a38dc71b059a306c36391f315a91c6e60d8bfd080a003a38ac41d107a2d12363c00f089a111c87c861b225e1d4c6288c5d09a216dc0c48ba102de1b1c5128569107220bc982814d02b64aac54346c7a25e314487c875318ba16dc39b861b0d8e2a1c2efd305029a36a42ef88e28e2343e45e88687123a165c5a646c784024512287c97d1c750d1e9878004860729ac2048a9085cf00b4009800505ce4b0c3758a6284b31a844b342379b920bac6e9402d80261b1c347824100220e2c1c7800503822dd4a5f820b28a2003c016823500df01bc70782d11bf501be17482dd1f2100b600986c70ea60e3c0e092610d1e090472c94bf200a082c388850f26e6003c0088b7528a200b4002821d07ca08d43648237126a290c4e3806f068e3e4c7528df904b204ec05f912c846f004c363868f26e60e3c0e0820b001e09040088b75297e51440028753200a1c44930850f07ca08d436482371bf237f41428303148d08de00986c70d1e4dcc1c781c10416003c120801116ea52fca2880050ea6401438892610a1e0f9411a86c905d23e4c7528259104e2f2c11b8f568a1f143c533471180261b1c3479373071e0704105800f048200445ba94bf28a2001411a86db8db61b2636482e905a234ca36dc71105d20b7436d4711a2560b446fe81871b791bee75181871d991bbea288f508db73e4c0c38ea48da7386416e8f9a8d931b2469a46cf8daa41549f246c985ba35ca363c01308e61a2c120804927191aee7fe878320511ace82a87148d63439447b46a984660e42117d36f045d1236378853c802f005c24641cb802e072a150c017054103c600b80f083bb005c0ee41ed802e07b2351c0171dbd05e600b81788cd7005c52d4669802e4b82333c017226d199600b906a8047005c0114661802e4cba32fc0172341197600b90e28cb7005c8814657802e3a2232ac0171b19194600b8a988c9f005c6624649802e2f3a31fc017248918de00b94b8877b005c1de4611802e55a20a1c0170285024600b80908b1f005c2c74601802e32922f0c01717a5173600b94088b87005c9cc45b5802e48d22d7c017272d051600b814481df005c07740e9802e03a22d6c01724f116ae00b925c8b27005c8c24591802e35e20acc01702b1163600b91428b13005c86c457b802e42422b6c01720c5156e00b906c8a9b005c8234541802e410a29ec0170ccd00ae00b802a8a6b))) (q (ReplayFast.packedGroup 6 0x334c3de8cca8a8b17c42f785451986345a24accdb0f6e125223bd05908ee454a0e1c591038517360b18157005516260ab816303390aee71f82eb1c2d047e14f811f06d1002e869870106e20dcc0058643057515360298733111d0d6e1ad8c168a8b34a42fd448d8d361232285c38f07ce44aa255c80f0755129e40088db107622fc6c5858b23950ff624f803b0cde13a41fe449989ee426a229c5d50ab1091e21d82470de910ee00d853f1419091e00d840f048e303a207c40f141910c662785391459102e00d9425181d0ebe56d87e515a90ea63b4869707510cce285825311761ed455d430f8d1605f217dc5550c16068a14bc68b0e99076e33a86fe83af16d43c841b786be0f520d1c4ff09fa1a2c26b817c8333196c79840eda2e607f204dc16b15c901960328a3b02ea003c03cc065147601e404d8a8f0812102c5348a73086207d4076409b80f2019451d952d14e6101453484a7036d01e60098a7300ca28ec03c8a8f080e1f84534897d151901e60098a7300ca28ec3ce861b0e361f1cab2801b0fca1512032c079013629cc03292910035019604d8a7300ca272403c82090c1e41ec0ed409b833229a403c8a8f0026102403289c90136062452b82fb1116225c0eb80df14fe423c007419980ca2724103807915c212aca20409b80ca48ac4e440658332006c032809b16de062204dc199003601940098079151e183c105941f14d20a5c52b40658332006c03c8a8f14e6183c52b907f08460354032840714d206c43d484d1031215a441d88670fc22a343b689eb0e3a0ccc156930508060e34116406594ae0354539842320fe01e454781a300ca026a0d1c45324ae226c0d4880114d253cc96740658332006c8f685d10c1e41ec3b68a7320fe03fc7d28797034629141b490ef078633bc6be818900ca09cc7b141a38332006c11687470ba21db43cb8fa523da295c06a80ff039a24e429786cb0b6a16243348a790e4a453c53f855d194649340d183108333188c03c8a8f0332004ca20800f15c242da0ccc079252229ca03cc79d0c3601e43ad87c680f306648cf8a8d14e60c3c38e807913921bbc8cf8a8d0c3636849fd93e9211e1bf439b8a8314f229fca3c8a7a80f324e41878f350dca163438e81990c3629cc3ce81cd01fe0ebc00d8da10cba1d2c393807914ae41fc53f8a5309321c5c53d84d30a6647fc92c816f034606a40c4843b14d1126652980ff04661acc64e8e7b29960834a4e82dd1cd90ebe0cc919f151a1f94539430f8332467c5468a730f3a24e4a4b8f352246165c0c4865f0b3e16343d68a69080a1f9400d9067061e27220ccd14d031205bc5a58a69035207ec20b8a57127249dc79a86870e960ebc00d8199041629e48e888850a5a1c742d592cd14fd0ebe897919f151a0ebc93b874b1e6a1a1c5a580130c361c1c5348a57055e45340c4816f03522a0c0fd8417039a24e4006849913924c2445e80d52546391c53f8a7b0a5a01e426a86a289333cd493b8687233e2a3452b914d03122d2c534801309324c8c99091230dd216a42a681d71072220459a93cf1489153606780df0a5629fa24cd19f151a003449c85cd24ee1d2c79a86870e6e2d2c009861b0e0e29a452b82af225e2a0c0fd84170f3a1c0c2a6858d093207043ea8667029a0e3c38e8a7f1bc2478c06f886511891bbe3f2801a8a8b1d4c546435b981e117c605409d813a1b2cab5835b0f2215145b842cd859a1c42359c2cd0d651b3e16686ee8d530b3436740058d520012262c2cd098905ce16681728e9b0b345a44749859a47e2232c2cd08c9148e16685228a430b34290448f859a123a183c3070009004e0098004864f0b3419340ed859a03b212ec2cd04b91cd61668bfa80870b340214731859a1f62106c2cd04191cae16691ae885f0b342174729859a4dca390c2cd1e011c6e71780048e330b343ba4249859a0922326c2cd0c991c5e97380048e274dac00246618cc20012387c2cd27151c36aa880048cbf197c002470b859a4ca2383c2cd1c191c161668cb68df70b3453146c7859a563231fc2cd2109189e78680048c3f0b343cc4345859a0d122eec2cd28a1166616686268a830b346b84535859a2d3a28fd4e5000912ce1668e6e894f0b34958449b859a2fa221ac2cd27e9024e1668092884f0b348ef441f859a24121f4c3e900090f9e166937487ab0b349bf43c9859a4c621d8c2cd22d90e8e166911c87030b3485c4367859a42b21b2d09900090d8e166906e8663150400242fd8e0e001217cc70500090bde17e800485930bdc00242c785f20012120c2cd04810b0e166836285830b341b242a1859a0b0a119c2cd06cd07f6166871883970b3416441a1859a0b1a0c6c70d00090616385800482fb0b343894151859a06820a1d10100090466387800481bb0a8400240db981e302c60988b7182d01ce31f91528037036c0c4807318be006c009800509a214d45fe40db8036037456a81f50356036c512807318be004c00281c127a230ec38b8b6d018238dc2048bfd0862050a06ec07318be2e8400d8013000a036c512829717fa54146288605023210ac06a80dd150e05b40ea88370d7a06c419e800f0f721edc259814d0392186461d8717018236ec70d81951c7904665d080db144a01cc62f801b0026001414b942b17f90376a08801a81b7006c009807318be) (q (ReplayFast.packedGroup 6 0x341c68b8c8f199613b43c1827516390b8e58c8389071e168c2cd82e30a161334a4f82e30b36168c58c838f0712142c26682990b4a1e5408c842f0a6a0bd41708d131a3a341c68b804109da1e0c8648b1d04ea332a29acb19071e0e24171850b1a32124c27e90c90081142e342853489272c6468683891a0233441ce85a50b4e0efc1c785a30b3613343ca8cd51a520a643bf8afc885f2c6417183890b4a169c6478c8b191a13f402090c9077e3f8c64242e396320b8c3a88589191e325c1758c8885c716942cd8b19071e142c2d184cd042e010402481190ae208ec249828f033a0b8c2c4842f195d16262c48cd719dd162617482f519e9142e10b80410ade1a14246859689fb0b7c16e8c9688df33bc67a82f519110e0e01d84ed07061eaa217d3230d590f5e356938885cf048427681fb9a4a1ef46894121991e1ef464c40898be617bc2b88089024202f401540cb815e032a08cc5f30bce07242f785e70a060e2408c838f043e15bc2d1859b0d161d440fd84cd0b5a14d4375829d842e01020fdc119071e1d440fd815b071201242a8855309c2127410f8571053a06ec046949f005602ac10b80410b12243c3d782e305ce33c467b8ced19d633cc33c803b0e5a1e0c23788a70e750b9e1748d131a3a328c33c810322f10b8e64c8c91191a32246428c9518fe19e43c1835c842f085c64782d11911085e16e82d319dd04660fd8551043e17cc2f7856f0b4a179c2cd80130a0604643308f6f071e085c16bc7951c75085e35f8e3a83f717bc2f384fc836b0a6c3cb40e381c603e40da818f215621243c2943e836b03e40da878521561d8416e883e810b00fc38180130dde02140fd41b58e220b743b541af906a3c6417782d6807f004c01f81af247a517410b41af807e088c00981af0c3606d42ca8019002215ec1c78217a1f2107a0dac03f00261bac0d7861b26421a1c22b90f9085e06d20fec2e306ad06be01f86eb00261d240fe868b0d0e115c217881081e7469c30d94bf039217cc363403f9062004c079875b19d2211c1c791a70a1600fc6fc81c1040e4014345820f247a4c8c30d802d2942204c131882b00ca1b6c11c83e70376085c2bd8717104e19bc0278315298903ce285803f106233a44238013071e0e2c0e082070416479c34582e9247a4c84991861b05ce1ba40e481af0c8249c41eb80f28c833e640c0924f04b50f5e131856324e2023403083d68a1720c46748847071e07040a9c20b001d00fe4188ce9108e004c1c781c1041600fc168800e807f216c4188ce9108e004c1c791a70716110c7098dbf1c1e04ec1f2923d0f5e00b4a50841104c63854448875b007e21dc5a0882911b20ddc0a983cd0c76190428586b50ea9216e009883119d2211c1c781c104160b740074847906233a43458013108e48f4990861b10b6219416e82d319de437c0de8ed690cb004c91e8831108e33a434593210c36219464490df037a3722432c013106233a4423868b10b648f4990861b05a2323c86f81bd1b99216e009923d1062211c674868b2642186c02090df037a371c4188ce9108e004c91e861b0d164c8402090df037a3b2c1748ece90b3085c16e82d31fb5211e00991a7223248f241eca81146e00345424831802620c40e0883d071e4f2491e483f85de395a41ec8310fd920d644982dd05ad20c622a81fb247a004a416ce1505a60ba47da43d799d2004c17482dd07b201bc7cf8f570d320f5a1ecc2e905ba3e4a1ebc0130d92110c1ce933f10a6221c1eb83d90db61e041c78e08904f209c6f6482b9c2a0b4470148139026382a3aace070eaa38d2413cdef05a237c2409ce1d05a238e216bc8931c020b5c6ef42e399120b8c641481187260fbc4bf47f99f6e246c7ec47f5a15636ba231d30708c60b7416b8de88fe70cec50647ed8682004a388c7111c491fa67a78e3d05de40623ecc18123d2096a3e4cedb1d9a0b746e547bfa876004a3ccc60f0f3248723d8c61927a21e6697e81af05411e3e296825b20b206023c5c77b04811dfe686827519a11dee02481c08cb7169c2d185710cb51dd62ce85a100d10a2e8148d9905163ff23b8ce3f05ba3f120c7c18f0ec11d46345804904811396272943c81c7485407182dd0ea11dae78a8dfd05de3eaa3b4c68726451d9e68c8c9705de33023b0cdb31b620b5c6da475185ae3792398c6871b41126e398825d0fae0ec42d28d3e87ef024c1fb849a8e9f1d443a7475f8dd61a2c0fe475b9bfa38441688e248da71d6c17482dd0da61e147c9475b8eb638441688dfc8eb71c5c3c2875585a238623a8ce410f0a13962728e2b05de3ce23a7ce41265a1e14a1947178f0a381a388cdfd05ae376a359d5771ff61dfc800449b8126126c42d82a08b831cd4a4640e381c6381a2cac6eb0d650d661ac92108a1b07cc81d450583561702253c4d30a62108c06f84a703aa14142ca850c8e0f11340074663a5ee09420e1c663038514a62948b308dff3d2c16746fb84ea51fa246c223091910be21780128ddf1bec00946b38342004a0fcc1f926051a8e37e8c408123083c04842c58ee60b12335c25517210a7614e8a0e8ccf1a8c0bc4535880214d20a4cd310cd5023e0478a3f02922bda16ac04105aa0b4416f8cf485ab33bc16a8d188293052453a465b80d200aa321ca0513890b6e7ce80411a320b6c65f462399a2) (ReplayFast.packedGroup 6 0x15ac03e8ef70be2041c0a180130bde16942f3859b197614043ca85511c75041e00583370232162408382eb191d046603e85a50702002c19b856b1dee168c2d3859b09ea085c0208caf0d86133c14783bf023208640c4839d19f60ba464542199a0e0ba46464119990a0ba46654107866e02262c48c96801701f42f8856b0b4616942d385e70b3602240058381224a041c1b0850b051a1f2c6868d0119aa0efc10c8cd0820f01f4044800b0702098c24e8cf719da33ac67a872d042e010465786930d8633cc3c1866d0d7220cc39d400b8ad63bdc2f985f10026050c0838ced19de33ac67a8cad0082100c1f28be70826220c4468b070786002a083c56b1dee17c40a185f30b4616942cd8361059234646808cbb0082100c3ca8cd507ca301a044c56b00fa3bdc2f885ef0b4a179c2cd86f90f9602246838ced0232004c083411985ea3232044c5f10bce1be43e5856b00fa3bdc34885a30b4a169c2cd80890702449408c850b0a820a3426783bf0aa2086c17a800e843732646458c95085e321210cc39d17b9046637c846e81131be40448118827b449471d4119802617c42f387cb00fa046465d8cf70b4a166c3ca8cf30f06308a08cc0130be2179c3e5856b00fa3bdc2f785a50b36041a044c0130be2179c37c87cb00fa15ac77b85ef0b4a166c0448107859232ec38982d681131134677407d893a046458c838f05c6004c4418493020e022409e807d19e22f6409f84ed191104fe6088b1f079e056c53e407d893a046458c838f05c6220c2498107011204f437c85f30bce01f409f8287050a09b42a286230d42278c0eec91918f904fe03e811916320e3c1718883020e02241738b1a80fb127408c8b19071e0b8c4418493020e022409e8013093a04fc2258d13191e13b403e413f8df230445898287050a04fc6488d2118ea130c26d413f89ce13b46498c950986319a09ec0131a0e33b46848d110f7a32342768c1100fb2c7c1a5807c820f124c1718b1907120e3c24e821f0be215bc2b285e70f5e1f2c1988cad0d26010410d81071a0e33b46848d1118ca33e4646845d0cf21cb41f280af0076104c448888d10ee42f448888e921a6002c1bb84710e761b8c37082b5027a04fc2ba87650bca0c2c184887a820f17c458c838905c60e3c2f387cb043e15bc1988883020e16942d383bf0026077435f84c883bb004c2d2859b0f2a1322083c5f116320b8c1c785e70f9632b410f856f066201242d1859b0d421902044c49305c602240208cad19ea2c646868d1908960e3c69785a50b4e0e2410c83bf1106004c2b5895b1a5a041c585828704b234a2083c49305c602240208cad19ea2c646868d1908960e2410c85a50b4e0efc4418013071e166c3ca86bf2a92278c6548c7b06360a1457540898b4a169c58c838904320efc1cc849305c6220c1c78049043e0ab408380891a0e34446868cf90e5a0f942a18373044e21e4687885f056d041e67b8cef19d60f94005934e81132c641c482ad0b4a169c10c83bf05c6220c1c78049093a087c2d1859b020e34640ee84cd098e022411e81ba83bb0ab42d285a7077e17cc2f78571044e1a8487b80bd03ba1032083c5a50732004c024821f0ad6166c22586e91a0a3404083879519fe0a1c5854107855a16942d383bf0be617bc2b882270d42340c87b86df017a077408346e988960f9400590fe84331ba410c80408dd3124c171888300262c641c48cad1a3233d46868d0108961ba46728cd08dd3168c2cd937926be13322a1c5a30b361334263808900b625446594219843e046458c838f07120b8c441849304320ab497485a30b364de4266944926d1041e6378c9f050a041a206cd13191e31cc68d8ca3007602bc142840d100e150a320c4cd098e02240ad81ba8433004c2d2859b04321e5413884c982b6023a138c5a50b361e542f885f3055a100c2b58d0719da34446858cf919920f941388b01160e1ce45824219855a4ba400982270b2a130c2648c8d19da34246888cf91992343c057845d0cf21cb436f821910c61032264c64109921ba43778c84899317c42f982ad080633ac5ed83e509911bbe2f885f3055a100c22586e9198e333466783e509d22f82374c44b061209b457546b599c2071a320ccef1a0e323c6658d1b1a2a09b425f45958d6a16546778c8f199631cc3208d1a8d6b32346768cc918e2343c320c0af04de24022cac0130c82165464546418be217cc156840307ca19042258bdb0991190657f8bad17b60e741428c6a8b2b33ac6378cc71a0604342258a9289932bd45d683cf02b62962249c2e3047e220c0098b1907120e3c08c849d043e17cc2f885a50b4e179c16482f70082100c3e5849309920efc0658d191a1a340464b8cd107ca0e745d88af509b609cc2618c7a899317cc2d185e70b361a849c48ea106d213241c1c12f038d032e1c18d130196323a1c1c5a50b4e0efc2ca86410f7a1b1c1c18c8b0d6a3212363ccfd199a1ad61f2839d1771190669283831931165664683831a11124e58c838f0be2179c17182f70f9617cc1c482c9080601044418119093a19042ca84928c83168c2cd84cd0b4a17c475087d48b2b16942cd879504ea14d41c18c991916323464a812107ca1e0c60345358b4a169c1df859b0f2a34946848cfd199a34843de842f873a1e0c5ee42758b4a166c3ca8d131a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x41c37f41199faa113c7ff41078de21b9416740cb889e5722047c5d1043e088c04790552b0e032a047d55f2b0e088c10f85d1011e4c94065d2750609023e2e8906716761db4032892f128e266c0f58992811305947b7407d8ea61004324406780ce17c42d286770195019e2f985e7039201f42b5800b215e019c04785ef0bce140c61c81070b36022414c812d014e064c3184089809204642b5800b215e019c04785ef0bce140c61c8107043e032c09780891fde08cc1b482c928160a3408e4089843e04840448233059104861468368823315ac00590af00ce023c2cd85e700fa17bc2818c39020e04642ae812f0c61046603e856b001642bc033808f053617bc2f385031872041c2a7836880fb15ac00590af00ce023c2f785e70a0630e408385a30b4a169c2cd85630ab23094295807d0b4e166c2d185a5001615ac857808f00ce17bc2f385031872041c2b18c250ab214ac005856b215e041c2f785e70a06156410f85f10ade16942cd87971c764eb42d5410789b6324464b84e71925023ea4f82f70d16087c2f8856f0b4616942d385e70b36165c2d59323052e12a43e3823305860e3c61282391a62196a033cb1900ce0bdc1c785f10bce032c04786e50f8e0c3a065c5f30bce071a047c21f00ce527c02482f70ea20a3404780cb011206542d285f10fb902262f985ef0111032e146829b05ee168c2d28caf07921ab2047c389071e17cc2f885e708061f1c4874067820e019a044c0bd0cb5019e0338d010bce17cc68c8089008207248648cd1024234341ce82c9043a15ac00590af1a4611741c781190cf21cb404783df1a9e21f443c885311d6032c36c83a3195104862b786990d2e34b469486850919032e6688055001616942cd8251049e0cb4131877f1a5a14841b78d28811f1cb41ce83c9086a34b46548699065a015433186d91d4d022668c8d011a1a15ac00590af1a4617bc2f385030be617c4156813d07ca100c009844d0975019e2f785e70ad6002c85785030be617c403390c90082100c09e8b19071e1f2c04480af011e1b746898cfd03f61fba047c28d071e004c8648041007613b40a18d07027e1ed468e40898ad6002c85780ca80cf023c58c85ef0bce15ac00590af0a0617cc2f8806705920104201838f0f960224065cc91191e322c09083e517dd02262f885f30592100c02085a50b4e0efc2f785e70ad6002c85785030f9602240658d130d8e3422065c5a50b4e0efc01d84ed0286505c5e440898be217cc16484030ad6002c85780410bce1f2c06580af05ce188c0ee802f03f6050c04489e11a0d022601785e70be60b24020800b0946050c2a28d1b00fb0a6c47e4067811e2c642d285a7077e17bc2f3856b001642bc28185f30be2019c03e8089071e0e743e581db05ea344c63984ed17822f24251850b0a89076e2b5800b215e32440908bc908d22f12047cb190b4a169c1df85ef0bce15ac00590af0a0617c42cd8299071e1f2c04783e70112148413a811905ea1ef410d408f8532023c1c7856b001642bc2f985f100260b240208403019611b423481db0286322c09083e517e9076e2d285a7077e002c6838cfb19960e7457c8bbb079e056c52e4143815e42ec406881721a61ff45c781db07ca1ef4682408f871e01ac0a685a50b4e0efc2b5800b215e32446898cfd1a4a333468482f50a6a1ef41ce80130d5e04fc5e284eb118d022664682f51a0d01f667d82f51915019e66582f5190900ae1e08c168017002c3d7807d009a15ac77b821f0b4a169c2f3859b01120e040098217047a13d40338041044e12f410c838f07121e540158271077e050c047402b8be615c42f3805b00564c5c35a85e70287064c0a14227811201f411e8067008215ac77b821f070215bc33084f5042e17cc2d1859b099e089c3508f6f0b4a169c1c483bf0b2908f603e80890702004c00587af0ad63bdc2f785a50bce166c65d85010aa208641c782d6843301f42b58ef70be63dba10bc07d0702004c2b58ef70bde168c2f3859b06c24a241b4411d8b4616941eb408980fa15ac77b8089023a0a6c0488233110504f627e8d1905c2323a08ec11d027a01f42b58ef7042e32ec15442178bde179c7c4411d9106002c3d7890f0539022658c807d0026002c2b58ef70b46166c1c7808906c2415400787b70233326417a8d2e81131694009838f224a01f409e800b009a15ac77b85f30ae2179c08c829d01120244154808d033a416c0e393130416003c3db8c9b215632aa044c1190b4a169c09e8389077e0e3c005811d294e188c04487bd27f2062209ec00b0ad601f477b85a30b360a34148828f099e13d409e8013163216241c78121192d04f62f985e7039215ac03e8ef70522168c2cd828f099e154400587af0b4a0e3c09e400b99be002a0a1c62f1c7504762d1856b0b3601f41b08381053a1b0c6574119843233b2005c00b020f0e2458c40918b46166c2a9947a801715ac03e8ef70be617c40838143023232b402084030016341c67c83e51809002e08c800b066e041c048811d0026220c2d2859b0f2a023c0ad8394823b32b4020856b00fa3bdc10f856f0cc20bf47d182270b5a1a842ca8394812315ac03e8ef7020e0464656821f0ade198427a801300160cdc02685f30ae2168c2d285a70bce166c1df82570d42095401584cf262e0cfc08e80908233) (q (ReplayFast.packedGroup 6 0xcc8d8915d0f4a552c376934301b6075c38f85f90bd6006ca1b870701c646dc94887e3040247642fe85f50be21db46dc8075054e06240b68d67256e14b421888cf01de5682153cb371b0d036e3ac954b22ba1e9401991b126860a9c39b801b01e217e42f5876d155e47643ab85ab2162003c15a8c2118261ee415b8585234e05343cb838d0baa109428692d10982036a15bcbe50852037c74d932b03920e3c18242b5803617d42f587e30522006c627852d0a6214048bf4291852248b2153c6810b850a460a691a6840345742f5876d0b0619449eb41378f4a1bb42c785b511f903c63b6954b22ba1e9401991b10522004c9a182b50bf217ac10081c703920e940a682f7001e04dc55781ef0e0e038c00d8079286e055c3cb90dd0b4217542c2850d01e10806019800f026e1c1c22780e31f9907be93d8bfc826f552c8ae87a5006646c4148801326860ad42fc85eb250a552c8ae87a5006646c4148801326860ad42fc85f50bd61bb43b68201038e07241d2884d286e055c3cb85a10baa03c40978123026e3bcc15f40f1842a07bc1b4920501e20a8e25482a68403552c8ae87a5006646c41488013268617d45578ce92656080429681370caa1302100d15d0bf217ac14881c9029a071caa587a5006646c40099343056a003c376876d05461434100884d0f2e175415b87b70f760b3c91691d8859f29c455e8c15181205ac572806b00f6178438f42b7983a306491687370f210a8eaa5829119d245743d280332362004c9a182a324e6063433085ab0a4e1582151d54b155e4cac8ae87a5006646c4148801326860ad42fa8137236a0a8a15ac67f0b8504de29281370b550a8e01991b10522004c4c182a30e3d0a468d88290855b552c55783c906090a46aa6846484eb15ac30983f684e33e6416e8e1684b321643aa425784ae096417482dd1d950966a078ed684af4a5c6e44251990232c41748cb4817302e400885fb047a002c2b091e4846f08dc7768ed905d2374a11bc25105ea08da128ced705da3732127ca23107a009c568423d89e613d43e6863500164902116c52d09fe1e3a113c5e90c3249c210dc40f003508662b0855f095e084a10bc0530e6653ba109c6190a0507fe092933c81171764297406982da022a030c60f04124bf40e385f30bf201a40ff877b0c1e082497e8175038e17cc034820f0ada085c09880610bf207fca4d83890425085e10480690c1e071c97e85f30bf207fca4d838921062cec6228175042507fe30e9471133901a63078209038e17e40ba92fd03fe01a41108225042507fe1048fc280d34fb4a4d806905ee0e3c0ff4213a0ce167ca2794ba83ff0824307908300661b540e391830dfa41c4a0081ff0a523bc43db87b91dfd07fe0ff902d205238d480f86b31a8907fe771844d1dfa3b9477d87bd184501a6104860f066a071c2b6949327da17e40ba92fd20ce18cc2ce85a1025a049c03481ff1da242820ffc95b09520c120d7c1af112507f610f8223059d07ee82b87d703db1b942c641df8efa49220eec883054d050e2fa85eb0e7e1bda09fc82d105503d62d480f481c7111c00740a188d62f7204bc7e9012e0bd41788dde812f47bc79d408f97a21b3a00ec5230e9a05e200ac097002a007410992d3007e023a00ed5a928c2115400e8015011f192c3df89e71d4e004a00ec9e70026107c00a867f0d1600fc0ff80130066082c8e6854701c500560098033011e007400a821f044604fc0a1881f20aa0284a3982c128c1050e01f8304827f00cc109894f25a60f1c307803f241d023e4f381ff002600cc047860d241e44ec891803f083e41544a587c328c211548e88547215204fc3fa81431ba104fe09f81db802629240a1c7850f9104fe00990ab1c9a0b74723408fa8c2004c08c808f027e050c0ed808f20aa04fc00981190fae115483890af2b31076e3e895a8828741543ed87d508aa1bdc83890ae827f041c0098305023305f43a687a70fa9023e047803f060a041e4f3801307921caa047c08f0fb61f5422a85f92439023e0098541167207fc307820b0c6648743c5877b215215b41468774806734ec2e8803323a608b404781070eae04642c885d10066474c297836882331db4329866906d219ec83981b50609041e307907b23da174401991d3045a023c3b69325020e1f6c91c81950f4e079c2488590820f08b4047872501971c9c2c840a7853e1e5a019c60f006626742e8876d0f2e08b4347808f0ca2029c2e8862d0066474c3ac8747019614f4486869b0d3e4acc29385f5215e041c412852b0a061572083c0331a3d032e3298669091a347a053c033045a023c2b785970f9e1a045ab848d020e0b54441800b11f900ce01985d10eda3e1c116808f264a49d43a18656806704fc0ee861d028617440ed862d20f61db469d91d3011e1e5c2d78f6d03f6157418384f11bd607b435086c12566077c59d80a70066190c4e7833f1a8500ce05380cb0066277a065cf33089e1134791915f1ec100ce6db80cb089a3c8c73c81191ec235ec0198fce83f7023c2d785d10eda1e5c82a858f09be229491c41dd845a07740f5c38f234d077604785d10eda1e5c1169239121a1b942c841db8bd63b1491c419380ca05ac0b689cc82871744116808f0b2e141c574413f8ba21db47c3822d0ea6119209ec1fd06ae0ba41778cbc823b) (ReplayFast.packedGroup 6 0x2046cc805101623eec1648fdd0636544440e94cc8103087c022828f01c100ee01d8d9901023f74ae1805b8416016c16a8a0c80b73ff404084511fb900ee10580811a3e054c02d803b1f01016e0628e37008a02047ee826d05aa3464147805b037623946b785d7093a12e481490210cde4cec468887119b23a540ce817122e100ee0a98e3701023f740d9884f101e08c474a8103015a00ea118c08102a606cc87288691fba0c547fe826d1cd24064224834e83673f7434c8ffd04da321c99c90191cd23a520a9c0c501023f741f390290d2a054c1478ffd1f0209bc74a81b3206208c447690e5190e092c139d0191fda0fbc21a41b3818a01141f390291ffa0a3c7c0826f1d2a015c0ce82d5071e0e2c0d98ed484df031462d884f10ae432c468823120620e3c756838b1fda0e7409d83750c761e141ae415381020b541a28fdc81033bb4062808105ce0b22064c2d50465020613680c51f76032414c829b051a3ff46cc90291f0254740298321268a215442b880911a2054c13790210cde128c35c80810d763ab41c7903084df09b4062804d0d220a240408ead071e0ada0a9c0c51f76032414c8d99051a3e04190826d268a213c39e829b1dda1b7c2708e37015e0af40a9819513f23a520a9cfbb064209b49a28853110e3ff4062901907c60e7c1c5838920623ab435d818707b500ee01d80c481933bb40a98292818709b448080af1c6d00ee06180c900761384822902084db09b41378263050109be13680c504e609bc1648fba84df0314136826f1d2a09cc6cc8e371032218440a83aa84e7098c16a836b02a61e2c342828a84db3f7413182731b323ff4143826d20524d747c042739fba0a147fe426f84c609ec6cc827304de3f72139c27b1b320afc8738f8104e63ff215fc27b05150a0e15a836a84f7098c06282d5008a5114115cb3b001d03167a180c50456098c13d8d99133a0a0615f829284f70a0c13d8269050108ae4ce8eed018a08bc11582e785aa054c119427f8c52003a117c6990d2a09fa115ce37018a3d0c115902921ce3e049a98ffd018a08bc7a1422b845636647a18cb91ff90a4e16a83688457031415a811f20520b541198f430ce203147fe82b505aa08ac42090e506d20a4c7c086b10fe254ec7dd42819fba09fe81490e71f0108a61148f42845f1fc4710420b801e082c77640c59d2a3d0c71b899d060a0314117827f1b320ad416a823306d254bc1318f81267212ac427427f933a08bc16a829f05cd08be4ce8f4305aa40a4117826305060b9c6cc422f84fe40848148f430ce238dc01c82811b32040402884a3045d0a064ce82d505020a4c173c369057f0b54adf800e85033d0c81486711c6e00e43cf427f9e8640a43388e37007226747fe828104fe3664080805105ce3ab4175807f093a0afc2c0903085d73d0c7fe82811c6e00e4421880485cf0a0401c8187077254f215fd0291ffa0a0434a86710d764e0c5bd427f9e860b5402384b928361e7a062c2231d2a38dc056871d05aa409c082850904fe3664062902907fa40840238ffd05020b5c7c0829301c311dc4ed40c584fe366474a8e37204e04142848039015a53247c08055065a038440d880f057e408427480c4857f0afc7d1427f9d2a409c2848e37020a02b438e82e7205209fc74a8e37204e041416a902109fe284c2749059143109fe813868305d609fc7fe42eb9d2a346416b82951f010b9e33886950506129496f42e3894213a480991c885bf01541968f6885af01541968f7485ab3bb4167c209001d001e18a903306a2001cac5886c857f459400742b78d6e19b48184289893a128c241902084df09bc1448f812a9240a215ac015001d0ab6969860d1b1e1da490742a7843e088c1a0402387920ec4353802284030e3c67486eb084e058e1c78ce90f82038e09e820c80e712d40398180818f2caca2b80130582081c0168b4b08c102ae2398e3b268602ac3d387a503ae469c0b180c705862672055c0e3040202ac119420181c611cc71d876d0faa0ec4008899d018e11cc71d80e302f61db43ea832707de492c378820083f3003c20281ee815711cc71d817b268607e44ce80ab24720d8c37987a50022075c063c0c7048102ae239934302f638ec0fc899d01fe1db43e886f10e3242c41d883270966006405583ef0312492c100870b0e3e0e043428339048a240c27d8d691bde3daca438f64840311cc71d934303ad07e63b682c30e560c9c3e886f107de492c0eb40e388e638ec68f830501c60b0a0f9c3ef08363a9a0f5c76705e20bd4641417d8096551a0bdc0591c75051e2d591b4826f0bdc14d82c281e3167c928408f8c1a023a077c6eb02f903a61cd877105ea0b7c70240e385361e4206dc3b302523ada052c1f9088101668ae80a500b2004c07881eb0559029602c801301e24574aa582ad043e04dc3c840598eda036c72491b100664d0c06d915d0f4a552c37681d700ca038c8ae803323624d0c06d80e9181630845578be501e21e942fc85eb0e3e01ec00784950f721edc81a943707c202940bd81c91fea0164757814681d3163c6ea40e3a36200cc00d934301b608048ec915d0f4a17e42f5954b0dda1db455781ef0fc603a456e80e30e0e075c38f80ef1b722494724929081df54649488bc7039103a68d88033268645742fc85eb286e03bc0f980e881df))) (q (ReplayFast.packedGroup 6 0x6c400c406f8d164be4033870f0025016600c837f06f20e2c01b8389009f11540e040378026115c0f9814f1c1100b65708018804f10b42ee401d8c3228b42868adc8033004c00c803f0c320164345803700ce00b438781ab01062b7402c80190d1600b40098081005a016400c868b006e01bca4f800f283a004c033803f0c320074387821f009e0a6c14b890f0bf2006c0508027035a004c326803f2a3648e408c838704be27bc03b848a8143004c91c8179060611540ed40838026006402c868b001e00b4204808188ca0c4a00ec05900321a2c01b802d00261e2c22a801c80df004c72c835f0481013e016801900b200dc033868b007e1864009870f052e17e491c9544806f00dc016c019010200b201bc4570032016422d8203001e1a2c01f8013006e1d443948d310bba1b6c03240378026006420f829d086e016411c845b040e003c345821f007e186432684650e1e56ec1899545035a06f42b6833d055e10241c3804f1d4a37e47c9806f0ec600dc05f8083043a04ec2b98155136244b202cc08100b233a2040c013083e006202cc0190026107c00c803f0102186400980590e6a193429187ed08aa0074325868712fe0e5ca8d914b0ef22b9c0de867b0bea173430f851d017901663f6801b03ea081c101800f003200fc00980590812028202cc019007e020422a8059001e07d41038203066e004c56e800d018e0c0c5178adf00ea02bc13240a180ca2adc0138a008107003c0fa8203002610dc04187df08120c0c5c38a0301762ae42df8027117a2fca041c0a1010600341e68a3c81070c0c5d58a2f15be16fc01388bd1885006600980a30032081c1a48083287502be82480c1023500660078f350036004c00c845903ea097402c8f0907a2102456e800d05490066051845503820cd479a801308721efc1a482a7086a0f2415087b1020e0c9c1ea838f003202bc2d4829b0a5602c411695451dca2a9c72740a3a822006c0098b6708b607d405180131a3e0f544ce40bb976e003455440af847208ec4c68ef702ca15ea051cd1f0542006421a83c906ce028c05792708163089c1e540af8a5a267411d82391a3e0d9c0fe86190a0615ec233814d071e05949178485049e12dc25c9125224e0aa43b782608147027c76487d8813f027c05184871c65028e17a82ba813f003c7f282e91c7d02565eb8a8b079a3182041c1b7002500b601f805b0102020c0164085843e0e3c1c58148805b00b411c823b043e185c3ce920f225e1f1c381874b071e163429e87d5121a16ac35382a9039215ec2fb808d124d020e5b38081846a337402dc055010a0c1202ad19f008f020402d87090e060d1c30b86fd19d2003c3ce87c7068204a4091812f008e020c2c6863722460b0c02a82a2810707c44c38405131d011e0408ce9068e016c38185050c2e1e741a081230e1224343e1865d20b607c432c9497008d02061a3823319d1016e30b920e80ab1354a944047888210640d740398f3a00e201dc6fd039215ec222959d08fa176a01cc2ad110900be11082550c6d001e1dd8f6e8007019c345820d01dd0006001800f00020b5400a8a0c8007001c3f0800300020b545154007801e183c00082d5241e28b2001c033001d000600780031fba000474a81031c6d000600081f71dd900060038001205e0b548a740078006001c7ee40038416015474a802f1b32047c0019028805f000481780551d2a032471b82d5021e409c1b48f3f0013220c182400380aa3a54000902f0006434407b82990609000e02a8e9500ae000c7c08697005e000481780c91c6e409c77681952032016c7a183050072471c995884110960f7c872870111a23ff41cf86fb007600248108371008e3fb41bf819c80b70b5414c8045013e065c761800e80ab032471b80031f020b5408280550202409c7768d9900b60a641b4405b800240bc71b82d51a323d0c1828039005e0da414f90291ffa08a442090e50df646f480c839d1fda257c05d827f1bd500ee3388f0a805f0b5413183688007000481782d51d4236641058003024200bc74a81011c6d00be3538aa10609000e000902f1d4202046cc400185aa0314000800300b600bc146820b06d5000e7c080031fba00bc18a82d513ed00be7ee803b000f409c0888e368007000416a82830106001c6cc803b204e09b4062829b205212940178e950e460b5c31c8003070900be01d9027000e3664062829b205212947fe8083000209b471b802f06f631a410b832b1f760e741394083800e366401d8081a04e043c71b40078002031416a82b505320daa000c03b204e09b406282d51a3238dc04080010222043c7ee8d991dda0b241178299008a015c0ca8fbb288a028c7fe90190dbe02bc2eb8191064a0ae404a885d1f0221449a040018102031416a8d19000e366402280011f020a3c0dd88e521ee175c3359454800303140038d9904da0b5400082c905323eec19089d4800338dc1368fdd062a0d44436886b10a2203c99980011145001e71b803b204e09b4062802f01063e040588fdd0a9a001c24e84a109c2435481040b1818a0b240618fba8107020401d826d018a1c7416a80b11fba0b2414690f71f7627545c486ab064a020c21f90188163020416a83371a3e3c9c4fb83192032078477640819c6e00ec813826d018a1c7416a8e95015a142408282df1f02) (q (ReplayFast.packedGroup 6 0x45fc01081c10652185495c896a8043004c0bd86f1007e38ec0049275076a4fb49a18215087a10fc8288bcd0042141c29e82c5037e1cba01fc0131c76002493a899c806f004c71d800924ea1db40da809f110500260098e3b0eda45fc9a1800f0baa172c01b87a909a227ac0c4803f2576156425a8e7f273a11fc004806d0f220e2c0d88403028e01bc44183a100e60e74804900f09da2482039cdf305ea3e2a037c0131c761db401b89eb007e4aec73f93430f5201b49ce8009216213440c485d50ab212d43c8838b0362100c0a3871f29ba09147b38205002d01b600980371c761db44f5803f257639fc9ce80090baa12d42ac817b087a13442ec806f042a01cc38f936700d901ce1da851e80df004c71d85d5007e12d42ac80170e0e3b82004c0131c761db44f585d50f1a43ec24680ab001100fe0098e3b0eda00dc4f593430e4a1c9c0e1853d2a9a00fa036c0db130500fe0098e3b006e4d0c3b689eb0e4a1c9c2c881c3007e14f201bc0131c7617542d0859d02f64d0c01b806d030212d426e806f033e110404080ab0f22147c1b2814b012a01cc16588fd060902063ab87470b5648e42fa866680df004c71d876d00dd01b60098e3b0eda01b4040806faa9a4e72036c0131c7617542e5806d006e45fc00787b900de005c3839008810300dc007900f089a005a037c0131c76172c2ea8c0d274611a4467406da4aa41f43c84037802638eca8a8037004d013e9488a8a807f004c0bd80ab0c4e08fc1f78392806f004c71d85d50ab24d0c39287270b2254542d0817b0fa2067c22091f50f2216ac0eb867f11fa1c7c1c9811d01f604bc09680170e0e297a013c0131c7605ec2cb9239004e167422987a70bd6079c09395c51bae347a013c0131c7648e493a85f90bd60e0c013402d802638ec9a1855f0ac600b432a9238805b004c71d876d26861c9439385910f25009e8d3832f1339005e01b9519002600dc016801722fe009c5f280130e3a304c269801b0bfe308471d803f109a17541a183331815009e009806502f600b43e880171c761db48bf84d1087a42c40c48abf02da009a01fc0131c7621341a1856700ca003c61087b302f6105c9a1803f0a922afa01fc76d0dae2da428692bb1cfe17343cb80e5091a3f4a01bc013005a005c2058c13001e30843dc8e3b0eda05ec6dc855f171a39fc06c939d1d3e3db477c402d8026005c205800f18421edc71d9239109a0d0c148801a802f004c00d8e3b22fe4d0c00b92390bd617e44269437068600b48d3814d02ae2acc18b8c0a805b004c0078e3b0eda005c4268343247217e42fa85eb18421edc0bd9343048e506401685d902b612c432a85630ccd00b6009801b267a44240e240178026003c61087b722fe006c2ff8e3b0eda05ec9a187d10e4a1c9c5c6802d1b7210ec00b8be50b2221341a185b312f62afc0cd843f00ca0624931845f0e3e4494605402d80261c9c392817b0fa2006c71d917f268600b401b803f002e14ec60591d700de026201fc013014a05ea01bc5910a3500b60098b8d0e4e1c940bd87d122fe006c2ff8e3b2686019401684d122fa2f9455f8591122e45d429d85d5181500b600987270e4a05ec3e8800f18421ee43db801b22fe38ec9a1802d002e14ec60591d70baa4d9c32392750b223e3a016c0130e4e1c940bd8e3b268611042c89161033d005e0098e3b24722e3438e800f18421ee48bf801b0bfe05ec20b84d1087a005c0c48abf005a36e401b80652372236c46e81b1100222d48c695310bc6033c277833525520edc0f14037802638ec91c87270e4a4d0c2ec859122e900b6009801b02f6105c71d800f01aa15a445e883b0b7616fc4338c0b00f2564404e871e802f004c2688189171a1c9c55f801b1c764d0c0168db9042a29440d885d9182e057400b402d802613443938725001e30843dc87b71c764d0c2c893ef0b56075c9b38b0f0c8e3e347c7812f0256564c34588f2804f004c609840b2541004e009820700d900665d38adb01be313200ad2fd004d004e0098015003210cca254013809e00dc01f801500322674ab181b10142088c016801309ca025c00781eb2a8a480482b84d10f521dcc3bb86f106221c640c482c12b760204215839f0b5a060c3a78df501822b1a050c0151696006204ac64b2a8500fe00a801924d6004c00c803f0c3202541f783f90935025600c803f006e33a43d481b104fa11549e840818302158c1da407182c652fa037c6c50c2101b60278458806f00dc027c0150866006201bc04f2b5200dc935404fab52006201bc019071600dc23990f30c2e00fa01bc01906fe0de4027806f001e00dc016838b07120db41ef8013088606c4a829563039240140e082070822314c30c8891111a3bdc488806d00e202047158e2d1c4e19cc2bb874115a6003462a408185ea02048068c3881030bd4060900d144501c675482f51b8101b6036809480df004c22b81f31a3d01b61038013066e2b74532800d1886270c4e08a2f152201b408b80af00e2061c46e80d1034a0502027c019009e00fc1c4837906fe004c22b81f307e20fcc14e805989321f34222404f8712013c00c890f010201ba01bc38b00320de41bf803700b2028448781b100dd028600787b70f72016400c837f06f20e2c01b80132022390c81a82dd1f8e43247c7839f0311020e3d481fa8103) (ReplayFast.packedGroup 6 0x1c6c011800f002e1c1c1ec875a802f004c00480071c76008c00b871b001e1b4c01840418026009c0038e3b00121e7430b87c7004601541c7805922b5009e0098009000e38ec01180550f3a3d748ad8703001a163489186170f8e1c6c00785a70be62ba4020806707163fc435382d120ea0efc5ed82af1769008e0098017000e38ec004879d1eba456c381800d0b1a448c89d86170e36024c20f8deb07ea09d40d08023027a0b0c119809109b204bc90f40238026001c71d80090e361e748ad87031eba00342c681a10022448c30b913b083e0fd430080931bd6008c00b8241047a019c05c82a91bb2094200bc013000e38ec3ce890d0012456c38186170f8e18dc006c013043e088c02340078026001c00b800d0eae19fc055400d8026005c003800d0eda4d0c004800f08ca02ac3a3802703f201bc204801c804f18640d887a913d6243424686650ab60e2c16d401d80262f9200bc79100120034003875708ca004c30c876d074a0c7400b8d310392469c34e85f7077648e494490af0989005e3b6831d0f2e22cc1c685d5012610942814007800e1e4400b80070eda469c91c87930baa0e5c44188fc802f004c003800d003a1e4400b85d50b9605f40bd9343001218649e8821125fa56642fc82fd031a243429e801323ea110200ec14d000e00343b68793108a1e4472485b10baa05f400e93a3004e00b63f1801a804f004c004817b009e009c282843f1b720624955882f11be006c9b2929c804f013c00d80130e0e05ec20b802d0b0a56bc602401d80260d0c61080130012003c3dd87b70afa232c31e801d042a42d4260922d00350076009817b0012141421f8db90dea06249168c0900d229c2003c013001a05ec9a18009001e1cdc00382fd031a186400e92390cd217d42fc87a5234e4f440a6806d00de1eec426838f0686056c32a8581037214b40ff922d1812009c009852d245a2af40068009042a376409785e10e3e29c403d809a80df004c0068c2080db004c0048007031a003400e92390bf24f448d3814d0bea4d0c334876d13d6186439b817b082e003c38381ef080e2134a1b815b274619540279241255e14b40ff922d2b5e2b64013c50529d2158200ec013001a05ec3e88009000e063439b876d2686006c0378c21004e3014426874723b216ac2fe85b3189e42c400e80df03520ac40e9852d106e1af4a83401d8026006c00486190b0a0074282806d0a72442434e40278026006c004850f004d01be009800d0012001c17e93430196004c00d87e3001e1eec38e8009000e0bf4006817b082e4d0c609806f0b0a0fec0e78be51b7254642c890b100f2149c260891680df004c00d80090e6e003428281ab04363dbc426814d245a0d0a003c013001a05ec004800700de07a4039838f0286160418292390a4e41ca039c61903823dbc8d385f30bee17b491c8deb025e347a037c013000e1d5c3a3884d00121864006876d02f64d0c037952b1ede469c34e85f30bee06ac2f692390bb237ac2d585070f2e0c1423c8219124e0d4c22086cb0c8901be009876d071e16044ce85d524ca0da2003c01300121864006934309fe001c1099599071e135c4ce8591025e149c968402d80260024013c3fb0b090036004870d00124f6c3a98b5300fa4e343a8841f00b5002600d8013001a1c1c0168009001e1f940408073004e30fc4d9917d0c3601bc79a81ab0bfe06243e38b7f0cbe1b940c292490a7e44bc3a594370c6e0fb42d58f850d3601942af84cb02da509a040c79d001101ce03993a7001101ce0068009075e186c3e38013001a1f944d980091e6a003c037865f0d0e30fc3a585ab20ea129c626406f859a1014601400d8026002430d801b0f3a3cd43e386870e6e009c897851900de00c460b8abf00e60034991949703124c0c0e0816f00ca057ca8440738026002430d879d0f8e3cd4343801b004e263c17c858d0f5e003c20a889511aa197c83a874b0b5601bc3f3840b18262afc2de952080df004c004861b0f3a1f1c3a5912f0036263c39b8f350d0e06ac1de83ed007e16ac12d87fb029a48b460b403f8b2e1f5486f858c805b004c004879d0c361f1c39b801b007e00b41ad403fa25e0022018c013183d00b6004919f00361f94004879d187e30cc30d87c70e6e117c88b8c56804f467c004402180260b0a00bc013007d0026009917f0042002471d876d002e006c29887e3189e009c3c940218026002400b82050e0e00c4a8c802d00420da47e8406d8026066c71d40318026005c3838205001245fc71d817b001e00c421e843f03de06248588407109a013c9d1816d0c0601b439b802711c605345b4855f00421c7c63c8369060101b60098009007f45d471d4027802638ec3ab874700124d0c04085ab004e00b2018c01322fe002471d9275002e006c00987071c761db40bd84172686003c2ff87e300f226f44dc85850b7e46e40b588db11be1fdc400882f03aa07449bb818b00a206940d381ef006242c44f587eb094e223462787250e4e104c2c880aa806f004c2204021802638ec004876d2686008491c87a70f4a16d43cb4021802638ec1a680131c76002493a8037060a004c0bd8e3b001249d43b6917f26861bc401f80a7076a4fb46dc8021002e022cab5870722ea403c8538e290a7a3b843a284ed0202065492a8e9c8043004c71d800924ea)))) (q (q (ReplayFast.packedGroup 6 0x1e62031c00b05360b04025800f23a6008e14d86d520f2155c2e791148037002c011829b05821a1400d812f0f15006e005802305360b0402580110002018c07484a100360032011c04b00160214011808a80c738c41708fb4804704bca2c401380160a34010401180920044aba83ff0096002c01180130109004600886eb00c601b431f40638022002c0258085009204bc031406d98e602dc10640638016003c969923d28ba05cc6c740498116002a011c12f1ab100460058d3700020bcc6b0804b0046364c007817f00c60a6c34282c1048205dc00880491872023c6a685771b3a474c8cd40639b2e0004007800b0096008c6c28785011605dc8e98c3e8097002c045806300960b3c0e0406380c6006c05c848080c70b3c8a3405f859e04ca026c4cd0019009e94f8b5b2479006e9cd800e8017003c005809f1a3e08243cc400b801633a400d804d272a0134006800b004e096405180cb094602d2026c01b0076027a013c01b013e009c01dc557001d009e00d800b013e009c0928256804f006c04980270c56003a013c09f0016006c674868b004e03f405f4027801633a4013868b007643ec91d403b804e02dc107864e804f006c04f80bd2479006e0058ce9013e04d4054806d004e0304857801b109a170200dc4f30ff21c0c00d8ce9215e058427c820f0b0e172c2bf803a803733a4857800d009a1a2c14e820f01d6017c03180ab28de171c04e93af258e029c4f6801a8183009c03684f90182027a013c00b00da027c674802705f6003a013c09f00da002c01380c3001901b6036923c804f1fe401380cb094202d669b82d31aed01b6054824900161fe405a80c5001a009c064826300da1284065ce3105a63ed2064c0c50152002c674868b018f1c1436840c5813e030405bc60d001d02d60058ce9016743548f58ef68153027c09a800b19d21a2c14e820f010a013405990d51dee03c42e49107015202d406287ff028a056405b8634818b02cc91e40b58bd61b9c2c980ec816702140058ce9013e13e400780c122ca42ba005c09f0dd602cc0628085026a1a2405a932101de177427993af00160d5a062c6eb013e003c2aa93210e6248f2061c61701834fa400740bfa64202f62aa800e8167027c05982cf027102e637e800e8167027c33f86eb26421554003409f805e027c007811301661544006822b017102ce017809f017a36dc08980b31a3e02d411b800f0c520542059c0b3005e36dc2cc8ce8816700bc04f80bd016648f205eccef021a323a059c68b005e4c8437387051b6e003ca50860d1b1e437c1008753016602f436694a5242e076407c40bd801e00bc04f8db7022605d459d81c10c5602e40068b6101ea133205cc07700c9027e6db81131afa31cc69b809f05ca0b4c0008d611aee1bac05a81cb0172145c3af40b989e24ebc48740b1a9220032057cd591dd6128c77340a39b0235f204fcd7d05da34da04bce9309463a3a049c131146600ba042c4cb01ce003202ac0e319d100be049808500aa24bc0174093810a027c5154085a33e0152017c02f0149015602a8a2b159a021201fc5cf001900be0428da113e21a1c288879d1676183c515802f0362134401f81930fa6274c4fb80b9015d00be28889d301620cdc6d089f10d0e144459d8065145628043e2806b012600dc37289f7012e028c01783e8816336844f886870a22024c0588084817705ac2ef40938f3a1f542cb80930f5a1632058cb3b00ca14444e9816b13ee1e7430787d3016202e62e7949120aa2d6c5108a1d0a5a4a82058c9f10dca27dc28889d31676019451583d31b42003401e80af140200dc3e2826b29ea01ac20289df005e0772057c00d0e3a2cec032851113a605ac6d089f10d0e171426881890eca02c40578a208163144c91840afa69216aa055c1990909029e20282af06763e52052c9f11b421a1c89d81ed237d004e00981368147004c3f940a1802629ca015c0130055027e00981de8053004c014409d8026130204dc01302bd02660098b24812f004c19f409380263b42048c013131d022e0098232810b004c50640818026304a03ec013184101ee0098b8c80e7004c55f406f8026305a036c6c91a6e35f46bb84bf1b35002e2b5800b215d011e0098c0e807b1e748c394b6801b01546198047001a2b0c003851100d90036003800d186a011c0198496801b004c0068bed0352011c20e81cd0c36001c0198b3b1b4227c461980650e6e1f0c1e987c51a8e05ac6d3806b10722334440806f03121d940669281074e090c1d48277162e0aa419b8715080a0f9401e8883058e110478c406f801a2fb40238007167601946d3883b10ce10740d480331866351c0a687c500d6186c3e1879d292e2e5438e949b142e14545d79535162e090c0ee406d8fc230d2006c007001a018402394ab1586285c0198b95186601a602c8839105e489c033c14d1eb50036006800680c305d40034059884649fa02ac033000d013e30287392a0d011e0098c0a804b1d4c012404182da1822013cfd91afa12847eb40239b2613b469b401780260182006cb3b00c900260b59138800f004c00480071c76008c02a879d1eba456c381800d0b1a44ec30b87c70e36010400b82c3051a009c0d5844104720212013c013000e38ec004871b0f3a185c3e3802300aa0e2c013848e802f004c0038e3b0012) (q (ReplayFast.packedGroup 6 0x2cec032860f0066002c07f8839107620bc45f8041001a4154a488c3f21563134a57858b00ce4aaa002c0030066001420e81e4800b000c59d806500661f8460181a9080e1e6c6d3883711120fac1b68b3b00ca000c6d3883b104200cc005801318ae05948b2852d174e4a4c1558075000a2cba009c0031b4e20dc35e800b0b72181429b8b2f22d62e9c1558882801700bc0018001000e419c84792090c1e00cc9cd82090b3e00340058c630d46313c62c8267038e1c74759400b800e00bc9cd800d0412183c37e9209211e1f846268c57187e071c12682fe800701cc0008add0fc22b6c019802c8003000c000802f002e001a001c0030016024400380a5082e00540328019107622fc048860d00261c7400089f1030a1c6c023807b004203542d580810a664b6a00cd50101aa01ea005c01500320624210800b000e000401b8017014a00bc1128221044625b44c3847b01aa0c8c73983e51d01006600380330f3a005459d8065001618340009497002e1c74017801f1b4e006441c89b30cb220bc1e9801a803f00cc000871b17e2300c5c280d5010e016403b883b001a22fc2e7801f16b62fdc29692da8033001c0008017005e1e74a4b8f35030a00cc00a8b3b00ca183401080dd0b56008c5ad85cf0032561400640238f3a525c352890d002a001c59d80650002005c01081a9001600a48a88f35030a00cc38d860d0aba173c00c87c51a8e01ac0a684cd016607242f983ad072100863a58da08037524400d400b800e2cec01984d1004a0624000860d173e06143d194fb0106004c0328d8f15f6005488b934900321714005838d297d002e00082f90f4653ec31b86a7030a4d242d5841729561cdc306800b058e137c45280bb00562f6a00dc0090019006600089f105f2183438d879d002a26cc61f80130b1a2cec2d58065002e313400c816b04f200ba00ac007225e2b444a3861b00261c7400089f105f2061437c871b158a00cc56d8da10f3a01cc5528017005e1d2c32e85ab121a1a9456580d904a6134c29992db001a22ec46085cf116a1af44118e512416534a009c0010cbe483a007c5510019000679a800f083e0054000801b005e008c0098ce904b201140108027000e18b48b285cf0ba6003490290af093e04fc08540218f3a008c674868b00020114120829d041e006c00987c7071e001c2bd81c100ba015c046862b15c600d43728020806b008c674868b041e1632013c7f904e20ba41688e04804b062403283c5079a00c200ac02300020f9c01a400f8046003a001cb3b000d00060118001006a2672000c0010026000c7828d5d263611ca001c00720aa001c00080131b420e3c00a80f3140d000601180071a3e1a2c000821f0026009400193210f421f1c10086db00022cec03c40038046001c00086c91a3e1c0c82a800d0006009c09f84a3007a0962001c00720aa45948578002806b004c02a40278d1213d499040238116006e00d800680431c0c8fb401b841200e200ac75d215d004e30680068023152c006400f80e243e2005c1b10805000e22292230c32068c1c791188003012c00880030002003c010801b1cb60404056802f002a008c04289810cfe002c783801308c60b5c131808e8017000c025801b1e7a004400a802313021284006800f000202140108e5b020200bc005802707b9008e00d8003002a003c00880211cb6040401780230015005600780110042000c00d8e5b020200bc00580150001006e005808b0002006c0058015806a04bc3758721247a13dc00a40358042017a00dc00b0036003c00880210006063c080802f05b2012c7da867d1a72002c1718981004704bc75840218002002c87a800f0006022c0918eb0801f012c005800f1b6a008487380228043002c0078db500960084011c085024e022a010c011000637746f8826900a60004005800f1b6a43d46ff804b1c6219f469c80211c721a64190910c804319fc991874d01161a6c859867a801f002c00780ff0115004e991805b0e99003e005802f00460044001804b1c62000469c800b010a38cc250800d0cfe01440678c8f00420a5413186cb1be201fc021880326aa38e2000c0110096000c69c800b0002004c0078085076a00d425088a9101600ec024810906b2014400d807e8093439c010808b1be2098c07f805300fd00ee00080351152202c25082f3021e00ec1ac90e700423c1c1318b32807719d400d82e2801f003c001806d0609008e0978dcc8037098c01040139c620bcc79e40038036012c00580490006024c04240038036000c008804b1c62027c71a84a300760032001c01b00260044005800300c60a6c160809f0016012c00880130036000c031809505360b0401180278baa009c00740238046003a04ac29b05821a2c36a8095018e0c3c3a98355024e04bc72640638096002c04280630092049c04b40638d16003404580ff024e154c7478e931cca49b4991837d056639c2001c01100361a2c009804b001604040178003013a02140978063001a154c9918ec101460cb418f8fbc814704041bd8a4880c7002c017804b00c6021204ec011020200bc00d809d013f002c345829b007602f4063409d80360044080802f0016024e14d808f801e1aa42e880268007006c005890f016e000a00dc01b001d018e09780ae8037018c00d804b010a01b6005808b025e) (ReplayFast.packedGroup 4 0x20401093050039004e0068189006600c4001801900f610ac59d809b00ca004c2b4801d107220bc0338e768033182c00c80150c65004e3059377107220bc004803f001e18b2006c01b00f6000c00d800100fa134400e80171676019400f80330f3606a401887870f021e1431080d50f1220dc41c883b115e2084006804700420204009806f27c24594233852d002201dc25640138c0e1af4186857d0af2061c2718114801b000c00d800100fa134400e8017167601943c488370d7a05ac0198031003e1e1c3c08785001a01bc302857d0026061c00785470c4a0202006c0030036000403e84d1003a005c0d487790b8e02249f093250bf200349268080803f006c000807d0006134400e8017003e2cec05040178c1e0054318863320e200fc00b801900de02041268046803f006c268801d000201f401980310006007c04080d3007e0084023800f20a500863cd8166803f000c019801b00621714268801d0352000404c80d5223e183c03b80b080371de401980010006002c0028c631676183c03285c502d60f4c2688c0503521f1420e8da900ee053401f862d0a5a00440078c4f1882035c26991a723fd00662aa802e802f153c0174015841200ba009c5b7009d003623a800c800b001426887e1031200cc001800b002615a45d34013800a))) (q (ReplayFast.packedGroup 2 0x14b400780111882313c06b816925b6122438e83950e6e4a04357804d0d1a00dc0bc4013800200cc004800518c62cec032800b000601a45d440098002000c03e8009002e183c00a92fd0039002603d8013008e00340c480330062000403e80031676183c04d80650ad220e441780091cee00fc0a6862d0022) (q (ReplayFast.packedGroup 1 0x2c0068189084205bc019800100262cec0028065004a318c4dd8c050b8a1f146d387652b5e01ac03b88391076053401f88cd110222fc1d3836d0c5a) (ReplayFast.packedGroup 0 0xc2001c30780030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39428 : (runProg 6 (evenMask 217) (s39428,get4 s39428 0) p39428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R (R Z7739 u92 92) u94 94),(R u1 Z3 1)⟩,⟨(R u78 Z814 78),(R (R Z4855 u56 56) u120 120),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1516 u94 94),Z5745,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2332 45),(R Z6963 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z165,Z3575,Z165,Z165⟩,⟨Z1004,Z5042,Z1004,Z1004⟩,⟨Z1779,(R (R Z6038 u16 16) u70 70),Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z7120,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨(R Z1143 u94 94),Z5367,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1993 u70 70),Z6518,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2760 u56 56),Z7398,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4504,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1287 90),(R Z5536 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2201,Z6824,Z2201,Z2201⟩,⟨(R u64 Z3065 64),(R Z7535 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7778 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4885 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R (R Z5784 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6983 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R Z1036 u92 92),(R Z5225 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1850,(R Z6130 u92 92),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7160,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1161,(R (R Z5399 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨(R (R Z2809 u56 56) u63 63),Z7420,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4680 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1371,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z6863,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3139 109),Z7576,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4942,Z932,Z932⟩,⟨(R Z1619 u87 87),(R (R Z5833 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),(R Z7027 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,Z3688,Z263,Z263⟩,⟨Z1077,Z5280,Z1077,Z1077⟩,⟨Z1881,Z6334,Z1881,Z1881⟩,⟨Z2663,(R (R Z7311 u16 16) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z429,Z4216,Z429,Z429⟩,⟨Z1207,(R Z5428 u87 87),Z1207,Z1207⟩,⟨Z2067,Z6735,Z2067,Z2067⟩,⟨(R Z2972 u26 26),(R Z7456 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4721,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R Z1411 u92 92),Z5672,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6907 u70 70) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3201,Z7607,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R (R Z4998 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5866,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z7078,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z323,Z3761,Z323,Z323⟩,⟨Z1105,(R Z5313 u87 87),Z1105,Z1105⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨(R u49 Z2699 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4332,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1248 u87 87),Z5485,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2100 u120 120),(R Z6784 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2993,(R Z7502 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z758,Z4796,Z758,Z758⟩,⟨Z1467,Z5709,Z1467,Z1467⟩,⟨(R u45 Z2306 45),(R Z6939 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3277 64),(R Z7658 u94 94),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7748 u92 92),(R u1 Z9 1)⟩,⟨(R u78 Z818 78),Z4861,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1528,Z5756,Z1528,Z1528⟩,⟨(R u109 Z2356 109),(R Z6967 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3591,Z174,Z174⟩,⟨Z1008,Z5048,Z1008,Z1008⟩,⟨Z1784,(R Z6054 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z7132 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,⟨Z1149,Z5373,Z1149,Z1149⟩,⟨Z2006,(R Z6542 u92 92),Z2006,Z2006⟩,⟨Z2777,Z7403,Z2777,Z2777⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4540 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1341 90),(R Z5544 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2206,(R Z6842 u92 92),Z2206,Z2206⟩,⟨Z3076,Z7552,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R Z7787 u94 94),(R u65 Z32 65)⟩,⟨(R Z904 u26 26),Z4896,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1586,Z5802,Z1586,Z1586⟩,⟨Z2476,(R (R Z6995 u70 70) u92 92),Z2476,Z2476⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨(R Z1040 u92 92),Z5247,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1859,Z6154,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7253 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z396,Z4016,Z396,Z396⟩,⟨Z1165,(R (R Z5408 u56 56) u120 120),Z1165,Z1165⟩,⟨(R Z2047 u111 111),Z6674,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7429,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4695 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1385,(R (R (R Z5582 u56 56) u87 87) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7584,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,Z4955,Z957,Z957⟩,⟨Z1630,(R (R Z5843 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z7056 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3712,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1093,Z5293,Z1093,Z1093⟩,⟨Z1885,(R Z6362 u92 92),Z1885,Z1885⟩,⟨Z2670,(R Z7317 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4240 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1215,Z5446,Z1215,Z1215⟩,⟨Z2079,(R Z6739 u94 94),Z2079,Z2079⟩,⟨Z2978,Z7461,Z2978,Z2978⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4747 u56 56) u120 120),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1421,Z5685,Z1421,Z1421⟩,⟨(R u107 Z2270 107),(R (R Z6920 u16 16) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7634 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3545,Z139,Z139⟩,⟨Z992,(R (R Z5008 u56 56) u120 120),Z992,Z992⟩,⟨Z1742,(R Z5966 u16 16),Z1742,Z1742⟩,⟨Z2522,Z7089,Z2522,Z2522⟩⟩,⟨⟨Z331,Z3769,Z331,Z331⟩,⟨Z1109,(R (R Z5323 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1956,Z6442,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R Z4378 u87 87),Z512,Z512⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5495 u56 56) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6794,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3019 43),Z7507,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z773 u111 111),Z4806,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1477,Z5719,Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R Z6943 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z7699 u94 94),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7764 u92 92),(R u65 Z20 65)⟩,⟨Z822,Z4866,Z822,Z822⟩,⟨(R (R Z1542 u14 14) u26 26),Z5766,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2360 109),(R (R Z6972 u70 70) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z180,Z3601,Z180,Z180⟩,⟨Z1019,Z5054,Z1019,Z1019⟩,⟨(R u107 Z1818 107),(R Z6074 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7139 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z369,Z3845,Z369,Z369⟩,⟨Z1153,Z5379,Z1153,Z1153⟩,⟨Z2021,(R Z6562 u92 92),Z2021,Z2021⟩,⟨(R Z2781 u120 120),Z7411,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z596,(R (R Z4576 u56 56) u120 120),Z596,Z596⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5549 u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6848 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7567,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,(R Z7792 u94 94),(R u1 Z37 1)⟩,⟨(R Z908 u26 26),Z4921,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1601,Z5809,Z1601,Z1601⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z7002 u70 70) u94 94),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1056,Z5256,Z1056,Z1056⟩,⟨Z1866,(R Z6246 u16 16),Z1866,Z1866⟩,⟨Z2648,(R Z7294 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4036 u56 56) u120 120),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1170,(R (R Z5413 u56 56) u120 120),Z1170,Z1170⟩,⟨Z2051,(R (R Z6715 u16 16) u70 70),Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z7436,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4703,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1400,Z5655,Z1400,Z1400⟩,⟨Z2242,(R Z6886 u70 70),Z2242,Z2242⟩,⟨(R u64 Z3160 64),(R Z7595 u92 92),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,(R Z4967 u87 87),Z962,Z962⟩,⟨(R u64 Z1643 64),(R (R Z5853 u56 56) u120 120),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2510 113),(R Z7063 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3724,Z302,Z302⟩,⟨Z1097,(R (R Z5299 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1889,Z6386,Z1889,Z1889⟩,⟨(R Z2677 u120 120),(R Z7327 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z474,Z4266,Z474,Z474⟩,⟨(R Z1224 u56 56),Z5451,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2086,(R Z6766 u16 16),Z2086,Z2086⟩,⟨Z2984,Z7474,Z2984,Z2984⟩⟩,⟨⟨(R Z747 u16 16),Z4779,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1431,Z5696,Z1431,Z1431⟩,⟨(R u107 Z2274 107),(R (R Z6927 u16 16) u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 Z3252 127),(R Z7646 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z152,Z3551,Z152,Z152⟩,⟨Z996,Z5016,Z996,Z996⟩,⟨Z1755,(R Z5990 u92 92),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7098 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3795,Z344,Z344⟩,⟨Z1113,(R Z5334 u87 87),Z1113,Z1113⟩,⟨Z1972,Z6466,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4414 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1275 u26 26),(R (R Z5504 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6801,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),(R (R Z7522 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4816 u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1504,(R (R Z5728 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u109 Z2323 109),(R (R Z6950 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7708,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R Z7772 u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4876,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,Z5777,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6977 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z185,Z3613,Z185,Z185⟩,⟨Z1027,Z5215,Z1027,Z1027⟩,⟨(R u107 Z1830 107),(R Z6094 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7146,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3861,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1157,Z5387,Z1157,Z1157⟩,⟨Z2028,(R Z6586 u94 94),Z2028,Z2028⟩,⟨Z2785,Z7415,Z2785,Z2785⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4636 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1360,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z6852 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7572,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z923 90),Z4932,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u127 Z1608 127),(R (R Z5824 u56 56) u120 120),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2491 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,Z5265,Z1065,Z1065⟩,⟨Z1876,(R Z6270 u16 16),Z1876,Z1876⟩,⟨Z2652,(R Z7302 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4106 u56 56) u120 120),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1202,(R Z5421 u87 87),Z1202,Z1202⟩,⟨Z2058,(R Z6724 u70 70),Z2058,Z2058⟩,⟨Z2958,(R Z7449 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4713 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1407 u92 92),Z5661,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6896 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3173 64),(R Z7600 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z983 u87 87),Z4991,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5858 u56 56) u120 120),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2514 113),(R Z7072 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z310,Z3756,Z310,Z310⟩,⟨Z1101,Z5305,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R Z6410 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7339 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4298 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1238,Z5475,Z1238,Z1238⟩,⟨(R Z2096 u120 120),(R (R Z6770 u16 16) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2988 90),(R Z7492 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z752,Z4791,Z752,Z752⟩,⟨(R Z1435 u26 26),(R (R Z5702 u56 56) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2278 107),(R Z6935 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7654 u94 94),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3559,Z160,Z160⟩,⟨Z1000,(R (R Z5025 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1770,Z6007,Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z7108 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3810,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1125,Z5355,Z1125,Z1125⟩,⟨Z1986,(R Z6494 u92 92),Z1986,Z1986⟩,⟨Z2734,(R Z7384 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z551 107),Z4476,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1281 90),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2176,Z6812,Z2176,Z2176⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7531 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z808,(R Z4823 u87 87),Z808,Z808⟩,⟨Z1510,(R (R Z5739 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z6959 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R (R Z7735 u92 92) u94 94),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7742 u92 92),(R u1 Z4 1)⟩,⟨(R u78 Z815 78),Z4856,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1517 u94 94),(R (R Z5747 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),(R Z6964 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z166,Z3581,Z166,Z166⟩,⟨Z1005,(R (R Z5043 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1780,(R Z6042 u70 70),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,Z3817,Z356,Z356⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z5369 u56 56) u120 120),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),Z6522,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2768,Z7399,Z2768,Z2768⟩⟩,⟨⟨Z559,Z4516,Z559,Z559⟩,⟨Z1296,(R Z5537 u87 87),Z1296,Z1296⟩,⟨Z2202,Z6833,Z2202,Z2202⟩,⟨Z3067,(R Z7536 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R Z7779 u94 94),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4890 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,Z5786,Z1580,Z1580⟩,⟨Z2435,(R Z6986 u70 70),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R Z1037 u92 92),(R Z5230 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1853,(R Z6134 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z7175 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z387,Z3892,Z387,Z387⟩,⟨Z1162,Z5401,Z1162,Z1162⟩,⟨(R Z2043 u111 111),Z6638,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2810 u56 56),(R Z7424 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1381,(R Z5578 u87 87),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3141 109),(R Z7579 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4947,Z936,Z936⟩,⟨Z1625,Z5835,Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z7032 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3690,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1089 u87 87),(R (R Z5281 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,Z6350,Z1882,Z1882⟩,⟨Z2664,(R Z7314 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1209,Z5443,Z1209,Z1209⟩,⟨(R Z2072 u56 56),Z6736,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2973,(R Z7457 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4723,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1418,(R (R Z5676 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u43 Z2251 43),(R (R Z6908 u70 70) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3205 u128 128),Z7608,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4999,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5869 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7085 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z326,Z3763,Z326,Z326⟩,⟨Z1106,Z5316,Z1106,Z1106⟩,⟨Z1944,Z6430,Z1944,Z1944⟩,⟨(R u49 Z2700 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4354 u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5490 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2101 u120 120),Z6786,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2999,(R Z7503 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z764,Z4797,Z764,Z764⟩,⟨Z1468,Z5711,Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R Z6940 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3280 64),Z7673,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R Z7749 u92 92),(R u1 Z12 1)⟩,⟨(R u78 Z819 78),Z4863,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1534,(R (R Z5757 u56 56) u120 120),Z1534,Z1534⟩,⟨(R u109 Z2357 109),(R Z6968 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z175,Z3595,Z175,Z175⟩,⟨Z1009,Z5049,Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R Z6058 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z7133 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨Z1150,Z5376,Z1150,Z1150⟩,⟨Z2017,(R Z6550 u92 92),Z2017,Z2017⟩,⟨Z2778,Z7404,Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1342 90),(R Z5546 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2212 43),(R Z6843 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3080,Z7553,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7788 u94 94),(R u65 Z34 65)⟩,⟨(R Z905 u26 26),(R (R Z4898 u56 56) u120 120),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1589,(R (R Z5803 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2479,(R (R Z6997 u70 70) u92 92),Z2479,Z2479⟩⟩,⟨⟨Z194,Z3651,Z194,Z194⟩,⟨(R Z1041 u92 92),Z5248,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1862,Z6162,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z7258 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z397,Z4030,Z397,Z397⟩,⟨Z1166,Z5409,Z1166,Z1166⟩,⟨(R Z2048 u111 111),Z6682,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2893,Z7430,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1397,(R Z5584 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R (R Z7588 u92 92) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨Z1636,Z5844,Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3715,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1094 u87 87),(R (R Z5294 u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,(R Z6366 u94 94),Z1886,Z1886⟩,⟨Z2674,(R Z7320 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z455,Z4248,Z455,Z455⟩,⟨Z1218,Z5448,Z1218,Z1218⟩,⟨Z2080,Z6742,Z2080,Z2080⟩,⟨(R u90 Z2979 90),Z7462,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4769,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1422,(R (R Z5689 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2271 107),(R (R (R Z6922 u16 16) u70 70) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3209 u94 94),(R (R Z7643 u92 92) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z993,Z5009,Z993,Z993⟩,⟨Z1745,Z5974,Z1745,Z1745⟩,⟨(R u49 Z2523 49),Z7090,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z333,Z3774,Z333,Z333⟩,⟨Z1110,(R Z5330 u87 87),Z1110,Z1110⟩,⟨Z1959,Z6450,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4380 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1253 u120 120),Z5497,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),Z7508,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z774 u111 111),Z4807,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1489,Z5720,Z1489,Z1489⟩,⟨(R u109 Z2316 109),(R Z6944 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z7700 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z7769 u94 94),(R u65 Z21 65)⟩,⟨Z823,Z4868,Z823,Z823⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5770 u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2361 109),(R (R Z6973 u70 70) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z181,Z3602,Z181,Z181⟩,⟨Z1021,Z5198,Z1021,Z1021⟩,⟨(R u107 Z1819 107),(R Z6078 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z7140 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1154,Z5380,Z1154,Z1154⟩,⟨Z2022,(R Z6574 u94 94),Z2022,Z2022⟩,⟨(R Z2782 u120 120),Z7412,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z602,(R (R Z4606 u56 56) u120 120),Z602,Z602⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5553 u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2218 43),(R Z6849 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7568 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,Z7798,(R u1 Z38 1)⟩,⟨(R u90 Z920 90),Z4922,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u127 Z1602 127),(R (R Z5811 u56 56) u120 120),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z7003 u70 70) u94 94),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1057,Z5258,Z1057,Z1057⟩,⟨Z1869,(R (R Z6254 u16 16) u92 92),Z1869,Z1869⟩,⟨(R Z2649 u56 56),(R (R Z7297 u16 16) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4068 u87 87),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1172,Z5415,Z1172,Z1172⟩,⟨Z2053,(R Z6718 u70 70),Z2053,Z2053⟩,⟨(R u113 Z2937 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4710 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R Z6888 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3162 64),(R Z7597 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R Z4972 u87 87),Z970,Z970⟩,⟨(R Z1646 u16 16),Z5854,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2511 113),(R Z7064 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,⟨Z1098,Z5301,Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z6394,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,(R Z7328 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4268,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1225 u56 56),Z5458,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2088,(R Z6767 u16 16),Z2088,Z2088⟩,⟨(R u90 Z2985 90),Z7475,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4780 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1432,(R (R Z5698 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2275 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u127 Z3255 127),(R Z7648 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z155,Z3553,Z155,Z155⟩,⟨Z997,(R (R Z5017 u56 56) u120 120),Z997,Z997⟩,⟨Z1756,(R Z5994 u94 94),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z7099,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3797,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1114,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7377 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4416 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1276 u26 26),(R Z5522 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2155,Z6806,Z2155,Z2155⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7523 u92 92),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4818 u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1505,Z5729,Z1505,Z1505⟩,⟨(R u109 Z2324 109),(R Z6953 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7719,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7773 u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4878,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1574,(R (R Z5779 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6978 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z186,Z3614,Z186,Z186⟩,⟨Z1028,(R (R Z5218 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7148,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3866,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1158,(R (R Z5393 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2029,(R Z6590 u94 94),Z2029,Z2029⟩,⟨(R Z2786 u120 120),Z7417,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4658 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1361,(R Z5572 u87 87),Z1361,Z1361⟩,⟨(R u107 Z2226 107),(R Z6853 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3115 45),Z7573,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z924 90),(R (R Z4933 u56 56) u120 120),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u127 Z1611 127),(R (R Z5828 u56 56) u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2492 49),(R (R Z7007 u70 70) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1067,Z5270,Z1067,Z1067⟩,⟨Z1877,Z6298,Z1877,Z1877⟩,⟨(R Z2653 u56 56),(R Z7303 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4108 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1203,(R Z5424 u87 87),Z1203,Z1203⟩,⟨Z2060,(R Z6725 u70 70),Z2060,Z2060⟩,⟨(R Z2968 u26 26),(R Z7453 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4714 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1408 u92 92),Z5664,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6897 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3174 64),(R Z7601 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z984 u87 87),Z4992,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5860,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2515 113),(R Z7073 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3758,Z314,Z314⟩,⟨Z1102,(R (R Z5307 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z6414 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4300 u56 56) u120 120),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1239,(R (R Z5477 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2097,(R Z6773 u16 16),Z2097,Z2097⟩,⟨(R u90 Z2990 90),Z7493,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z753,Z4792,Z753,Z753⟩,⟨(R Z1437 u26 26),(R (R Z5703 u56 56) u120 120),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2294,(R (R Z6936 u70 70) u92 92),Z2294,Z2294⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7655 u94 94),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3560,Z161,Z161⟩,⟨Z1001,(R (R Z5032 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1774,Z6014,Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R Z7109 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3811,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1128,(R (R Z5359 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1990,(R Z6498 u94 94),Z1990,Z1990⟩,⟨Z2754,(R Z7388 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4498 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1283 90),(R Z5532 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2177,(R Z6819 u92 92),Z2177,Z2177⟩,⟨(R u107 Z3045 107),(R Z7532 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z809,(R Z4824 u87 87),Z809,Z809⟩,⟨(R Z1513 u94 94),Z5741,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6960 u70 70),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3327,(R (R Z7736 u92 92) u94 94),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7743 u92 92),(R u1 Z5 1)⟩,⟨(R u78 Z816 78),Z4859,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1521,(R (R Z5748 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u45 Z2335 45),(R Z6965 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z167,Z3582,Z167,Z167⟩,⟨Z1006,Z5044,Z1006,Z1006⟩,⟨Z1781,(R Z6046 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7129 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z3818,Z357,Z357⟩,⟨(R (R Z1146 u70 70) u94 94),Z5370,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),Z6526,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2769,Z7400,Z2769,Z2769⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1299,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1299,Z1299⟩,⟨Z2203,(R (R Z6839 u92 92) u94 94),Z2203,Z2203⟩,⟨(R u64 Z3070 64),Z7540,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3403,(R Z7782 u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4894 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R (R Z5792 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u64 Z2449 64),(R (R (R Z6992 u70 70) u92 92) u94 94),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨Z1038,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1038,Z1038⟩,⟨Z1856,Z6146,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7215,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z388,(R Z3996 u87 87),Z388,Z388⟩,⟨Z1163,(R (R Z5404 u56 56) u120 120),Z1163,Z1163⟩,⟨(R Z2044 u111 111),Z6646,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2827 127),(R Z7425 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4693 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1382,(R Z5579 u87 87),Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z6869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7580,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R (R Z4948 u56 56) u120 120),Z941,Z941⟩,⟨Z1626,(R (R Z5839 u56 56) u120 120),Z1626,Z1626⟩,⟨(R u49 Z2502 49),(R Z7044 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3707,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1090 u87 87),(R (R Z5288 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1883,Z6354,Z1883,Z1883⟩,⟨Z2668,(R Z7315 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1212,Z5444,Z1212,Z1212⟩,⟨Z2076,Z6737,Z2076,Z2076⟩,⟨Z2975,(R Z7458 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4741,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1419,Z5678,Z1419,Z1419⟩,⟨(R u43 Z2252 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7619,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5000,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5915 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7086 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨Z1107,Z5317,Z1107,Z1107⟩,⟨Z1950,Z6434,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4356 u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5491,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2102,Z6787,Z2102,Z2102⟩,⟨(R u43 Z3009 43),Z7505,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,(R Z4799 u87 87),Z767,Z767⟩,⟨Z1471,(R (R Z5713 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R Z6941 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3283 64),Z7674,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7750 u92 92),(R u1 Z18 1)⟩,⟨Z820,(R (R Z4864 u56 56) u120 120),Z820,Z820⟩,⟨(R (R Z1540 u14 14) u26 26),Z5759,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2358 109),(R Z6969 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z177,Z3598,Z177,Z177⟩,⟨Z1016,(R (R Z5051 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1807,(R (R Z6062 u70 70) u92 92),Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R Z7137 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3842,Z365,Z365⟩,⟨Z1151,Z5377,Z1151,Z1151⟩,⟨Z2018,(R Z6554 u92 92),Z2018,Z2018⟩,⟨Z2779,Z7405,Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),Z4572,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1343 90),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2213 43),(R Z6845 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3092,Z7555,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7789 u94 94),Z35⟩,⟨Z906,(R (R Z4899 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1597 u63 63),(R (R Z5807 u56 56) u120 120),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6999 u70 70) u92 92),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨Z1863,Z6182,Z1863,Z1863⟩,⟨Z2626,(R Z7261 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z398,Z4032,Z398,Z398⟩,⟨Z1167,Z5410,Z1167,Z1167⟩,⟨Z2049,Z6690,Z2049,Z2049⟩,⟨(R u49 Z2902 49),Z7432,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4698,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1398,Z5653,Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z6879,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R Z7592 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4961,Z959,Z959⟩,⟨(R u64 Z1638 64),(R (R Z5847 u56 56) u120 120),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2508 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3719,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1095,Z5295,Z1095,Z1095⟩,⟨Z1887,Z6374,Z1887,Z1887⟩,⟨(R Z2675 u120 120),(R (R Z7322 u16 16) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z459,(R Z4258 u87 87),Z459,Z459⟩,⟨Z1222,Z5449,Z1222,Z1222⟩,⟨Z2082,(R Z6755 u94 94),Z2082,Z2082⟩,⟨(R u90 Z2982 90),Z7463,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z724,Z4772,Z724,Z724⟩,⟨Z1423,Z5691,Z1423,Z1423⟩,⟨(R u107 Z2272 107),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7644 u92 92),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3547,Z146,Z146⟩,⟨Z994,Z5012,Z994,Z994⟩,⟨Z1746,Z5978,Z1746,Z1746⟩,⟨(R u49 Z2524 49),Z7095,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z335,Z3793,Z335,Z335⟩,⟨Z1111,(R Z5331 u87 87),Z1111,Z1111⟩,⟨Z1962,(R Z6454 u92 92),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1254,(R (R Z5499 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7512 u92 92),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4809 u56 56) u120 120),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1490,(R (R Z5721 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2317 109),(R Z6946 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R Z7701 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7770 u94 94),(R u65 Z22 65)⟩,⟨Z828,Z4871,Z828,Z828⟩,⟨(R (R Z1545 u14 14) u26 26),Z5774,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6975 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z183,Z3604,Z183,Z183⟩,⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R u107 Z1827 107),(R Z6082 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z7141 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1155,Z5382,Z1155,Z1155⟩,⟨Z2025,(R Z6578 u94 94),Z2025,Z2025⟩,⟨(R Z2783 u120 120),(R Z7413 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z604,(R (R Z4608 u56 56) u120 120),Z604,Z604⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R Z5555 u56 56) u87 87) u120 120),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R Z6850 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3102 u92 92),(R Z7569 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7813,(R u1 Z39 1)⟩,⟨Z921,Z4926,Z921,Z921⟩,⟨Z1604,(R (R Z5812 u56 56) u120 120),Z1604,Z1604⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z7004 u70 70) u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,Z5263,Z1063,Z1063⟩,⟨Z1873,(R (R Z6258 u16 16) u94 94),Z1873,Z1873⟩,⟨(R Z2650 u56 56),(R (R Z7298 u16 16) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z402 u70 70),Z4103,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1173,(R Z5419 u87 87),Z1173,Z1173⟩,⟨Z2054,(R Z6719 u70 70),Z2054,Z2054⟩,⟨Z2942,(R Z7445 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4711 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1403,(R (R Z5659 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3169 64),(R Z7598 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,(R Z4974 u87 87),Z971,Z971⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R u113 Z2512 113),Z7068,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3735,Z308,Z308⟩,⟨Z1099,(R (R Z5303 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u109 Z1918 109),Z6402,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u120 120),(R Z7329 u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4280,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1226 u56 56),(R (R Z5460 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2090,(R Z6768 u16 16),Z2090,Z2090⟩,⟨Z2986,Z7479,Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),(R Z4785 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1433,Z5699,Z1433,Z1433⟩,⟨(R u107 Z2276 107),(R Z6933 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7649 u92 92),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3555,Z158,Z158⟩,⟨Z998,Z5018,Z998,Z998⟩,⟨Z1768,Z6002,Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z7101,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z348,Z3799,Z348,Z348⟩,⟨Z1115,Z5352,Z1115,Z1115⟩,⟨Z1981,Z6478,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7378 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4470,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1278 u26 26),(R Z5525 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2172,(R Z6808 u92 92),Z2172,Z2172⟩,⟨(R u107 Z3041 107),(R Z7526 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4821 u87 87),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1506,Z5730,Z1506,Z1506⟩,⟨(R u109 Z2325 109),(R Z6955 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,Z7728,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R Z7776 u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4879 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,Z5781,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6979 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨Z1031,(R Z5223 u87 87),Z1031,Z1031⟩,⟨Z1837,Z6122,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7152,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1159,Z5394,Z1159,Z1159⟩,⟨Z2032,(R Z6594 u94 94),Z2032,Z2032⟩,⟨Z2787,Z7418,Z2787,Z2787⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4660 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1362,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z6854 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7574,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z926 90),Z4935,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u127 Z1614 127),Z5829,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2494 49),(R Z7012 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3683,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1068,Z5272,Z1068,Z1068⟩,⟨Z1879,Z6302,Z1879,Z1879⟩,⟨(R Z2654 u56 56),(R Z7307 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4116,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1204,(R Z5425 u87 87),Z1204,Z1204⟩,⟨Z2062,(R Z6732 u16 16),Z2062,Z2062⟩,⟨(R Z2970 u26 26),(R Z7454 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4715 u56 56) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1409 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6904 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3176,(R Z7602 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4993,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5863 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7074,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨Z1103,(R (R Z5308 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u109 Z1931 109),Z6418,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z498 78),Z4326,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1241,Z5482,Z1241,Z1241⟩,⟨(R Z2098 u120 120),Z6779,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u90 Z2991 90),Z7494,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z755,Z4794,Z755,Z755⟩,⟨(R Z1439 u26 26),Z5705,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2299 45),(R (R Z6937 u70 70) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7656 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3561,Z162,Z162⟩,⟨Z1002,Z5034,Z1002,Z1002⟩,⟨Z1775,Z6022,Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z7113,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3813,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1134,Z5360,Z1134,Z1134⟩,⟨(R Z1991 u70 70),Z6506,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2757 u56 56),(R Z7390 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4500 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1284 90),(R Z5533 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2178,(R Z6820 u94 94),Z2178,Z2178⟩,⟨Z3052,(R Z7533 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z811,(R (R Z4845 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1514 u94 94),(R (R Z5743 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6961 u70 70) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,(R (R Z7737 u92 92) u94 94),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7744 u92 92),(R u1 Z8 1)⟩,⟨(R u78 Z817 78),Z4860,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1523,Z5750,Z1523,Z1523⟩,⟨(R u45 Z2337 45),(R Z6966 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z173,Z3585,Z173,Z173⟩,⟨Z1007,(R (R Z5047 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1782,(R Z6050 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z7131 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,⟨(R (R Z1147 u70 70) u94 94),Z5371,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1996,(R (R Z6534 u92 92) u94 94),Z1996,Z1996⟩,⟨Z2770,(R Z7402 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z579,(R (R Z4538 u56 56) u120 120),Z579,Z579⟩,⟨Z1306,(R Z5539 u87 87),Z1306,Z1306⟩,⟨Z2204,(R Z6840 u92 92),Z2204,Z2204⟩,⟨(R u64 Z3071 64),Z7547,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z7783 u94 94),(R u65 Z31 65)⟩,⟨Z883,Z4895,Z883,Z883⟩,⟨Z1584,(R (R Z5798 u56 56) u120 120),Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R (R Z6994 u70 70) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨(R Z1039 u92 92),(R Z5232 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1858,Z6150,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7229 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z389,Z4012,Z389,Z389⟩,⟨Z1164,Z5406,Z1164,Z1164⟩,⟨(R Z2046 u111 111),Z6658,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2830 127),Z7428,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4694 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1383,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z6870,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7583,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z4949,Z954,Z954⟩,⟨(R u64 Z1629 64),Z5841,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(R Z7055 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3708,Z270,Z270⟩,⟨(R Z1091 u87 87),Z5289,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,Z6358,Z1884,Z1884⟩,⟨Z2669,(R Z7316 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4238 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1213,Z5445,Z1213,Z1213⟩,⟨Z2077,(R Z6738 u92 92),Z2077,Z2077⟩,⟨(R u90 Z2976 90),(R Z7459 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4746,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1420,(R (R Z5683 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2269 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7628,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨Z1731,(R Z5954 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z7087,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z330,Z3767,Z330,Z330⟩,⟨Z1108,Z5319,Z1108,Z1108⟩,⟨Z1955,Z6438,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4376 u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5494,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6788,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3015 43),Z7506,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z772 u111 111),Z4803,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1475,Z5715,Z1475,Z1475⟩,⟨(R u109 Z2314 109),(R Z6942 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),Z7678,(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7755 u92 92),(R u65 Z19 65)⟩,⟨Z821,Z4865,Z821,Z821⟩,⟨(R Z1541 u26 26),(R (R Z5764 u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6971 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z179,Z3599,Z179,Z179⟩,⟨Z1018,(R (R Z5052 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u107 Z1815 107),(R (R Z6066 u70 70) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z7138 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3843,Z366,Z366⟩,⟨Z1152,(R (R Z5378 u56 56) u120 120),Z1152,Z1152⟩,⟨Z2020,(R Z6558 u92 92),Z2020,Z2020⟩,⟨Z2780,Z7406,Z2780,Z2780⟩⟩,⟨⟨Z593,(R (R Z4574 u56 56) u120 120),Z593,Z593⟩,⟨(R u90 Z1353 90),(R Z5548 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2214 43),(R Z6846 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3099 u128 128),Z7562,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z7791 u94 94),(R u1 Z36 1)⟩,⟨(R Z907 u26 26),Z4901,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1599,Z5808,Z1599,Z1599⟩,⟨(R Z2483 u111 111),(R (R Z7001 u70 70) u94 94),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1044,(R (R Z5254 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1864,(R Z6242 u16 16),Z1864,Z1864⟩,⟨Z2628,(R Z7293 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z399,(R (R Z4034 u56 56) u120 120),Z399,Z399⟩,⟨Z1168,(R (R Z5412 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,⟨(R u113 Z2928 113),(R Z7435 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4700,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1399,Z5654,Z1399,Z1399⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6885 u16 16) u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3158,(R Z7593 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨Z960,(R (R Z4962 u56 56) u120 120),Z960,Z960⟩,⟨(R u64 Z1640 64),(R (R Z5848 u56 56) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2509 113),(R Z7062 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨Z1096,Z5298,Z1096,Z1096⟩,⟨Z1888,Z6378,Z1888,Z1888⟩,⟨(R Z2676 u120 120),(R (R Z7323 u16 16) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z463,(R Z4260 u87 87),Z463,Z463⟩,⟨(R Z1223 u56 56),(R (R Z5450 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2084,Z6758,Z2084,Z2084⟩,⟨Z2983,Z7464,Z2983,Z2983⟩⟩,⟨⟨(R Z746 u16 16),Z4774,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1430,(R (R Z5694 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 Z3250 127),(R Z7645 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z147,Z3550,Z147,Z147⟩,⟨Z995,Z5015,Z995,Z995⟩,⟨Z1754,Z5986,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z7097 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1112,(R Z5332 u87 87),Z1112,Z1112⟩,⟨Z1964,(R Z6458 u94 94),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1267,(R (R Z5503 u56 56) u120 120),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6800,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),Z7517,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z776 u111 111),Z4810,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1503,Z5723,Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z6947 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7771 u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,(R (R Z5775 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z6976 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z184,Z3606,Z184,Z184⟩,⟨Z1025,(R (R Z5204 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z6086 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z7142 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3860,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1156,(R (R Z5386 u56 56) u120 120),Z1156,Z1156⟩,⟨Z2026,(R Z6582 u94 94),Z2026,Z2026⟩,⟨(R Z2784 u120 120),(R Z7414 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z609,(R (R Z4634 u56 56) u120 120),Z609,Z609⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R Z5562 u56 56) u87 87) u120 120),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2224 43),(R Z6851 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7571,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7818,(R u1 Z40 1)⟩,⟨Z922,Z4931,Z922,Z922⟩,⟨(R u127 Z1605 127),(R (R Z5819 u56 56) u120 120),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2490 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,(R (R Z5264 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1875,(R Z6266 u16 16),Z1875,Z1875⟩,⟨(R Z2651 u56 56),(R Z7301 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z403 u70 70),Z4104,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1201,(R Z5420 u87 87),Z1201,Z1201⟩,⟨Z2056,(R (R Z6722 u70 70) u94 94),Z2056,Z2056⟩,⟨Z2946,(R Z7447 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4712 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1404,Z5660,Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R Z6895 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3171 64),(R Z7599 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R (R (R Z4975 u56 56) u87 87) u120 120),Z982,Z982⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5857 u56 56) u120 120),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2513 113),Z7069,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z3737,Z309,Z309⟩,⟨Z1100,Z5304,Z1100,Z1100⟩,⟨(R u109 Z1924 109),Z6406,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2680 u120 120),(R (R Z7334 u16 16) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4294,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1227 u56 56),(R (R Z5469 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R (R Z6769 u16 16) u92 92),Z2093,Z2093⟩,⟨(R u90 Z2987 90),Z7489,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z750,Z4789,Z750,Z750⟩,⟨(R Z1434 u26 26),Z5700,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2277 107),(R Z6934 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7653 u94 94),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3557,Z159,Z159⟩,⟨Z999,Z5024,Z999,Z999⟩,⟨Z1769,Z6006,Z1769,Z1769⟩,⟨(R u49 Z2529 49),Z7102,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3800,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1122,Z5353,Z1122,Z1122⟩,⟨Z1983,Z6486,Z1983,Z1983⟩,⟨Z2731,(R Z7383 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z548 107),Z4472,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1279 u26 26),(R Z5527 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2175,(R Z6809 u94 94),Z2175,Z2175⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7527 u92 92),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1507,(R (R Z5734 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2326 109),(R Z6957 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R (R Z7734 u92 92) u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,(R Z7777 u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4884,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,(R (R Z5783 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6980 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z188,Z3618,Z188,Z188⟩,⟨Z1034,(R Z5224 u87 87),Z1034,Z1034⟩,⟨Z1849,Z6126,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7159,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨Z1160,Z5395,Z1160,Z1160⟩,⟨Z2038,Z6630,Z2038,Z2038⟩,⟨(R (R Z2808 u56 56) u63 63),Z7419,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4678 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1365,(R Z5575 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6857,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3137 109),Z7575,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z927 90),Z4940,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u127 Z1617 127),(R (R Z5832 u56 56) u120 120),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2495 49),(R Z7023 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z250,Z3684,Z250,Z250⟩,⟨Z1076,(R (R Z5273 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1880,(R Z6314 u94 94),Z1880,Z1880⟩,⟨Z2662,(R (R Z7310 u16 16) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z423 1),Z4212,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1206,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1206,Z1206⟩,⟨Z2064,Z6734,Z2064,Z2064⟩,⟨(R Z2971 u26 26),(R Z7455 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4716 u56 56) u120 120),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1410 u92 92),Z5669,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6905 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3189,(R Z7603 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z986,Z4994,Z986,Z986⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5864 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),Z7077,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3760,Z320,Z320⟩,⟨Z1104,Z5310,Z1104,Z1104⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4328,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1244,(R (R Z5484 u56 56) u120 120),Z1244,Z1244⟩,⟨(R Z2099 u120 120),Z6781,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2992 90),Z7496,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z756,(R (R Z4795 u56 56) u120 120),Z756,Z756⟩,⟨Z1466,Z5708,Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z6938 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3276 64),(R Z7657 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,⟨Z1003,(R (R Z5038 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1778,(R Z6030 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z7118 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨(R (R Z1142 u70 70) u94 94),Z5363,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1992 u70 70),Z6514,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R Z7393 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z557 107),Z4502,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1286 90),(R Z5535 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨(R u64 Z3063 64),(R Z7534 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z813,Z4854,Z813,Z813⟩,⟨(R Z1515 u94 94),Z5744,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z6962 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R Z7738 u92 92) u94 94),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39428 ok39428)
