import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s34929 : Store4 := (N (N (N (N (N (L 5637 197927 17624978221092 5637) (L 15829951401634 14183106911304 15829951401634 15829951401634) (L 8470158879 8740315387177000 8470158879 8470158879) (L 117411 8597649457442824 117411 117411)) (N (L 20573393541 202083 13080339183664 20573393541) (L 14642600485 19342580752 14642600485 14642600485) (L 14114132549 14182002491438 14114132549 14114132549) (L 8742248285049000 23659569166 8742248285049000 8742248285049000)) (N (L 74257 11841667356696 8319480261300286 74257) (L 32392960681 13214557428760 32392960681 32392960681) (L 15192072777 7472856570040384 15192072777 15192072777) (L 34557254353 67192868 34557254353 34557254353)) (N (L 9857679021583380 14182429793324 9857679021583380 9857679021583380) (L 14970393 6767927609027614 14970393 14970393) (L 111193 16246162642992 111193 111193) (L 9024343214502072 31736256616 9024343214502072 9024343214502072))) (N (N (L 99987 220471 16377544472614 99987) (L 14105727525 16521179750484 14105727525 14105727525) (L 21998972991544 7471616935095340 21998972991544 21998972991544) (L 28625445 22048425996 28625445 28625445)) (N (L 11279883 216433 8601228238968880 11279883) (L 31856089765 14587878470672 31856089765 31856089765) (L 8177645701663940 16522768597038 8177645701663940 8177645701663940) (L 63298283 6697694155796494 63298283 63298283)) (N (L 23794622093 16514591809560 23794622093 23794622093) (L 24474633362 16513104901144 24474633362 24474633362) (L 63283913 8458844703336520 63283913 63283913) (L 8813030826419378 31988440106 8813030826419378 8813030826419378)) (N (L 15482395 28496930862 15482395 15482395) (L 16257413657 7895064474849310 16257413657 16257413657) (L 65389273 6694669693491208 65389273 65389273) (L 51303210046 11704338502692 51303210046 51303210046))) (N (N (L 51714693 209221 13079533877290 51714693) (L 31321313957 7891764060893200 31321313957 31321313957) (L 102083 8738941534502956 102083 102083) (L 62771943 6696319497816076 62771943 62771943)) (N (L 45423243 213375 17617734106162 45423243) (L 6319525391 8458424870280208 6319525391 6319525391) (L 62235333 7261748993757238 62235333 62235333) (L 15195741743 67184660 15195741743 15195741743)) (N (L 47000211 14182426123294 47000211 47000211) (L 30702137 7895888303269912 30702137 30702137) (L 15725791765 15352397864974 15725791765 15725791765) (L 62071 32795846706 62071 62071)) (N (L 19662099985422 15419383005238 19662099985422 19662099985422) (L 17068248617112 7259822969346088 17068248617112 17068248617112) (L 12182188888462362 67178504 12182188888462362 12182188888462362) (L 199939 12254094320676 199939 199939))) (N (N (L 52252295 213335 8601227433662506 52252295) (L 16103487915146 11564214669328 16103487915146 16103487915146) (L 101959 24442858542 101959 101959) (L 33483510503 17615845089292 33483510503 33483510503)) (N (L 10611334667 21915268112 34409577532 10611334667) (L 15183667759 11565288411160 15183667759 15183667759) (L 11759150042745870 16518473613370 11759150042745870 11759150042745870) (L 15195757105 13076581087252 15195757105 15195757105)) (N (L 14430743 14182428744744 14430743 14430743) (L 5588619561984085014 11840971626526 5588619561984085014 5588619561984085014) (L 60951 15346766466084 60951 60951) (L 13237654830231608 64022588 13237654830231608 13237654830231608)) (N (L 11817509 33328787514 11817509 11817509) (L 8740697655 13766462829608 8740697655 8740697655) (L 24202299093072 7330049980126216 24202299093072 24202299093072) (L 212243 14315683870756 212243 212243)))) (N (N (N (L 71301 208171 8174891259944998 71301) (L 86569 16519569137736 86569 86569) (L 25954184863 23100677164 25954184863 25954184863) (L 118435 15961199507464 118435 118435)) (N (L 27017941637 201065 16241447172144 27017941637) (L 8199096845 15412515331088 8199096845 8199096845) (L 5912387943877872708 17068231524398 5912387943877872708 5912387943877872708) (L 29152811 31712663566 29152811 29152811)) (N (L 10876100105 12528862129176 8319481066606660 10876100105) (L 25950507665 15413589072920 25950507665 25950507665) (L 11829656495362064 7473268886903872 11829656495362064 11829656495362064) (L 34557252273 43546662 34557252273 34557252273)) (N (L 24870465173 15419380383788 24870465173 24870465173) (L 16257413687 8456777481874462 16257413687 16257413687) (L 23374361 16797529598002 23374361 23374361) (L 128747 67230830 128747 128747))) (N (N (L 5509637 220475 6697148158074922 5509637) (L 14105727497 17072537792608 14105727497 14105727497) (L 25954185905 13217241789484 25954185905 25954185905) (L 61196997 24732790796 61196997 61196997)) (N (L 53287563 211321 8386548860481586 53287563) (L 16241464267940 7050087903559696 16241464267940 16241464267940) (L 8177645701663880 13768341877814 8177645701663880 8177645701663880) (L 63298277 14312731080718 63298277 63298277)) (N (L 23794621065 13422887981086 23794621065 23794621065) (L 16020019 7472301445513240 16020019 16020019) (L 63283857 8740320487450702 63283857 63283857) (L 31779429 46168112 31779429 31779429)) (N (L 41760403 32255041582 41760403 41760403) (L 33470902967 8739901728136222 33470902967 33470902967) (L 65385113 6694807132445704 65385113 65385113) (L 67498721 8385584908751908 67498721 67498721))) (N (N (L 69127 216393 16240641865770 69127) (L 31319216777 6062589015505936 31319216777 31319216777) (L 11427678725 8458016311513132 11427678725 11427678725) (L 64868007 11426239368204 64868007 64868007)) (N (L 45425293 221567 13081412925496 45425293) (L 8468057615 8740312165951504 8468057615 8468057615) (L 31730013380 8739492632498230 31730013380 31730013380) (L 6597218146260130862 6696320571557908 6597218146260130862 6597218146260130862)) (N (L 11415071251 16514593382430 11415071251 11415071251) (L 16009749 8741137873420312 16009749 16009749) (L 6128982939130169364 58545194 6128982939130169364 6128982939130169364) (L 60983 26354944056 60983 60983)) (N (L 15277104901262 17068650459190 15277104901262 15277104901262) (L 8471209515 8737566608087080 8471209515 8471209515) (L 108235 6485212726839304 108235 108235) (L 220075 8386134664569892 220075 220075))) (N (N (L 5509489161 221527 12255704933424 5509489161) (L 6588487205 8455813530144784 6588487205 6588487205) (L 5876288089845695494 14592978742318 5876288089845695494 5876288089845695494) (L 33483510501 14312462645260 33483510501 33483510501)) (N (L 27821153931 13770105589776 34411153468 27821153931) (L 15179471401 11840163174424 15179471401 15179471401) (L 8389164252632262 16519547359290 8389164252632262 8389164252632262) (L 15195230769 17617726241812 15195230769 15195230769)) (N (L 40185479 26217569324 40185479 40185479) (L 33201943223 7470927861274654 33201943223 33201943223) (L 111303 29973575716 111303 111303) (L 34559356661 31725246526 34559356661 34559356661)) (N (L 30780246661 13769684059712 30780246661 30780246661) (L 8740695599 17065010295848 8740695599 8740695599) (L 47270113360 12112897269768 47270113360 47270113360) (L 217369 16789594470436 217369 217369)))) (N (N (N (L 71303 201009 12666679619622 71303) (L 14103629349 16520374444110 14103629349 14103629349) (L 50429598 14591636560940 50429598 50429598) (L 124611 8316999112361992 124611 124611)) (N (L 27022144137 200045 8316592164207664 27022144137) (L 5408123594653059084 6767925729979408 5408123594653059084 5408123594653059084) (L 5912387943877871624 16519547359278 5912387943877871624 5912387943877871624) (L 65918635 11426507803662 65918635 65918635)) (N (L 10884489741 13426107645976 17623922301032 10884489741) (L 13217941246096 7893826718952472 13217941246096 13217941246096) (L 54894225 8458843629594688 54894225 54894225) (L 9023792654438576 31987391526 9023792654438576 9023792654438576)) (N (L 29173822089 24470383662 29173822089 29173822089) (L 17068585 14589757518878 17068585 17068585) (L 31765065 31730751548 31765065 31765065) (L 67496685 11429460593700 67496685 67496685))) (N (N (L 9710085 215361 17615852953642 9710085) (L 24876765863 5569595485728784 24876765863 24876765863) (L 25953923248 15416273433644 25953923248 25953923248) (L 62245541 31175266316 62245541 62245541)) (N (L 44906123 217465 13492926052402 44906123) (L 6589011495 8457462797598736 6589011495 6589011495) (L 120523 16517131433014 120523 120523) (L 63298221 22855832596 63298221 63298221)) (N (L 14313150027912 12528863702046 14313150027912 14313150027912) (L 16016933 7261744967225368 16016933 16016933) (L 32405562001 8742247048732768 32405562001 32405562001) (L 33484564181 31721576496 33484564181 33484564181)) (N (L 40446092 24470385718 40446092 40446092) (L 25952604825 8459663699918878 25952604825 25952604825) (L 63069 23657996296 63069 63069) (L 67486401 12116655366180 67486401 67486401))) (N (N (L 18619911 218447 8316591358901290 18619911) (L 8175441434724488 6766276462525456 8175441434724488 8175441434724488) (L 55939781 8458428628376620 55939781 55939781) (L 16267921993 11701117277196 16267921993 16267921993)) (N (L 72325 13420736819216 34408003640 72325) (L 6589012521 6062590089247768 6589012521 6589012521) (L 31730010252 8458842287417398 31730010252 31730010252) (L 32275027174 6486176410133524 32275027174 32275027174)) (N (L 28628560531 11842341328936 28628560531 28628560531) (L 10844766130430996 6415121812836382 10844766130430996 10844766130430996) (L 14872050501780 114236 14872050501780 14872050501780) (L 64874167 32797419576 64874167 64874167)) (N (L 18979 26894700602 18979 18979) (L 5660817894048289818 15415736556584 5660817894048289818 5660817894048289818) (L 104091 17614233421832 104091 104091) (L 206089 6697697108586532 206089 206089))) (N (N (L 4758337232222555140 213345 12668021796912 4758337232222555140) (L 8199099941 6767238535206928 8199099941 8199099941) (L 60661447 25786610734 60661447 60661447) (L 33483510441 34396469260 33483510441 33483510441)) (N (L 27824823947 15415078076432 16248963387452 27824823947) (L 8737018385 7048714587756568 8737018385 8737018385) (L 8389164117101710 17070110579770 8389164117101710 8389164117101710) (L 12955628752379952 23933772836 12955628752379952 12955628752379952)) (N (L 41758343 26217575468 41758343 41758343) (L 6697699689188502 12528165346334 6697699689188502 6697699689188502) (L 126675 34418280484 126675 126675) (L 34559355577 31726819396 34559355577 34559355577)) (N (L 15690632610948 14594751899712 15690632610948 15690632610948) (L 17071663 7894516061208616 17071663 17071663) (L 34418834648 8315624722817032 34418834648 34418834648) (L 213279 8317827504185380 213279 213279)))) (N (N (N (L 75403 210231 13078997006374 75403) (L 7661178377 17070130262094 7661178377 7661178377) (L 8740696625 12530045447212 8740696625 8740696625) (L 28627557 19095624716 28627557 28627557)) (N (L 7048439726935172 209263 17620149510192 7048439726935172) (L 23264578189 8738250581634064 23264578189 23264578189) (L 29180138181 16520352668718 29180138181 29180138181) (L 25028950545508 12113702576142 25028950545508 25028950545508)) (N (L 9575653213215756 14182424550424 9575653213215756 9575653213215756) (L 16518490706064 13764315345944 16518490706064 16518490706064) (L 32405562063 7895482428857416 32405562063 32405562063) (L 64875251 44595242 64875251 64875251)) (N (L 7612489329617032 25812566062 7612489329617032 7612489329617032) (L 31748649 7050089782607902 31748649 31748649) (L 56994505 16385220598864 56994505 56994505) (L 65661164 17614509198372 65661164 65661164))) (N (N (L 43324037 198981 12667216490538 43324037) (L 24876765861 6765864145661968 24876765861 24876765861) (L 99907 7261197895761964 99907 99907) (L 29151847 6203738284902412 29151847 29151847)) (N (L 18422729546250 201607 16791473518642 18422729546250) (L 6589009423 7895062595801104 6589009423 6589009423) (L 61707915 7472305472045110 61707915 61707915) (L 121517 25540197396 121517 121517)) (N (L 13380115 13216058474526 13380115 13380115) (L 30696997 8739488605966360 30696997 30696997) (L 108227 15346491738124 108227 108227) (L 33484557013 46692402 33484557013 33484557013)) (N (L 75916 13770115551286 75916 75916) (L 13219017609368 6415398032922664 13219017609368 13219017609368) (L 42523 27952979976 42523 42523) (L 34557248193 8315628480913444 34557248193 34557248193))) (N (N (L 52236935 214357 8177090820087850 52236935) (L 7931189803 8455126335372304 7931189803 7931189803) (L 28641168005 8740315924047916 28641168005 28641168005) (L 16267907625 17615039779852 16267907625 16267907625)) (N (L 10607664647 13423421184016 17624983463992 10607664647) (L 8737021481 8455127409114136 8737021481 8737021481) (L 11759150178276422 8742241411588150 11759150178276422 11759150178276422) (L 32139496654 17616115622932 32139496654 32139496654)) (N (L 55913093 26216526888 55913093 55913093) (L 8470160935 7892865451577374 8470160935 8470160935) (L 61017 62504558 61017 61017) (L 16271069753 54566972 16271069753 16271069753)) (N (L 85667 30107549754 85667 85667) (L 16021037 7471616398224424 16021037 16021037) (L 115423 8314937528044552 115423 115423) (L 211217 8386546981433380 211217 211217))) (N (N (L 27015844487 220075 8316179847344176 27015844487) (L 14645746219 7893138450438160 14645746219 14645746219) (L 14112034373 30089966638 14112034373 14112034373) (L 8742248285587624 17623898183692 8742248285587624 8742248285587624)) (N (L 14175577117830 17068640497680 16799258171452 14175577117830) (L 5480322201191733288 8456089481795608 5480322201191733288 5480322201191733288) (L 10892382737 16522768597050 10892382737 10892382737) (L 34557255377 27960320036 34557255377 34557255377)) (N (L 7656975881 13426112888876 7656975881 7656975881) (L 8668436978551958 15414394379294 8668436978551958 8668436978551958) (L 126663 15349185540144 126663 126663) (L 9024343486091448 31729965136 9024343486091448 9024343486091448)) (N (L 5299825683971458054 16518897262656 5299825683971458054 5299825683971458054) (L 16545335 7895065817026600 16545335 16545335) (L 118501 17616112477192 118501 118501) (L 220447 8600951750447140 220447 220447))))) (N (N (N (N (L 5639 200999 11704606938150 5639) (L 15828072088710 14595423774792 15828072088710 15828072088710) (L 16543279 8459665042096168 16543279 16543279) (L 120551 17616917786632 120551 120551)) (N (L 22720877189 207203 13492657616944 22720877189) (L 8200149517 13213483686928 8200149517 8200149517) (L 10890807817 14594320924718 10890807817 10890807817) (L 120427 24733315086 120427 120427)) (N (L 2285640201 13423423281176 8389849006002238 2285640201) (L 25950509713 13764315339800 25950509713 25950509713) (L 13040390673 7895069038252096 13040390673 13040390673) (L 34557254321 22860551206 34557254321 34557254321)) (N (L 5047131659050690568 14591657289772 5047131659050690568 5047131659050690568) (L 31748663 7049402587835422 31748663 31748663) (L 25473621 16383601597488 25473621 25473621) (L 128635 32004693096 128635 128635))) (N (N (L 6836920372497540 210235 34403285030 6836920372497540) (L 7661177353 17070935568468 7661177353 7661177353) (L 21998972991536 7893829403307052 21998972991536 21998972991536) (L 26511909 22316862476 26511909 26511909)) (N (L 37558923 218023 17623907620912 37558923) (L 31856089741 15412515337232 31856089741 31856089741) (L 7614145052117128 17072526508078 7614145052117128 7614145052117128) (L 121579 8386544028643342 121579 121579)) (N (L 28089589389 16518886776856 28089589389 28089589389) (L 32528492194 17062862812184 32528492194 32528492194) (L 54891153 8741144315871304 54891153 54891153) (L 125557 32793749546 125557 125557)) (N (L 81563 28505319470 81563 81563) (L 16255308313 8458014432464926 16255308313 16255308313) (L 59093657 17611012184072 59093657 59093657) (L 51302161470 6696735035905060 51302161470 51302161470))) (N (N (L 43330181 209223 13491852310570 43330181) (L 31317117577 8454714018508816 31317117577 31317117577) (L 104131 7261747651579948 104131 104131) (L 64869095 8174063136557068 64869095 64869095)) (N (L 72331 215423 17620150034482 72331) (L 14910510631 8739899849088016 14910510631 14910510631) (L 54889101 7472855227863094 54889101 54889101) (L 29152847 6274108103346196 29152847 29152847)) (N (L 47001235 14594742986782 47001235 47001235) (L 14961173 8458838260885528 14961173 14961173) (L 6128983214411523140 55396388 6128983214411523140 6128983214411523140) (L 31780407 67200050 31780407 31780407)) (N (L 19662099983374 16517144830006 19662099983374 19662099983374) (L 8471737907 7470929203451944 8471737907 8471737907) (L 114379 5851894024521736 114379 114379) (L 203659 6697284791723044 203659 203659))) (N (N (L 6977933276680327 214359 17623906048042 6977933276680327) (L 16103487915146 6766963657297936 16103487915146 16103487915146) (L 20746823 13218583964718 20746823 20746823) (L 32407670473 12250873095180 32407670473 32407670473)) (N (L 10611334663 26210235408 14319978842172 10611334663) (L 15179472401 6766964731039768 15179472401 15179472401) (L 28105870991 14183076237370 28105870991 28105870991) (L 15195755089 16787446986772 15195755089 15195755089)) (N (L 14433815 15419379335208 14433815 14433815) (L 25684176563 6767240414255134 25684176563 25684176563) (L 12041175985327126 14523474927652 12041175985327126 12041175985327126) (L 6777679273082794040 131132 6777679273082794040 6777679273082794040)) (N (L 5263725831013024772 33337176122 5263725831013024772 5263725831013024772) (L 8740697647 14591099696168 8740697647 8740697647) (L 24202299093072 8174474916549640 24202299093072 24202299093072) (L 211225 15964957603876 211225 211225)))) (N (N (N (L 75397 212269 12254362756134 75397) (L 6587436581 17069324955720 6587436581 6587436581) (L 25819966622 13217241783340 25819966622 25819966622) (L 124651 16236078462984 124651 124651)) (N (L 22722978441 207209 16791205083184 22722978441) (L 14645746213 16512031153168 14645746213 14645746213) (L 5911824443228325896 14183076237358 5911824443228325896 5911824443228325896) (L 62773995 31981100046 62773995 62773995)) (N (L 10884489743 21917365272 8601230923323460 10884489743) (L 32397157033 16513104895000 32397157033 32397157033) (L 54894281 7895481355115584 54894281 54894281) (L 32407659185 25544916006 32407659185 32407659185)) (N (L 24870464137 16518892019756 24870464137 24870464137) (L 7664849433 8738252460682270 7664849433 7664849433) (L 25473609 34418287666 25473609 25473609) (L 67499765 67233908 67499765 67499765))) (N (N (L 9703941 208189 8174891796815914 9703941) (L 14107824649 17072546181216 14107824649 14107824649) (L 34544647865 13766999700524 34544647865 34544647865) (L 61196965 36730892 61196965 61196965)) (N (L 40705675 213369 8597655094587442 40705675) (L 16241464267916 7261194137665552 16241464267916 16241464267916) (L 8177645701662856 14180660311094 8177645701662856 8177645701662856) (L 63298277 15962004813838 63298277 63298277)) (N (L 28097979021 11841668929566 28097979021 28097979021) (L 14968357 7894513913724952 14968357 14968357) (L 32405562057 8459670947676244 32405562057 32405562057) (L 31779413 25547537456 31779413 31779413)) (N (L 41760395 32263430190 41760395 41760395) (L 24878338713 7895889108576286 24878338713 24878338713) (L 8741146621743256 8172550771186696 8741146621743256 8741146621743256) (L 67498689 17615046071332 67498689 67498689))) (N (N (L 3936775 210255 16378081343530 3936775) (L 31321313929 10877016751120 31321313929 31321313929) (L 11406618186253316 8739491290320940 11406618186253316 11406618186253316) (L 60657319 6204150601765900 60657319 60657319)) (N (L 74381 51141667 16242520913976 74381) (L 14910508559 8459661820870672 14910508559 14910508559) (L 27970341004 8458429970553910 27970341004 27970341004) (L 32409245391 8596276678510612 32409245391 32409245391)) (N (L 22293011 16518888349726 22293011 22293011) (L 30702117 8742237385056280 30702117 30702117) (L 32940337813 55402544 32940337813 32940337813) (L 65400563 27965562936 65400563 65400563)) (N (L 15281266963606 25812566074 15281266963606 15281266963606) (L 5658706694147429402 12529507523624 5658706694147429402 5658706694147429402) (L 128723 11288263542792 128723 128723) (L 222127 8597240898675748 222127 222127))) (N (N (L 9804456457 212315 7330605104653360 9804456457) (L 8200149547 11839089432592 8200149547 8200149547) (L 54366919 15417615608878 54366919 54366919) (L 32407669449 15961736378380 32407669449 32407669449)) (N (L 21378702983 14182422453264 15970863194172 21378702983) (L 8737020433 6415395885439000 8737020433 8737020433) (L 7825252091006094 17069305270330 7825252091006094 7825252091006094) (L 12955629021876304 22323153956 12955629021876304 12955629021876304)) (N (L 48050839 12530072972332 48050839 48050839) (L 33200369319 7893140329486366 33200369319 33200369319) (L 126681 14526159292452 126681 126681) (L 34559356601 31993683006 34559356601 34559356601)) (N (L 11842341913732 13770118172736 11842341913732 11842341913732) (L 8740695583 7050091124785192 8740695583 8740695583) (L 34553049809 6697143594672136 34553049809 34553049809) (L 218393 34402760740 218393 218393)))) (N (N (N (L 75399 207153 6697697377021990 75399) (L 7663276583 17070110579747 7663276583 7663276583) (L 50162846 15416273427500 50162846 50162846) (L 124579 8317823746088968 124579 124579)) (N (L 5921439234722948 203117 8386960908909616 5921439234722948) (L 23801976485 7471613176998928 23801976485 23801976485) (L 31325523653 17069305270318 31325523653 31325523653) (L 61707947 6696457205206030 61707947 61707947)) (N (L 10884489737 13765812719640 17624190737512 10884489737) (L 16518490708136 8456776676568088 16518490708136 16518490708136) (L 30253883081 8459668263321664 30253883081 30253883081) (L 8495820645179568 67193894 8495820645179568 8495820645179568)) (N (L 12664958429320 26220194862 12664958429320 12664958429320) (L 17068569 15414394385438 17068569 17068569) (L 23368217 31733897276 23368217 23368217) (L 34425399532 7329778860313636 34425399532 34425399532))) (N (N (L 18106885 219457 12254899627050 18106885) (L 23800925833 6062176698642448 23800925833 23800925833) (L 34410429624 16515789255724 34410429624 34410429624) (L 64342725 31712139276 64342725 64342725)) (N (L 53302923 219513 15966836652082 53302923) (L 6589011471 8738937776406544 6589011471 6589011471) (L 104075 17066889344054 104075 104075) (L 63298221 23929578516 63298221 63298221)) (N (L 14317311564940 13424767036446 14317311564940 14317311564940) (L 16016917 7472851201331224 16016917 16016917) (L 8459670569717904 15346490689544 8459670569717904 8459670569717904) (L 64349909 31990012976 64349909 64349909)) (N (L 78996 26220196918 78996 78996) (L 33470902953 8741138678726686 33470902953 33470902953) (L 47643 24731742216 47643 47643) (L 34559353569 6697147352768548 34559353569 34559353569))) (N (N (L 37556871 203089 17617732009002 37556871) (L 8175442375036040 7047751441333264 8175442375036040 8175442375036040) (L 60134085 8739903607184428 60134085 60134085) (L 16270021193 6696731814679564 16270021193 16270021193)) (N (L 88717 13421542128656 17617735679032 88717) (L 8737021485 10878090492952 8737021485 8737021485) (L 106063 8740317266225206 106063 106063) (L 16524813913294 12251946837012 16524813913294 16524813913294)) (N (L 55913107 13423427475496 55913107 55913107) (L 93751 11566093717534 93751 93751) (L 16796599297172 55409726 16796599297172 16796599297172) (L 64868023 67203128 64868023 64868023)) (N (L 20003 27700010042 20003 20003) (L 5660817893911712794 16515252378664 5660817893911712794 5660817893911712794) (L 128667 6203875186985992 128667 128667) (L 208137 7331015810904100 208137 208137))) (N (N (L 4758337233296296964 215393 6697698719199280 4758337233296296964) (L 6051088909 7048713514014736 6051088909 6051088909) (L 54365831 26862449710 54365831 54365831) (L 32407655081 8316999649232908 32407655081 32407655081)) (N (L 27824823943 15419373043728 16386402865212 27824823943) (L 15183667753 7259820821862424 15183667753 15183667753) (L 107089 15421642156090 107089 107089) (L 32409246441 24739082276 32409246441 32409246441)) (N (L 48053911 13217241782307 48053911 48053911) (L 8668436978558118 21221628958 8668436978558118 8668436978558118) (L 108183 15348109172774 108183 108183) (L 33484559033 31995255876 33484559033 33484559033)) (N (L 15691169481860 15418975371328 15691169481860 15691169481860) (L 17071647 8457466018824232 17071647 17071647) (L 34418834640 17615844040712 34418834640 34418834640) (L 215327 8599302482993188 215327 215327)))) (N (N (N (L 83595 213303 13491315439654 83595) (L 14107824679 15421659725908 14107824679 14107824679) (L 8740172337 6767929488075820 8740172337 8740172337) (L 27576901 9776971914252 27576901 27576901)) (N (L 7048439728771718 211313 8319478382252080 7048439728771718) (L 31855040165 13213483693072 31855040165 31855040165) (L 28104297097 15421642156078 28104297097 28104297097) (L 12814822679300140 6697144399978510 12814822679300140 12814822679300140)) (N (L 9575653213215752 14594741413912 9575653213215752 9575653213215752) (L 8457467242565776 14176633779224 8457467242565776 8457467242565776) (L 30253883025 8458432386473032 30253883025 30253883025) (L 64349875 26351274026 64349875 64349875)) (N (L 14868143221896 26222821422 14868143221896 14868143221896) (L 31748633 8457464676646942 31748633 31748633) (L 65385173 34418303056 65385173 65385173) (L 67234028 6204153822991396 67234028 67234028))) (N (N (L 51712645 200005 8175441552633898 51712645) (L 23800924809 7047339124469776 23800924809 23800924809) (L 35395 7472304129867820 35395 35395) (L 27577927 6274107029604364 27577927 27577927)) (N (L 18422729546244 213919 34406430770 18422729546244) (L 14911036967 8458012553416720 14911036967 14911036967) (L 54892173 7894517940256822 54892173 54892173) (L 122479 27956125716 122479 122479)) (N (L 4938833749578622995 13426109218846 4938833749578622995 4938833749578622995) (L 30696981 7895475986406424 30696981 30696981) (L 124627 29967284236 124627 124627) (L 64342741 25548061746 64342741 64342741)) (N (L 81439 14182432414774 81439 81439) (L 17068248624296 11842313803816 17068248624296 17068248624296) (L 63051 31174217736 63051 63051) (L 17694254547136 8597103459721252 17694254547136 17694254547136))) (N (N (L 39657095 218453 17620147937322 39657095) (L 5372023466279846922 8736601314180112 5372023466279846922 5372023466279846922) (L 60140229 8459665578967084 60140229 60140229) (L 6489413298765219880 12113434140684 6489413298765219880 6489413298765219880)) (N (L 6316368399 21915261968 16243326221372 6316368399) (L 6589010449 8736602387921944 6589010449 6589010449) (L 11757088458443790 13769684058170 11757088458443790 11757088458443790) (L 123505 12664263700500 123505 123505)) (N (L 14588969297028 13216730873896 14588969297028 14588969297028) (L 5586648824694721558 8455815409192990 5586648824694721558 5586648824694721558) (L 45591 131155 45591 45591) (L 16267915833 60870716 16267915833 16267915833)) (N (L 87715 30115938362 87715 87715) (L 17070637 7893828866436136 17070637 17070637) (L 114383 17614501858312 114383 114383) (L 216337 8597653215539236 216337 216337))) (N (N (L 22722974343 221537 8386548592046128 22722974343) (L 14641550861 8456088408053776 14641550861 14641550861) (L 9816541705 32241644590 9816541705 9816541705) (L 8460291869348008 6273007786403854 8460291869348008 8460291869348008)) (N (L 14177456430730 11222520970264 34421659708 14177456430730) (L 5480322201191206928 8737564460603416 5480322201191206928 5480322201191206928) (L 15192072783 17072526508090 15192072783 15192072783) (L 34557255345 31181557796 34557255345 34557255345)) (N (L 7656974857 13767023562796 7656974857 7656974857) (L 94777 16513910201374 94777 94777) (L 102039 28366108720 102039 102039) (L 9024343486083256 31998401616 9024343486083256 9024343486083256)) (N (L 24606232199 17068242825280 24606232199 24606232199) (L 8471207455 7895478133890088 8471207455 8471207455) (L 120549 12662653087752 120549 120549) (L 199973 17623367602212 199973 199973))))) (N (N (N (N (L 4650039322884967428 208167 12116923801638 4650039322884967428) (L 8104935117636742 15420049113160 8104935117636742 8104935117636742) (L 16543263 8741140020903976 16543263 16543263) (L 124647 13487288907784 124647 124647)) (N (L 27015844485 209251 14317294483504 27015844485) (L 14645748269 14175560031248 14645748269 14645748269) (L 14112033289 15418957791278 14112033289 14112033289) (L 29153899 37255182 29153899 29153899)) (N (L 6581132813 21917359128 8390123883911230 6581132813) (L 32397157037 14176633773080 32397157037 32397157037) (L 15187874321 8458018995867712 15187874321 15187874321) (L 32408707761 23665860646 32408707761 32408707761)) (N (L 9857679021583368 14594746656812 9857679021583368 9857679021583368) (L 8739122729 7471615056047134 8739122729 8739122729) (L 23374409 34418286640 23374409 23374409) (L 63035 67227752 63035 63035))) (N (N (L 68101 212283 6486041923969066 68101) (L 14107824677 16522781974624 14107824677 14107824677) (L 21998972989488 8456779360922668 21998972989488 21998972989488) (L 62247653 22853735436 62247653 62247653)) (N (L 40704651 219505 17624176057392 40704651) (L 31855037069 16512031159312 31855037069 31855037069) (L 8177095005538440 17074673999918 8177095005538440 8177095005538440) (L 62248621 13075775780878 62248621 62248621)) (N (L 28089589385 17064347627544 28089589385 28089589385) (L 16654588003474 7050088977301528 16654588003474 16654588003474) (L 63292113 8742243827507272 63292113 63292113) (L 31779443 67195946 31779443 31779443)) (N (L 79507 30107549742 79507 79507) (L 25952612009 8739489411272734 25952612009 25952612009) (L 65385161 19094576136 65385161 65385161) (L 26267245665342 8174478674646052 26267245665342 26267245665342))) (N (N (L 51718789 211273 14316489177130 51718789) (L 24876765833 8736188997316624 24876765833 24876765833) (L 100933 7472853885685804 100933 100933) (L 61198023 8314800625960972 61198023 61198023)) (N (L 38083205 217471 17623371272242 38083205) (L 8468059663 7895887229528080 8468059663 8468059663) (L 62235277 7895067696074806 62235277 62235277) (L 29150799 6485214337452052 29150799 29150799)) (N (L 7400970914441363 15415081746462 7400970914441363 7400970914441363) (L 30700069 8740313239693336 30700069 30700069) (L 6128138514200037396 58542116 6128138514200037396 6128138514200037396) (L 61043 48265272 61043 61043)) (N (L 10066995192540174 16518894641206 10066995192540174 10066995192540174) (L 8471737899 7893141671663656 8471737899 8471737899) (L 128735 5992631513925640 128735 128735) (L 206083 7330603494040612 206083 206083))) (N (N (L 70153 217431 17624174484522 70153) (L 31451858058 7470651104317456 31451858058 31451858058) (L 27038279 13768341875758 27038279 27038279) (L 32407670441 13075507345420 32407670441 32407670441)) (N (L 10615537167 13216054804496 15969252575292 10615537167) (L 8737020457 7048439709847576 8737020457 8737020457) (L 32132931215 14595394670650 32132931215 32132931215) (L 15195755057 34398566420 15195755057 15195755057)) (N (L 40185491 16515265781800 40185491 40185491) (L 25684176551 7048715393062942 25684176551 25684176551) (L 111315 15348108648484 111315 111315) (L 13237654827085880 26356516926 13237654827085880 13237654827085880)) (N (L 23264053893 13769684058147 23264053893 23264053893) (L 8740697631 15415736562728 8740697631 8740697631) (L 47270115416 8315212405953544 47270115416 47270115416) (L 213273 16239836559396 213273 213273)))) (N (N (N (L 83589 216367 8597241167111206 83589) (L 7661178405 14596229081166 7661178405 7661178405) (L 50429622 13766999694380 50429622 50429622) (L 120515 16373517940744 120515 120515)) (N (L 27017945737 209257 34405906480 27017945737) (L 14641547789 17061789064208 14641547789 14641547789) (L 5912387942937561096 14595394670638 5912387942937561096 5912387942937561096) (L 62248619 67181582 62248619 62248619)) (N (L 6581131785 26212332568 8319482677219408 6581131785) (L 32392958609 17062862806040 32392958609 32392958609) (L 59089615 8458431312731200 59089615 59089615) (L 34557239985 31182082086 34557239985 34557239985)) (N (L 29165431433 17065558470700 29165431433 29165431433) (L 16255315497 13215362741278 16255315497 16255315497) (L 31769177 16385214307384 31769177 31769177) (L 67499757 5992772710976548 67499757 67499757))) (N (N (L 18092549 209815 8315629286219818 18092549) (L 23800925861 17074685276272 23800925861 23800925861) (L 34544647857 14179318133804 34544647857 34544647857) (L 64346853 26343409676 64346853 64346853)) (N (L 44899979 214393 17616928796722 44899979) (L 16241060825228 7472300371771408 16241060825228 16241060825228) (L 104011 14592978744374 104011 104011) (L 32408717997 8388193296097294 32408717997 32408717997)) (N (L 28097979017 13423424854046 28097979017 28097979017) (L 14968341 8457463871340568 14968341 14968341) (L 30253879953 8741145926484052 30253879953 30253879953) (L 30722645 27963465776 30722645 30722645)) (N (L 40708749 33328787502 40708749 40708749) (L 33468804777 8458839066191902 33468804777 33468804777) (L 47699 22047377416 47699 47699) (L 67494625 6274934884556836 67494625 67494625))) (N (N (L 10228231 215375 16790399776810 10228231) (L 6486041818646664 6414432739015696 6486041818646664 6486041818646664) (L 5840189336398889988 7473266202549292 5840189336398889988 5840189336398889988) (L 8671741968485542 6274519346467852 8671741968485542 8671741968485542)) (N (L 45425293 26220194851 16379960391736 45425293) (L 5444222897855681550 8741136799678480 5444222897855681550 5444222897855681550) (L 31730013324 8739904949361718 31730013324 31730013324) (L 32409243343 17614236567572 32409243343 32409243343)) (N (L 22295061 17064349200414 22295061 22295061) (L 30702101 6063278089326622 30702101 30702101) (L 32939281045 58548272 32939281045 32939281045) (L 65400551 31186800696 65400551 65400551)) (N (L 15281266963598 26222821434 15281266963598 15281266963598) (L 5660817894048293930 22563806248 5660817894048293930 5660817894048293930) (L 108187 8174062599686152 108187 108187) (L 198921 17616119817252 198921 198921))) (N (N (L 9808650761 207763 8597242509288496 9808650761) (L 6588487181 6415394811697168 6588487181 6588487181) (L 60658375 16517131430958 60658375 60658375) (L 33481411241 16236615333900 33481411241 33481411241)) (N (L 27821153927 14590444349456 16383181627452 27821153927) (L 15183667757 11840166320152 15183667757 15183667757) (L 8389164252632206 14596199980090 8389164252632206 8389164252632206) (L 12955629021863984 22860026916 12955629021863984 12955629021863984)) (N (L 41758355 13424770706476 41758355 41758355) (L 25683650199 8456090287101982 25683650199 25683650199) (L 111255 16247770109988 111255 111255) (L 33485083321 32798992446 33485083321 33485083321)) (N (L 15691170269858 14182435036224 15691170269858 15691170269858) (L 17071671 7261197358891048 17071671 17071671) (L 17622443339984 7330462296989704 17622443339984 17622443339984) (L 220441 8316590553594916 220441 220441)))) (N (N (N (L 83591 212277 8316178505166886 83591) (L 6587436553 17070121873486 6587436553 6587436553) (L 98881 16515789249580 98881 98881) (L 100003 8319473013542920 100003 100003)) (N (L 7047339141565572 207213 8177091625394224 7047339141565572) (L 23801976461 7893825645210640 23801976461 23801976461) (L 28104298121 14596199980078 28104298121 28104298121) (L 8812479994762410 8385307078052878 8812479994762410 8812479994762410)) (N (L 9575649051678728 13770107686936 9575649051678728 9575649051678728) (L 16516476129424 8738251655375896 16516476129424 16516476129424) (L 32401366729 8742242753765440 32401366729 32401366729) (L 9023792654426288 23666909226 9023792654426288 9023792654426288)) (N (L 14863981684872 42759214 14863981684872 14863981684872) (L 31752761 16513910207518 31752761 31752761) (L 31765017 32807643196 31765017 31765017) (L 67237108 8174203796737060 67237108 67237108))) (N (N (L 37032581 220481 8315766725174314 37032581) (L 31319216807 10464699887632 31319216807 31319216807) (L 34410429616 17065547166764 34410429616 34410429616) (L 64342693 67180556 64342693 64342693)) (N (L 7118946179815563 221561 16241715607602 7118946179815563) (L 14911036971 7261743893483536 14911036971 14911036971) (L 61710027 7050093003833398 61710027 61710027) (L 121573 24734887956 121573 121573)) (N (L 14317311564936 21918938142 14317311564936 14317311564936) (L 30702131 7895063669542936 30702131 30702131) (L 43603 15346759126024 43603 43603) (L 65399525 67199024 65399525 65399525)) (N (L 78988 13218609922102 78988 78988) (L 33470902937 8742238190362654 33470902937 33470902937) (L 42571 35682312 42571 42571) (L 34559353537 7330466055086116 34559353537 34559353537))) (N (N (L 39654023 211285 7331841249937450 39654023) (L 8175442375035016 7469963909544976 8175442375035016 8175442375035016) (L 52791941 7895890987624492 52791941 52791941) (L 16270021161 8174475453420556 16270021161 16270021161)) (N (L 73231 11566787350544 8319479455993912 73231) (L 6589012497 7469964983286808 6589012497 6589012497) (L 10892381711 8459666921144374 10892381711 10892381711) (L 32275027150 6697282644239380 32275027150 32275027150)) (N (L 40184453 26216520744 40184453 40184453) (L 7664854567 7048440515153950 7664854567 7664854567) (L 16796195850388 58555454 16796195850388 16796195850388) (L 17075645566134 49839164 17075645566134 17075645566134)) (N (L 22051 28496930874 22051 22051) (L 17070651 17065010289704 17070651 17070651) (L 17209720673434 11425702497288 17209720673434 17209720673434) (L 203021 8175440747327524 203021 203021))) (N (N (L 20573393543 217441 7331017421516848 20573393543) (L 14641550885 7259819748120592 14641550885 14641550885) (L 8106588688450694 27669328942 8106588688450694 8106588688450694) (L 33481396905 8319473550413836 33481396905 33481396905)) (N (L 10877042234502 16518884679696 34420609084 10877042234502) (L 15179469329 7470927055968280 15179469329 15179469329) (L 13040393801 16521157978170 13040393801 13040393801) (L 32409246417 43022372 32409246417 32409246417)) (N (L 48049799 13217267744812 48049799 48049799) (L 8668436978558102 13215362735134 8668436978558102 8668436978558102) (L 126687 15352405205034 126687 126687) (L 34559349433 67209284 34559349433 34559349433)) (N (L 7394316839 15419385626688 7394316839 7394316839) (L 8471211567 7261747114709032 8471211567 8471211567) (L 17622443339984 6486174799520776 17622443339984 17622443339984) (L 217375 17620146364452 217375 217375)))) (N (N (N (L 99979 214327 14315952306214 99979) (L 14103629321 15421668114516 14103629321 14103629321) (L 11263474171670576 7049404466883628 11263474171670576 11263474171670576) (L 27576869 6694807669316620 27576869 27576869)) (N (L 7048439728771716 213361 8389847126954032 7048439728771716) (L 31855040141 13763241604112 31855040141 31855040141) (L 31329718981 16521157978158 31329718981 31329718981) (L 12814822679300140 6697281838933006 12814822679300140 12814822679300140)) (N (L 9575653213214728 15415080173592 9575653213214728 9575653213214728) (L 91699 14588952212504 91699 91699) (L 32401366673 8739907365280840 32401366673 32401366673) (L 64874163 31183130666 64874163 64874163)) (N (L 14868143220872 26894700590 14868143220872 14868143220872) (L 8739115545 7261745772531742 8739115545 8739115545) (L 56994457 18826139656 56994457 56994457) (L 51303214190 6274522567693348 51303214190 51303214190))) (N (N (L 39131781 202053 8316179042037802 39131781) (L 31319216805 7258445358575632 31319216805 31319216805) (L 36419 7894516598079532 36419 36419) (L 27577895 6485213263710220 27577895 27577895)) (N (L 38083211 210303 8316592432643122 38083211) (L 14911036943 8739487532224528 14911036943 14911036943) (L 62232261 8457467897872438 62232261 62232261) (L 29679183 31714236436 29679183 29679183)) (N (L 39660179 13765814292510 39660179 39660179) (L 16020005 8458425944022040 16020005 16020005) (L 108179 16247763818508 108179 108179) (L 17075377129684 26353371186 17075377129684 17075377129684)) (N (L 19657937923086 14594749278262 19657937923086 19657937923086) (L 17068248624280 6767241756432424 17068248624280 17068248624280) (L 38427 31711090696 38427 38427) (L 197891 17615851380772 197891 197891))) (N (N (L 43851399 221525 17623369175082 43851399) (L 23130358922 6063276210278416 23130358922 23130358922) (L 55937669 8741140557774892 55937669 55937669) (L 6489131342348980264 6697144131543052 6489131342348980264 6489131342348980264)) (N (L 10611335695 26210229264 16380765699132 10611335695) (L 15179472425 6063277284020248 15179472425 15179472425) (L 11759150178276366 14594320924730 11759150178276366 11759150178276366) (L 15195757161 8597651068055572 15195757161 15195757161)) (N (L 77335 13426111840296 77335 77335) (L 5588619561984091174 11840968480798 5588619561984091174 5588619561984091174) (L 60999 131283 60999 60999) (L 13237654830239832 61921340 13237654830239832 13237654830239832)) (N (L 91811 32255041594 91811 91811) (L 21723960603692 8738253802859560 21723960603692 21723960603692) (L 114335 11700580406280 114335 114335) (L 218385 17616925126692 218385 218385))) (N (N (L 27017941639 197987 8597654826151984 27017941639) (L 8200149541 8737563386861584 8200149541 8200149541) (L 14114132551 33317483566 14114132551 14114132551) (L 8741766846058664 10189557213198 8741766846058664 8741766846058664)) (N (L 14177456430726 13421544225816 34422185020 14177456430726) (L 25950509737 12527360039960 25950509737 25950509737) (L 13040393745 17074673999930 13040393745 13040393745) (L 32409232049 31718430756 32409232049 32409232049)) (N (L 9855475836790792 13770112929836 9855475836790792 9855475836790792) (L 17068599 17063668112414 17068599 17068599) (L 126615 14527773057072 126615 126615) (L 8777846451450040 32803711056 8777846451450040 8777846451450040)) (N (L 31052354215 17068653080640 31052354215 31052354215) (L 16545327 7895890450753576 16545327 16545327) (L 124645 8175436989231112 124645 124645) (L 202021 8390120394250276 202021 202021))))) (N (N (N (N (L 69253 199979 7330466323521574 69253) (L 15829951136902 15420057501768 15829951136902 15829951136902) (L 16539167 12530044394540 16539167 16539167) (L 118467 14311925774344 118467 118467)) (N (L 22722974341 199017 15966568216624 22722974341) (L 14642600461 14587878464528 14642600461 14642600461) (L 14114132489 16518473613358 14114132489 14114132489) (L 28628523 27954552846 28628523 28628523)) (N (L 6581132809 26212326424 8317831799152708 6581132809) (L 32392960657 14588952206360 32392960657 32392960657) (L 15192072721 8739493974675520 15192072721 15192072721) (L 34557252305 24739606566 34557252305 34557252305)) (N (L 9857679021582344 15416291016748 9857679021582344 9857679021582344) (L 8739122713 7893827524258846 8739122713 8739122713) (L 31765077 29977245746 31765077 31765077) (L 128755 67229804 128755 128755))) (N (N (L 3412485 219451 12117460672554 3412485) (L 14103628297 16522790363232 14103628297 14103628297) (L 21998972465200 8738254339730476 21998972465200 21998972465200) (L 64344805 23659044876 64344805 64344805)) (N (L 44898955 203659 12668290232370 44898955) (L 12117892221068 17061789070352 12117892221068 12117892221068) (L 8177644761352328 13218583966774 8177644761352328 8177644761352328) (L 62248621 13488094214158 62248621 62248621)) (N (L 28097979023 17068642594840 28097979023 28097979023) (L 32527697042 7261195211407384 32527697042 32527697042) (L 59089553 8458845508642894 59089553 59089553) (L 30729813 24742228016 30729813 30729813)) (N (L 79499 30115938350 79499 79499) (L 25952611993 8458426749328414 25952611993 25952611993) (L 56988313 9776435043336 56988313 56988313) (L 67498737 8315216164049956 67498737 67498737))) (N (N (L 51726981 214345 15965762910250 51726981) (L 31321318057 5921851526102032 31321318057 31321318057) (L 13578310213 7895066353897516 13578310213 13578310213) (L 61197991 17614234470412 61197991 61197991)) (N (L 23257750149 219519 17624981891122 23257750149) (L 14910510607 8458837187143696 14910510607 14910510607) (L 62229133 8458017653690422 62229133 62229133) (L 29138479 11289874155540 29138479 29138479)) (N (L 76309 15419376713758 76309 76309) (L 30700053 8459662894612504 30700053 30700053) (L 6128983214411523092 55399466 6128983214411523092 6128983214411523092) (L 61031 25549634616 61031 61031)) (N (L 25677344399 17066900647990 25677344399 25677344399) (L 8202774059 8456091629279272 8202774059 8202774059) (L 114331 6203737748031496 114331 114331) (L 209815 8315765919867940 209815 209815))) (N (N (L 9804452357 218455 6486180168229936 9804452357) (L 88621 7892863572529168 88621 88621) (L 19172871 14180660309038 19172871 19172871) (L 33481412265 13487825778700 33481412265 33481412265)) (N (L 21378702987 13426105548816 16381571008572 21378702987) (L 6588486161 7892864646271000 6588486161 6588486161) (L 32132402831 15420031537210 32132402831 32132402831) (L 15195230801 8598063384919060 15195230801 15195230801)) (N (L 41759383 16518890971176 41759383 41759383) (L 25684176535 7259821627168798 25684176535 25684176535) (L 114393 15348377084964 114393 114393) (L 13237654558650424 27967135806 13237654558650424 13237654558650424)) (N (L 30781297317 13769707917376 30781297317 30781297317) (L 17071675 16515252384808 17071675 17071675) (L 47270115408 6486037360566280 47270115408 47270115408) (L 214297 16377276037156 214297 214297)))) (N (N (N (L 99973 219439 17616120341542 99973) (L 5513169417 15420862808142 5513169417 5513169417) (L 25819966622 14179318127660 25819966622 25819966622) (L 120483 34395420680 120483 120483)) (N (L 27022140041 199021 8175854674803760 27022140041) (L 14645746189 12526287350800 14645746189 14645746189) (L 5912387943877872648 15420031537198 5912387943877872648 5912387943877872648) (L 62772907 6696319766251534 62772907 62772907)) (N (L 10876099081 13216056901656 8389851421921360 10876099081) (L 32397157009 7471614250740760 32397157009 32397157009) (L 63283919 7895893671979072 63283919 63283919) (L 9023792654438608 31718955046 9023792654438608 9023792654438608)) (N (L 29173822101 17068647837740 29173822101 29173822101) (L 16255315481 13765120652318 16255315481 16255315481) (L 25473561 34418290744 25473561 25473561) (L 65923821 6203878945082404 65923821 65923821))) (N (N (L 18094597 211265 8597104265027626 18094597) (L 24874667685 17074693664880 24874667685 24874667685) (L 34544644785 14591636567084 34544644785 34544644785) (L 62245573 27954028556 62245573 62245573)) (N (L 53288587 215971 13080607619122 53288587) (L 16241464264844 7894512839983120 16241464264844 16241464264844) (L 106187 15417615610934 106187 106187) (L 123629 22050523156 123629 123629)) (N (L 12114126772360 26213899294 12114126772360 12114126772360) (L 30700083 8738938850148376 30700083 30700083) (L 32401363601 8742245438120020 32401363601 32401363601) (L 65399539 31184703536 65399539 65399539)) (N (L 40446092 33337176110 40446092 40446092) (L 33468804761 8740314044999710 33468804761 33468804761) (L 47691 22852686856 47691 47691) (L 67494593 6486041118662692 67494593 67494593))) (N (N (L 10231303 216399 34404333610 10231303) (L 8174891678910600 10877019896848 8174891678910600 8174891678910600) (L 11406619796866052 7895478670761004 11406619796866052 11406619796866052) (L 119401 6485625580573708 119401 119401)) (N (L 45423237 11221713563664 16792278825016 45423237) (L 90673 8742236311314448 90673 90673) (L 31728437388 7895892329801782 31728437388 31728437388) (L 16524813913294 7330463907602452 16524813913294 16524813913294)) (N (L 40184467 17068644167710 40184467 40184467) (L 30689813 11566090571806 30689813 30689813) (L 16796599297220 58552376 16796599297220 16796599297220) (L 65400503 31723673656 65400503 65400503)) (N (L 15281266961550 26886311994 15281266961550 15281266961550) (L 5660817894048293914 14591099690024 5660817894048293914 5660817894048293914) (L 128715 8314800089090056 128715 128715) (L 200969 12666411184164 200969 200969))) (N (N (L 9808654857 211297 17616122962992 9808654857) (L 14642600491 11839092578320 14642600491 14642600491) (L 52792967 17066889341998 52792967 52792967) (L 33483510473 16374054811660 33483510473 33483510473)) (N (L 27824824975 14594739316752 34414305340 27824824975) (L 15179471377 6767239608948760 15179471377 15179471377) (L 8389164252630158 16520352668730 8389164252630158 8389164252630158) (L 12955629020815408 23665336356 12955629020815408 12955629020815408)) (N (L 48049811 23128208428 48049811 48049811) (L 33201942195 8737565265909790 33201942195 33201942195) (L 108231 16797525927972 108231 108231) (L 34559355625 67206206 34559355625 34559355625)) (N (L 8033879178167428 14594341644352 8033879178167428 8033879178167428) (L 8740691487 7472303592996904 8740691487 8740691487) (L 30257295568 8174887233413128 30257295568 30257295568) (L 210207 8598065532402724 210207 210207)))) (N (N (N (L 99975 219445 17616925650982 99975) (L 14105727527 17070110579779 14105727527 14105727527) (L 8740698673 17065547160620 8740698673 8740698673) (L 8530729332999330 17623360262152 8530729332999330 8530729332999330)) (N (L 7048438653193348 209261 8599304093605936 7048438653193348) (L 31856089771 8456775602826256 31856089771 31856089771) (L 31325523593 15420836846638 31325523593 31325523593) (L 121453 11701385712654 121453 121453)) (N (L 4902734445166467080 14178129583128 4902734445166467080 4902734445166467080) (L 16518490708112 13214557434904 16518490708112 16518490708112) (L 28105872017 7473269960645704 28105872017 28105872017) (L 9023792384942256 24740655146 9023792384942256 9023792384942256)) (N (L 14868143221908 51147822 14868143221908 14868143221908) (L 14963225 17063668118558 14963225 14963225) (L 59093717 67223100 59093717 59093717) (L 67237100 8314941286140964 67237100 67237100))) (N (N (L 39129733 222127 8386135469876266 39129733) (L 31317118601 10464703033360 31317118601 31317118601) (L 34410426544 7050091661656108 34410426544 34410426544) (L 60132005 5992632050796556 60132005 60132005)) (N (L 72205 199555 16379155085362 72205) (L 8468586023 7472850127589392 8468586023 8468586023) (L 54367883 7261199237939254 54367883 54367883) (L 62245549 38828052 62245549 62245549)) (N (L 14317311563912 26213905438 14317311563912 14317311563912) (L 13388309 8458013627158552 13388309 13388309) (L 109267 15348101308424 109267 109267) (L 65399509 24742752306 65399509 65399509)) (N (L 40446092 13426115510326 40446092 40446092) (L 33468797593 11842310658088 33468797593 33468797593) (L 63059 25537051656 63059 63059) (L 34559345345 8174890991509540 34559345345 34559345345))) (N (N (L 43848327 212309 8176266186360874 43848327) (L 87595 7892176377756688 87595 87595) (L 30791799493 8458840945240108 30791799493 30791799493) (L 15194165801 8315212942824460 15194165801 15194165801)) (N (L 10607664651 11841665259536 17623372845112 10607664651) (L 15179472429 7892177451498520 15179472429 15179472429) (L 14919441935 8741141899952182 14919441935 14919441935) (L 32275025102 8597238751192084 32275025102 32275025102)) (N (L 55915157 13424769657896 55915157 55915157) (L 8470687255 7470652983365662 8470687255 8470687255) (L 45639 51422788 45639 45639) (L 127609 51415100 127609 127609)) (N (L 84643 28505319482 84643 84643) (L 8740173357 12529508576296 8740173357 8740173357) (L 25475669 8174200038640648 25475669 25475669) (L 206093 8316178236731428 206093 206093))) (N (N (L 22720877191 218465 8175442357940272 22720877191) (L 8199099917 7470925982226448 8199099917 8199099917) (L 102985 28476208174 102985 102985) (L 8742248285587656 17623361310732 8742248285587656 8742248285587656)) (N (L 7258857692533894 17064345530384 16386939738172 7258857692533894) (L 15183667729 7893139524179992 15183667729 15183667729) (L 15187877449 17070915889210 15187877449 15187877449) (L 32409246385 25544391716 32409246385 32409246385)) (N (L 78361 13217242578988 78361 78361) (L 8668024526163094 13765120646174 8668024526163094 8668024526163094) (L 114327 14524551819312 114327 114327) (L 9024343486091480 31193092176 9024343486091480 9024343486091480)) (N (L 5299825134215644166 16518487007296 5299825134215644166 5299825134215644166) (L 8471211551 7472853348814888 8471211551 8471211551) (L 6381115388755739682 12250336224264 6381115388755739682 6381115388755739682) (L 218399 8319476771639332 218399 218399)))) (N (N (N (L 83603 219447 15965226039334 83603) (L 6587435529 16521171361876 6587435529 6587435529) (L 11263474171670576 7260510700989484 11263474171670576 11263474171670576) (L 28625477 19900934156 28625477 28625477)) (N (L 11278859 215409 17623370747952 11278859) (L 23801973389 14175560037392 23801973389 23801973389) (L 31327621769 17070915889198 31327621769 31327621769) (L 25028547102764 8386131711779854 25028547102764 25028547102764)) (N (L 19499129481 15419375140888 19499129481 19499129481) (L 15494707 15413589079064 15494707 15494707) (L 59089609 7895894745720904 59089609 59089609) (L 65922739 31720003626 65922739 65922739)) (N (L 79387 27700010030 79387 79387) (L 16257413673 7472852006637598 16257413673 16257413673) (L 59093705 9638996088840 59093705 59093705) (L 51303214142 6485628801799204 51303214142 51303214142))) (N (N (L 43326085 206149 17616926699562 43326085) (L 24874666633 7469551592681488 24874666633 24874666633) (L 101059 8457466555695148 101059 101059) (L 29150759 11288800413708 29150759 29150759)) (N (L 38083211 211867 8598067411450930 38083211) (L 8468059687 7473262444452880 8468059687 8468059687) (L 62232205 8738942876680246 62232205 62232205) (L 29679151 32787982356 29679151 29679151)) (N (L 40708755 13770109259806 40708755 40708755) (L 16019989 8739900922829848 16019989 16019989) (L 109141 58530830 109141 109141) (L 126583 31722100786 126583 126583)) (N (L 19662099985430 15417633194038 19662099985430 19662099985430) (L 17067308306584 7048716735240232 17067308306584 17067308306584) (L 63003 31979527176 63003 63003) (L 199555 6486178557617188 199555 199555))) (N (N (L 52240007 210263 8390121199556650 52240007) (L 31452124834 6415119933788176 31452124834 31452124834) (L 8036632260609156 8742240069410860 8036632260609156 8036632260609156) (L 6489412817325690920 8315625259687948 6489412817325690920 6489412817325690920)) (N (L 10615529999 13424763366416 16793084132412 10615529999) (L 8737021457 11565285265432 8737021457 8737021457) (L 11759150178274318 15418957791290 11759150178274318 11759150178274318) (L 15195757137 17616920932372 15195757137 15195757137)) (N (L 8139287 13770111881256 8139287 8139287) (L 5588619561984091158 6415396690745374 5588619561984091158 5588619561984091158) (L 36375 131295 36375 36375) (L 13237654830239800 62446652 13237654830239800 13237654830239800)) (N (L 84517 32263430202 84517 84517) (L 97855 13216704918568 97855 97855) (L 115297 6907837511914504 115297 115297) (L 220433 13078728570916 220433 220433))) (N (N (L 27022135943 200035 17616928272432 27022135943) (L 6588484109 12526286298128 6588484109 6588484109) (L 14112034313 13769684058158 14112034313 14112034313) (L 8742248285573288 22317386766 8742248285573288 8742248285573288)) (N (L 14177456166022 11566789447704 34423760956 14177456166022) (L 23801975441 20416322584 23801975441 23801975441) (L 15187877393 7261750335934528 15187877393 15187877393) (L 32408720049 32792176676 32408720049 32408720049)) (N (L 9857674860046344 14179340426284 9857674860046344 9857674860046344) (L 14970409 12528166399006 14970409 14970409) (L 8670640303869078 15352406777904 8670640303869078 8670640303869078) (L 9024343482937528 67215440 9024343482937528 9024343482937528)) (N (L 12529537205382 14183098522696 12529537205382 12529537205382) (L 16545311 8458840408369192 16545311 16545311) (L 117443 8316174478635016 117443 117443) (L 208165 17623904475172 208165 208165))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x6ae8bba8ef8eee2bf8c8a33788e993ccb1e0b0a43a45e917e93bcfc690d830123ad77e6ae8bba4a983922bf80be23a81de27194ba2819efd93ad77a4a892a65db835e52e862216f9e690d7c3462ee82ce0e481d6073a40e0ca823e0d764df0a3829a937647b0d08bc6437917e0af87f691e647f91f8fdd939cb1e0d0a4e392a837d937e4da5e163f30a3a3f1936ca6e2a964d72288a9d92ce2462f297862c08b1e29ba4b1934c196288895e26564cf0b1a3e9932d0668f18381931c95a26764c32a9a4bf0a3830192eca6e2a764b743c90ed8ead78e20aa3aa5db64b356e82ae2a964af0a0864192ae26e0c064a70afa3e904ec8de2bf413704d800e04e64a32ad8bc9927c29a2a3649b1708849920c63e857640b2d4832d8efd7763c28e6e5e1a40a8ef969a1ff83428fea4825e26417187a4165e3649735f8f418efce6e5e18e469028bba0d1a3bd924c7021af648f2ee8b521da82ce8a0a48b0cda48705180a690364832c1a47191fd17e437647b3f7837d91dcbba20482e60e564732f290de91bd17e91acfde45ea3d5919c0ea918c1028a663cf2d4a3cd075c2e2075645f0d581ce0e4645b2128f4e17b978d42bcb1229a90ad410d06e41064578918842914d0ee913d0f2419644b2d28cde3bf63e72ec8b428f96447437a44345f917990fcd5e3cb643b3a487da3cf63bf8ef978a8f7a4370a3836590cd0de891642f0ab836590ac30a19f82fd909ce922028f3d901e4065e364232c78bc9907cf3e906d17a45f905e21064173d0a41335f976d903c2aa0a78045902cbae8ff6407170976d900cbb22f863ff5e2a3fb2eca3bd8fdc8d625463f31c983018f6cb1229a8bae8f663ef8a48a8d8fac7ca0d0837d8f6c29a8f646a318f86a18f9cf6e2f863e32d4876a8f450b345790b18f7ca6a2c1a3db2a3a29289150af2a3830242b91763f263d78a2837d8efcb428ef63d30b3832d8f3c2d60cb63cb3978e6a30b63c743c8fed8f0c63e79b63bf3d48be18eed0ee43c91658edc8428eccfde8ebd17e41763ab18985c279a492f5db977a0e481ce52e812e18885be24b9a962bf497325c8ba98bacbb28ba63a72cd8ef50f1c0660f163832cc8aa18d4c8a22a84c971d08b2a0c24c933258c922bf634f0ec8c968d446d70eca34e1b58afe325a3818d3c3b210087763a6a34d8e8d1668e7d0f23f5639b3128cf114eca9a39e44c7346814e14e84c5408d0223fd63970588ba98e4cd1a12f512f0ee912d8e3c1ea02d8afd8e2cc8236863873a78b4a33a8ef98e0c0c2101637f05684c18dec3ba38d864941fd0da41f637725f8ba98dcc462102636f3218c2d8dac85218c636714a84c58d8cdba8d6635f23780458d6cd0a34d63572cc8afd8d4c0c2102634f3258afd3bccef22b58f018d2d17e4544f7b3de80093e0cf8200262330eba2313f6c30a3e5cf963f6511f2e789990f8c3ae0f850fb2fb911e45b90f90f8cc560f86347318a3430eb83e1408d172408633f31aa33b0eb83d9440c3ae44062ef0eba2ed44bc2828c24f8f3e3912d400d16e40063370eb808e31b83e13dfd0023df911e34d510b2fb8f8e442633338f8f310f9c3ae31a8e360f98016192500f4019172403631b11683ae8cc83de2fc8bf68c6633300380121018c06130632f34684c18cac3ae00483e58c9c3ae0f9632321f808e31b88bd8c7c3ae31583d98c6c40600884c18c5c87e011a31325989998c3c02623782b62d38951453d12a3ebd0da3eb507b45390798c2ce36193630711ca3030eb83d58bfc3ae0238c6e0f762fb4498ffb4538ff98bdcd2605984c5440cc6a38d864e00583e53e1cf864408bed8bccd1e13062ef19086460058bfa0f962eb2cb8bdd8b9cfb28b8d17e3f741fb2b18fe645790c507dc1f600881f98b7c09a31e83ed8b6d79232b98958b5da0e1c99671057cace2b281560578ba98b4ce823b2a2cf212a2cb456915e41862c73b389228b0d1628afd14642462bb2ec8b3e2968bdd383c02e0038c6622f41d7075a281340ce0e33fcd022fc8cfd8adce1a18c62b317b85be58562af17185aa61f5b9b10b84166e662ab2ec8b423d98be18a9cbb2286895e27562830d1839124ecbb68a0492724e89262bf495734884c1252c9562b489498a8c3ae31b83e58a7cb4e0cc629b0d2834e01162972d383358a4d0e28a3d17642b50a325b89e13e4cf92428628b2b08f3d8a1cbb6235895e28589d58a0c8d6277627f2ec8a3e2f6627b257899136bcd1e1324dab36b8c0636a62772ca82be1d0838689cc30a89bcfde45f8fc589ac75e899cb520cd62630d08f0a0e0a25f3cf8d6f3fb90f2463433b3a98c2d0c9c33a2b6832535ac72a1ea8841351cd4635a8c2d352cd4a35b8c2d896c63e1af62570b0829a0c16253048894d893cb2a1c78ec1892c7d689062472c18bae2f2597f0d18395597d65e1c9870265f565f59786fa58a62430b1837d88fca0e88ecb1e2f441532c78bc1052c14a0548ba988dcc1e2fda23302183e588bc282192622b0e883c5) (packedGroup 6 0xdfa3b2212650b2eca5095dbc63617b94ba5a6976e06d8d7e7409e6627281f5965e3aa21165930d797921efa58f3a0a58b3c28f3d961c11a8a565838a3915595fc19609b656f04080ea01165273d7861e21b648b1caa54991ac3425dcc6be4a9c79e40d904b45d904940cd17e40c52a30d18bba0b38b4665fa2822f888560daa48a0d941cf073835e5e497724a8978a2eca3fe3d88b4656e871e1df9ea54a8c35e5e48b1a5dc92a25a682c620292a60d9828e91a95ba1c7830295b8fc591ac3660a3835e5e48b1a90b97868fbca6a2eba246395a3ed4a9d772202833e89097763fb8f0a94952a30d797922c697724a892a62ee834695f836a0d995ba01e828e0b0871e0c08fc63f3917e457917a439a46a89187be5e1997e0e682a60b88146011634b3b0a34a40c6467919832595fc3462ee835e5e497723a182ce90b997e5e187be5dd87063958f0a3b0a57b3cfa577910915142fd17e42f8ac595cc69a0c0656f45f8fde45ea24295acb7e909656729b82ae958cb3a2a9655f3918ec1956cbb22958b3e2f641cf073969a5dc977a6ae9775901c662779577f2eb8e568f741cf5de81ce56e97720d797921c48b2a0b083463a187da93b917e45ea40541ad06e41a41cf2ee977a0738b465df8be1073d7720d797925de87123a1978a2c681ce2ce9786955e24643b90f2459a54b3958ec1073d78a4a992a20d781ce52e8bba0b3997e0d197725e4977a1c48e86952917e45e835e5e48b1a1ef8f3e2d88bca43b90f25db906616f8849952d0de891a555073cbba0b3a28207581ce9526413462909f451909d5dfc2ce2ee997e2d18bde5dc835e5e483463a18f5a5e3a41245e917e5df8b0e955e42e5e164131efa4115dfd7720d797921c48e864548eca3298a3e5df6553065a54f3578a52266654b90387760cb65470358309896ce861c1a259950ce863c287f23cfa53b9118bc9941ca622f9646b0d797923a1a4073cf8f0a5dd63ff3d88be18efcb220f5cca63b2435f8ff83d63d5835d5e0c80e9254bc30d1a47524bcb162808bc10d7d77a24b969a94195ba0af835e2cd978689190de45f8fde8fa97750d7e50656e8b1e24b969a0f5977a1f98f4e5e3835e2b997825dd5ab305280455e0e3be3c2834291aa47245f8bae43797862f48a9e28088a25df435f5de892e5a687e6941835e0f58f4e5e38bb65e08d7a36a9ab10d7c3d63d3978e90197723a7835e8ef8efa56e8b1e5dd8f0a0d0a46a91c917e2eb90de5e18bd229b8a9e28089265df651b0658369941c92e5a683d65de87e690197720d792a24a982d689aa3ce0a382ae5e18bae891a3de43b90f24198f4e5e3a41652e863617b884a1a09e51905c06e03aa29a90389cf05e836924bd77a2eea4160b9a28265f87be5dd976e3c2892e56e89ce2cd8b4a5e1977e89190de45f917a3d08d8e5e081de52e862204d85be0359b61273cbba90582e68a08e9e0f58f4e5db977a5e3862635f85c26a59e662bf89ce36a492f2ee82e68a08e9e0d1835e8ef92a24a98b5289aa3ce3be806e029892e90364170f58f4e94697710f5e53a8f9978a8ef835e0f597723a78ef62cd978689190de45f917a3bc8f363ca886621b8dfe3c187be90586290f5c3d65a6a53a8f9a5065e243d794e834691d83d594fcf0e3ca653b5de835e7a9a53a1c995b994ec35e8ef8b523bd8e9e1be977194dce9e3bd652b334a52a30b65332af82fd94bc0d60bf652b3508f123c9652743c918e90965232c58a062f164139048f45928d05e419917e43c8fde43ba4a20df651f1f98d7e1708846417917e3f7917a0df8ac23d1651b5e3835e5de976e18985c21be9e4d945e4220afa51343d837e3fcd06e3fc650f7a29ec21a29de9942ca4e2f7650309283350d7c35e3d5a501941c80a90165030d787520f5e3be0f5a4ff2e98f290f5d7724a883660da977692b807a18fa17686383d693ec6967e664f71af903b4579039933c30292cd0e691bd15e3f3641b3a68e9630b64078efa41a909917a463917e43c90de3fba4b22d9a2418edc8423c2834291b905d6aecf0a9338d6e90948eb8ed837d0d7d77a0d7969a23aa3fe1f986f66ae95ba0af8b1e93c884a3d3a40593cd05e419917e43c8fde43b837e93acb662f2641b8ef8b7e2d8a24291fa4b16aec7e61bd875e5dc9aba90664df19aa45b45f90321af48eb5de835e5a687e67b788ea8ef9f164a886c67a1867619c9d8278080860f548eb1dca3be7c592a27b186961a69e0276082aa0f5435f5dea45a23a835e3d49789916cbba1bd8ada2c08b362d0997e5e1978a1ef8bae2f290ee43c9066906c8421ea97758ebc7da906a4398eae3ae45e435f2ee977a0d795ba8ea997e0b987718eacb1e1bda3be1ef97763c287aa210905e418917e457917a3f3a28a93783010d7d77a23a8bba1bd92a24a982ce1d7997e5dc87be0d794ba9169abb8ef905e419917e43c917a43ba43a2d8a4b123acbba23a8be25e248eb0d1977a1bda4ea56e97763c2a4f25dc82e68ea8e9e)) (q (packedGroup 6 0x1182da8a0665361ea6520f666f306583619bbd2ea4bc828e0ac82a60c082ba0af96c62ee81d69af66eb0dea6e72de89b59b8c8d628b895198fc9f698fa6019b7c0260ad66cb0b08b1e0c2a4b20544fdb2c78fda89166c399a8f25994e6ca57781ce9b0986e03786f6994a6db2c782fa3f3915e4398bd22798a0228189ea61f94e25dd98719b5c95e26666cb2cd987657786f645e4fdb3f690f5939c2be93966530a3829a99466c72d28f4e3378eed927cb1e3918e6e61d8a6a2eba49d9b0cb4a1bd95de45e987639ba4d59afe45e011517b2c7a2460a690de439917e457917a3f3830243bcac243b43db1e083d9930e5763b050ef98c98510f6d87a0f68ace2b690ee57781ce61b988232c87462c78e823b2a68a454915a0af917e45796c645e90e62f28b623cf87be65f50ef2cca6c661d491b32aa6bd0f6d5de61e891a9b081ce62087464baa6c661d88ae0f6a6ca61f8caa29b8b1e9b490ee43990f245791663f3a4c19b4cb1e88f8bd253889e6228a4d6065a6cf3c889a19b2ce822c7a3520a3a6ca2f489e635788a226489a2257819661c89fa53866cb1d190ee43990f245791663f38eca0be844e77966c76208e8261e81ce577874656e66c39b0988122bca6e39d88ad9b0c1ce1d19ea59afce563b34fd73a095b9246c1ce577988261e986e32c8fd624698759aec18a0ac83619adc3660da82b20a9a6b13f5d86e62095de0738fd689166b305e80459abce463be66ab1a3869e7e766a74128fe10a8c32e0cd82a295b645f2eea45d9a8c7160b090ad9a7cbb228f8bdd9a6cbb235e98722898bdd989c2c260d516317a8ddd424ce463bc4fd743b90e643c915e4598fce9894a9f9608ecd246ca6e0378b2a1d191622b08aba0c28fd23f5914643c9092459891a3b3888a3918a9d9a5d1462ae909224766272ca87460378cb29896693297811a0caa68f2bd8951458ca6e2ca874632ca68a3b28abe458916645190f24248fd624682fa222828e2a8668b2ca87460378cb29a1c30a8e88ec99a0ca1a26464c33b28ece2b08e46930667f0af837d99ec9ea98666772808ddd99ce3aa212666f417884599acf123c38c2d999cba63cc644f457908d354e4b20be4d433548d413fbcfee9138839998c0de53966279898309350cd4230b659f0b3811a0ca657b3c2a59d2f8cbb23d68be18d3e57a3b2600f45f917a3cf5afb6bea00e8d38afd997cf0a1fc8e923cf647391ca65b2ad8ab25e166573a7875e3bf66532a99875941cbb2941664f3609815931cdd626c8d2e931664b2c68f0a1ffa471991c71a990ce863b2663f077987198ec5b60fa9e0998ccf0a98c4a8b29a8a8998dcbba2d18be198ccf3e1fe981598be5ce213662b212905e4188fdf45f915e3f7915a0dfa6272b08ec9988c73e212661f32a8cb2624661b231891d985c28e984cb362a9660f1c285e6212660b032811a53885ea08d66072039815980ca0227d986e96ee28661c54bb35f98153e2c7e63a0873e0af8b2a96e94b9002c00a4368f898bcc3b68bc65ff0af8301958ca6e95865fb202a24197dc4566e865f317a9e6997bc32697ac32a0b58775979c1ca60565e32bd832942dd0f242d4fbf41b8fbd977c1ce04da5d26f9509745f9095976c5e617894f5975c1ce04d9bce974c0d203695e18cbce82974430f0eda32d0bec30e2ad82f9956cf5a95665b3201a5b1974cd7e3778f469109135973c30291b90612a9ca6e2a946c32ad8ab21b064d729ba4d58d4ca6e8d4514345191413c9cd5e3c965cb3a68cc23bb48af22b8a9d2a9ce6e2a965c717985b260a65c3417884996fcf4e90f65bb45f905e4548fc62128eca114830996dd06a21265b30fa86c196bd18a406d14640665ab3578f31969c7ca0afa5a3210a3b28fa65931ff97851b9cb2a1b965739608ec1955c80e06d94ba0e1917e3fb90de43c8bca4638b623cf57933918f355dec95e2ea5777065895e35789995a6e5723b055bb2c6a55552ecfde45e837e0d7cb7e3cf41cf5dd94ba0738bc25a6977a2eca3fe3d88b4656e82be0d787fe7b7435f52e81ce2f0969a0d0835e5e487be0df8fee3a08f0a43c918e3cf46e70c0a3a23b046e31b88afa1b9578f0af90ad5ded4ba0738bc25a697760d0835e5e4977a56e978b0af8e821ff8f0a5e1e25e0df577b52e81ce2f0969a5dd83425e2835e5e48b1a1d387fe3c2a4722eb97865dbc2ae0b58b3a0cb54bb5db95ba0d797922caa5925a682be5de87425dda3ea3f7917e3f1830296894ba2cb829a5e1576f9688b4652ee5a22ec8bde2f8a5925dea50a3d694ba5db978d968d78a0d797925de8b1a964969a96895ba1d082be5dd87ca8faa4e693c884a3f7828e45f83723f190de0c28bd2089819652e65a3964969a0d797925de97761f283429688b3a5e18bae9288d69968c3425de87ca0d797922c6872a35a906293ca4a24578ac22eb915a5e18ec229b82ae3918aa5964c35e5e4977a0738bba0b9997e5dd87be964917a45f905e35a659f3a087ce907659b) (packedGroup 6 0x8a6a6f1014c3da01485f632898827a59b72125811e7bb986e329987e3d68be53eac95e2744ca37a580ca0f6805217d98828ae8be661b8f5a61f8ca67bb848e95f45f72d08bdd018cf0a1fb9785014d87a9a680523ea96c662092ea4bc9e9675da71a3fe9875014c0529a698820f682021049e966dc849611f848a0479eee77c9e5a61b8ca20188ca688a902217d405361ea69a0148faa5b1a71e61d92ea4bc9e9675d8ffb07582b20a980461de82e69174fab5778b1e0afa69e0c040537a5805203282020f684120659c5e09b817611c848e3ea9df23fe9eed9c7d87a9a69882071a71b2eb95de2c7a7172f190e28a3a5b18a4cbc68a48a8d9a6e69a61e67130b682893fecc3a3fea22991ed0de43890968a38a8a222a39261b8196934899691e826261c895a06a89b59a6d5de2c79e969c39876984a69a9bb670f5778b1e2eb829a2f1a4b245e670b34b8f352fbc00a2fb54bb8f1918e52e8f459c1c8fe42f66579958eb9976d05a976a652222a6d33918aa90a4d86e0a498719b2c2be9bf517f45f98159aae69a0c262a3023a2a19a7d5de6208b2a9a6e46e99266938ee8bd1995caba24466533298ecd992d0e62f466278b890de2f465db913905a32989122ae8ec9971cb2a2f465b33958a8d950caf23be517b0f695de1bd875a45e647b23088c661c81de25789d58f7cd7e2018f458e4ccea252636739ba4b93e0c88a3e063633a78ef90a4c8c60a44f830a68a89070d5de070986e0af81c62a2888a23da4d261c8293979a6e9071c29a57741c303295de0af82020f684124bb92e623b8b4a33aa6e2254894a61c88c2222a6ea2a281c207180520a480e23e08f9d8c5c8d6250630f1c5a6c901dc06e01d8aa18b7c2ea02cc0b22bf42df0b780456bfc08a8c55afb6bf9af90a8cb3a0a862af003a30d898cb4e9a462570d0a6496e6ce9296c517f2c7a47945dcbae8f751732c6a54145bc07e8a8515f2c4a255456c7fe89851471a6a6a944cc5ca9765123172a5c50f1cc460f1511b30ca361441c3b68e450ff0eda36543cc42a6e650db16fa2ad41bc43a8b743ef0e983ed12dc3aa12d489721d8895226c876226489f21d889d2a4ca6a2a44a8f29a8a8d2a1ca6a2a1505341b9051421d0f24214fbb43c8fb9432d1724324f8345c8f8141dd17241d4ff745c8ff5435d1724484fb74518fb5430d15e430505b45791592e0d1762e0427745d827540ad17640a501745d9015411d17e41148d341688d1434d05a44c50cf4169119420d05a4204fa34368fa13ded16e3de4bef4418bed432d0fe2fb4b834358b812b1d0ca2b150c74348ac5430d0c62b150874338ac53f0d0c22b148d342188d109dcfc209d65df3a0a5933c2834296465d731e83f30e983f1967c4be30584ba00c864d935cb32935652b0d1a4af0b38395893ce8689363ff2d4a6558f3cb4e96763871d7a3cd8e0c3ba92b637f29ba3818dccbb28ff631b0eda37d8c2c75a8e141d72ee81d58a0cbba8a062f70eea309255c3b625550a32ed90a136bc3b636b48bf21f88bd390ca76390428b29e82890f7c3ae0f7440b0ec8409103c3b210344bb0ed84b92f9cbb22f94bdf2ec8bdd101c3b210144030ec84010ffc3b20ff4aab29b8aa92a8ca6e2a849d72ed89d52facbb22fa44cb0ed84c912fc3b612f44c30ed84c1276cbb627649d32ed89d1277cbb627749e32ed89e1193c3ba193464b0ee8649190c3ba19046470ee864588bc3ba88b626b0b5a2690e7cbba0e743932ee83910e5cbba0e5439b2ee839989fcb3e9a744c70ed84c584fc3b68bd5fa7149a3197c9cb3e89f5be7062817a44fc04690382ca0ca4bdb2d48c9e115843a113845225289528bf8af623788da7e99f6a7c9a26a8dc4bd70468196189826d0f6c3da57781ce2f58a6253880d295681363d69b81298cbb22988f5a2f94bd78fe98822ec95de073987e32a8bd63f694e218d80d217aa5de6f9a13e2cf893e2f64fdb2ec8a4e2f94bd78fe9882073987e32a95de1d18bd6538863603485ea3f6813633f9bdd3f6cb2a2ec8b3e3f3915a457913e2f789e69a68ddd3f3ce823b24bd757781ce8ae986e037a3fa33f988261f8caa6dda50a2b48bd67bb89ee61ca2a693481da01d81313c0c0762654aa73bd8ef29728e9694a43db99483da5778aa657781ce1cb95de07394e2034987a3f3a5d670181362d28cde3bf8f023a798360b08fda39b9875975d87a3d38fcf57781ce53880d22c7987e18da23e17a8a0e4399af2975a0ea6f39aee4578b4a24a8fce0c282ba0b08afe3a79835423cbae42b4aa761e81ce2a9986e423987e1cb8f4e7a9597f2ee997d423c0de2c78a0232b8bd2439915e4238fce2478abe1cb83092a9c1ce4ba8b4a2a98cde2978f4e3bf8af23a78e9a254894260d80f28bf87161029fba86b842280b4aa70738aa61cb9ea545ee6260c04aa761f987a073917a61d872e2d28b1e9b48aa643d8f969bb670335e8f4145ed87a073872e45e66ff0a683019bec8da2bf66f72ee81d605e823e))) (q (q (packedGroup 6 0x3d14a838fe98822a0805253895de89f8a1a61b98720358ca62318fce8b0891d2b1cac661d649f029902304a81a201b83612b1d87e06b90220d196c68fe988289f8ac661b502361f81ae2a0a27e61b8052538a3fa6208ca64088ada2b196c60e587be60590da8cb5023577a3fa620a27e61b8ca601494e20358e822f78a8228698722319852247a74a98c492395c8a8d06bd87e2a0805253895de61e81ae24898822f490e6416a44e91b902261b80d69b4502361e95de06b987e24898822a08bd2439905a91b8b329d6492301494e25778a8239ba4d661b80d6992a44e91ba71906bd87606b95de01494e22488b4a61b80d661e987e2a08bae2f190f63ef90e691b81c6408492361e805253895de61f8a822eb8bc6439a46e913905a438a28e9e0986e035a6ee620a49e9c381c6248678b1ffa67d248ca8e0bf89220b08c9e8d898359e0d87e61e8a822eb8bc6437a442438a28e9e081af577987e2a081ae61e67873918a8d9e0d5de0f6a49e8c2a77f60da77b99798519ddc2c21c083059dcc2c23a490864638f399cce7324624a8327980525388a0e282987a2a0986d9c8c9b29048f396f6e46e9c850230bf9bda40866bf079a28194cca2a9af4a832cf8bdd248c9222478a8294c676342c8ec19c7c28e1cd82f942ccb263918aaa22289229c78915409cb9e26745f30fe8ea632641b3032894d06be762620400b08a823a06c81ae06f85f20029025424d5de2c4a46e42c917a4248a8d018c342018676f0af81ba9ba676b4278fe904ec0b604e676799a8ba99d6e352935828e391a7599d8cb1e0a69b719d7ce562a1675b1cd83029d5cac23b067532228c9e253674f2e7899a264808222f674b91090899d1c96230b6743425a442981c9b295acb763ce62bf8b8a44252ee56a97e4ac73a095de01494e20358b2a3298a0a0af8a6a98194ba06a81ba61ca2a62308ac68af891d96ec1aa06ea5b952ed4ba0e1673f1cd8e560a686e59cecb2e2fa67373428c3232e90d734e90d6444673342789b99cbce823ce625f06d880e89783859cae42695da24d8e8e63e8e8a6419a6c1869a66727056a2f19c8cfe6426a6e99c7cabe3ac83099b4cca69b4671b2cda61239b828e92e82fe222a7172af89159b4c922247888a2af8aba0bf8eba0a3a6d19bbcb1e32989222478abe2ae82fe2a08eb99b8ce823cf66cf3638f453e0cbae35795de2c7805253889fa61c895e2648bca438a28e3e066431c7a6419afc8d627566bb3609d5b06f9d599abe5ca99a8f299a7c2c21c083099a6c966265663f0b0871e0c24cb732d90ca44463932d2a392254888a2bca6ae2a165c72dd89b56f6c1aa08d85c66055777538981618b90da6f642df0ba82dd014d77601489e65778be63d6a50a2d098822798ad289f986e61f89ee61c895e8a989d206a81de35d96c660582be3a0880e3d1918e950e3c60e164c72d08f662fa5efb93588a29b35777014987a7be986e27a987293189e65dd5efb0f6a4c61869efa620987a01489e6577811e339894a22288a261d8bae2c78d5e3898d7689190de4388e82910a28e3ce8a863c18e463cc48ab065a4d20d888aa8a664c761e805261fa60227d9872605895e280986e07481da2eda63e5b192ea4bca4d222a88a2011a29a61d8a7a8918baa4378f0691097817bed87a01489e60f69efa61f8ce21868f4e91ecd5e38b626f89b83797beca0227d986e61c811e2d28cea9b85d778a390e22f25b732eba715452c1d6091817a0629b7143bc9be9048f410a4e28e4388bc5014c05229382913e4cf924524ffb06283710a4d5de61e8ffa97190de91090ee5778ffa61e8b1e97190e691b82921cd83010a4d5de61e8ffa97190de91090ee0a380524ba92f207198760a496c607583469ae8362091817a6dce28245fc2da0114293577987a0148ffa97190de425a2e20a44ffb61e98826dc95de014a23a439a46e2c78ffa032824a40882fd3fecffa5778b1e4ba92f245f98760ac82a688e90e691ba6ee1c0983675d96c67be82be0bf5efb4bc92ea0ac82a65778b1e014a23a439a46e9bb870260d9d765b190de425a2e20bc82932918a220a45d7707582e69af517f5778b1e01483da2eba70e2f190de43890e643a9096910a28e91b91422a38a8a391888a75d986e2888a52065987261f88c645f82fe2429816360a4c57a4cada8a0517f0ae8ac20af96c665f8d7a1ef8f453fed17e5778bae3fea6f175dcb4a33aa5422535b73620828e071917f9849875408c2ba0afa2825b14ffb0d1985245f96c539cc90a7a441c343091863d240530708052577a3fa39c41c357780520708e731cd9881070cffa75d81c261d805257782b21c098363a7902239ca32677c867a7ac50232cd86f67bea4ba3be868a314a32677c41c357781c21cd8051070d87a0708ffa2eb95de2c78bc643790e6910a46e43b82fd070d88261e8bae5778b1e2f183da0328ffa438a28e43790968b8a47a07096c53fec0520f695de4ba92f20a382f66dc80ee0418ca3) (packedGroup 6 0x6bece5661d581707680454b9c28e61b98762eb8b064b98e4639a8a8e8a390e22f189ea61c8d5e2b192ef02288bd4b9c0522d48f4e97292ea4bc829e0aa8296614876e0c5875e073a30260d864218f9bf27e6841e100a01d436c95e0aa8196934899a35588bd2a9dd762a34893065a4d2257888f22f8c5e26642973d38aa5002c22e08a986e61e8d5e00289e628189ea53898722578196266400b08b8d5e36d822a61b987a61d8bae2c180522f190de43890e6910a28e416a44e6be8a862a3888a2248ac661c88c66059882223832603290da2478cb2073810e03d94e261c8b062eb8bc643d8fbe4bb92ea4b992f28a6836205b82960025afb61e98762c18bae2f190de910a572605c0528e1a77d5b1e29a0d94ac7287a279223c0521bd8ece3b08cb23a181ce1d5983508bc22a61b987a61d987e280822e6208ac661e987608a986e61f822e620888e2eb892e439a44e4168ca62808b060148326032891e2ae90fb3958eb9436c0524ba92f20408d3f03a8ca1223cbae24b90e64168b061bd8e569944293045832508bd87a08a986e61f98766be9afe5388b0661f8bae24b90e28a3828e2a28a8e223888a43a914243d8fbe439a44e0148b5228092ee4ba92e64bc8e4e0a496c60b3a28206a98164368d3e073876e0cd80ca03d8d7e08ba40e376816e2598d2e2674d3f32b80da2478de237788ca34290fa34f429301482aa2c1987e2eb892e43a914243d8fbe439a44e437a4428b88a024ba92f20a481ce52e983689a80f6903a29a5775aff0a380524ba92f26bf96c6767c2ce91781d69035aff61d8b062eb892e438a28e2a2888a4379096280a4d261c88c6993a5e626f5afb014a38660d987e61d8bae24b90de910a7795e2c0ca1bd83253b6c9be0838ddd230ccda30b46373a198350a4c0da32b85ea247823637788c223181aa35d987225789e108ac29261e987601492ea4bc86360328112046812203e8eda08aa40e0a2cd5e29081868c4422b4ba92f28a6836262080522d3818601182ca0a2832e1dd86c694a82293b6c052048811a3b657770b3a2813b6ccde3d38d5e290862238b422b5b194e23578a4296e822a27e98728a1895e2668bd706181e908acbae2c18bc643890f68a38fbe08a816e2f589a1246cafa0cd46374bc92ea01486363398eda3578a422464edb0148b4e0ca8af629089512a7c2ce0cd463761d8bae2c181ce61d80524ba92f23578a4218d828e2468c9e337988239587322a78a8d246c29e252a2ae6bf818690346372908b4e0ca8af62548cde97b429361f80522d3987a61d8bae2c182925388a0e18d98822f18ac643790e68b8905a6148eda0ca832e04886f624681cd3b6c0520b582ce60d96c62f6c7ee0d0a24118dc63661e492b051836922ae2be437463761f82925388a0e0148b4e4ba92f222a96c62ee83460b383922f680a60448122073863617a8eda24a97768e18362061804629e828a2bf8e961914edb01492ea4bc8eda5dde40e577c1860da4edb014a3867679836614a30218f9f6a835869e1918e5e84b4bdb014829222a96c60b383460e481aa61f94e22838b4e8a5832a1db828e0aa81ce8c085ea2f68a1661ca64e2eb8b062f190de43890ea425a28e45089be2a28dde230a7512f6d87e53880528a5876e07385ea18da26a2d392ea5dd9f6a2f6841e84a8eda6be48ab61f94e22838bae2c18bc643790f68b890963ef88a93bac2d244f4bd7222a75d22ad87e5388a0e014a5ba2f5917a61c8a1622a8ee945ecd7a26f89ba2af8f832de83793bad4e261f80522d38eea2548cea073863617aa1313bad776538987e0148b4e2f589462548cea3ba81ce18da2fe17aa0ea1119f692f5c8c2235987235e89bd22ac12298281cd0a4d87e0148b4e2eb8b0604688aa0a498822f190de40c8ac60caa3ce0ae82d661496c660d87ee8964ac72c1828e6dc4a83189825d0a4d87e22a80522eb8b060a48a8122ac0524ba92f227da60261c81da074a40e22a4a830468a462f5876e33aa39106bc88a391a4b9014ca8206b80520f6cf5a071ca4a2f9405361e805253881c60f68b3261b8a0657780d62b198822a08bd2439a46e9c7805253895de61e81c60f68b3261b8a062a08ac662080d62f490e691ba44e4168e8242c87363b043db2b1988207195de61e8a8206b83da3e0833e0d196c65e298510f6c05253883da2798a0627e986e61c8ce6228a3153e0d5de2b19882071873601494e261e8a823e0986e0358e822f4a6da439828e416a44e91ba7613e0d5de2b19882071873661e8a823a0a3522f4828e43790e6910a46e0c082ba0af96c60e598521efa5892b1c1c65778a8206b83da3d38ce29848e6e2cd8ef23bb828e61486f61d6917a39f98363f182c21fc863e91641c761e98762a081ae07189e63e041c70718bae2a08bc643890e68a38a8e2b1a5733959881424cb9e3cc4ac72a081ae0f68f4e33890912a0d5de2c78b2a61ea3fa62041af61f81ae2b1a2ea577a3fa62087362a062c3427918a)) (q (packedGroup 6 0x42191863968e4e1e9a7760e288ca2338f4a34481420338bed410c8c64318f96410a7761af80d618f8a4e553567f5a2962a591967e59c8a6aa0d863e231a84e1af48f723d9c32655962570cca6a8969c3258c625ba12964256c967a0b188c6896a84f41090c5a12cca63b29152910a65e3d18d7a58d48f7587968656a96660b188f5a11cf4695d8ec923dcca63b2915240ca4428968f4635e99d923cca6a2a488f60c18fc63e590be45a88f123dc8f6242a845665ca6a40d903e8a3a39e2a4830623d90853f0ca6a655998e5c4999639588c60af8fc243190868a38f964598a920c1890a3b1595795291529108f3e3d18f0a35e9955a11d0be4548ec5a10c2c2896903a461a65da0fcb622f2683b3d1a4462f168370b182c256d683335e86be9f08f49a0bcb0e2ca9681322cc8a3218afda0acbae2a346a31ec86a1a09e8123cb8f363c38c6a39e65839608a8da08cb62248681f65997169399629a05c7b285d4c4b3138c49a00c8567a188561efa7fe9fb5b131d29b1201ea7cb0da834620964fb13884fa8185b2b6caa7ca93ea1759f2c66a19c9fd56cae0029f2a1fd6b7dade6ca5b131d882b600c834a1d287662158852009a8022e78f0e209827a0e49b123c7a382a05681b395a809a05c8561efa7ee7a1866a7c567a33a4a49f9e88bc56c4c36a3cd8e7a0658bf231a8c4e31981f2103849e2648a169275adf6b7866a6c46813318a811a00c7620ad874a8e08766a006813152a325a00c8563cb834a3ca8c5a39e8026302840ea008369a03ce823b09152910a80a997961da02cbae24868075a0999e0b0a259a00c4c621488561efa7ee7929e6a7a19e26135878e1589812152a7ff1989e019fec2c20c05b2b7b09b2a7a067f79fb9eda19a9e759fcc2b601e83699fbdeaa2159ec59fac5fa25567e73b0a7e38ee8bc59f7cb2a416a46e3b28ac20c067db38da22d9f5ca3a09b5b2b1989dfd6c4c6967785adf6b79e716c3ca322f95adf19c9de96b3dace6ca9ad219c9b0d6b3dade6c486966b35adf19a86626b767d37a1866a7b167cf2d98b625e167cb198a18d9f1c3960da82da01e82b59f0d04246467bf0b086e540bd0b640b67bb1fca2597bac90a7ba67b767ba7b65a264f79978e921fca4f570cce5670c67b7669a65e1fc82c218f8e9293de4f646167b33a19c33930a65d6d2dc326d2821a74067af2358a2a25467ab2838bcd9e9c7d60b1a4f22104f8f04887560b5a29522cc8b20aca37d34ecf8e34e674f9568a4a357a74e90f4ac73578ac5979c7523a7a5e59e8e00e437679f89595d991fe47e96e679b1d1a79703482f99e4cd5e264666307380d2998678f91b90e6891678b2d28cde2506783004812994dc75294d670b391a7099dfcd7e3d14c4b3128f359dec5c608d6763073a30a615675f20398219d6c80e57467539da89bd9d2c73656e671f3c287fa3cf642b60d83421ff8f0a3f88fe6412a46e0bfa42a0c2a70f196879d9bbc29a9b6c7020c066d305384c1995c8aa891664f1c0a64b18f83021af90323f148f323c8ec598ce4b6891660b0368235981c88a265660361e9831979cf6a912630f203a30d96ecbae2f1658b91fa24595ccd6e3d164975b0a3cf3c2a3cd91cc5c606d8235916c0d6329a3a18f3d6ba8f0c7fa9256393200a30f06d83858b1c7f60e060eb3a0a73d620d03e40ea3c661fd18652e587b0d087fe3c2a47161dcc6261cc07e8c9586f3a08ec1614cd6e60d4f8306e8f8226e58370d0a789538c3de00384054bcc0d28c346374208ffd014cce23bc400b01486360ab80090d5c35607883914bac1aa0e4400b014800a18d8b468ba8aa234fc9860dc40630b180612bae5823ae463761d8a6a014800a2d1a27e2f7986e2798a4a2868b0a61f9872231a3fa6208ca63a08d7a0a5909a461a6050a5d05a91390c23b2891e0ae86f683a40774219165002d2f24ba80520028aea01d82966208b3a0aba4da6148e6618d976e60d86461c1a3c118dc00a0148b3a0aba4da391985261e92f24ba8aea01d82966208b1a1d5863660d9152910a65d01dc0520028b3a61e92ea4bc81ce0aba6122a8a4da620a5ee2228e462c6873203280768e4986e34f8cb25388a068b1639300280522ce82ae984a5ee01d92ea4bc80fa8a6a42d89ed16684ce4b62f24d3f0ab8d3d0a5ce6e0a5612f4168ec184ac7063b04aeb014800a0ab8ae983ac0ca0cd463701486f61d586363b060d70b5833575dc8d62744aeb014800a61f8b3a61ea6122a8a4da620888a3918b1a75d986e2808ca62baa649807c0f67dac2d20ca5d7700280522cea35139ae4da2a88e46222a6552bad05a913a6552b8c11a0c949730aa8b520a5876e08a8e6a2be8ae22ba8e9a0cda3ca99a80f6903a29a25c5bf33578a5238b5aff2d4876e08a9afb2be832d4b9cba226642972d4876e0a550db31988bd08bc1ba0e0422b2d48ce21db8efd002c22e08a986e61e98762eb8b06014800a0a392e66209afa2a3a28e4388bc62798a0627a94e24369871) (packedGroup 6 0x1389c41a15c4b282768531469f41a13c07e8c0684b033877da10c14e8bc683712c9e499f8e7e23b2683304380f60115f1f10e9f1da0bc4768c068271c1873657e6823318a231862e15a8638eb2862681f318a339a06cb2e90068132c68bc9a03c9baa01cb5e2f14107041826d9ebcce69eb680307981e201167f738b89ca38867cf021808e2a84da73038c1a36967bb0b18e862c6880a9f388ab22a8bc991eca4291e66932c68a029a483d58d4cb32935a352391828e9ee67c73fa909e3f981ba23190c22da89b59f0cb2a0c0645b2caa4599efcb7626c67bb3a1a7bd9edcec295d8f399e3c96e01167772cca3519c4c56615e9e41788c57278866f701e80822a866b70ac8ff99acc3460da65fb8a6a6b5962c34e0d2810603b804595fc07ea0464e305181f183ac11e7cdca4695f5a5b077826609a818a9bd50cf04782693ffd0ce3ff59a73c2a49d665c26a261825d656cada2bd894d5c5c11e29189495c2c9922e78f25423e58a890502f23981da27540cf033908e40b86f63f556e33058e795a2c1920dc47a73a0a809033c0ce1d9874a5a287a55a6d69a5c5866e1999de95a6dd6679c8692778568b21583660dc834a5918642a0047a71d2908e1d8999640b80ce1d987a559fcf5e90f561f997a7c29ee47a76668bee1e99152459a2e2910a4b62f28b6659f961e65698365c2567f997a5fa5c847a72fb86f63a087a63b0564701fa8251e9c3661e9834a19d869a1909e7158acbca439905a91b9699423c0ce1d987621d2908e5a299a60b086f666699ee5d7863e2f687ee3f9903a58a4aa72eb8aa556dc18a9ac508f40b80ce1d987621d2908e56d562b3a486bd56dc7661d8874a58a9646033999a56d87ee18f83720d98ba60d286427599e7679c88561a487b23cb9de215295f5423c6f60a6908e666967d423c6f60d99f360a69d6e0b0829a423866a759502f66580ce1d987621d286f640b99ae5a49a5a0a68b1266697665b899f575cca5e09b599f0d4a711588c4d283450af1fb82c6509834240fa3c60e2502f66580ce1d8874a40b962266695ae70c963d40bd996033874a40b90ae66697555c3c2da65f50af938885642ba0e91e9dd7266687a542bc2ba0b0997e5c3502f1d899962fb87661d286f60dd82be40b8e560a690ae0c08b663f1a2e21e9a67d40bd99e70c99e51a8ca8e40b86a19d4cd723cb672b32e8fa30388fa244566df3588f2d70cd42670c8bd9937e4de3f1517f0b8917d4a9c63e1fb92a650964f72c38b2259964e30a69d8101dc0763b264ab3299f09909d05a3b2625b2ca80d698f60a706583717cdc34a1905c338f1903d6c4e7520e25a530d28365678c0d61ec9b69666c3460d959970338f620d983722f999672e9898a3cb571775b866275748f339588f15b8c3421fb82c692aa2413b1c4b28294e4f12e942d1e9c7a65c5967e66b47a73938bee1e94e4f3a187f22028e4e56e97211e9ce823b187a550bd42e65996e28138512725596713484fe13e9ca15b8c4e21399cb550bd42e7d89c7213b9f3550bd42e71b85067d0542f13684d671f502b3128cee3028e793f0c00e9b748f702188cb31aa325033c762410874a0a387661bd9b1250b88ca3d8a3722f9886a2b48b022cf859e17e8612185902a003807a07a836a2e98f2a391a2a6033814305088f620387fa5bf48f75b887fe630414320187f220296e5033c14203389e63f08142033a7be23d4fc323d8fc263499a266198eb329a32d033d8ea03341432b08e8263a814140ad0422f9942e0a382b6009834a07a836a8a9898a3cb8f363c18e4640a98ea0338ac2050ce92050962963ad71665987fa637571720198fa1fb96f940ace823b0915640a91529108f3e5c598ea99787fa63658eb658a4265ca57173ce8d7e35e98ce63a86a2607542f0d1a7c5410c01200c82b5232c7620a387661d286f6232942e59f90429ed567f65997161ffa81d410cb06a0d9042655964550bd9ae67d904318fa83693d48cb1d89b121d286f6410874a8e0828e1d886f62c6967e50b87a6232a80d5e3cbae5e348cb2c68e825d488c91e9ce821e9542f2c68e863b0a80a454942e8b8a44252e9721655e78e0c0567f3918b1a1bd8e563a0967e1e988ca58797531ffa4e559fd42e5c8880a9fd542f99787f2461a84240e95aa509c2c69ee50430a3942650b828e3938e82a0b8f0a410918640e87f2395a80550bce5666754273938e82a0b8ec2454a4423c290433cfa65e3b1c7fe2324e4f3a0a82e657963e6799726395a8229ca4bef2c6a82d23cca6a23c90aa42ea28e42f8f96455830623f8ec5233cd6215448cb5c3a81a5c247a7657a81a65642770afa4e1070c63e1ec9e71050d99a664996666c8f0a35e8f42461a46e0c180d62939531033d67e033999a664996666c971666988c63c28d7a0af8a6a07040cfa0d82760339a5267b814269742776759a4a68e814318f8f0aa0c40cf29a90425d499e250b94260d0863e3c286be40d903e40e999641282768e7a3c6)))) (q (q (q (packedGroup 6 0xada366308864e0da833e9aca5262218bfea5da4d22658d722798a468c9a7ca6b38f2221b8866a1786121efa15299f8b1e98967cb3038c1a3679296a5b928185bcb1e2c494394c5c87e8b68c1a3088c2a3038bfe4c58e7a2d48f56829886e219a16e9f282520cd82ce20953174c5a0a5a5cc61ea59cf6a21b6873865865e87c53172ff801e4c584ce8c99acf30880421939add4c5cc22010864e0078c1a3038bfea63a9668c992d23d78f56368931635f8c223039acea1c9f91a59e98e306803a132828e21fa2da0078bfea618606064854e8d08762045886209b825e1ef89e638081aa3d88f56a5ca9664eb9b724f169731ef8f623d5a6b20daa966a5ca98a2b09159a63cc1a00e84ca0078bfea638606064886e15387628d0698f3088042193801e2ffa3266ca69731ef8c22010864e0cfa966a62a9727ec9445a62d2866dc929da61cc1a00e860606484ca1556983069899d9a0c87e221a681a5fcb2e92e697b21f88823038bfe2cf8a5a25089460478cf14c0d30235e9315a45ca46a45697721f8886065899da5cc87e0078c1a3038bfe6dc94429348d72367941a8c9a96f35e9f916dccb1a6dc696b3a099a5a59c87e221945650e93b63a08b0e3958f0a3cf91864168eba6eba9632918995a57cda2278692711d83dda1cc31ea49685f2ff801e8c98c0e33b802e010803a9a192464869206a1c87b2a179ff5a56e9363ca69570daa9532e98f2da1cd24e32992297cacd7a36393556f7c5ae8cb5bafa1c944d6e1cbae92750f36e19bde43c9f2a10f9bada53c87e2208b4e253694b656a295a51c342a50c7fe8f5693f2b0837da4ec60621b69372e98365a4cca529e4692f185886da4ac3bea1485167d3692729c88821d383123aa8afd854d3b64b1801e010803a00b93129a187b20f0a1527d0687fa1f8551588d6227e062532d3887e2208ce6894422f1ff822da48ca1e9e4691f279a79321f88869e462db2cea2d9a46c88629c83462ea691721f8882a44c11a2d38945804c87e2218d5e2675bdf6e19bde7db841e804678b21f88829e25b2f11e9b2da43cb362a8616f2d4876a3a7a16e0b5a3fe89a912e1bb846ea3b647f2d48a722208e9e0b58afd866c76a902616f1d48ef57ece47e0df5f937e4a16e7ec8662866616f19586527f3615312c934d7e4df92854867a85b690b8c985fa8d050ff05390fda41c7429f069033a0a74925bc1d225b89d58c5ca2a8c5479b2a688bd1e5c79a2df8795230ccce23068fba3e981e06d94e9a3ec1caa3e68ff911a65da3ec1ba53568ab9898385945cb1aa2a5ad32d88b7e9455a9320287fe60c5a7b003801207f5a7736398a5538cc8e1168c565385a7312e84be0049a9141bdad269d9a721459a790e9c3a641b68d3212a3aa3d1686f93c88499a1c3b61308c1a011625701fa86d6a4cbf60f75a8b6a49a896a6c14e12e5a936a684d26a45b2f315807e0f7440332384016c9c34299f5adb315848601c83dd6b2c46e6b25ad36b4851a1449b256b4dad21479ad920dc8366cb5ae73caa8d23cc5a7f06e9a7d6b2cc8e02b84096b0cbae8955a6f0afa68569ac1920da43ff02e83fd699da666b99a6e1079ac9699da6a105842a6995a6b69a843e6b059332ed8bba54596f606e9931a3dc06e04b68f302b84059b7c0ae32384056c2cb8a9b740633a480615bfc7e61f687ce5bf48376c788366c268ef101802e30b68eb2eb9879a39c8221ba68d7026a8d50fcc09a0fc68e308081f5a37cc7232e409f0278596a3568db02b8045a35cc7e0fb68d33588f75a33cdf236a68c72f38bd22d7a8c5a32d0de96e68c72ab89b596ecb0696e68c302e81fda2fcb4690068bb2d48efda2dc67e1a19fd11aec7fa20396c11adc6ba2b086b588ac05688a68b3346852e8c65da3a2c9da21a49f7da2cc6661989d89a2bcb4694268ab06e89fa9898381a29cd8e3d068a323189ea26d63672cda365a27cd9a23889d1a26c95e2878d5622d899109fcb1627a8bc5055c27e0558045a25cb162f467432c588c627a8d8e2f4a74243763c33c2a3c1944caae2afa5122f168930b988120e7688f069836da22d18a463909e92d89b22ab8bc5a21c2ae9bc688372d9f62146a111a1fc4be132814e1574cdb3368ef99edccaa32997f1987ce829ed62db0ab8aa17c7c4ca1535ba71878869317cc5e3198f356e1dba6110842e1149b856e9df1e11384226e95f3b7cea2da8465f1f7c79b8d8b6df7a1449cc17cedf3a7f584fe7385f3b13e85067235cc76dd9e1a1079df5726c1ce987a2da62f5c7771d9cc681985127265cc713884e67315c777ce9f8213b9c75a1ee87a7d59cb2144a09da1ee87a13b84e2723687ba179fd5a14e87aa149ca213a9c7da14c4f6a14687b7369fca139a0917d3e87a13b85127d3687b72b84e272268777e1878a7ce60bb82e84e27fd68735158ca65035f678149f66138a101a1bcc620f7686b513940e27b941d8a4cb068a468673ef90f591fcb0691f68632868be9a17dce2139a09da16dc4a) (packedGroup 6 0xae9d7c232a99d1679ce56a8199e5ae8ce828038ab68b366fb3a9a6f9ae7c5ee650587f3a0a54a416987dae6c2d61d5833197ac2ae97a6b8b2d382ae22ca9aa8b6887eae26b7f40cab7dae5c17a07f69a38eaa9a18a7c2d604887568a76b9317294cd898e5ea339a261ae3c7560a46b8b8a6a885ae1c81e7b7560b06d960996be5ae1666b83416a549adfd152952560b06e960984bc72a84b6b7b2568b81addce820d087fe3c2aae29b89182461904a4168eba1a0865e1e76b730729469adbc72aa816b6b41a8d692facb3e2898be984bce82a51a5924618ab684b6b6732a8ebd8b3e2ce3b06b6316f8231ad7d05a9d56b5b3a09159ad5cc9e98f6b53329a63d8d7c8828d7484f17687b621348ff23f90c19decfb208d5bdf2039bdd3edc80e5414ecf454a3bd244c1b63eda77906bd05a9138ece06b8911ab4d06221266971d08b2a3a087e6ab45a6f8b982313f4da6e9a58fd1ad3cd826416b4b1349fd5ad1ce861c48ec1ad0eb4265085e65e86b4316c85c260141db0768045acfcba20db6b3b1caa9f9acdc7e63a0915245aa2e2910906a3d1a6e2212857aa8269db8b8a442a76624f3a18b2a417906240c905a91b86be89386760c041db0b783f603b81da23980c5accc34e2ea6b2f0478951acaeb2a1f787ca63c6b2b66f87f66426b270b7aac5ac8c72a1cd9655768dda27e7a14e19b9db5ac7cc0e3088eaaa746b1b2ff8c0e33b6b173228cedac4c34e2e682d6a70a9d28b7a40da57cc0e2208c1a221a95dac3c8262196b0ba3c8335ac1cb0e2486b03051aafd85fc66e85f6aff02981e9abec6f21b88ea21935d730469d71abdc0ce184aae5abcc0ce17e886dabbc0de70b6aeb04d9b81ab9cf6221b6ae33a08f0a1ffa34d657d05a61f995dab7cbf63018cf1ab6c0868d06ad7620880a1af6ad33b091528b8a4420d7a67dab3c2821936aa7329aaa5897c2be8976acb0d68ba9059c1661326ac7237a355ab0c0ee0fd8499aafc3ae0ed854d7edc6627ed6abb2cca4b9aade4429b86ab3a9e8f29aabc6668566aab2169ea5aa9c5c68cb6aa332a97edaa7e5768ef668b3a082be9a26a9b182886daa5c71e1b96a930af86e5aa3c1ba26d6a8b0298125aa0ea827a76a872c38b2a5a161ab86a9fae1139bfdaa0dd7a0bd9b79a9fe19e1a49fb51b7c6465a646db1b786da2bf4acf2b38ba9a9ee2f65a66a772c38b2268f67c33a88c2d92ce4b29f06a73318a325605c1d26056a6f46180ca91b83059e1e28e9e16a6b31aa3416e9cf5e6e96a671ff880e63c587f3f9987da98e09e81884fa7d56a5f23989e1a96ce82a7f6a571ec9ec5a94d9ce32c97c9a93cbb6235a355a92c4b28186a472098861a90c7fa9276a3f1ffa58da8ec80e540696b2c687bea5a6a370b0961d0b8c3460b8997da8cc1de8a042e30e681460b86a2f3e3a5e984ace8684a40af01a88621bc825211980ae04b6a2b1cda5fd6f9c11a2d38372a6a9be58d2c7068d26a2706d8381a88c7b2a87c4b21e86a1b6b48f3da85c7361c19625a84c7fe6696a0f92ca421a82cb7e0e06a071eaa579a80c5c217695d1572d63257287ae17f95e1a7fc2be96469fb1708e8235f87e2a3469f71f9a00e2ada2d1a7cd13217581cda7bc5e617681cda7ac7aa96969e30af8e821f9a9e2a77e2e2910a9dda78c742417a9e221069e70a982b201169e31d08b2a4548fc63b0869aa41600f3a087e6212a59a4178b7e80369df1f9a9db9b88b7e99f67f31f3a672a51617b8b8a4420e08b7e9b85a6f2ca9a6d1e2e7f20d941830d381820da47871e1a0a285e878e86d47871e2a0921e1a0691e2c7921e2a169a75c4c22fda325a74c88229c8afd052c14a0da4eeb2b68ee9a73caca2b9832d6becad66be69cb0b480c597acb4e046a5ea2b869c72e98361a70c3ba0ec86eda6fc64e1bb69bb2e98369978cad297869b723780c5861c0a601a812d82de0b6861878e877654b2c3a549a6cd182412879d3afcebe2ac8ecda6be442a51634b3a1a34a50952670b581161d58335498d2624998045a6ac2d203e83295b8cbf65b869a793f9a69a68c7ae176883da67cb3e2898bdda66cad22f769971f387da54750cf29790cda64c5d61eb883d42fe44242f8b6e9b8698f28d8bde2b48ada2758ba20e442e30b8827a01168ef69a8d6299968b70eca8ed1e9cb1a1e952a70d092a59d3cf5a9d343d72c583d58e8cb2a8e866532c5a6518f7ce928f762932eba291990c68ea2d63930b1a39198fcb2a99048d32caa63d21ec87a234515f1c0915d1e6cc661e6682f01ca82d93dcb2a93d43c705684b90e8c3a20f1698b0a68b1e2eb8a8e42aa2e299f69872cb8aa1a5bcb468dc48af2cc88ada51cf0a1f3a6e19e3cd7a9ef8f41413c79e413904a8f19182a5149df27789da239a78d378c92e28090ea4508de18d5ca6e8d549b327a88c626c677b035a779a17e85e4cd87ea4db685f1f187c24c967cb1fba6271fd93256b3c1960dc931600780420ad9ace854cf62a065acf21f81960dc801e4c58042)) (q (packedGroup 6 0x3a0881e6db995e2438a527b3595fab8995e3b259973f5a2ce045861a1b58b220dda4c21f9881e6db9e56242890e7b2a896437a17a06a9995930e2ce3f595cb1d595c98d2c27697f8b66a8362cf298a2cea78aa0658f62cf1b58b221f9abee3a0abde210aa061ed95fe576ab36957a8ed4b3c966a7952cb2c887e679550d343490093f7cca699d4fd71caa4c23f5a2ce1b58b2223b8fdea2b98065f2a7b60d087ca35a4fdf4b2a89643990f6416906a4b3a6523f78e461f2a56639597c54b3ebc65f34fdf43d906a2128b22329a9ee8d28fdd4b2ca024b292ce5f39f6aaf497fd930cfd61b5872a1f98a622c888ee930a62a988a89643790e6910905a3a0a6e23b08f06391a5a998aea06a9466232798a621f9a4c23278b223a0abde212859e3578e2635d8f46461905a3b08e463cc8b9e95464c32c89e56ab897c93f7d0de3f790e53f5c6d623b8eae3f58cfe8b386d632c8eae7c2a8ae3dd64279548ba29464fd71cf86d632ca2ce2c887e63f5a9f6298873e16785ca988aae26184fd71cf8cb22c88fd698aa4c2212627b84c90653f5cb2232c873e16785ca3f54d6b1ea8d6a23aa4264185e573a0a34e3b28b6289e4fd7795a622ab88fd5988c1925a2a8ee358855e0aaaa693f5cfd6617634f3a0a34d97ac19a35cac05966c0868c0651f0659a6a5a28d722e882aa3cc879a267634b0cf9a69325c2be1b58b22a7788fe0cfa4ed23fc7420af8b223a0a9de1f997864548fc699f8b6e3b28c9623f8fe58b3c72a3ab8782572c3761f988227a3489328888911b5c6d6a2b95c9898cf767a9624b4548b62aad5e170b187d60e15aab914a2456a9c7e621059e73a1ab7e50956372c38e568d24af30659a6a35c92e51b5d5ca58d86d61caab2aa81872a04693b2ae29f36679859eae846d757296361caaa061ca8eae0dd86d63dd8af2433c81e1f99edd2bce51e1b5ceae2d3811a0dd8a5e1b5881e1f99e8e6aa9aa61dd90ce9eba6062bca2cd1b5ceae898828e8928b1a2d3811a0dd82d63e3a58620887e66aa9aa66db86d6785a3ee5f198ee3a0ab3610e8ec9947e24a2c68eaea8b8f8e0a3a3ee2c697c667a98ee16e8caa92687de98aa4c34198b6684c624b3aba5eaae28f8e892936158dc72a572aa0658d5e570ab96839bc8ba2954563767393a24e78e8256e9f6a67255cb58da2ba5a096060dd8fda3d6966e2089632a51919241a85c20d087de9479e5698895c95a0d6361f9968189dce5683ace82930a9455a0c7422ca8196293a59a167826609b81aa032a27559dc48e254563758dac4283a963e0d09612acaab221ea9682ad0883e41790628b8905a9d5838a06a81ca8a19675ad0c59e16c9f3604795cd83ad636acaac421d08b2a0dd8a46065a59a167a0ea7cd8266954828a03cac35966c2be966884a0cf90629bca46eaf360eb167a0eaad0442b10aa8d55a0ce46395a4d65a06bdf2c6905e419ab97910a4b6b04563b2d8a6e158dec42afb8eae0dd96360d087ca208abde7b783823dd81aa43387821ca9e8d58dceae0dd95fe1ca87de58e8a5e58d882229b8b326aa9e8e1e0811e433861a2bca7ae09ba2cf04eab9558ed5fe1f78b1ab129642419a4f2170a4b62b0a2ce8918e469359639af7e2e2417abc59e9d0f641aabc5892c72a2c687d69e9abde19aa24958dd5fe58e8e8289190de910a17a3d181aa0728d7624e9635433c61a4336c4b57fa49a5906c47021aa69926c7de9266c43b10a9e259a6c43afb872aa819631b0fc0ba1024f9323181ca3608f91b0ec1aa8a95b1327b88c60729b11125c496acbc48e09b40772ca871e3a180752bccaf22b58ce6acb6c3725781fdb0cc80e63f6c2f3298cb25f96c2bb0a8a0227a99ddb0ad9c627d99d1693ec2a28089ea6936c2b69089f668b6467919a6f1b09d1864168eb9981c116b0950b792d90b62f18a86279a6053afc7323af6c27186826d3c0cba23c0a299b08cba20da5b131fd8d826c46c1f2e8a29a22e8995b06c2be89c8379b05ca5209b6c13a0fa6e1223c88e2656c0f293a2e969bda6e0e06c0b16f823508eca0608e658b294a589b01c95e2888999b00c28e9f769f341a884544cd132a7ca9ee5346bff0d0822dafec5d6211658b065861a9bca58a09b6bf706e81f67466bf302e81e98ace2b251a85c25216bef2c687e63a082bea779ad293ad0de93a97853afccb23af6887228a2d97dae8862ce82ae8b6834e0d288ba011a56e7da6beb2288b328d780f22516b27228a7769a6ab255c5c8a25c5699b286a99a3ea6be71708845af8ca1a2f76b2722cab26a79624b3a182c61af903e92da3c68926bdfad19152459a2e292da24b93aa249af6c1a60da6bd735981a626667e72c6a7e5af4ce5684b4f933778f9226f67572ada755af3c28e97f64272b0a425af2c5ee53f6b5f2adab5d06bcca62c8905a06b8aba8ef6bc71f28d69af0c73e1788849aefc28e96c6bbb2c8abb7329ab75ad9c732ad96bb319a8ec1aa8cca6aa86b83ae09185aebc7325f56bab3d6a8bd) (packedGroup 6 0x3e4800a2248a813e4c9e6280826206a9971383c11e0aba0a5057c15e047ab8e0a382a204e88ee4998b3a1b588b60aa800a224833a2a0ca823298ad76dc9a212a0c33a6dc9a226848fd6641433b28097bd057c11e2b586d6047813a0a8833a2798e0e28888ee06588b6057800e0048a820dd81fd3c9ce5696ea3ba3af4e0f5f997de395a5ba6dc90e60a3905a0c986f6994415f047813a23b88b606582a20578a8122dda6a2e9a51d16eceae3008c264f78e7a39583c27fc415f0ce8a2227986d604e82a2b0b88ee3ab8cfe093815e0a39b72688990668485ba3e4479b6dc93e1057c1960478eae0dda5ee5a2a9c6057a302a3090f10cec2a2065968209b42a30479996294a792357813a23b811e1b58eae0dd833a1dd83260a3819609b8262268899a8cd808a1e68b9e25789663c981fe384802a0b480ba0a888b65f797da27a9b710ceca529e48d5e04e88ee04783760658262268899a2e48b862e7895e259896207f802a02f833a3838f3122dccb2731433b0b58b3a22d8afe3a883393f5c9ee3f54de368589ee6424af33298de12bae4c24604ae32ba8a8d04ec11ea2b86d6594971604e997668789231c199e666f413b2c697162488a46047811a04e96521b58eae7cd81962bc859e098800a06a8ae20a396762eb99726dc8e5627d8a8e8a3915684a994e631996e1fd84b2407597365e90ae670567765c90ae66e4ae32d3811a2b8a5ee97896755c5c11e248813a0468f8e2919f365a0caf218956574f792b64b393ed248d6521b59a02248996a1c199e666d49231b5813a6829652680811ea2b9a06248828e0aa9b7222490b727d99fd248c196395a8ae6818bae2c6ab8e9bc97d62e8ab6642d916504ec11e3ab837659589222d3811a2949996954828a06587762e48b862578262125813a07f5657594811e0dd82d6248811a2d3832a294a792357a5520a281962e48b862578962268826222981fe00aa2ae04e8cc69f0492304799961b5811ea2b9a065949a022eb8b1a3a0abae39589220a39681594c11ea21811e1b593d64f39f69593cae60b49ab158fc5ba8cb562f363990d580cd6e0e252cf2c68bae395a582ad94ad73ab8b3a0aba5ed246eb2a96399bd23ccf0a8d344972b58919123ccaa99141d3222828e2a2411f58f86d64b3811e58b81d28aea50a5928b02aed41d31b5811e58b87fe3c2a6e2463a4b636d8eae0dd96563dd8b1a12396522eba5ba24b89e627d964a2bc964e002a286074882258084ba3b1448f1b5962eadd8c9e3299716592411f1b582be2ca811e8ae8a4e8ba848e329873623c448f66d9a023a087fe3c28495047c6d6047848eaca99be6878f0a3a084979b891864168736952448f0af86d6a409ef9047ceae36d8f762ca86d604799beadd8c9e3299716681411f0659abe1cd8496291811e1239f35125c7362ca82be06586d61259e96a718ca66db828e9f790e54b3d63e1b581964b3965a58b8a621868a5295487fe3c2965609b8266256895e9b8811e06a964e462964a427a8a14b3c6d60af8b2a4b38a628ae8a4e94299c2682a2ea2b48e820d087fe3c29a229b88a6a461918e430a3c6231838ab0e9a194b3cb2a0af81961b59eca4b393e6689ab2a66f8736962861a2948f0a0a3826ea9ba6e14b3cb2a0af86d67b28736a409efa4b3a5de67052cf065861a294a55209b82662e18b9e03280ee06aac1a4b383424e55efb97799b97a5e5de66d501f2eb88d62578faa42d8d764078599123c8a27be894a1239ea5642d90a3f5c5ae3e444971cd8b2a0af81961b5a90212589e62888bd243790e643aa2e291b914297f830a0a380ca9bc833e0df837a06a825e167ac32329a5da377ab4e6844497a40873606586d63f59a023298a027bb84967a54fd71cd86d63f5800a95787b27ac8a0227d93d64f399fe4b3a607257902d957c1964e599b64e68ca628092ce7bb9e9603bab2d930d04a1e85ecba4c93f14b3ca6e065ac1e9bc92ce2ea57bf27a9a1958fdeca1b5a55e8ae8a4e942a2ea2c0963e5efabb65f5563f32aa4c258f82be23ceae266d99ba3a0829a23c655f1b5963e3ab878236da261930eb7658b62cf1b59a265f88a5235781969548af2268a13e002a3360f09c7a7eb84f67cf5ecb1b59eca298a2ba59697e69a29a097b2ceae1e086d658f9ea69098f7558fc7361cc95c5572e2ba7b250cf13a9e313f5d63e2918af12a8de021059e2522ecb3a8078aa222e80451b5c72a4338fd61b595ca3ab8376a2b8f76aca9ea67b7875620750cf3f586d65728eae0dd8bbe3dd9ea61d590cd7b2c196293a51a2e8888d58fc19669a968a35c8ba23cc92cb2678d6b0228799031c3f60314c973dd9ec51b5c72a57286d62c88c961f9a2ce32992ca58f834235a563f58fa9f62938af27b252cb32992c98b3ea06590617b1eb85da2115ecfa80961616995f17b2d64217695d96dbca022f455cb1ca95c9665ca52065a605657d152ae5916539cce727a655cb3f5a2ce0458a621b58b220dd9996aca95ca))) (q (q (packedGroup 3 0x83b45bb23b8a52357a54e9e489a225988be300a40d0a8c196383811e057811603a810204e86d60a8ac2e23b8eae33f88b6224a6f2002a3020ce85ba8a693e23c992b916ec5ba4ad42a3acfa54d057c11ea2b86d605782a2687891a2489975246c91a1b5811ea2b815e0a8813a2a09a26329ab8ea2b88ee22d82aa0028892378491b1b5811ea2b815e0a89a1e3958a8268997e2246ab652a0c6d6047a8ae057813a0a89a1e3958a823af99965f84a83047a8ae1b5891b454a44224642a31b5811ea2b815e4f993ea7da415f829828e383815e0a8813a23b811e1b5819622d82aa) (packedGroup 2 0x47815e1b5813a04080ea04582a2a2b85ba0c597e21cc8cb223b8eae22da2ce002a30236d83c233f9fa916ee8ae4f993ea32842a3383811e05780ea040813a1b581960a885ba045828e595ac2e23b8eae33f831603a810222d8892002833a1e68ad69038966223825a6dc97de1cc85d2)) (packedGroup 0 0x11f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,25814925356),(20,9024343216844969),(24,15494687),(29,2183407038751322646),(39,20218434833935),(43,1163550312669915689589385),(44,4439367835568378503),(49,3573301278731210887),(51,28504847017),(65,7330466743261317),(71,25807876639),(77,13766483845257),(80,47791167),(82,17209720648843),(84,24202299088921),(85,3500503850672786564),(89,61445803),(96,88715),(107,3886938240195407942200),(108,8177644761352201),(112,23906250285),(113,67232481),(115,23129511976),(116,11976244269723733),(117,41755271),(118,979322498721404693058692),(125,27690344591),(126,10106035520441366),(138,9024343485272729),(139,10068167183053841),(142,4903334301640431624),(157,1587452352362197524),(159,24202299088457),(162,63279755),(164,12667106699409),(165,521695736133447875308306862662),(183,6838365632402564),(184,3501489495471364740),(190,19248976242696),(195,31854777994),(201,24736245896),(206,4330716830105899584),(213,27824827531),(215,51302136859),(228,21381065870),(229,25543128214),(230,25543128206),(231,25543126158),(232,20075359784997),(233,20217631100425),(241,45176463),(245,6777679272678298168),(246,123617),(247,15691170269828),(248,31316855428),(249,16860746438821),(251,10351220965264902),(252,10351222039006729),(255,24471752335),(256,31320527015),(257,30914203270),(258,15829951401606),(259,30917873286),(266,10351839844781577),(291,13237654151786025),(293,33200091784),(301,10492233332577802),(302,45176458),(303,61429931),(304,31452124810),(305,62215821),(306,61429386),(334,8742593090390677),(380,8389854532038313),(381,65389264),(397,166693),(400,47802002),(401,63532211),(402,32528492178),(403,63530642),(424,548644650502071925889556),(429,10911423485731878),(430,11840972938796),(432,10913279717174822),(437,13213632856607),(438,4006810751191576243),(439,32528484500),(440,13081444705446),(441,2183901954535861268),(481,8316592448919611),(482,28494606482),(485,11052161512006698),(489,4265293523480596),(525,17622164922433),(531,22005416226861),(542,14327059314675206),(547,7473407698475140),(549,22278551144964),(550,11406619797654020),(551,22278554290692),(554,6678160371231),(555,60140233),(556,55939717),(558,1968078994472919180426),(559,15696547383940),(560,4494115958587740834),(562,32928516740),(563,16585061651620),(564,19257708261896),(570,1173121464878773270),(572,4264467675772472),(573,32928516757),(575,4262334276842521),(580,3921971562467456463377),(585,4439755275991616150),(586,40443531),(587,24204447889481),(590,16383207117454),(594,15970888681608),(597,33733826186),(603,14321486209675),(604,2365677319451660858005),(620,11759152459977801),(627,40444555),(628,16383207118022),(629,14321487285390),(630,16383207117966),(631,2198916836179791387780),(632,16383071587470),(664,63292049),(673,11970670340647492),(674,11969020535539732),(675,11970670340647444),(676,11970669802981396),(679,14868144796296),(680,17614509204009),(681,7984501533204),(682,32805062804),(689,63282884),(691,17209049584794),(696,1118157804029905775124),(698,6903811391202546714),(700,2183725488440119856),(736,14680279306769434),(752,50687647),(757,10877042236038),(758,38401764895),(759,59093200),(760,63292120),(761,67224272),(762,34418826953),(763,15421656855129),(786,67228389),(791,67226309),(802,8213862748890262),(804,8142874722520726),(805,17074701303868),(813,290681581417453893118873634),(822,4494257382739767465),(831,17074703667368),(832,9059457384681640),(846,14327750679119916),(847,54889108),(848,8531211309384866),(849,16661983364258),(850,8530935482505890),(852,24265498044424),(858,32935873173),(859,196383),(873,32275012803),(874,63037134),(875,62740106),(912,17212950832818),(915,6204291286111277),(922,910663148647224842267959369),(924,8176268057276425),(945,4618382739772300845),(947,14504292224635448),(950,891347717867934217594741257),(954,3500503713500958852),(956,17625670340792),(960,3753831811553235590),(990,7009925527627107332),(991,10387101005170732),(992,3085762254072306215953),(993,7155734524663464994),(994,8323791601177),(995,27025822361),(997,221977),(1000,6505733887642307588),(1002,31998451398),(1003,207629),(1005,6765303652171280),(1006,219921),(1007,221969),(1008,28494080647),(1011,25854790905912),(1012,679988677786627498800067080),(1014,67224209),(1015,6633563740602405424),(1019,10102389892739120),(1020,221983),(1021,201509),(1022,38871685),(1023,185125),(1024,199463),(1027,153383),(1029,213805),(1030,217903),(1032,7047477656097414),(1033,33750616204),(1034,4620428611250661576),(1035,14321487258247),(1036,211767),(1038,215863),(1040,28494080651),(1041,211771),(1042,213819),(1043,2199942180326882842),(1044,222011),(1046,215929),(1050,222017),(1051,16247770126381),(1053,201541),(1054,203589),(1055,207685),(1056,208709),(1057,15102216357055510),(1059,3418733584072218),(1060,64084171),(1061,211791),(1063,217935),(1064,16383070510219),(1067,8322989964814),(1068,794379567531040428695761416),(1069,1903624282471762530368),(1071,7444212014166604822),(1072,14820741380344854),(1073,15207769473322006),(1074,7083676930625537058),(1075,11696956529189),(1076,188199),(1077,12709269563033644),(1078,16864778488452),(1083,2201632407266294798),(1084,8174891275718697),(1086,13237654827085909),(1087,31453435533),(1088,32930355365),(1089,62216363),(1090,7335878509758284834),(1094,25028816327212),(1095,33750622348),(1096,16515776930345),(1099,64317077),(1100,8456091637678641),(1103,1995748863672387177604),(1104,217969),(1105,24739113493),(1106,7366887130079885),(1107,187149),(1110,15853174286),(1111,19252876423688),(1112,6633282058657485329),(1115,26486065805),(1116,8328099952183),(1117,15594727956),(1118,6026879608643403278),(1119,6836922120737924),(1176,1681505132091699915806),(1177,14868013200017),(1192,7929841245044377),(1193,4300816520080927),(1202,8636416122759820),(1203,4265087365042708),(1209,31729989260),(1210,21381065743),(1211,15696547383957),(1212,1750639122602799633),(1216,8458431731129900),(1221,13426250298001),(1289,21319293627935),(1291,12117487982637),(1326,51346173471),(1336,16035439791781),(1389,6836920374336134),(1390,8330919848504),(1394,30254637700),(1399,78987),(1408,13479879285156878),(1410,7258430177813007),(1415,16255839766),(1416,3212766662235806251),(1418,572496452967249102254614),(1419,8457458502377024),(1421,8326480686623),(1422,51302939198),(1423,2183725211272633897),(1425,17625527700109),(1427,1182642709813306566711940),(1431,8738942885097529),(1439,65659585),(1442,45426833),(1446,46745748),(1457,13353360624772),(1464,33350342356),(1471,24469078591),(1474,9023999215509700),(1475,49888915),(1492,3416946066076180),(1499,28636704409),(1500,295535712162958065967576086),(1501,41759374),(1502,17209720675994),(1503,16265816596),(1504,26267244322335),(1505,4300610622731286),(1506,20574138889),(1507,2093088959872381460),(1508,67229813),(1541,3735817411837107844),(1549,38401752601),(1556,51420872217),(1563,25854794051640),(1564,30646815373),(1565,31854774925),(1566,13043267103),(1567,8326479900191),(1568,81554975),(1594,2183723561065668655),(1612,8459593101368335),(1621,1750498728841849876),(1622,15969947823752),(1623,25923508547646),(1625,34414605965),(1631,49888918),(1638,81556),(1639,23932512403),(1641,2129118242235513915),(1656,4790099056538129),(1683,4330928912239732817),(1684,75923),(1686,3754291410237996689),(1689,7858231926919209),(1690,45429905),(1691,738988346639628114956),(1692,23130362021),(1693,4474830646887079468),(1694,27690344069),(1695,15343522954769),(1698,15348110280749),(1700,12530046752799),(1702,45176461),(1705,21998972465183),(1706,84197973),(1710,8739647007),(1712,8328098117151),(1714,31320526473),(1715,26223145105),(1716,8465531026969),(1718,31317904009),(1719,64054436),(1721,8813168260382893),(1726,33200091796),(1727,9024342795301524),(1730,34423029421),(1731,34423030479),(1732,1043666750166766728214),(1737,19662107328025),(1738,34423792804),(1739,16035439790733),(1746,6202226479473166),(1755,24204447887433),(1756,8328098127892),(1761,2201915051686010942),(1766,10911011032551958),(1769,32397163665),(1771,4476030499710358112),(1782,5064866169173584910),(1783,2183725211268700703),(1785,7085412151797905),(1788,17624593424529),(1804,16255839775),(1821,6274522591290413),(1830,4476028846677742124),(1878,2198914543412146101777),(1884,8493269950734988),(1885,16383207118025),(1895,6836922121267857),(1896,12668317542456),(1925,19662508932622),(1928,8385302767099407),(1941,4264468890549304),(1956,56966798),(1971,8456089469477400),(1978,17618520281609),(1991,8245260959422602),(1993,67224265),(1994,32263429711),(1998,17615851427885),(2003,4257390680305859117),(2009,3428939870628241453),(2010,14663329329809),(2020,16379978270830),(2025,23801450149),(2028,1750392832935080982),(2029,4401998446357409843),(2051,4261783317528086),(2052,63276684),(2055,14866129954951),(2089,75921),(2093,9021516841263163),(2094,4619860497102043693),(2101,14868151087752),(2106,4265292310279736),(2122,25854794051639),(2123,8330643011103),(2124,57604880472),(2127,53303467),(2132,59091649),(2139,15421668110873),(2142,11266773109732909),(2143,4402210514662869525),(2145,7048438654769801),(2146,4620286972878451250),(2150,17137093913748),(2154,2180901626364667392041),(2186,10280714513697289),(2187,32528492181),(2188,30646815381),(2189,31586339477),(2190,47270109209),(2191,24204447855121),(2192,19662106279450),(2193,92324437),(2194,50631850558),(2195,5786883498704646678),(2196,16588422861465),(2197,16309645560461),(2198,9859949053882897),(2199,4300608609464849),(2200,8742247067643960),(2201,17135885954184),(2202,33468265096),(2203,19314340539406),(2204,10103969626205192),(2205,4263367762277944),(2206,43109365848),(2207,115401),(2208,41757838),(2209,54366862),(2210,51303185431),(2211,213845),(2212,7984500744212),(2213,13837351070856),(2214,13353362459780),(2215,13837221048980),(2216,51730597),(2217,30253354126),(2218,65397473),(2220,8454714006200856),(2221,9056771813757072),(2222,59085457),(2223,108293663),(2224,44993928254),(2225,10066791182906382),(2226,193345),(2228,2183407450398945328),(2229,4474620919341420601),(2230,55937177),(2231,4439367835577029255),(2232,211743),(2233,147217),(2234,59091664),(2235,24474638501),(2236,32123213450),(2237,64317074),(2238,187173),(2239,26486067365),(2240,23129574020),(2241,12736904907396),(2242,17143951617705),(2243,19660086717457),(2244,31729981579),(2245,8495405637407428),(2246,31452124815),(2247,31317905573),(2248,28506688165),(2249,30646815364),(2250,30646815371),(2251,2183725211272634415),(2252,32812947635),(2253,51728549),(2254,30646816933),(2255,32928518309),(2256,30645766788),(2257,31853726340),(2258,1750497148295459348),(2259,4300822433266744),(2260,7508100124798489),(2261,8670639898856598),(2262,12814822948522028),(2263,7085755747341444),(2264,8777707397673143),(2265,65383108),(2266,8457399598141584),(2267,4458087161577702562),(2268,59093185),(2269,8812409389659277),(2270,32931145362),(2271,28641167508),(2272,47802005),(2273,33468265108),(2274,32275027177),(2275,1163753641890538370178698),(2276,19661164658193),(2277,8811376984807051),(2278,8742248823245992),(2279,219929),(2280,8329029759496),(2281,9024343486081720),(2282,196417),(2283,8392516071479),(2284,164639),(2285,2291252861890591),(2286,193377),(2287,13237654829437496),(2288,51300824623),(2289,219935),(2290,8777776389260450),(2291,6887562815480813598),(2292,14868144796308),(2293,13460100299111962),(2294,15594727961),(2295,51300822575),(2296,17137095488148),(2297,65389249),(2298,19662509981206),(2299,8328098916884),(2300,9861875215118870),(2301,8177645703238280),(2302,127713),(2303,17625667169945),(2304,67224280),(2305,12666411446323),(2306,17135885954196),(2307,6836921314907270),(2308,196431),(2309,6836921314910857),(2310,8777913827689634),(2311,4300611033528376),(2312,47270115353),(2313,123537),(2314,3100283360259080),(2315,55915673),(2316,108053077),(2317,78869),(2318,51303186999),(2319,67237105),(2320,211839),(2321,196449),(2322,9024343485289144),(2323,215881),(2324,181057),(2325,3418733988575288),(2326,4265084135944721),(2327,21380014731),(2328,3500503851210183302),(2329,6838434352408721),(2330,295535712162958065967578646),(2331,215833),(2332,4903897732499644936),(2333,25952075418),(2334,17624593437360),(2335,17140997254809),(2336,6697271100995127),(2337,3500503713233836681),(2338,13237654822890049),(2339,2300121232225427860109),(2340,5588619561848549910),(2341,13452271123978270),(2342,11266773108153887),(2343,2201915052223668286),(2344,11300861594058266),(2345,19662509981209),(2346,17623356334665),(2347,25543128217),(2348,12428405926800404),(2349,220001),(2350,32805857988),(2351,9861875212759574),(2353,33483506384),(2354,22067281671182),(2355,12426138184068116),(2356,54364305),(2357,64072393),(2358,32805857940),(2359,2593897362220654816790),(2360,14175577119366),(2361,1749582148462719508),(2362,3802231194235847589398),(2363,14506555925869078),(2364,11300861057187350),(2365,14595412521561),(2366,9019316715674149),(2367,67233947),(2368,3898476276773102223),(2369,34423030417),(2370,59093137),(2371,32797444156),(2372,1750639124755791386),(2373,2183160540908237841),(2374,78993),(2376,24202299085329),(2377,32397160593),(2378,49888921),(2379,5047132827281795089),(2380,16589230019214),(2381,9024343210295991),(2382,51430864984),(2383,67234035),(2384,29488985156622),(2385,5047132831443332113),(2386,25854794574392),(2387,32399499916),(2389,2129117961841814545),(2390,63292105),(2392,32805040788),(2393,64072345),(2394,51302161483),(2395,3500503712831706249),(2396,38551477310),(2397,196473),(2398,8323796596280),(2399,62212749),(2401,13837351070865),(2403,51302923323),(2404,15853174294),(2405,26328300025904),(2406,23129574037),(2407,47012011),(2408,1173121465287982614),(2409,2291115287920153),(2410,65661169),(2411,6903389177123722254),(2412,11971013938031124),(2413,29764273860656),(2414,47270111824),(2415,65663729),(2416,28321164849200),(2417,11760043531471886),(2418,9024343216869080),(2419,11300238277225492),(2420,3608941865172476425),(2421,10351428197436934),(2422,1990083537928036261335608),(2423,16255827478),(2424,26749511816),(2425,17143548969655),(2426,54352529),(2428,17615838007825),(2429,4617465615406617124),(2430,7507624614759556),(2431,9857679023157780),(2432,3284678918876452895),(2433,27971625607),(2434,4902736167321215502),(2435,11266773109730857),(2436,65383060),(2437,65382933),(2438,5912387943879447048),(2439,4300824049659960),(2441,6873467973299231),(2443,812829790063401643028),(2444,112509525),(2445,34418802329),(2446,6203864315089425),(2447,25854790888985),(2448,32792146453),(2450,558052020690302575848468),(2451,1089945352910605134868),(2453,13041430047),(2454,8395737808410),(2455,100169271),(2456,3608942978106667529),(2457,64084123),(2458,17279518606498),(2459,28321164851248),(2460,26328300023856),(2462,5912388563428479496),(2463,19662099985433),(2464,31734472387),(2465,6063482661833860),(2467,8177645701639816),(2468,4265433113072184),(2469,8330642996761),(2470,54626443),(2471,19253279076872),(2472,2092913037880341012),(2473,161567),(2474,1750498385244466184),(2475,2365677428242525553826),(2476,81548),(2477,55911045),(2478,2198914543618304531985),(2479,27824827527),(2480,4620287597540902050),(2481,17144231355081),(2482,9857682922028569),(2483,26266698546223),(2484,31452124813),(2485,31730015884),(2486,9857678887365652),(2487,31316856457),(2488,51303215678),(2489,11757088457373198),(2490,3085761198471216114702),(2491,9857682921763350),(2493,29046938245),(2494,4169151857939541654),(2495,9857682922025494),(2496,26267244338750),(2497,3811382050662549564425),(2498,67168877),(2499,2898338761752728318997),(2500,16378065346063),(2501,5911824443227778568),(2502,1551523243637121153774088),(2503,51302135343),(2504,2201915943963890758),(2505,32123213455),(2506,271296174662301883736263684),(2507,51303215726),(2508,13483184410629134),(2509,1035021108688099235880),(2510,34418830032),(2511,8330916672022),(2512,8121938121263),(2513,8530454180103330),(2514,8330919848473),(2515,32406356692),(2516,67237037),(2518,6062165827010072),(2519,7470917923657759),(2520,2301021600982673938472),(2521,2125490676725617083546),(2522,171807),(2523,3085761198471216116241),(2524,2201632957424758297),(2525,55939732),(2526,14501465305652232),(2527,26266707459119),(2528,7047339142091398),(2529,14688731803986452),(2530,17143550808771),(2531,6893259586958822462),(2532,63283395),(2533,9855477985060881),(2534,9859944751048721),(2535,1589162442899634273816),(2536,2201175836273441847),(2537,24274232702495),(2538,24204447889425),(2540,4265292308705335),(2542,16265801247),(2543,11760047558270534),(2545,1356409126571194286091281),(2546,13424742135327),(2547,29046950533),(2548,67200117),(2549,8493682265495688),(2550,32931145365),(2552,1118157381336404369464),(2553,2183901960056381496),(2554,8844564054758026),(2555,25952549948),(2556,8323796332592),(2557,4620181701090173071),(2558,9857679029449236),(2559,34402761267),(2560,3735817413582200452),(2561,24202298040395),(2562,1118157803548331765780),(2563,3252647643033599254030),(2564,47276409436),(2565,17616092292141),(2566,67224277),(2567,31854776485),(2568,31854774933),(2569,12527377609262),(2570,11970671011736084),(2571,23801711241),(2572,3500750622851404937),(2573,17615018548781),(2574,2129575983209029694),(2575,47276933720),(2576,32123213453),(2577,2183901548677987384),(2578,8740318759709848),(2579,23129574029),(2580,8315216172447789),(2581,9018889634340397),(2582,5992632055781900),(2583,13426115509819),(2584,34418831567),(2585,181009),(2586,4331351124730495057),(2587,896254645896069791254),(2588,8601229310588979),(2589,1755653242558547256356),(2590,17615046121517),(2591,16249249684132),(2592,4257601786525802541),(2593,55939737),(2594,6903391588219657802),(2595,45429908),(2596,25952075406),(2597,47270109257),(2598,32406612687),(2599,16592452820682),(2600,11758256689549838),(2601,26267235417135),(2602,1750498386051345422),(2603,59060881),(2604,31856088719),(2605,8530729332986023),(2606,9024343482921113),(2607,67224217),(2609,12407864320630286),(2610,55323175504),(2611,34556715726),(2612,4159323789357104),(2613,10351839440555529),(2614,3500680253165605508),(2615,6489131755068493864),(2616,27690343953),(2617,4438310101765930134),(2618,13041432095),(2620,30914203273),(2621,7048439326118534),(2622,7259819739201039),(2623,92567095),(2624,16265816601),(2625,9859947972275220),(2626,15693991201412),(2627,33476151444),(2628,7332188635869841),(2629,27028959889),(2630,33612727967),(2631,63276625),(2632,63282883),(2633,8034223312409220),(2634,16240650246693),(2635,17624583205033),(2636,63276689),(2637,128660),(2638,17618138389137),(2639,19669758524954),(2640,13460100298325530),(2641,51302924859),(2642,8176613294420616),(2643,15969947562632),(2644,67229851),(2645,67229836),(2646,67233940),(2647,32266618510),(2648,13908363518604),(2649,17143546867888),(2650,6728543168929851),(2651,59081369),(2652,17143546867857),(2653,61965969),(2654,8742247204226705),(2655,32808217284),(2656,31728437421),(2657,30254925972),(2658,2093088960677688345),(2659,15489707090574),(2660,5766898775761115665),(2661,12526289190416),(2662,62505679),(2663,59088585),(2664,6903494938280620077),(2665,34423790225),(2666,14870424922247),(2667,55463674427),(2668,6903811391202550810),(2669,7083486392946823),(2670,128652),(2671,4440069320367221906),(2672,16929735394966),(2673,65874060),(2674,6977933679333511),(2675,28368253588),(2676,16934844335766),(2677,11842744554628),(2678,28397400505881),(2680,16257400345),(2681,7507624615810182),(2682,4474699529753),(2684,29764273862704),(2686,8330240356399),(2687,15853174297),(2690,19670295395854),(2691,37740656665),(2692,2129118242235512351),(2693,8456776678957113),(2694,13448552071577113),(2695,2898338761752725707290),(2696,5660817893910927898),(2697,10066997341336593),(2698,9859951060857364),(2700,27824827537),(2701,16255839769),(2702,9904075587088),(2703,51302921759),(2704,1127380506738518160943),(2705,13287602872478),(2706,4617890158157520429),(2707,16933634019990),(2709,67139117),(2710,16255827481),(2711,16383071558791),(2712,9019316742674986),(2713,30089969183),(2714,32927468164),(2716,31854774916),(2717,7895894752280665),(2718,32926410898),(2719,8597653215539221),(2720,8316176096614425),(2721,8458838263259225),(2722,5921439236297348),(2723,6019629290723229201),(2724,2183901954537435668),(2725,2183901954401643540),(2726,17624583205037),(2727,13483945434059320),(2728,3826100919570059860),(2729,2183723561065668113),(2730,13288542921272),(2731,9019867545235477),(2732,17625783543954),(2734,32805065412),(2735,23667754636),(2736,3321100183190708871),(2737,8670639898832007),(2738,8811376984795789),(2739,63530645),(2740,28870920663088),(2741,4155611592277526),(2742,30645766805),(2743,17074704208552),(2744,4264467674984479),(2745,30249676976),(2746,9020965738586120),(2747,4619858152578634265),(2748,17620690885289),(2749,15490387104401),(2750,6697699686034578),(2751,10877042234505),(2752,10877042236041),(2753,2183901959383445524),(2754,4150924148528198294),(2755,17618138393758),(2756,1163753640974713503427209),(2757,1173364702432691474763926),(2758,17074703667395),(2759,8741009044106390),(2761,2272956226127314644642),(2764,17209720673419),(2766,16270000687),(2767,53291148),(2769,13237654554444343),(2770,9018477314857515),(2772,13237654147853849),(2773,25869827730969),(2774,16255827470),(2775,28947170488343),(2776,4902735617424890892),(2778,29771790842939),(2779,31752763),(2780,2743260556027764751),(2781,8329038427679),(2782,14685849613542426),(2784,26335830911544),(2785,17618003639358),(2786,14664268853905),(2788,2069066828360450333200),(2790,7612422758410376),(2791,4331343547430362129),(2793,4330504077833441338),(2794,63292057),(2796,6777679269313409075),(2798,8330242455071),(2799,11972941976744021),(2800,11267322865537553),(2802,3283694852345717294),(2805,32401101997),(2806,88730),(2807,43115659838),(2808,59093199),(2809,11266773109733423),(2810,1007786148838921449574020),(2811,8328092859929),(2812,11497396838026),(2813,4618944876103089681),(2814,11263474171664913),(2815,19664389029393),(2816,14822876119068697),(2818,4902735617424890888),(2819,59091601),(2821,16585054296200),(2824,104076),(2825,13483945434861656),(2826,8458432382542394),(2827,4330222602856731200),(2828,7050078237785631),(2831,15829951401615),(2833,32927468181)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34929,get4 s34929 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34929 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x2b6981a32998123c28bc265f980e1ef871e8d341af8baa81a36d8f6200281ae6068a5a289a9f3535862ea7c41afa068f62002a2ea2798b2e1ca81ad8b4c5ee8b441af06b9186ad9e9466045fb77ed9f9685c867a8555fb77ed9fd2195a19d7edc6527ed6b431da886ead0886565cc3260cd82aa2b98aee0b49971ad8c9e67ec65570eba556a42691b2eea919ad3c4b21ec863e8196b471ec863e0f09f81ad0ea022096b3f76799993fec2aa3fe6b37acaab2f911a945acacb1a2f46b23425a44226e68832ca87423b0576f1d3976d334ce9a3a58c2e8f28cd17f2cb523bd43e301c83e17dcc72e1cc95f5722c3460e65c7f71f9c8a13e84fe7365c8b71f9cbe144a88171fc516146850272d5c737229c7e71c851ea205c7f1429c7d722df7272285067f2565f20a872a5976ab734884bda9dc34669a6a6f0b3a295a97c7e29df49b728189b5a94c82a047698f1e2a6b20ac82e126ec9be26e8aba95a6587077a98d2dcc74e96141fb07e8f3e461918e430a3c62dc838907ecb7e2db81fa0e268d336387e216fa8d12dec3860e08abe2b08b7a2df89c29048f49224d0de2246a2f0138c32a8ac90a2256a0b1d9a92d76ec2025f79a062829a25762ddb676e86967626a071daa8b9a80c76a2d482d689aa3863a7a3fe94d912e124a6de1bb69ef2d18be22f78a1aa7b9829a7dd4d618b8a1aa7cc5eea7bd81e36a8d7a79969eb1c98841893d812893ab6e00267a70b9997d893e24e6039c322f096b98c6cd1a8c6624f60487062c6a7a600287aa1f0a24e574a9eaada9169a7aeb465c58e469599821893c2c289388419e9dc325aea9ea94aa7a5a7ae9ee9e9ea365745c33604a7a6a7a9c31248c70624867a7604800a9e9a82a57467a7002a7a61b594d59e9e7a69a2a246606a88660869eba7aaa5a57469ef604a9ee5aea9ea70cdc3260369ef2c68812604980e9979186416999a0ab971660869eb1d3976e608a96e6098baea77d87a60469ab3e381cd9aac7e69aa69430b58e9e1d7a9c1996c3423c2a65a2f466ab910a2e29aa660b3d3a449224c3860e08ab62244aaf178a60916ecfea16e909e2ab89bda4fc9fa99ddfaa437a675244c9123fa684ba128779a0ac726a7a680b2c1a8292a1cb062a167c72c6aa75861c23e8615aff2d3a9a9059cd2605942972c8829558acb1e58a4e6b2c88e693b6c9fe3b6497325c9afd97ec9f29f165139ada5f9248cb0ea02422f1ff834206e89fa08ba51224866f32c5a6f19c3c7b29c369072ae8f499bcca0606ea6f134ac96234a68072cda805a3bc0ca33a894da30c8a28d965b3203a5b1a03c0d25f068073d58e6e94d67df0d0a4428b88f0aa5067c31f98d7a98a676b0698d7226665b38b8a7c296c667706e89fa99d8bd22d98b5e2ab83829daaa8d9f0c1b6a8267b70aba6119ebcb0619f86822a96757a7c90f59bcc8c624866eb359899d9b9c9fa7ea66ab0e083862dfa2899a2ca06a25667727e8bce7ea90dd250c8da25062930a6a291355cd5638b665327e81ba2c5a52223190de24890969ba66473388efd98ae2e29108f423d18b7ea4f64f31f9905e419a4f2910a4b6988e83e8a265ef1bea3ad976c75a3be454f155a34615365b3910a2e2203a28a8c35c7f1439c7d962ce9a3bf65834378bcd957c04200782b5955c01e30b6553315a231950c8f6a088f31933c29a933651f221887e26764eb29e8a7619264c31c28849914cf462aea78d8fbce4645d6353a29918e072a5418abcfc691ba2e2439a2ad42dc95ea97433b42d833a68250b728090b51c5c0d21c562cf2038d7e6b48f42463a2c792da3c68abe4222d9a67d5e1cb1e0af880a3a488aa6b48b665e159972c199951c5c7160c261f3319899183bc80ea295ff300b803a22081ea2754cd33348ef17ead0968b881ba0e183822afa6e57cdc2be0e15efb16f952d5a0cb1a5a05ecb914884d7a5e4522f4595f2c6995d731dad20af8b1a3a0a9da93a5abf06dab616accb1aa8a594f1fd994d687c7121f58849684cd7215659bf1eb99bd679c4ee81859bf169884566eca0e2f45997391a82965dc7e61ca884165ce29a2ea596f27e99fd5f7d7de5548a0e6824dd73298dd5642e1f282684de84559070b58756a3957e32ff8c2239e57df2818a0255857db3578a4226457bf25789d95e3cd723cc577b1cda3515c5ce5684a56832eba5b159dc9a22668a9a42456570afa905594cb1a8fb99a12a1cbae2a152cb1ebabf94aec95e28789994adc5d617881cd45eeb7251e501f33989413f5cbb65de4f9395598d93e0ca06035a6a93c9c1ba45e4ebf17181b62038d7e1664e0f9dd912e9354de32c68ca66db8a02439ac02976497f262897e2744ca325d8ba92b5cd72999a88d0a8c3420a84a832578a1675d49b70358235248cfea8b8909e437a80626d491b2e7899a2908ba62e792ca0db48b70e0859a4068fe9224cb662f1479b12c85990dec37a3e08b6642590de05445bb3faa2e242790dea0342a306da2c5057eb3e265413b0a6978d) (packedGroup 6 0x63c5b93214885a38e8e368e999367f296120a68ef62d2991e3bc8c0a2fe9d8a0a082b601b9da65e8861254480d67009b921a59bf5769c2ee1049da63bda3a62d282b633d808a01e8e1637f89a1769dda63cd5d77216885275d96120c9a3866be98d6a2e86fe12497a175dc7be1cb87025e898d617e881260996f263c87b23c2834260d9d6e3f8904a9c34d973659d75866cd8e06fa7323ce61333a0ab8d84bc7523a786e97e5cf5621958eb1c7a3bd413cf0a0d087fe41355938b1918e8f0558f8f19b25562cf0a1fc863ea6ca65d55fe1a2846885287054cb4609186464904a40e906a1e594ca1ad556f89e8845556cab284c55432c78bca43d906aa7a55271f38841543caba27054ef98a905d532c56220f54ab17098e9030c0c2101547f1eaa5a14a9cb462f751dfac890dd476cb1a94ea94542dd05e93ca4a2910835f2ac835d25cc81a94a491b3d389710f5c3d6246958e7e594ee550955a1f3a17a9d3905d375e9a29974d473ca8ef23bd8c8699a43d747791da51fa12e0f595923d5876a7f28f363a58e9a35143d784b9542246958e51fa96e5629f9647791da3a08b1a4a9999a0d9837252a8ba60d3834a068aa3e3cc8046461918a34b9afe416914255b83d628086f6375832635d8d7a02990b655f52a755094ee1ec92a652aa6b22f08186549a38254384baad352a73c2ab764a98caa32994c984bd5423c2891a563947ea5b958a7e594ee391a12e0daa6b20dc8ba60d2a5428bd94aa1ec87fe89295922c6ab764a98eba32a94cb549956e3e394c984bce46550947ea5b958a246958e47791da068a12e2e38ba60d1834a0d6a29a59394aa6bf87fe55b8eba866959184bc1a20618e46550891a563947ea5b958a7e594ee47791da0d988ca903912e1eca24a5648b1a84b956e03e86f61d3a7b2549624b3d5a1767f586561daa1a184bcb163298ebaadd87be92b94a903ec2d203ea2953aecb1a3a08ca6ae3a24a3ae547f51fa3ae55087f21ffa12d8ebe5be564a3ae55042e306882e18ebcb2a3c2a3ae9b88fc6463a3c660d94aa2f0999a549828e9c9c2c21c7830196fc91a5639f9653b8f568f9958a2c7a5be55b95428eb90de2f489f655f8a828a1a72679284b254365bf246958e6db90de550a3af910a7de997a12f52a8bc2549567f1c3a3ad246cd5e2468f365508f5e3d3955aadb9591246cd5e7e594ee391891a061a12e0d988f659f8f1625595421eca17387d9fd613aa09d59fce4685ca5be59f9592556958a2c68e821ca8ec2454a442a51954184bcba60d1a5be59f954252a959284b9559246cd5e0dc836a24688f62e88f2e2478e1a2665f9735c81a67e583720da8ba22e9899e266978ea14ca4235a5f975639f9656481a635c91de47683720da8ba22e98346550899e266978e52a8f0a35a8a3e39187fea8f893624c8a16562918e55f8b1a8b18d7a987947e1bd99717e5c1a635ca2423d58f52556958a7e5a8520da8346550a65a52a685327989f6266895e55f674f910a3c2543665b996a35b9f790dd7a5c7262c79e9621062430698d72a5561f32b0a5cd85cca4a3578f5a3cb8f369d38b9e87c5fd31f9a62a99b4fef1be8fee8905f971f8950d23cc7fa23c5f4f2638aa9788de2275b9ec21a39e89788de2275a868275f5e2319f869a7a85e0b2418895284cdbe26b8a1176bc66e19d9dfd769cdfe8e65cff73f9e667889d1573fdcfe15e85967825cff740857673f5d877619f4e76986961989dad761dd867e59fd219d9f817e5c6661a69f95761dd86763866a7655da77d39da619c9dc57d3c69e1a4866e85c50130088012049500ba149f4e14784f271b43ef36fa359001d00a40483ee00184b59fec70e9fe65473148cf9055cb26951410b2d3a35e01180fa25140f309b82660da837204280f20556beb29188b29dd88a29a682a6afaa9e5abac202035aae9b03c1a69ac5b0f3dc9b0db01ca4e572819694683722e8808a26555cbb0395c9b00d0de910a3c15dcce920b183421ec8f0a18f9771afec0a693843530d48391a3dc0a6a3d6bd73d69b0daf4c7e696c85be9706ad73a4aad5af3cdfe33f6bcbaf2868619ba159af2ddbe1959db1af1ebc6af29d9a1999f99af2c6921989db1af1dfd6772866e85d6bb7707890a8746bafaeb85e217a990daebd5161799505009c02600c81f1056c0120566ba3190a3820a18329153cd7aac8415b056854dae5c3ae0ec876212667e32c6a7e108ce86608c6b8f2c68ca624ba3ba3ae6b7f92da5b9adcce361916b6b0d082c61fb8389ad9c95e287abd5a63e52a0d1999a5c3a98da7cc09601382060384dcf30c8c7a2438dce32e500730d83a62259076401624f77a84d278c5c7f05684c971cc0a604a801207c4abfaf298d9247dc7e71c42f32c98abe0bc891d289ca2660a8a5b3dc81c506bca5a06b9821296ca5a002a9f28939819a7cc00a36da2baa67a9f1893c7423a0a3be454a442ad94a5b00287423a095ba60941af06ba24e6094a2706b98222c38f629009f26)) (q (packedGroup 6 0x5c4a24643d906a54b813a65e884221287b6612aa762af55271ea9525658c13a65e96261c998da66a8b1e29ba36639ba6120a3a1f23c199621ea87ce83961f366397120d18bba2ea897b25e8f31839e41e87c8841663d8da66aa0e6668a4ea589813a65eabee66399b193ae7b6a1142770a68275839d8daa6c60271c88849663c13a65e87e663699aa2c7a2ae04e997a1c9a5fe0a3829a98499a165ce97e261a2e9636c13a65ea3fa66cab6e65856530af8742803552f1f898d93eee46eab44f933ee906504ee02666893865c48f9254b965266c99620d08f5665c962666399aa8398e46a62813a1ef86f621960e7a698f2a3cd8b8a2e78ba6a4da82293a9add809cf9254b965266c8f568d98e6e9ada612317a9a68e0a3266b756534e19712663965266a598f3e4952e4e2cf623f64f933e493862094f934e1971265c96260af8f9266aa3e666ca5de6584f9365c96262c793865c482be4e28f5666c8e823e4538b7b787fe658538766393864e2a98d663c346663a51a54b598f6369962b03984a12c85aa9ac818612e9e2a2169e4965ce96e66aa0e60ab999a5c4a886663996265c952e2c58a062f490de8b8a025839d97254b99a2a689712a5b99aa89190de8b8a0e5a6cd9aa2eb987a65869a3b03984a65887b294a98da12c997254b85aa0b3a2820f1a957813885a827694b2d4817a062a76e03aa56e90382ca902676f3ba833565cd3864e28196acf97129db876a2d4836a2e88ba60d2834e95b99719dbe8ae66aa76e658684759499b19dbd3864e29f6a66c9ac26685653658a846594a76e0d98ba60d286425a6a57e01f8f3206988c9a11ea5a589676f0dc96530a382ae59460e7658a0270a898d97e8c7fa3638f0a3d244177e8a026105a0e5272c9ca36a674fb08899d9ccc3ba0ec86e19c3cc36a8a60ab3a08f456f0e0aa2429bc19afc7e23638e82a11649b78a9e521389ddd53bcd7e53ba49996fc8a226464eb93aa22e38f8ba9968c1228a564f30b4a6bd66fc7c666f63cf3548bc98ebce561cdab058e9d0de910a3cd89ce13e346a396130619f1ae96b9458ccaa458618ba7e8a25849c02a00d81f1847ca761935f7f0b38391644d56668a85c66445efb17085ee5465db765285be5674abf7be8abd769d72a18f9711762c5d647a513317297a5173d13200285ce5f985de53145cf17385d25584247091a4e1700dc4e0819b616e4e11e8498dba848592f0d1927649ca299631c2d202c582b39583d5609d8e25ba87ee631564f1e4857e1ac98c1451c2ca593508b3a0a549404ce1a18b4f6f35f8d8e6284a2760981af40495d289f981a2c983da60a81ae3f6a4022f994d62d089e628680d660b981e32988c6986908a8b890969db96ba289800a18b85ee79a41af0f6982a06b982e2d08f6e2f7a50aa7d800906bc3da60a90125748f6206b50ab3d9a8bd404cb46a5b800a942882a535abaa60a862e17ba9ed351cb464994c8b1f887ce6044c87af78845249cc86322892622f8b3633f493f090839124ecb36351449363c885a12485faa959825124c492609871b1ec9b91124d7a212498d63c2871a651885aa80961220496f23a788521ef8606182951265080d26c99b823fc813640491922d2aafe3d08efe35d8d7a24f893a64b44931c69946124885a21486a6397864618f90aa5e886fe85650ab1c69946124863e1a98e5e191885a17ea8166094eb70348b1289c9b25254c28e666471b451871a5448612700471b1c696121c798d620496f2a9698f11c6dd8a21489525bc8812635871a5e886166508ca66478122a9b4953762849221487be25499421859c01254ceb63278e4632a8ca65e8991e048a94a2d383268a5888a2a6828e2bd99362a4895242a89e62859faa64b5d8b1248e467009d8a584870663588123e396f263c991e2c8ab75762cb2a1c798d620496f26fa98f1700c7325e85beb3a0ac26a8f5b932169ec555fc44610c9f21451c852aaa4e377629146a9f4493214849255f994621688526e49bea58487363cd85426098cf6a088e36862a19e19d9db56facf36150a822a0b83256e4c8527ed9b9219a8682678c6967df557f21688523bc9da660985fa18197a2544957e6789c02584aa027f298d612586fe03283e26fa9d7719a9fb5700c72e0349bea19a9c020f89fb56fae1566fa86960f89f7d678c852124c492788557f21499e2769982617e885a2148ef21ef859e315a3420219d7655f5b93214a14e6e45da721688523bc84ce38d8cf6678d9e26e49da6124a14f853865e1a29f81853df9e19ca14d769c85275d9db56e4c8526789dc67ed8493124aacd678e642451a19d33dc47a8c74493124982638d8cf5124c4926518c0a2fe885217e860a5e8994233c8caa1cc9e9938dc7b263c4cf763c849233d99461c187361cc98d658497a22048f8e18596f2647abba6504cf72149e89124ce362148e3a2168ef62d2991e7f296123bc8c0a2fe84926e4847a8ce860a33d44931cb97a218485fa124951260999e2) (packedGroup 6 0xa068e829ad82be977a73e61766b73a096d25b08736422a5769c75c7371c8bc20024f673a7875a3d95c73a2282e68a0a3fa2ef8a261f89c72619ab6e62f5c7306a86d623b82ee2ef8a263d68a62af58be671c89e66e080d653794ea3c2a6b5a22e88aa28c2e68a0688b2ef8a2635f8db6a2889e617da88a002a7fa1b58a0a27b94fa96198a582ace821d0aa9e82a69b39ad98a552ac7e252a68a32ef8a2635f8db6a22800a17081aa13d862e961824e36a9ef5a22cf622f989ca7c467fb1d0a9f93b3e2be3b367070b08e8698fa70623467cf461903a924c2c218fa491248ce563a189219c3e3ea90c66f32d18f7290066df3f181559b0c2c22c78bd27a590de439903291b86be199a7f99a7c0ca9a766471f6a2be1c3a5c13d9cb423d9a64599be7de99b66af27fa189914e4424258d7a27fa451803c5ee1c4a00d1b5e27e1b5618b1f989b9621c72a42246d786286d6a5b80091b5e18a2d186d62f898911b5e18a4a989e68fe98961b596ca0b399b28a0988a28681aa621872a4228d7aac891511b5c82a86292a6279a3fa62586d61f994e6286988626ecd7a26e81ba2de649b18b9e69862e49a002a27e578a6c2625a6ae89f8bbe8629892926800a29894e69b2c5be28966c389fa18a8aa98919abc7429fc9855862e27e578a49a0028bbe8fea18a62543870af81ba1f989ba0e165cb9658f41862c742862649b926a52f2cfa371926d5e2926938a539649b8f9989692696ca2f0983aa8d9855932cd7a987649b0dd82023d88be6286abf662164831c9a6c991acb2694b5bdb06e89f223182be6f68155901d4fa17198bd8c1e7ce2325e475b696de32996c9785ce8678582c697e5e3bab3a7da3a59fc978dc6ee11ba6dd786c2d644b86ed781de1a1129dd53bfc2d6ac2489306ea6f29b98891330ce9a3308efd75ec8061fc9811718dc6240d5d6379ba4067a246eb19386e9355c05a9c34cd73358d55740d57e6ea5c638a3a809716e00a74c85828135c5329e8a6e2e687896afc06e0ad5a670b3a2820d19abe0ca4c532cda36639ba5ca3bb8c529b047172c782c21c54e33034915d312e36639b8c5e9ab414b1008c4a6998e7a3028a763c38e3233e8afe237a35e8a68149712d99a2095c4757582c65685b5f0d98ba60d2aab145be81e8cf8f3520ee4ca20e51171f0a481433c63e91a507f23190c5039e81a033404b433804a34baa01012c0e601284f234b84ce712916e7ab4cbf31c8cba443900216183a513ddd0279989ca79640e730f804a13784f24338d2ea809e5213d841211c847611e845a7a29b6a7ad9e12016890a0268c7a9c3907241f908240091163e983f232f871e0395007242805a40144f734b90ce13daa013e7c4ce8c0404b4338d2e1339dda0129e2e7129e3201f850a8c19e2913dc4cea139c49012d0ce7768d2e01284f678c4f7b133a2a113dc68279143e701ca3010bdc4cea0b4273095862d012c4ce8cf88f631a88ca61c8412012808e01c8f9ea289b5e33d845a11c82f678f9d7a7b8a9b27c0aa8278783aa04f887631e809a0398f9a4008f7a0fc82721a983e679f42f713d9d6278d9e3a78b9e06242aa2e0bd809a70fd0823e980e53e7c4121339c3ea229c667169b3a33d845a11c8c3e7189c46714890a02682f60398f9e41d8895712e49a7159c4a13c9c65a80ddda77e84f277a69f72ec8f75a7be9ee433c51643369ef78f84e27ae5b5f6de84f66d7692701ca925a7ae9ea776851278c69eb13b84e677a69b37c0890a7b8649b9269e3e13b9eb9926c51e13d9e316a5da96893e24e92685061369e31926dc561359c49893da9678a9c4e13b9e516a5e9b2a7aa49a135a24d6a1da961349a85a7ae9b278a9dda13e9e31a6ce57ea69e9a2a699e3e1359eb9a69c50a1379e31a68de2a79884f279468a3a28850ea62c4f678a68a378f84da798688b7139c661379c49933c11687c64c32c482c21c3a4ce89145e3178a4c13f4c2be2ca87423298a0a0358fd205568471ebaa1d8fac7e698a49bb3fc91923fa909e06e8d7a26e4fe36368d6e5e046374608fe23c2a28a8fa43a318d83a19adc8c643b656b39b878993ac7429fc64dba79a61191cd17e2bf4fb396c8fb291c61f32d4a1f18ecc8c627c89bd43bcd8e43b62c38b089bd477d1de96e62e73cda28e665626327e8d8e8668f462d8a889543cb7654361f31db83352abe8662ab618716f884558ecb1a27aa0e6a28909642790de462963a2f160e72c68e822dd8b5e9275abf86183616aacbae47659b30d1a42d66ae28200b803a07c59a393c81e29039999663ce9e1bb597b09f8d8e4379096910a56a26c50b33d88be50bcd0b20a382fa0bf8eb20bc596335d8f41636c1b60e0c80e0e0571316c88392f3c2322f35627589a2e66af56271f7aa2539dce76936552f20ea3b29294abf206997d1dec13a65e8abe66c952e5898742636877a898423b03582392afcabe54bd98e5c4813a25c4abf58999622af99a1549daaa5494abf04e997a1c998da66a998e))) (q (q (packedGroup 6 0x461a17641687b284a938a57450370b08b1e3a4a64d312d5fa6378b1e3a0a8267b1995eaec9e851a8c2c23a4aa9501bd07e01b8f6aa828812630932e4ca979a312999a63b828e9ac8bae92395fe35797929a8406f1a88f6a1da886e182a3e22d482ce0cd806ea82881278ea30240d980e1eca24940dcf6aa82876a21b860a8f88b520b3833601ba30218fa1763f2df9a19ea1591a8cf6aa8288123f295fa48295be666958e1bf828e410960e3578bae2c18f363cb8e46b118f121a884ca574860a1544fcb1ef88121b58f6a3f291ba46d94fe3128e9266683d6924828e40d8d5e8b94fcb2c788123daaa0a58f93224c99796312999a034872e634828e2eb8d5e0be8f369e18fc958fcb1e3a482c258f999a1c0a4bd58fc7be3f19032924558f31294f721fa3654e2cd625e4507f1248f6a41f930358490bf1da886d41fd8f220498d63a486d654484924d3934a3da87be924903e8e7a9661d997a2034915e31299353f4d8cead49915312cb363124fbb2c3a65e95d97153eccb4694092a53b3d8ce2489929314c28e2484bdb27d8d7a4774abf170a5c9244cb1e210905e4189066910a46e92da6220c046d70d1a519071e65e461903a1fc81c5153cf4e31444f7997918640e81c73a4a49106bc7aa7a5413b98c918d01dc4f604e80769428ada3f68f622af407704e8bda01da3fa3d8800a3d686d60718b462f7854e3d8800a1f68b462f789e60b386d63a48f5a8a081aa06b98be28698a62318d7a8b041af3d8800a1be82ce8a081aa66c8b462f789e61b58f5a06b98ae4228a1a45498a2425a442231a5c690e41af06b86d5153c9e60b38e9253e94f68a087128ef8a1a06a915215394e9071c6d63d8800a3d6a3fa2ef81c624494fa53d87da82a8d7635ea99a53a49131f6a6ca24441c71b5946657d95f206bdc7206b407704e8bda01d800a2f98a1a8dc8adaa06a636666a2829ac8fc2938407798da3fa3b3946653e82c21b5a81a2f983d629a81c653d8ca628694ea23180753b3c1c63b349130b089113b3cbbe28985be20aa499340c7da0b0815642f8fc52f6c13a13d8d02002a3fa61386d62f694da298a586612983e27b94aa6034bdb8fe984e1b58bda3d6984a71c980d2f6e8be2f64d0313d8f62a5ba3fa613a81a5758736a129ea5244c0d62c9870e3ee830923fc5ee1f6a452970413b13d813a24496be29896da8fe96de1b58fda3d888fe00249138fe8912613806261a4bdba069301244d38a04748ff3a187128ef9152910aa5e5ae413b13d813a2d18be2a5b800a8fe86d623f94fa52494da3a094f61c48ecd23fcb462f789e62f8a96e00288fe5af877a8628a1a60f48ff2d18be2a5b800a1b588ee8fe88fe5b796da7918b221c487da8b448ff2d18bde2798be2a5b800a8fe86d61f988fe62fa18a28698a523fc2c62c88e8623f8a1a62888c606e81f923fce861c485ee8efa2ca687413b8fe84f623f813a57d95a25759c462448f623d6800a80395f1244e3fa57d8e861b58b222f98a1a57995da97e8bd904ec8fe1b588ee8fe8b26035813a5b796be0b088d28e88e863e59e463d6abd66ad907e5b3413b23f86d68fe8d022f989e63ec813a61398be06b89128e44fb3af581f6a3e9d1904ec8fe34086d623baaea2f989e6a0686d6035a3fa2ef8fd200280ce7a9871e2898fb204e4d038fe86d63d88f5a3f4800923fe3fa1b594fa52494665368b221c7958e2f98f623d6800a53d88fe1f98ca6340558f8fe94fa1c78e861b58a4a3b394f53f4d58e1de8fd2613558f0afa2be1c3a6dd4c0e84a5979ea53dbc8c627b8d7a9efa72d351c5ee9fc4d032dfa34d2facc1a36793027e444f756384f528dcd6e63644f72ef8a262fa84f6298a2ba8fe95f662fa96e351a8be4a98d7e00286263409c9a28d85c236aa13913dcbea13d8f5aa2f8f6d13dcbea2ef8a263dba96e0b592a68fe800a18b89e61b594fa62fa4061f88d7e13d96de8a0986a06a8a1a3c2a9b113dc1b613d4f6f8fe95f52facbbe2898bea0028f62a5b8bc256886d62f9880e27981c629395f2aa994652facbbe2898bea3d6963e3dbab3a57c4f6f20a862e2ef8a264a989e61b594aa23b8b2253d872a16f8a1a3ab8f6e36a98a283da6be1d59c9958fc7e220a8eae8ae86d60478b228528d464a981ce72689e628d873e58fa6be628614b57c95a252aa58627b95e52facbbe289a8be2fa8a621b58be657c89e652a4beba2f8bbe289882a51985be07195f218b8d7e8528daa71c8bea5785c7328294a9563d58e71c8bbe28986d68fea73ea2294fa16fa6b62798a0a2f98f5a62f688b8fe9c729cf96de2ef8a261f88a6262f872653b673f1b58bbe28987e220a9c729cf811e29896da35fa0a99cfc74271c8bbe289a7fa9cfa88aa789491a22ebd216f96da3d69e699cfc7423a0882a2ef8a26167862e594abd6524a8d25b3558f71c8bbe5638a259add6de53e81b696c80d69de558f0028f628fe86ba9ad96de61a8f0a563a3c23d098be6c39a75563d58e46366b7) (packedGroup 6 0x3bbc87e8d994393b6e2464e04b8b21f888626444874e9848648c8b8a4f68edaa0a92813b6ceee3b6a3fa50c4edb12192322e293da40f93761c382c23b68b2a0d1a4ed40fceee3b6915212192322e293da21f82e63ec94321d08e822ca8ec2391a97e42294193ecce9e40f4edb3bb8b8a4f6a4423ec92824e98f0a1f3a9469978f3e50c937639f8b423b64fb39f793a53bbc48648c8b8a4f6941e4e98eee5068ef31c995253bbcb8a4f693a621fa366adb9431292c1f20e74837292a791121c4864dd88364a080624e944872e293da121941e2eca47e50cab6e4e94837121941e2d18bb20b3a9d220d93769e9a28266a86d23ec4837121941e2d182ce2ec86a68feab1d121c87e8b6941a2eb88361219281385c28e5a0483720d94323a0887e8b6941a2e293da94aa91a1ef8f063cf872aae0483721fa2da5068bae2c1904220d92822eea52aa46a47e1ef8f069e8937520dc87e8b6941a410a5ba437a2e29108b8a4f694ba9c3937691f88365088d7e4cf48371d78f4e8ff88363859b35091e6b2091a2812e2d3a641f941a3bc937621f8eee2e294323a08bc2a7f928141fc042308864e4e98b8a50c8c0e00b8a7e39597e241f93761c1863e85580ce4b0840a80683ea4cf507f0108c2219393a62e28a7e5f8801e0108bfe41f80ce1d3a3420ad9d8541fcb8a29f97e250c8e562f0907e4a08f62a3a941d41fc01e3cd9fb6a9caaf28d1503f2ec8b42a744b8b2e293763088042193903e4a088120b9a12d40fd4f6506a3fa5078bae121d87a4e943e312183e12e2cb8a8f9941d2e2d4f640f92322ef90422e290de910a65e4e95043a4794222808a0e500a916475503f5068b060a682c21c0995540de9eea804f733a78ed93bcc87e1fc84f63bbe2da48c4edb2ee82e6a744d371da93152e2d41a96e941d2c2cb962e28afd249cb1699e471f3428c4234da2fa88a44938a58b4e9a343df11faa69052c0860f7406f01b88121ef8492052877a2c298f5052c492052871e1b588121ef999a66c828e24998d663c84f65844927a09892663094fe38795f9249c92654095fe0b0a4b288f49272c68f0a9eca34e3918ca613da4d6581471f1248eda05286d6204892663e994654698de997918e92da23e1c7492729b806e2048bba3d58b3639ba6128d9887e0228f2a3178ba63c3a22e3bca66a24e8e9a1d98eee24995de45f4ef30eb9b293b6c49201b88126528e6e3d5a36698493564d48f2a3178f0e24ea22e1d9aada6b74493052806e2048492650877a63d993a2c18eda652806e204877a3a493564d498f61ef8346666836a0a3a48e58582c29934edb2eb9171182c2c29b6449318284921b588123b6885621480ce3bc94fe97c97953bcc0ce1b587be3bc8a0e3dc98ee63e979a2eb876a4bc95fd3dce65e463a4b60d1999a3dc83693bcd50254684f61da94693b6c8121b587be3b68ef246e91b653f951a13d946a0d1999a92383693f4cf567b14ef33b688120d1999a0da828e8e08f7243790e2910a28e99798d2637a80a3918f5621b9b2a3bc8f361508cf53dcca0e88fa5ba64f93464d0a48e5834edb20486d61ef950263098ee63e8a0e3a48b062eb8f5696ea49e4388f068a3999a3ca8e330a39995124c60a05286d620487be63598f2124951264d99463a48f564c08f56635a49221b903e1d9a39e38c97a1387e58e911a23d182c14a3b68e1e18298f13b6cb1a2c39935387c7be963918e92d814a1b58e1e64d99ba0f54e1f1efa58e461905a1b58812387971653f4e1f1efa58e463a4b6461905a05288123b6a5ba3874edb2838e1f5c598d5052e52e0524c532c397152c2d9b213d9615052c7be0528b0a20498caa5b84f65814b0b387814a01b86d620487be314877a53f8a0a2c288ee8fea96e3d898de57e8be69638ca60359186416a44e9868a1a3f44c53052806e1b5a65e461a46e3b695168fea96e31499493b6c14a1ef84f6052a65e461905a3a488123b6a3bea5ba8253b6e96e8fe96193b3ceda9864e1f854814a01b881264e98d24d1934238792a25834e1f3a4a65e461905a63aa3e664f4c5389696151c7d9b2586414b3d88812630806e63d86d6540a4022d18b422cf95fe63ea45a639406f01b9b0e0d181491a8c20a6ce414b01b8f7205283922b6a401052c6d6009806e3dca6f2a06878901bc06e05298f263e871e20498c23d799b266695fe0a3a3829f486a11c7d8fa182d8ee20498c23149999052c06e1c7814a0b3a28206a99b220487be2ee8f5e666a6b20a3a38201e829e05196463578f363cb97e22e58f123c38e7a2fc8c023138eaa01180a602e80be0798afe36c8b4e0c78e1e38884a2279860a3b398de5eaab4660b4ecf6dc8ece58e9919052c71e0b3a28266c806e204934a4d384923d7999a21ba6b20c7807a0a787620c596465e883fe35790f20528f35312cf0a9b8a446a04471f01b88121ef999a31298d658482c2651871e2ca8e920a3a649312d99a0a38f5e20487be3c2a38231290365868b1a9b8863e)) (q (packedGroup 6 0x249801e00b992e946492704b84f621c92228fe89264fa487321c8cde2be925e2f093253bfd1be2f091a52bec1c62be4cdf2be88728fe934e249c7fe0d08b1e99fa2e23fc90de464848641089252bec87204b920d21cc8723038c1a36c803a121812e00b8afa07f8d8e2be8c1a00e84ca7909d1612c81ca9c4925a1819e652bec34621f80428d98789292c7fa292487321c8afa46948738fe91e604b91a21fe834256482be21c4afb2f0812e46887fa12191be292ce929f39fa11e3dd3e75186aa74a45eb7b19e4a1e39e85102e92a402439f0b399a904bc39e04b840a17a876a0108c221a9864a29283e218f86e9292cc1a303839e04b840a17a876a0108c221a9864a2d48bfe2a7863e1baa556a9146eb7ed86ea678a14d1badfb61a0a14d17ac76a0108c221a9864a3068c0e2ff8ede21ba556163c63e3f2a249102c39e1028afa3d5aa05102c39e337812e1da86a666a88267e5439f04b8cde8fe84f6121887e4fa91ce27e8f0a3a487f28b693e22c19b8504bccde2d484f6121803a00b812e473936e91f8f7249d81ee69f412f3378b528fe8486306803a303802e04b840a17aa47e3a78f720e781ee1328db21ba8a66163a86a27a89fa27d95751bac12233aa94d163db326a09aea35e858e64c45eb1ef876a121801e306804200e8c0e00b938246f89fa109877a99d92620b3806e367a5a207c8d7a41f44273daaa09102c12e337a3fa121801e010803a00b840a4e091be27e85ea89484264dc92621ff889117ac4868fe8cde04b840a4e091be27e876a0078c1a010803a303802e1de90aa49882ce367a5a235e8a667bd440b1da8c2201084090e7cf6a08a412f1da8cde308804204b84260e7840b0b58e9e1ba439f303802e4ab840a0e7442700e802e0b38a490e7d1be8fe9382121801e010803a00b81ee498a7ca06e89fa7509d269b98432109a77904bc39e3da876a337a3fa121801e010803a00b87be17a938246f89fa04b8afa0b3a44a49888924dc412f337839e007802e3bf812e3ecca429e24eff1daa26517acf6a1da8b520078c0e00b82d63a7a5e694d812e1019e1a0cc439f3378b528fe84860e7944e479938227f8f723ec928e1ef89b90e7c76a3378b52121801e010803a00b8efe3ec877a4ab91be27f85ea42a92620b38a9e0e780ca06a8d7aac8a77942ae62699d4fb31da8c1a3088c0e2ff82d63a7a8b61bc4eff1ef84860078c1a010803a303802e3bf877a46f89fe99d926201b8d9e07c8d7a06f9d153bfc76a3088042303802e0b58e9e101a9bd337e3fa13d848634d8cdd362cf6a1da8b523a7a3863bf9e1a94d4cdf337a9164f54cdf4fa887e8d993e22eb8cde9108d8a61e9275362cb523dca65e4db4cdf4fa89eaa3293e1245cff24648fea4278d7a1ffa90626f44f78fe89163378d8a0d087ca12184f6513a93247981ba804a79205b81a62799a6e175931113dc91613d923e3378d8a0d087ca3ec93820b187aa1be88e93eccdb620a84863068c220108c0e91f875e3a78d9e35e864e6c699061c892c5337c91613d8cde8fe923d362c486245928e13d91fa42a929600b803a00780422eca47e49887c220a8c1a3038d9e2078d7a7b549171218fb2362887e245a3664a1a246437a44245c9296465c7ce4105173007804200e802e3d38f0a1f38f3e9978e7e498822a91f875e49487226c749171f28486996987a27da91e2eb8915362c4f63ec91fa1f28d8a996503f21fa2d93ecc4f6121887e8d98cde48d8f0a1f38d8a96e90de910a8a64834d8b12189f6a479245337cbba20aa47e25c4cb70b999a9245c87e8d994411b3c87e8d988861b38872a4c8196510ab62265487321fa36647a83d6a479fb11b3c48600e802e08089fa06e889207ba5ba7439406290944113dc7ce3c2a82a121887e8d988724a184f64a3a246437a442a29925d13dc7ce007804200e802e1b384f649846cf3d4887e8d992860bb801e0108fb20ad87260a69dd21b39dbd21cc87e8d987ce3c284868fea16e21c919243da8a6997904224589264e0940e2d28f71249c87e8d9a24640f8bd1245c87e8d9a3fa85b848624589ea2f449178fe934d21ccf96121887e8d987ce3c28cde4758872501a246437a442a29933921cc87e8d984868fea16ea4687ce3c28eae21c89ea2f490de439a4429138f42a298f3e410a28a35d8d8a3618e8a24991964d58f4e24580de03592aa46e875a1868ce20148f1e388491723189ea24549271f38f0a21fa3668fea16e27a8bd2437a4423cf8e8a3d08d86362a28a410a65e439a44e2318eae21c91724668f4e4828917249830a2458c361ce8cb5482c87e03792ae3389eea7c251d741aa3fa4d3887e22199be4c48d72a604cdf3e5887e8d9a3fa85b87ce2d28f7233784f64e04cdf21fa3661f38f0a1218cde45c918e92da2462f489f6510517399790421de4cdf2d2887e2208f4ea478cde2f4894e43780ca9108f3e8a28e7e0c286f6912507f2999d59410cf0a9c0503fa4794413b6c0623b69379) (packedGroup 6 0x129d11123d1e66b083d5049c156121812612384f69bc928e17a89faa4c91a517ac87e8b692869bc928e2eb8b0e3c28e8292787fa49744f712381260558486a4c91fa2ca91a6296928e27e8bd2437a4423bb925d123c1260558f5e00e8bc230684ca0108c2219285e9049c15600b812612382473d8a3722f98ada091448f4a5812e05581268548486007803a00ba96e3d891fa7c9927eac68ca6123aaf646981ee04a80d66d581be497448f3d89f2649f8ca6a5b91fa007802e4948132abb41270558486049928e4a589f613d925212391faaca874632a8b1a439905a3f3448f27d8b1a21f801e010803a00ba2da4a1a5ba43990ea416914212392621d393164698d7a45844f7049877e13d91f91dfc486049928e4a589f62c6815604b887e8b687624a1931696e90e6416877e49fab1a2998ca67bb477f21fa2da4a1801e010803a00b8f8e5c5926113dc486049928e4a589f62c68f0a35ea72e462918e427a4b62f1a23e2d791a61b389b249f41270c781562f0812e244877e0558bc204b8bba26fab1e0108c22192887ea46812621b88623c5838e92e8a4d049c1566b3802e00e81f2055a6b230690fe6b3887e2f0812e2ee89beac78bfe303891233c802e00781266568a660108c22192848672284f6216878e82d49130558bc226f8c1a3038d9e0108c22192848621f803a2ff891292ea91a3c5892621b88669fa85fa955806e2fa84b2363a0c9249c15624489be04ba91a21fa4ba1b58f063c58e462f08bbaac782ba12186f64078b1a249886a01b8d8e987492700e802e2148925293e91a3c19ace2fb8bc21219c8a1ef806e13d878e29344f74e084f64794a4f3a0a49e8398bae89883d526fc03a00b8ada8a086d607c4913010801e0ad99990c7c04230881562f0864a2ee812e21f801e2ffa2da0b3839e4c5ab1e033831e8d0830739e9d8506cc1b20c1487317b88491e3c9fa27d91e91b3c19621c4157337ab6e055438721f801e220802e2cf878e2959009055c12e3378386515848605586ce511a246437a4423c287cea29935d0e1c12e1218cde0558386493a2ba95691f2517839e9ab929d0e1ccde04b8156956a97a47c848651789fe17b87ce0e1a4524a7905e2128cb61c393911b3c6ce515903e493887ea5f8b32956a97a51791f21ea872617b88fe4a787ca0d081ba20e48ff9008f16a4646cf21fa2da49386ce20dc28e1ea87261c4c7ce24446cf21fa37d055ccde04b84861b3815623f883651594162c587126db483733786ce0558836121812e23f8b1a27dab2e2f448ff504945e51389eaacd4837055812e1b3ab1a6eb8c1a303944e1218d9e3dd8d7a8894713437a44246541571b38cde20d871223f834604b848650588c627b919635e9186462a46e42789be06aa51a8a08cb647c839e0ae9392493870e05548ff1c484861b58cb60e787cea518d7a461918a913909e45088fe4688afa48a48ff35e874282a937223f91d11c4c34604b9412946945e3a08b2212188c632d91ea1de8712340839e49148371b38cde04b848620d9296517a946463a3c660d9246a2babfe47a4837337812e1218836505929e23189ee4658d7a462918e427a3c626f983606e924ea2b91f120dcc1a1b38c0e367812eac68cde121883649f89ee329a94635e9186462a21e913909e4508a4e2be91a520dccde30686ce3038d9e04bab1a12188361218ca635e9f0520de946462918e427a3c660d922aa2b92a647489e63c946cf20d8cde04b86ce50587cea51919241aa93224591d24b292f91b3c6ce12189ea2c58cde24590aa04b8bd243d906a66fab364d750ab12189ea04b90a945ce09e84684de87d50abacd931d41fc1aa58e46cfa4c86cd3e4c7c6a1146cf04b94561218cde4798f921b3a9ae41746cf12191e627c812e515803a00b934e07c87c641f87124e082d61b3a2824a346cf0d086ce5894f9327c945648f87420358f924d3507fa6489164c44f931f185be06fac0a3e48849407d61e4e0500b0498945337d00a04b93fa1218cde4fa91ce27e901eaca4cdf40291ce20d8cdd402c12e4fe86d6402501f437a4423bb9335402c11e49d4fcb0b3ab1d3bbcf0a3a08d8e3ce4ecf0d09b11337c4864fc89fe04b93fa3c28d7a9cb918e92d8cdeaca93e9337d3f2121812e4fe8d7a3c2a72e461a44e462909e4508afa89f93d52bec9fe2c88ca62318ecd245c87e22181a69ba478f21f88822cf8a5640746cf05ba011193cbc24e144f70808486306803a303802e01b81be3638db207c840e1e3422f2f081c64e0412f0108c22193a3fa04b801e08b8eee29f82b604ba3fa48f829a2c484f6080848600e802e66681ee4a383421ff81ba09d9cf61949cf908bc48613d812e21f801e010a3660ad86ce48d8b062eb822e66691f91b3c4f604b8042007887e8d982b612189fa3c28afa66692860d087feaff82be06e9faa24590de1b34afb27ea2923918042308864e0078bfe7618ad68c9492707c9c8921cc87e221a96113dc4f621c91ce)))) (q (q (q (packedGroup 6 0xa5781250f7c0720f74a5b14f9b2d152c54a8954a579a08125293e9220494a4b16f85aa00249bf1cd962926ecb269c649b32e3ab11249cb0e2b849172c7a349244c2c6ab548d37fc8125227cb166db48932c7a5fd019c06622747df904a3b11dfce9a323a8b916ecaae94844f71d38861121e4b69ea4387701841e7ee4323310a229091cb4e044832907cded279f9e3e5939e1d07bc76a2d48a9d06cd70e1909e7504bc80e8d4412706c812612181ee04b8f623d793b64ef89f616e412f06c812e04781264e681b204b848647181f24ed89fa99d87de4cb41f3471939a091921a1d09bda4e8838607c42472d18be207ce6ae4ef41ef07ba93204b812607c86ce07b41f34ef8eae07c41ef06c8376049848600e802e07b91c606e9d1907cd3a2ac6a4a906cc12e07c812648682464e687421df83224eda91a3c18b2a121887e22084f62b682ba0b98be24d9a9364ef87da90e828e35ea34e461a0aa327a46e06c93a113dc77e04983224ed812e07c921a091939a1d0a91a3c1997e1efa6e2461905a21f8b2a3a08ec2391a97e42293ad091c77e04983224ed802e09141f31df832204993b6303812e3ab82ce2ee8b46a748c223aa8bde0d182ce2ee8b46a74803a00b83960e486d207c824a2a7439f42691863db43231df8bba04b8eae049889223483224e88b4e0d184f50c8c12623488ee2ee812e3ab848621f839e0d18bc28b6a52a4c584f64eb88522eb83210e7c39e234c12e049848623493a22f093663a1a7424cb48d304b812612188d2486887e3a089124ebaabaa468f1e1cd89169f989e62e249132c689522a948d3234895204993ae89190e691b812e4868b1a9c98bc24d948d3391887eaae48931df8912049939a486848604b88d22c687422458bca437a44222449172c6887e2218b622eb93ae93597da391a4ca4ef48d348693a227aa896439a46e41690de2c6887e23493660b9997e8a087be41f48d3234a63e9c1890a6ab4913049877e04b84860b3a52a8a087be06a891258e93a1244c77e1b3839d224ce824cb878f36387e23d1477f049926d055c9fe26e412f055812e04993b504be3fa04b46afac8a58116ec31e4cb4383a25a3ea437431f0728d8e20385ba2de415704b831e049848647189fa0e093be1ab93a21e390e691b8892486891249b877e05549132c78b4a21f88823dc93661c592b233aa69e253489312181260c791c60e093be27e878e43790968b88f26914926e1efa5291abcbbe049848647189fa23b8a6604993be471848600e802e4cb81f2369a6b90e0c31e04991c6121801e306803a00b8fb24e889164b884c20e0939a1ab921a04a80d60128d5e6de46af121812647189fa21f803a00b876a0e7a2da07b926e4eb9a7e06e88922eba47e741a6521ab93650e0c9164b88fb24e885d60e048338f4876e699438320c8b1627e94f64eb8bae0e0921a2d4891249ba52aa468f721ef8f069e89365244c83243781ba9aa483327e878f21f88310e0d0f63ef89b606f932d0c7e932049831e1b393a10c7c48604993be27d83820c7921a21f878e42590de20ce5ba8d993ad1e3c8c61df8b1e26c8b762daa7724d987526b3438304983824e6477f360932d0e0c1260c7921a2c7a9321b393a2b0aa89643790e643aa46e45083820af87471b5926d0e0e4424258126121887e0e083029bf828ea4393ad0e0c6ce4e888c6a5d8d2ea4c93be35ea78e20c8dd90c7c126121831e34d93990c7e9324efa9164e889ea21fa2da4eba5ba437a44242588c60c793661f6a78d0c7e9324efa9164e889ea21fa2da4eba5ba4378bae0658b523dca7c20c7437b07283810c7c87e2218b52a45a26a499927e03292522c589ea09f89964398a52913929632ba619055c2be06e89fa16e837904bd3c6049c48604b81261d1945e1e3945627d81561df929e35e831e4938b1e2f490de910ab2299781aaa2493910c7c12e049877e0c7929d1e3c48604b81261d1945e0558d7a3068c0e367a96e3d8a3722cfab1a505887e007802e7b99f062429b7e3f681291dfc12e04987465178156121877e515a96e3d89f2649394160af8ece4d7477f04b81261d1945e12189f61ffa7de26e90de47ca8961b394151d1c12604b84861df8746515887e22187fea4ca7925f691f22798892505477f049812e4a7831e049812e05584864938bc24e48a4a4d74747296815517ace822c68f0aa90432300b8c0e103801e2ff87620c88cfa8d090f24af92aa3a0997913de4763f2448f0af8eb5049c4f61238126055aa5a3d78c1a00e8916130920679284b248344f713d848e049848617a8746a96923d1d1c9f68d6ab2917aea5a49144f70558f62049848e1218c1a3038d9e7c48e8235ea9fe491448f055a96e055848e4c5887e8b6874e049aa3e463a4b63b6448f13d887e8b681260dd81561218c1a00e8c0e00b81ee367a96e12381ba7ca9d1513dc1569bc887e8b681260d08376121803a00b87fea4c81ee123a51606ea6f2306803a24584c24c48d5e) (packedGroup 6 0x92c88249f812507fd95e61b418f497aa661fe96f1059c4da1359ce1056cb9ea27a66904ccd9604c815a1368d9d056c132824850672b4133142850e1379ca1041c10604c861e3d7886e1d28aa23588f360f7aa6a063825d04cc1661878f5e21b874a1d49ba61b2810620487be1338aa218784ce04c8f5e21b86f62988266056824a07f97ca1ec84b27168572801424b0fe824aa0d95c10fee8365a9424b6d7828e245415b5e897aa56f9cc65a741076e9815a13381060f18d5e40d41ff5f295ce5ac97a21ec83423c282be12c87a29a98389041c8121878f5e2a8916e07f8a3a0929872041a325092cc56318a7f507fda7a8c9aa72315916e3888e2e09284a60fd83fa07f920a36c516fa07a31e8ce8e229fd8bf22fd8db1056dba6204861e3d7816645b8d62a4e8f361d2815a0f7aa6a003818e9f581fd45bc1663d7a5262a8c74a45b41676e9861e3d7816694986ca1d2842d059c61e3d78d62a4e9b0aa548f361548752a1f96e20598f12360442f0739e6a789826610ba31e7c242672a89e6904cda9a12e83c6099825e0088012297813149fca3a2754cd32d48cc28f28cd27f252770129e9d497ea665c952532ce91f91bceafa1bc82826be5237012924648d9e61491c04a78f52371349df948cc4ba0f181620e44aeb3c284b21fe8aea9c751fb8a891f948ad85e1ff96d1483c4be12e920b2fda32947ee30692e4de73458de68e24f73af28f727664eef31a9871196c65a3bb9da9196c6561969d91475df027b889027bc51bf42d8861469deaa1a59ed910dcc8ea3c91a5108c4227819e0d108c4227a6841a77d4423108843677951bb2868be508cca0e08ca23d469c2d689aa29633f519b911a3dd43cd13246690f278880168de519b44caace9f68bfaab690e942dd0b617e90d1458e81aa2f82b5434d13243490ea44b8685434d0d244cd1624669e7244c867a1a09de2b119e81466c65619786521969ec277aac4675b51637a29e6e758866619a9d6ab119ea144cde6e79c867e759510b2e9a75143cde22a9a8685428c1e2428468743c9e8a77a868675b50f343c9de61a49d6943cc67a19f9d5d43ae50e43a86961a09de543adea219e9dfd434d0d2788a2f6005aa69434c086ab38bfa8d050bb8649fbe42e868a1a1a1be44b9dc142ee1927ef865685750b742d885e9d450b72e9abd942ad0aa5e587f25e650ab1fe88065eb50a71989e85426c69a84a507f06f90ed414d05242e4f4b27489d635d81aa5808f4941ec61eb05503f2d8a61d407c762a0c8325403c06e92b500b1769131337c656197a001200d6fe337900a1fa88025c6500b653970130fcc3e402a0da1959f75402c68a1979f5930fe0fa7d7867283348971c8971120ccb5220c405f30f805e2254fdb36ea735397c7e21f996ed390ce5e390483b1c888393f3cb362bf4fcba1ca1693ece1c285d87928274f83a50937d3dcdfba1969f9931bc3ae31ba3229be8c2d3c9d10a0014eef1a19f852dcc2d62dc4ee711986313b6c65a7724ecf3b89ec53adddea1959e713a8ca7a8474e373c287ce210a41e55690652b9d8ae35e98992b2cb9a0da45772b98aca0cd442b15d8429369c3166af4d9329d8a6e3138ee639e4acf2b28acd284c2122844c7f31f809e4348d91367c4d67364d97365a98a72584f272d4d9772fa05a13ba111360ca6e2ea4d372d381228fd4afb212a3aa3d044b738d84b69909d8e1a29dc51bac6ea8539fb51badd761ba44b738da64219e8682765413f344858604fa8d640384b5284cafa241907a4298a112d2cf763b78f3128ccea28db4a2328885beae74a2354485c256549b71f994ed08dca4e08d471728ca4c508dc12608d88822218c1a3038da228689d116ec90a709423708d8c0e306812622188823688a22274423716e83964d5934e46e82364ce889e43d8fbe2a981aa01bac0e94a92d248385de26d439700e802e0e5423700e802e08d839707a8aa508dd35646e8236177ac0e4b4423746e85ba4d5803a00b83964d78aa607a8b4a4d38a0e21f888201b8bc2722a52a4c981aa483a23e43990f691b8fbe1c58236a3b92a933ac06e94a439716e934e4d591ba283ab2a43990f64168fbe2a991ba21f803a00b81aa07a823601b8bc20d180ca94a83964c9995aad5920d16ed32e4d391ba4d58a0e21f8d364d785ba33aa23e96e920e8b6934533acb4a340933646e935621f888200e802e43d906a3ef8aa606a81ea08d8f720329326a17894e9838cea4aa45bb34d935e4d391ba4cd8d024d58a0e4ce889e43d8fbe53d93462eb8aa646e803a00b81aa07a823616e89b603292aa48382ce87c4d374d5934e46e8a0eacd9335340cd024fc933617191cd340cd024d585be47a4d0317085ee46e489b242889933cc7e642d47f71fd9591337d6fe609415b051815932dc7ee5dc4c4770c8a25310c7ca9964bef2c69e552facb263e04b3f2caa7252c5cf4e5634afb30f9e092b8c6ceafa406731180652abc23eac0496b25a8d95234c8862344aa7)) (q (packedGroup 6 0x3738d0e4354213084a1093ffc3223ff8dcd583d00297540b302a80b1580c072a9a512b026912957ed0263cb55cf6da9c560879eb1571c3fe2f0abf156fe07286584ea7e7559380ea08a161a1d9563d55a8e35583189819218c557f55f9d02808557f560841e55f9f9d560db961069bf5164dfce13aa095162c592872890e70245831628581164c9022419c11162c58a748857e74b458b164858a80155776e59c1613a9bb909ec27a0c482b5160dd4a80c858282054d301e9999115dfc66e584567e751378209fbe13aa1b53f3e59a0dc4ddf29b8fcd084c21274c45b73779136aeb85b65584ddf5348dde5f9555b2eea471347d17e8a042173479c0e0859b4d545c2de1bb550f01f808e26754ff76293f11fbc2c61fb512b01380e1446c34a0ad4faf34285953dfc2267ac4d3b140a1e1347c2260839d51158cd1e43f43170c596c505dc25218a41732438cbd000cc32446817644a80023eb8171001cd0e1588d3a001440711b840510acf7e10a4dbb36ea8dd318cc62150a925453c4cea9c43ef0c5837105dc17645383ed53be4fe0da513720a9135532ec325cc54bb1caa2d5517d2b6ae494f1511cb12920544301aaa8950eebb687a4d233489c7d037d53a03794c150cd47259280da5715423a0a954d3fbc3423fb541f5d880621de541b1f3949d2c9cb265cd87ce5ca4b271f987fe67041f301281f10e8c0d62c9a44e91b83a1504c4ce3cc895648d54070129eb913fc4fe77a4c937ae8c9277a5403133862d4f8c3e68c080860c945d30f085d27db53db203837a363a5714e9d8baa8f918e8f182a2289538b9fb9e894e1e5b264340d303494c60379551034c0d603497d54e0d38235f8d7a640538358b9a194dec95e96f53772179ec50e8e71691a439f3a08d7a0e788c60e8439f3a08ca60e788c60a546c33da86c14dcc856216a0e14d9c2dea93424b04981de0928aa54d7eb6e55144db13384d21369dea61d9c554d5ceb28434e2b35e8e294d4c8c65604ddf16f97a527bc9ee3298ddd4cfea5e8ea933d4b2c7e21f3950144dc5b2aeb4f6f2cb887e0498a5692e8f22a184ddf35e8dde44d90969108f6d4acc0d603695c1390d2ca644431b0c58319277c9d22774ce73d78ce5284c05a284489b30d8899373c43a3734a2b3a58e4125aca2a25a42f32c882f1433c7269b047ef1fb90cd1fac7ea532493b39b8939451c8eeaba4cbf10e8cbd09dcb1209d4aef2bb914526ccf4ead0431b0c689b118dc7fe18d4fdb0a6a3ad31fcc723f646a36d29c0208386a126bc5ee4ac459726b859631f534f1c982f9323d51a32394b54a0cd8e4a04e2f220888638b53471c988914cfc7e2af9457b15ea6a923ac2be1c988e9313c7da313533b90788422b08ab297353372758125353cd4e7c7532f2e99ae54c9c7e699b4c931469c550d5c2ce2ee83564a58c9201153231f8a185014c75a014478f1f88d8e1e3950ea29457b15ea3e94c5c72221053031f3a1794aac2d203a8335388c70e3884c934aa98c5229c9a226688a69d140c32bf8c9203052f32af94694b4e8fe8914abf35f87e22af52cb7be9db54b1d2c616f85d660b52c754685a653e52c355387c654652bf286a6d54acc5be5bd52af0a3a3ed4aacb9a0e44fef1f58fed4a8c9ea59b52970d581e601152873c2a5c94a0c1be8ec4a372038a3549fd0020e9525f0b48335482c72e9e54ce7339861691e4f4b0d08f0a1ff8f4940cca1e2b18c5e05647df7e88d8e06f87dd28dca369df4ef7282aaa51a3e1a27728d961a3a2f687f4d8b0b5874e2d4a26a3a7a3863d5aa063bd912e78d4ab79f790de66e8ab62aca591338c7c68614cd71d78e9e7f247d38eaa4391c2ccd69ea46c38ff8ce21da8b523308d89178c7d20fa870a178905e419903292d86c22f2500b169900945bcc5631a8ef93b6c5a6321467f19f869a61b4e2f278812538ac9f6ac84e231f68b1e2108b6e59f4db3b00a23d367cb1e90e870e31382c2461918e91ba4b60c282262f44cfb2038d7e98a4b6f2d8a2790e8cb6e0e84cd717ba755323cd7e1709fd1313e43a1c3a6712dacb6a3139fc61479c85313c5161469cd52dadcea7fb85128784aa36a6891d0e8cb6a9c840670e8806510bc3ae0ee9d85099cb1e8f3419b1f89329041c106949876a1d8819a1878f5e2949bf2357826610b4573323a15a7e6868a86342931d8829110bccfa9518c4e5c2419b041861e75c819a3d78a5e335987215c8d5e2dc9bf23398aa248d842d365cd961948ed9365e17619f9db1337de027a1ab728e09f161a79d81323ccde7ee867286c48cba9c88ca3cd4c830268c7a9ca4167059a11a6799cc1092c8860924167059a09e1419cb12a8cc8e6b2ac3e09a4a632988aa213884fa78a4aa377784d67764a6377a9e321349e5128eea6228eab4a8464a3b93e84d67de49d322088862748125041c1066e986d6209481305384c61b2c9563cb45731878f5e2948d5e84f8e2aa10a54d0fec4c205883690f7d106aad8f2d099ce2a3208e2d) (packedGroup 6 0x2e0833e12b88b53afcebe67e987a2eb9a1e6974ebf2838ab663e90de96e9a1e67b495b1469aea66a895a5668ebb42daae5256d54e66a98de567951a1fd8a92522451b6ba99aa6378e822a48eba14698f6a7f9615146ceba146895a3a0abda0cf9b193aedaea1468a923a08eba6bb9612a7f98f13aec95a3a0880e9df918a4068ebe12b8b830698d720dca9ba155855a3cc85fab114a935db81820698d722a4a9ba3cc96e21324a9366781a635ca74ea6e85561568f32319a909256c51a66a98de2a4895a6bb95952a4daee544495b0dd9aea146895a3a0880e6bba77e52091820698d72687a74e2caa28e0dca9ba3cc83d6222828e3918a91256d9aa6378396a5b999e5db91e20698d72af6a74ea6e8f328a680fa436451b6ba99aa637851a2568b823ae9b2e63d4ebb3a081b6203915a73196412e0cb1a2ad99ba437a44296c9b0e57f495b3a099aa637976e2568b8263da8ea64e4b8306da5b245690de89199e9256cb1a66a8ab666e90de910a5b225691be5e687be3e3a6e26398f063ae8e465e3495b10490d1146d9aa6378e82146895a731a9fea8e495b51a9486203994e9df451b3a08b1a6ba99aa63783760e5999e5db83d62eb851a55281a635cabdaa8489e64b9451b2eb8a6a3a08b1a14695020d087fe9638f0aa8491822e089e6256a769146cbae3a08b1a060880e35fa77ea0e91862798a0227d905a651851a55a81a66c4451b3e380fa46a8519651cb1a32a90f9586d946a5b8f628549f26586aaf245199256cbea5a5855b1b66a98de06d93da45699de67ca99ea5b8f6285499d2590aaf24515b1335ca6d56c3ce82a869b0b1ef91bd6bbcf628905aeb0dd9ae720991bd653d18e92d81a635c9a1eaf692e665383d56b3c06267e4a378978b7e28d5acb2d1925e9035abf0afa4294d9c8b24d958d328398d1656d95a90b51bf66a91bd6add9aa42d886d6abe02e6ed84467cc4d67069a88e35992e56a0c6ea8e084b569fccce9625a7baab9dbd497c0f649758d71fc87fa6355a6f1069ba1030daf26bb80c11bfdff686b844670b46b71bf86b5699c0fa5d05a530afa26e22442670a6826566ad9aa0339a1f35c81a69d3abda0dc8a9a99959ab35c81a6890abda0dc885e66a59e78ee99b9678e6668d19d8566ae666b11855d667c19e665c2aa0dc4d5b2fd83ce356595b0ab88b265640f329180f1656dafe8a646438e09a52190594f279a5b91fbcf0a3a487ed5eec76a1d397b95f4d7d21da95c15e4c412653443f5e4843e6d6845277d56ab84c96a9371d7625bc976635f8dc5655ea0e2244443ad790e510fd792110843e6dd509b42686e52cfce463ae46e70b08b3e93786e5429dec66d79e0288b90a5653ccb2ae943a30e890e563ee5b263e593f22a984d64de79e57d59331ae981133eccfa604592b363a839414d052a025603b1196020c953734dca1a1644c5ea5ae4af3ae3a70a2bc59033038c1a36889d1634cd7ea0e413b04e8f4506fc1be63458ef1d78e9e98258eb27e9a19637cf5eaa658db28e88127ce58d327e8d8e1ab52a363489f64a858d359e8a0259854bb3b8abc5356cd5aa1f423ba198239506d85a2a098553f6d41a5c54dc71cd8fd905ccdc605c544320a94b9334ccd290f4d9f1f68d9d2eaca7a2ea4dbb30c8db9031c2ea031423f08f944128acf0e28a503307386160024c6f21f8c6d229e51e2294cd32939031320c43a32044373d38cd1100c43610051470bb9145445c7aa44558cf60c98378f0980d058e13e44184be12e9a9a058899e2fd801236088bd4bac7e660d4f930129ed1166c4b23c287c61698d7e8f09182462904a4068f92166833e4ba4cf31f98cf1632e53a997545f413863a641945d476d87a47696dd630d4664c895d1629db9a57458771338e4d5bac7ce5ba584b363a5aea295297133929560dc84633cd05e33ca2e29108b662d8a3d560ace821fe8aea2d98c494a5d232012508f0cf908d091c2ce66782464a558272d98b624118f914b1c4ce4b157e7175956d54bc7ca54b483b06e88395f8cf0a4ce57afadb949d5eac72a89d4b232c881ba78552871f392851f7ce821f75517a70a8da545503fa5088191e8cf0a1e850230b587560cb400f0d1800e00b9021003c346408962e003802a0298d1d3f6cb2a3a08fda395903d5e9c63a41357975e594715e8cb4683557971cd95654bbe13e130899e2fd92ed5e4db62797844e777577360a95655bac7fe5ba57173ed94a1506c7e6506571389a8819428d0a2556570f36396795c2c7366f656eb1fe96e95c0cb5e86656ff965a9455bbeb6e51b569f169946959fd97e2b68bdd597de922f7564f96c905e4c8458b0129b7914bc52e44143531628351226c05a226563f08fabf92eac34a2ea42870a186410d4e1d6703890a87142db0b6835158ec346207533722088864cd562f008a7813cae9c63ca562b006803e0ad56277efa0821399cc9587e9ea71550d7061851b90396c5085c51a738421308582126f44dcf13384c1343cc32))) (q (q (packedGroup 6 0x62381ce18480f10a1c1ee1b594f1091c1ee53c930e4c4ab3e5b581ee53c930e4c483560ab81221a3824662e811e905986241e963662d98462dcabba62342470d581ee53c930e4c482460d581ee53c930e4c4a4166118b526188286ae8800a20591151a3c1ee06594f10d5c1ee82994f107bd8620d5984607b800a163cf0a1eaa5ed0d5d86207b800a16396d6adb81ee00298621a398ba1ea8e9e8e1a26a0a782aa2d487ce3c2930e4c48356289989ea29918a464909e41a9282225a9aa623468f07b800a3bd8fbe5b5458f61893a607b800a6188ef60dd82023a787aa517932507bc1ee57b98621638bc25b5a9fe1238e8262e458f61181ee57b82cb071986107bd8624c393120b296d60d199b22f09776048984699791864168c5262e999a07ba4860da42cb0a198ba61882ca611976e04887fe9638e82461905a95287320738f8e6238d6e28942cb6188b7a42b4287618876a0a182aa3628f5619088ca16398450a1c76a8e1a40a0b282863d5868d3f1c1a24354fbf57b98622f0800a1c98fbe3f195ee40cc7ce3c287aa4ce828e0a6a6120484fc73ef8f0a1d79ea628987aa3d38abe62d4fbfadb98b93bdd5eea0a9861317e9da3f19655123d5ee31798621d4812228987fe3c2882a3d5886e614978262da97240c94f21cb848d317d5ee317a8060024c5f3a7930e4c4872615398b626d8a2524ec87e3d58c5e24e4d6f4c38ef61f798b66278d3f3d78cd12dec1b62894ae72d98b621e747f7511934698581211f1e0ee1adcd6e2de41bf27e87e206f8b622d7907e2aea1990ffc8b28d7a3550fac1d6944432b8ba8d3ea614123048807662a4247905a269048c7f65b4985e04886d60f5412304895ea1fd96d2091800a2f081c6610424709187c6608424704895ea2c782464179066910a4b69a28bd22f2988a27e8b6262699622a042471eaa18660841231fd96d25dda52a0b381aa1ef83ea00286b60f58ae6622812262689fa091832a21088461bda5a24ad432b0fa87aa00242474179066425a4b6a3141232d386b60f587f65b482ce94a97764c2930693c81e2608a40e0cb832a09181221b181ce18883fe98e98412b9c3ea00286b60f587f65b4a52a1ef977606a930a4c1a68a28190f641a8fbe2b9989a93c81e2608a40e292ac0a5e288492b9c6b60f583ea002a68a437a44242587f65b4977606a878e60846b71fd96d24c29306acf43eb1fd96d294a87be0b38bc233a9842997863e461918a40e909e2b9988a45681ce0fa86b5456c0ce9684ae74c1930a1fd96d21b583d633a97764a099a262647f71fd9842018985d1fdd15a62c8e9e0dd985e48a87f6362800a33c87aa413884218e872264181cd1fdd85e3c2837648a915a62c95ea8b1a7de46390de3d08d761fd8f4e62b8ae62278a8262247f757a82be3c2930660887f604b98ae3349899456d26e0f5a7ba610a75e731abde57a915a002abc20738f8e622a68a437a5b2608515b456985d49bd26e047515b3a087fe963918e92d915a49b83d5456c7fea4f8ab6456a68a62698ae06a988a257a53149bc376617aa5a57a922a963918640e810650998ae610abba2dc988903cc19603c51d7311982d46fc50a137a08e8268eb281c51ab45c84d6142a0c5448c1a6684500b448900a073519b85c919a7ff84f27d5519b1388516831417f05fa311436db46723844e73b50b742d85161449c6542ddc421479df9409dc6e727844a72a4f7316b8d7e12ca3c21fea5ad058eab60584ebb64d95a1387da7660b4dc737184fa1459e61371ddde1429df91a1c6864ab90e9365c04a4754aa37139c5613e9c411bcc8a229089451b8caa248d46cfa7aa85a58746070b586f21b8418f0638606064ac22aaf818203c8d72687899e8c886cd353d05a3144a932808e1d1b3cd4e15740f31b380f1256c87e934812522deb7294f86451b6d70e585453b0698d729d4910aa2390263cd8f0e3178539005c68e3dc8016a42468f1a38d9669e45fba969549171d19a66e451b9ee9acd063c5fa14699aa256818e3ae85c65d996922f099ae07199f5171e96eb039765063c95a14699aa637818e6bbac0e5d8418f66a8eba14688b6256ac0e2a499aa6379ae65bc818e5c985c635f8ef63c2974246f90b656b8b2a3719c521cd975683da61e4dc9af22cc8daa19a88d61b6a0cd2a4ec0e2a4818266a91bea5b87be4a2928e5bc9c4a3bd9a669034ebf49b83660d2926a40796a5387ce822c6a7e22d8a34d256ec0e22d851a66a98de25696fa5da8e1e437a4428f0972d387ca0e96e9a1e5d7495b66a98de3a09ae625696f65ca81a635c9a1eaf6a71e4b9975a46389e6adf495b2a491be1ef895a5b98e1e569495b3a0895a9df918e92da23e68795a92e0ca164de495b3a08b1a2eb9b0a63448b7146895ab0388b5256ec0e14699aa63794b2525949e653a3c122ddaee52b451b14685fb3d59ab5146d9aa637851a2568ebe58688b6698aae6a5b8f627c985fa5a5914669248b725681b620385c635fabda) (packedGroup 6 0x2824607780762eb91d9091c1de01d986a091a9025764247077986a0f996c20d180f200280762c1a4ae1ef995e0d541df03c800a01d8b062eb8bca43790e243d9046910a28e41a81de3c287ce3cf8f4239f8e8e3a282462d482860b387aa54988461bd87229028336073828e45d8a8a3918e5a1a2865e21d8efa1e59ada11b83aa15a8d123c99dd50a1c0f200283e601d8b062eb8bca437a44299787ce49692565af82d65498722073891a93396da0be9491091c1de0f980f200280760a180762c18bae2f280f200290f641a8ef21ea86d663041df01d8b062eb8bca437a44242583e603c800a5b083460b295da93098320b9839260481aa1e3985a07782450b2c3e65b083464b792e201d8b062eb8bca43d906a03c800a92b87be1b594de0be986624682c90f9c0f200280762c18bae61e8bca22a90e691b83e660c84263d387f6576a3864ab8cd5109c0762c18bae2f290de61e8cfa61943e701d8b062eb80f20028bca439905a61e986a0d5ce8292242fb2c18bae2f290f641a85ee07487090a1cef256842470a182450b2c1ce4ada0250a1c0762c18bae2f290e691b80f200287260a6a90254991760be986a5378e46035920a9d8424701d8b062eb8bca43d906a03c800a51995d21f88a4a4c881d39eb884904ecb062eb8bca439811391b944503cc28604480f201d8b062eb813a5398bca437a5b2606413b0a180f204e95e209181d104ec0f20a192f64be813a1d382ca0a3a4650b2c28604e80f20d598960b2a2690d5c28604480f201d9ac261542cb03c8286041989204e807604581ce4b38d8a625428704e82861d382d63e3a2960f9868601d4287074824604480762eb987a576424704480762eba422439a46e0a68892079e7ae3f441d301d81d23a0a74a074811201d9ac257641d304480762eb85e9044c13a2f080f201d8b062eb96ca074949207996da2838bc6438a28e04495a201d8bae2c18bc6439a46ea40829a8a496de4828e468c281cd044cbc201d8b062eb874e0b58b4e0a1a2960cb96de044828e09141e704e8bc203c96ca97996de3a0807607990e28a382869d295a10a1c0761d382d62d38e160cb41d304e8bc20a19182463a28e92d807696e8b062eb81065b689f607496cd0a1c13a2f0810692596d9079e24601d413b079813a0a181061de428701d8b062eb8a6a3a48286041986699787f246399a60e283550a1c0f201d8b062eb82ca2f190de910a65e61998561878a5e0a142cb03c80762eb8a6a27981066249866628a65e23591820b283571b596d90b2cf0a3a483550a1c0764b892de615985a69696c25e195da0659d7104ec0f201d82863a482ca537842675e941a35d8139109ce9201d8b062eb89fa604880664a42cb0b282850e2e3c60b183420e289aa42143570b18342ade8f490b2d2d201d42470918a8d0a1c07660ca2463c280f260e90de910980e1fea8a63d0983e35d8a81079c0762c18bae07998320a194da2838bc6437a44260d428707982861b596bd0a1c0762eb82c9079c1e64b792e201d8b062eb82865378a0e2f190de910a3de99596c29ac999a01b82e10a1c0f261592de4b880761b596c25e195da6f9828e248986a3d5876aac341e73a480f201d8b062eba65e1fc918246399a68a3a4b68f189e628389f607986d60a181264bf96ce065a51a908ab6a0d2834e57981aa95b82610a1c0762c18bae074c19607441e7997918e8f191ae46c94ea539a28606aab6a524999a07981e290381c651941d30dc81d293440f30a180762eb80f224b90de91098ce8f7a65e60442872f080762eb80f224b90de0a196ba03c80762eb892e4378bc2a778287910a3c235f86ba98a96c1054db2a38cabc503cc0f204181523a080769d283560548eae0a180762eb8eb90d5c28601d8b062eb834691d835651995d62818bc6437a44299795d90d5c1523a0a74a01d415323b80f20a183560548f6a10981ce04d848e519a5d26e0448f9989b81054c3560a180762eb94fa57d8a060358152439a46e12396de17ad87a61a448f0d1a476457984d0d5c10603c42cb98080750a1c0f2041828601d8bae0b2a522437a5b247580762818f6a7bf8356287981d0d5c376269abf50b2c2860dd83560b294ea01d8bae3a0997a535435726c94f90b2d1ae34f428701d8bae0a182ca0d1a4765dd8cea1b591ae46c94da5378e92997997a46194ea416a4f20788c52903a3e253e42cb04194910a1c2860b289b25b742cb0a180762eb8b062818bc60b296be35390e50b2c28601d8bae28180765b086c264496dd0a1c0762eb8b062818bc6439905a437a442425834691d977633a92820a192d64b6983e60ca4f207885ea903a3e26134287314a65e61a92de6168f6a33442471da8e463d58d8a2329a8103cc0762c18bae61980f25b698ca19340f3619987a01dc07603c41ef1c9800903cc24657b80f20b2984503cc2460a196d63bd800a12398ba09182865b58ef600281ee53c986257b8b2a4c3810662dab76aee8caa)) (q (packedGroup 4 0x7b41b303c81220ab828e003807648092565e19cc68ab88924b5931a1bd8e9ea70400f1b581b2002800e09181de03c8122481920257495daadb87aa3c295f62af8e9e15395f1091c1b2002800e206a52a575858e57641b300380f2048807666c8bc251995d63a49d7a57695d29c7863e46381b292da68a5788b322288e0e47e9e7a7a19de2215806610490f1003c2862f080762c780f2048824600394de60498321718e921c09d7a619999a3d78b167b1828e1b99869003c2862f082ca09180762c782ee3c281c6536980e1fe8db219383a260e800e035a68a6e090de3daa442963984d0e8c0f20488a6e2cc88b20e890de910a8a63cf8f4260f8e7e35d88d642843a303c812201d8bd227e983e3578b810b2d2da07192e10a1c00a0a187420028076322abde212ab6e5378a4a60442870a1986a03c812201da366984888a0a394de0e888a261542870028bba0a182ca00243a328183a29a242cb1c990310a1c7ce3c280f204880761c994fa4c6931e36787aa7a5984e90789e62818e7eac99895091d2de07192d5077c0f266c812103cc1de0a182ca03c86d653e40f307782ca03c800a091807689190f641a982e1ea93210b2c24603c800a6aa80750a1c0f2) (packedGroup 2 0x27a8ae2578412f07b80f204882b20a9828e01d89165e182be6b481de4b6980e04b981660f41ef03c81220ac82a606a800e01d925a5ae98165b38d8e2b896ca23189ea43b8b621ab41df01d8b1e03c81220ac82a606a9f367319ad28b1a2e246390de3d08bd235d89e62749816387a806))))) (packedGroup 1 0x12f04b81ef003a19e00387fe64c41df003a75a568412f03c81220a982b20ab807606c81ee04b92065749816579831e))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,2003440557538418701),(1,529912234623875781775399),(3,45170220),(5,4619721342865466004),(9,27687461007),(18,44620333),(20,9024343216844457),(23,22279759104525),(25,5781708623909),(27,25954172462),(29,45137964),(44,8670640303837831),(48,1163697723999235912265776),(49,6979104057921671),(52,3609646665553687049),(55,3608800579803160585),(57,17622435721897),(60,45132332),(62,27026076295),(65,63275665),(66,984109663875323186975876),(68,28942325267993),(72,28499290156),(73,105667),(75,6062039957315116),(76,16241463466029),(78,6677214805529),(79,2001149307240847881),(82,15691170269845),(84,11980302630044245),(85,7775920340497),(86,4530109155565733026),(87,27968743564),(88,29848852651),(89,17615853000749),(92,2003299476452429321),(93,8456435778263689),(95,31729984139),(99,98989),(102,21894561338),(107,3418390391191065),(108,6062933445737516),(111,6676409507345),(113,15494681),(116,5768026257022810672),(119,11840167630872),(121,17137079200313),(123,45121068),(124,4258095609814797357),(126,2128800067555699726),(127,4265293524270136),(132,7330463116982289),(133,9016834626968101),(139,4042099502906111513),(140,2039043217558871052),(141,99886),(142,6362500580910572044),(143,11565310745225),(146,51199633),(153,3419217707676168),(156,8458637488248973),(157,2994939759440921),(158,14593399007876),(164,13285581990033),(165,1018936984635640380655702598),(168,19661701529105),(182,41756302),(184,6838846670842509),(188,1551522591883805445075464),(189,23799861805),(190,3982511260859409),(193,4476101144938629268),(197,3501313572802464900),(198,8667952042027657),(200,10281332988987913),(202,59091604),(206,4330717392616596032),(212,8177094318133820),(213,25854786710081),(215,51294534683),(222,19664385883674),(224,3876957475602975),(225,4618171231154229799),(226,1037816405611105742345760287),(229,32263453840),(231,3896501617222000201),(245,28491950096),(247,67197099),(248,61164169),(250,14663329332881),(251,24870459529),(254,31452124812),(255,2272956225641032262794),(256,8460285679586969),(257,16042552005254),(258,16240656586797),(261,1755761540207100850217),(264,15967658264617),(266,529930807683350654897673),(267,64046740),(269,4494080768978535577),(271,15966583984169),(272,24274246070295),(277,4185825666927710756),(289,29495847598097),(292,8177095001846408),(301,32797444244),(310,16294581918251),(317,13288408440985),(319,11278060116493),(326,8742232010288671),(331,62218923),(334,67236013),(338,31853726349),(344,32124524173),(348,17624983495844),(349,28368253576),(350,28389880913439),(352,6696735325321263),(354,16240649198088),(355,17069623),(356,4293419473298552877),(357,2021525393510518287),(358,2869574792861474349),(365,8457466027237425),(366,2180467588098120782405),(371,8457466570416177),(372,4185544188875528745),(376,1750638091812229649),(382,4328530521953677840),(385,13081444699289),(386,19253279076884),(397,55851644447),(400,93363),(403,16518620176438),(406,6697284814273593),(415,25854786697749),(417,24739103317),(424,12113723592721),(429,13483184271932942),(434,17623906604682),(435,22860077101),(437,81553),(438,8458425944038936),(440,16241464002605),(442,32797451428),(444,8494305721552008),(447,4619861459183128617),(452,1749687770707669524),(453,33483506383),(454,13288541025837),(455,2021525594702891529),(465,26210497566),(478,32260022326),(479,9024341457063577),(486,2787442124458158742030),(488,11052161512002586),(497,2201632336259071502),(500,43115905591),(503,4262747674795537),(506,3533724541142800557103),(507,4131102158367),(509,2587035813934722465305),(512,25817594943),(516,34404914829),(524,17138035012244),(525,10252238222873),(526,373667590336171491472401),(540,11266773109731345),(548,9858297498448404),(550,22279225379337),(551,47274312265),(553,4367803784557315212),(557,67202227),(562,34404911748),(564,27968486544),(570,2291252854535193),(572,4264467674984495),(575,16866527512223),(580,7530636319),(581,3417152224506388),(583,16241461893165),(584,8328098115092),(585,2183901960995908116),(590,8775572390244514),(591,6238580965450381),(592,8178677569393348),(596,81429),(598,99985),(602,32408182473),(604,25817595545),(606,33618499269),(607,16387099430029),(619,8455115715656721),(621,7774039727647),(622,3030318835227676652040),(623,2183900653707080214),(626,32275014287),(628,62496963),(631,4294759441364491396),(635,8330244035120),(644,3912966614556169),(648,8459661816660529),(650,65398450),(652,4457805617201508002),(653,4159527523725841),(654,17615853013037),(659,123587),(661,61981379),(662,31319214733),(664,23666968621),(672,62496457),(673,23380216818244),(676,2183725213557226552),(680,12116676336140),(681,63014542),(683,21243959945),(685,7778335473169),(687,8398959835183),(690,108172),(691,33611420826),(693,64051860),(696,28641150097),(697,11054292084487730),(698,4155887006276122),(699,4510436548685929092),(700,2363367143188720554544),(702,4300061277712432),(706,17281662946454),(709,33483500194),(712,2182526810302725649),(713,16518485696575),(719,8628501410517566),(722,4638513034370072768),(730,8319476780027949),(731,43116184152),(732,13838566896273),(738,61972675),(746,33612731539),(755,1750639121656978444),(758,7778342313486),(762,3417908137176081),(763,8329040788536),(783,8597655110371376),(784,6676543731231),(785,11836002424863),(786,8328099953723),(787,8392514756633),(791,4261784118374932),(792,31856085641),(795,586227181937647821808028310),(799,3912969836582952),(800,1034912703361480397316),(801,4263983552428080),(803,2290247614915584227344),(804,16239844948013),(808,8811376986633357),(813,4061979761183),(815,1035020967602979360265),(816,9024342811586744),(821,17625670315673),(823,34407532594),(824,11263473902968337),(825,32399262377),(826,25945780782),(828,43109351967),(829,31319218341),(832,16518897279025),(835,1034984937496532241929),(839,6836922118378628),(840,65885839),(842,17211874989738),(845,8177095811617433),(846,4259567977453869605),(849,4265083063267345),(853,43514104329),(854,16592175979177),(857,32401087124),(864,17209721459866),(866,33470901913),(868,32944531129),(869,4259575142564794925),(873,14593398482057),(876,3982507766460945),(878,12674016471191592),(881,16241461852717),(883,31451845677),(885,2037918284298350125),(887,8777843493670038),(888,3841331969881567257),(889,62773993),(904,6674529152537),(906,28396335963662),(907,62490254),(909,3419215024387640),(912,8742242760060977),(919,13765120655935),(922,1778638962201611020050505),(925,30792592020),(936,108211),(941,23933777977),(943,1782962471475419303966),(947,33484534332),(950,2183159578843176493),(953,8457467241242761),(955,32928516749),(956,6677214819865),(959,6874234757856272),(970,34423777420),(985,17143555255977),(987,59091651),(988,7773232060942),(990,51726893),(991,14301717078537),(992,8776323730554934),(996,16243342474285),(999,22591899693),(1003,2021525599668948495),(1004,9020279890671675),(1006,16262657591),(1009,13353361939078),(1010,8601229328963644),(1011,23129574028),(1012,65372732),(1013,33609588378),(1014,13215383715344),(1016,4300265012081681),(1019,2291115287666719),(1022,40182405),(1023,1007241916823841294857),(1025,7224818159113),(1026,16515803939377),(1027,13284240077358),(1028,9056771813759120),(1031,1792816911374168958090),(1032,14868013200020),(1033,2143142954508103471628),(1037,31720032301),(1039,17136969664153),(1040,26266027457595),(1043,8068555807),(1044,21662229899796),(1058,50497628728),(1059,5460254887800351),(1062,1776727954374963700461081),(1065,34423270564),(1066,24471698984),(1068,59089089),(1069,16239844948525),(1070,13081439665212),(1071,17625656942745),(1075,2129117414510063129),(1076,94376),(1077,6836921312808068),(1078,4619860081572336140),(1082,64057508),(1090,67197595),(1093,13080608405047),(1094,14589372738180),(1096,45438116),(1098,4758337235311401481),(1100,48325800),(1101,4258094783273662509),(1105,17614753772049),(1107,31852922925),(1112,17622424167556),(1115,8777844433973413),(1116,9023440718166061),(1118,3716324017282490383),(1125,26266027459131),(1126,17623906076717),(1129,32798964773),(1130,9023440718160429),(1134,67224271),(1135,2254688603069809451565),(1143,3876958148533774),(1150,29046954149),(1154,19246962976785),(1155,45176485),(1164,23130357398),(1165,16241463478317),(1169,31719971370),(1172,28633549465),(1175,14868147417735),(1181,16242537164845),(1183,26745981390345),(1185,7567882352176),(1189,21379996205),(1192,4330717387247886872),(1193,59089049),(1194,14868143219335),(1196,5921429684494857),(1198,32408444556),(1199,31734472332),(1200,8735636005879312),(1201,8735636005872173),(1202,19344424464),(1204,13041432119),(1210,6674529148959),(1211,2180541901898895399050),(1212,1404550923254726930448),(1216,22005416228397),(1221,21998972991529),(1225,4474834542623),(1227,8742521945545371),(1229,54625934),(1230,2200047871017890324),(1231,8124081928239),(1235,19250184202248),(1236,4330713533582183952),(1237,4185541234463371824),(1239,7891211218092560),(1241,2272793884952518018186),(1244,6803733945020464),(1245,25952608828),(1248,16520373657152),(1249,7448404042906091025),(1250,25920305208),(1270,8119513792026),(1272,12667513293465),(1280,16518490693677),(1281,31719979053),(1284,8601228251567149),(1287,4331349469804150843),(1288,4472645635001823760),(1292,1848139093323991232521),(1294,9023168515707452),(1296,8739488593379897),(1311,2291252726873622),(1322,4265085080207919),(1326,8777769798944916),(1330,7050089782607935),(1332,41753221),(1339,67233932),(1341,65383107),(1343,4330329808329269805),(1347,31728421509),(1349,595709342751437119426204292),(1353,6677214819896),(1355,1173051027419577881),(1360,3419215024912409),(1366,1163698193149439382459524),(1371,1750639673706313776),(1373,4257390679756397064),(1375,6485353944873001),(1376,16518490706061),(1378,8068558362),(1379,305071034699754558386605986948),(1380,4294756899263379503),(1391,4257883677040603181),(1393,6802151137418890),(1394,59056772),(1395,14312477325329),(1406,34421704844),(1408,16861011987097),(1411,13693943545875974),(1417,3428728348857628717),(1418,28496965781),(1419,13764334261897),(1422,25819966619),(1423,27686410889),(1427,4474831388177),(1428,8323793436185),(1431,30253596302),(1437,16246439488140),(1439,30253612191),(1440,23380887906836),(1447,2743259596376518672),(1450,484365144891586978486702110),(1466,25811254843),(1467,5357936419549200),(1471,4261784125994544),(1472,2201914775732772369),(1474,4262747667444241),(1476,17136969659016),(1477,6766276462542352),(1499,28639063705),(1500,4475043130731954192),(1502,14664258055705),(1505,13033553433),(1507,65661101),(1508,8458009464566825),(1509,4474336694497210896),(1512,15486626378376),(1513,24040732191),(1514,8326890160699),(1515,5569042652085264),(1518,3483299586605345832),(1519,31998451342),(1524,3483299582159900696),(1526,32399528644),(1527,4330505730185798208),(1528,1173121465287979540),(1529,896327512937632651793),(1545,14537545323666989),(1546,4263982880546349),(1554,2200540450614170638),(1565,12116676383789),(1569,50497628737),(1577,1465522769842612803481622),(1585,4439367835569164935),(1586,6678160373303),(1589,15417615613499),(1590,17615853537325),(1594,2217327018047162318865),(1595,17143548964505),(1600,63021251),(1601,4438310032373005465),(1602,4403828865601927213),(1611,6766068979761182),(1615,1172828644167726024120351),(1621,3419213808808468),(1622,14664277247129),(1623,50631852606),(1627,1903624281370101055505),(1628,32808217229),(1629,22006489970719),(1635,8773577642429590),(1637,40179845),(1644,55918233),(1646,24204447887377),(1647,21998972198445),(1656,8597241445820548),(1657,25922434805777),(1684,1749369114056730638),(1691,4617465608959970824),(1695,9024341465460905),(1696,32797453476),(1697,14523474926123),(1701,46224429),(1707,4618171372372251174),(1708,9859952268816916),(1711,6055240937992),(1714,2078759987163003431562),(1727,27017947271),(1764,2199422118674351553584),(1776,1921998196476869644842),(1786,4265294463792671),(1807,5857215542374697988),(1809,3284683118814965783),(1812,108184),(1816,21387351992852),(1826,49888910),(1841,8328092073497),(1855,16378901371951),(1889,32795871380),(1897,8456777481872926),(1899,32792143381),(1902,4331350711309991953),(1957,3418390391191577),(1970,24273158959149),(1997,19662099984910),(2003,16799417837709),(2012,8737564444088361),(2015,21381067406),(2026,14536653850295825),(2090,2183725622650764313),(2121,27691655311),(2124,4265295674128457),(2172,17133872688264),(2192,131245),(2195,23666956333),(2204,8812409389668523),(2219,19323208351257),(2225,29493690908185),(2227,7778332327449),(2246,31854777999),(2281,6365145258705836062),(2352,6677214817817),(2358,8775571979441286),(2362,8323796328473),(2364,27824829063),(2372,14663329325702),(2375,61965964),(2384,33599605397),(2388,31317904021),(2391,28505354389),(2394,17144073498770),(2412,55444258321),(2415,16246439515337),(2422,4494257383142420137),(2427,16391632951),(2449,4474160561689),(2466,47270105617),(2475,7775921126929),(2499,7572183876127),(2508,25549696675),(2515,61966476),(2523,1995749638349062213764),(2537,49901215),(2539,13041433145),(2541,65383065),(2545,15421669438041),(2551,108295711),(2558,8330240351769),(2561,33476149943),(2562,23380216818196),(2563,3608795632000836105),(2570,8739634713),(2580,16868673161877),(2592,13237654830219801),(2600,48053902),(2608,65383113),(2621,7048439326121609),(2630,65635999),(2639,6676408712721),(2640,33468270233),(2642,4492423663213421197),(2645,6803732065968170),(2659,26088129695),(2664,16241463418925),(2665,31721608237),(2682,22860028429),(2684,9293627406424585),(2685,17694254546624),(2708,19493323295),(2717,45432465),(2733,65886379),(2762,47276409424),(2767,13353363518097),(2777,63282861),(2789,6802701166654088),(2801,34406484116),(2803,8742042119266984),(2804,4474294517265),(2817,115345)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x220823a07b816e262897e4cd85f635d81aa18b82320b0826a47942c303c8246077816e17d933606a82320b282c24ed42cb03c8246077816e17d933606a82320ae93be0b0c7ae4a142bb2839e5908cd1ce48893f208c93e909ac1de0f591a24718bae2c487ce1eb956d08ec24608e862e007804200e802e9a1813108ed4f6091800a07780f2049816e2958b8a285826a0ae87ae48693b64e891c64eb823a89142bb47392224fc93ea4f5823a88f426b007802e010803a9a19406002424721f812607b8ac6091898a64042473d5887e8d980f2010a9521e241ef03c887e8d9a55e0dc40f30078c1a2ff80f207b818e002a3263d583faa1e41ef0498bb691f897203c81262218c1a220803a303802e07a88d213289e23688dfa37a813304c855600241df53f85de17691cd073d1aa45ca06213ca145048c6521979ec103cc0f22208b520498bb629c80ee0b38afe3b48ed630881262eda47e010864a0078bfe069a3261ba40f3049801e306888200e8c0e2ff80f22938da225f81a612e800a8c9923503ccc1a43f8882049801e3038bfe03c8da225f81a6002a32646640f30498a1e2748dee2e240ef049839628788d1032c236340818e00285aa16b91e9012c04a7ae9e321369e5102dc55a102800902ac0aa5b987e663840ab20387e25c640a31f0863e210905e419904692d8ae62f240770dc9afe3f140670838226a2a400f0b0a6ed002c00a01980f2048a80601d800a01980ca00380a21bd876a1d995d671181ce62098a5028c0f204882ca019407700280f2048806603280aa01d9786028a80653640a303280765e182be01980f204880a202d81ce1cb8beaa30983902dc0ca01d97864b5800a01980f2048876624ea365028c00a03c8122a018065002c066032807600287e6028a2ae1fd40a300280b639180a248080aa51980ca1f9807633c80f204880662cd91fa2c590ea57c86f621c40b703c812202880aa51980ca01d806639b9f163d395f22ad95d9028c06603ca7b6048406703c812203b82ae01995f602d872e07380a200280762c780aa53e80ca61a8ab66af98be0358ce662540b703280f204880ee0ab806657d828e01d975261a40a303c812203b82ae01995f60a380ca01d87e602d406703c812203b82ae03280aa01d8066002abee1ca9466af48c45019c06601d80ca2c680f204880ee0ac82ae02a80a21cd867a51982463d795f266e90de96c8c45028c82a03c81220ac82ae0a380ca01d81de391869602881ee3d782472329e01028ce822c682be6acaa5a26fa46e3e587ba2d98b5a439916a4319056694ab2a3b28c7602889aa23e887907bc0763a080f204895f29a4a4d657841df3a080762c680f204882ae0a380caaa4986e077995d019ce8201d8b1a03c812203b82ae0a380ca02a9ec63d781ee019aa9261b946667995f1019c0ee03c81227b08a9a7ab88f677a82ae7dc806507bce4607b86f63ac90ea9549eb507bc0ca4e2880e31141db33c997503bc0f204880ee5a681b38a88aaa3bb837104bccf26a940ef03c81220d983720d2a2f67d3a665032c00e03c812203295a295982ae49480ee5b78e665b0ab6e002976e1b740ef03c812200380ca9ed95a1032c00e02a949203c812201d80ca5b280d6281a68a439a44e91b80ee26e96dd03bc73603140cb00380f204880caa3096dd032c0f204880762c78736032ab2a439905a61b8e4693540cb03c81222cc800e02a9492495925a01d89e628389fa5b696ce5de88a29a6a89a8c5896a5af8a324d940c72c780d6281a68a439905a913a46e0bc986d02ac0aa82940b71c9891502ac0f204882ae00380ca03b80aa496925694482ea5af81c65b040ab03c81220ab80ca03b8ada47e82ba0a3807604b895a94482ea02d80aa6a480c6245412f03c81220ee92de6b7a5de2a6a3664c640ef00380f204895a2481920294482ea07640cb09181ee03c81220ab807603280ee1bd812e575a7ba24495f618e8b3647e9ade3b88e62429412f1bd807604b95f61d4800a33c88421ea95d904bc6f601d811e2fb874a073810632a95f103bc0f204881b20ab80ca481a512008824607b812e03b9ea67a29d067a3826a57582fe57d811e21695d212e9e4e1599e2d0bfdea66a780f204882ae29b8b363a791fa8b7aac643a9b665788a9a3b78e7109ac0f204882ae01da7ba24495f61988b3647e9de503bc0f204882ae032824603b81db575806257640ef03c812206c82ae03292069448022091812e0a982b20bf95f67dc811e073861203b83f607695d221b826aa339cfd0bfc0f204882cb2cd91fa39b90e9032c24607b81b204b80f2048828e01d8b1e0af89166b4a2c68ab82fe46380ca3d08d7638ba512031c6f601d9cc60af97862c780f204887261cb800a073861221b826a2798bd2437a2e20df8b660b291fa2b48b36031993d0b2d0eaab084aa3b7984d091c1b209142876b786c64699ded091c00e03c812201d8ae290996ca5b096da8e9889d06cc00e49581b21ff92dd) (packedGroup 6 0xd8831e20f905e910833d0d8cf0a4ec433f0c7a6e25148f8248e933a0a3829a98494350c7c6fa0c7937d0bcc2f20ed83ae0cf82ca00b93e60c1835a4ec87aa0e58f220d8838e00285a64d2438f0ed83ae0e343970ed83ae28ea11a002838f2339a6a51285ee478437f2b38bdd0bcc3ae0ed82ca0c1833e0d682f20d743630eb83ba8349f6219ca1150d7c3ae0ee9add0cfc3ae0ed82ca0cf8f2210b433f0eb83baaf1431f1ca8726514a94248e43070ed83aeaaf942e00242f300f801a0d98f2245842cb154923600240cb3098c028fe8e7900bc02e0ed83ae0ee82f2167885a21482ca032867a1949f990bcc18e00283b60eb923628e83ae0ee88560bf42eb47093b228393b90b2c18e00283b60eb83ba7f5a1768278a3a19584d2214937100bc02e3578f5e063800a0ed83ae466402f063800a0eb80360b282ea0c784ee13c84e20bc866a19483064ec802e47081963939c8e2179c790c1cc260eb803e0068c020ee8f628f9a152458830500bd3ba063800a0ed83ae283833e00b818e00283b60eb9236466885e7eb433f7f89fe63c89fe90bcd3ba063800a0ed83ae0ee9c767e3898a06590b27e282f2470431f4ee8c1e0ed83ae30483ba368932a35f9f52198a06d0bac3b64ee8c1e3048da24ca82ea35fa0950bcca0e4ec42eb4ee8c1e0ec8c12368932a35fa1ba15fa0410b2c18e00283b60eb83ba1ec82ca0ba82f27e084ea1e18fb221782ff3c886e90bcc2ea063800a1ec83ae1e490ba217a1c10bac18e00287b20ed83ae0eea0667d0865681c885e3ec42cb063800a1ec83b60eb83ba48d82ca8199f4219ca09a3c888690b2c3b60eb82ca1e49f661349fbd0b2c3ae0ee96210b0c19650b42bb85482b9060c18200242bb007a3722b690b20d1a6b28a0878a4528a1a009426b0648009092d06291b905e910a2e299f835e97f42475a2800908ee81e8c0807e04c42373d590bd08bd12e8ccaacd07cc01e2d3811a9db41ef0d389cd04ac01e2d4a94a4aa83269188361049c01e0da83720aaa29903cc4a69548499032c18e0029fba4dc84e281f40c7997918241287f2063800a1ec863e02887960cf84b240340a31ec9589010cf5ea4b403b010a2da010803a2c6a12a454a442997916692d91568a386a6007818e0dc999a0d9926a19097220d3834a96e901e27981a22e897228c099e20548f22264404300e8b1a84a9152910a65e455a28e2228a86010999a5c84043007818e8a8803a2c6a12a454a442997870600286a63ab8a6e2ce8e769588e6666c83720d9864649aabc60208b8e2e9834e768995a3d78aee3af885eac5972a32a85d100ec2ae0078b1a84a91568a3828ea029152910a65e3a1829e0aa803a5dd8cea4eaa802201a6ce676403b2c6a12a454a4429979721007ca4e256801e0e5402f26286cd007c0a207c8b1a07b80ca21fa2da049801e4e692221cd81c64db82e6a8c91ce03182364f588f236c8b32327a3164fc401f032887e8b680f2049801e3068042220803a3038bfe00b818e0028bc29aca6868c9824a1038ac60918da204a8cee25f9236466885e128862907cc1ee032887e8b681f208e923e4ed822e4fa41f3032887e8b680a207c923e4edaa5a4a341f33db80c907bc0ca07b81f23db93b508ec0ca21f8b2e23fa97d07ceb6e02841ef028ab6e07b882a02891c6047874507bc82a028812621f820207c8e4608e874209a82c24e88ac607b8a164ef862e17b82b90b0c0a207c8e4608e87422c6a0e909ac0a29a284422fa423b032887e8b6823a02841f3032887e8b680a207c823badb921907cc0ca21f8aaa0a3aaba028874207cab6e4e841f39a280d635440a303280f221f80a25158b2ea5f81f24fea2da23f93c6493a82a4a740a303280f20498bb621f804230a803a8b693c64938b1e08e93fa1ea8726a0a80a24a79392a4682e63c1aa321f3a41e47c9e9639f8a060ff941508ec0f2032887e8b6924e2c793c63c2826a4e48bc24a787fe9f7a2c6437918e2f4823a3d0426b03c80ca21fa2da071924d08ec9e635d89d107ce152032416f3aca14103bca1a4a940cb25680ee09280ca0f580f247c91c60dd816e96391864168b0e3a0812621f8ac647a82464748ca643e416f1f387f23bf91cd032c1eea4681260328a562868f1a2f940cb21f81262b180f2091802e010803a007a68600280ca4ed944e6eb940e1778a0a05b8f7609a416f4ed80f25158bc208d98d68cb40cb21f81262b182469ac802e010803a007a68600280f22ed8c1a3088882303816e2f0864a1038da22a980ca25f81de08e8b56ac7838e07c423ba468f1630880422f0864a0078bfe94aa326216885630f41df591919905bc00a21f81262b181de03c8f769ac816e00b804200e801e9a1823a09ac00a077823618baa49091c1263068c0e3688a8108ec87e0498ac603c93c64eb93be3a08bae2838bce2bc81aa8a193a103cc95a29380f107bcd7207b42330a6934d03cc0f235c80f207bc1a694740f353d824600281de03c8126)) (q (packedGroup 6 0xc5c23a094818e0028316a0b802d0c5c23a3188866094818e4418175085c41208584021bf8316112844e701431797d9fb908ec3861da8106104831633f811a08e83ba291826d08ec18e08e838610483168c7800a247814e041876aab784c10c5c23a104818e69c801e0e1801a10f80ea04083150b0c2c27f18d3a84342c30b084fa145a1350b0dfee1429f6d08ec412063823a0b080090eee39a33f88da263898aa4443a3063a6d10e1c41206393e20e1886e3c8818e00286ea96782c10e3da7208e438706386e2002435f0639036002431f5f79dba55742f37dea0fe195a0dd0badb1e6b886566c5427739794c9085daae0e1843269b419b06380ca0024177216818e002815205d403700d9fd6723851e7ff403700d821687d4037145803505dc85a167818e0029cb27d58512a5540cb7b19e021389e4900dc51273c402f42d8c9100ac1760c9401b00b8036006802a49c897200b8036006921e4da81c64e5403f358800900ac03600b9396006936a06693f6032802a4f7a7b6487870209d402b4e587fe0d083764da863e0eb83ba00a803e2078f0a1fb9f861e7868a414403f00a936a0b193961ff837618f83b60eb83ba2078e92a1d867a1a59c621af402b0dd936a4e5863e0ed83ae0ee828e00a8692205a87500ad3961ff83764da83ae0ee881e19687ed006c02e00d939600d802e06693f6a50801a00a82ea64b802e00d819a4fd83ae00f83ba95a9add0bac0ca00d802e06693f6a50921e0dd82761bd88229cc42771ff834293982760a383a1066c35e00d802e4e58e4600b8036066921e1cd80ca2c68e8261b9152910a71e4cc419b00b80363ab80ca0ba819a9598e564f742eb30983ae30083ba0e3419b0eb83ba95993de1039175054de021399c6900dc03600287b60ed831e05482f24f080ca00d800a1ed819a321403705480360bb82ea00b83b60eb83ba23386021e091310c7c59e01242f3032803605487261ea83ae0ecab6e3c287ce38d933a2108b66417904691087a21e78f424d6866e1619f21054c0360bb82ea0eb83ba3d3831e58aabc500dc2ea00b803e00680360ee802a05482f23d383e647da94249a92621f083fd0f9c2ea0bc8f4e03283ae10983e6485a52a9eda9421ef93aa337a7fe91544271f387aa0bc83460ba8f4e00b83ae00f83ba8709b2a39b903e1e242f30548c260eb8c020ee82f24a6924a66c8e7a6b742f30328152adb82f10e5e5660f542f31ca926a48599b23a095ba4ea41530e581520eb83ba0bc9215054c39603282ea30983ae30083ba0548e7a4ea93c2395977e103ddae7a041533d383ae0ee93aa89190e28a381510c7c2ea3d38e6e0c743971f287aa03282ea33c83960ed83ae210884a1eb859e23380090ffc63e205a1810bac2ea032802e2ef87aa0e583ae0ee9ade7a28ece32543970eb83ba3ad42eb0ba80ca4ee926a33c87e60e583e71ca87264f09216a5086fa4d84397212884e16785ee002830606491c10bac396032802e0f993620ba897248542eb1f68e922ef8e2243387b60cf82e90f9c3964ee80ca0f98b620ff92161c98b1e2f2932a43d87e2170a5b50ffc0ca2ef802e3098c020ff43e70e593ba0328bbe00b8c2630083e648583ff66ca94239e8f760c743e71c9932a1f885c235f8af90e5c02eadb83e61bd86fa1c983fe0e580ca2ef802e30983ae30083ba3dd99b239e85710ffc3b20ee924a48482e666343e7adb87aa0328f0a1f383fe97b884290783e641790662ac945a4e3a44292d99ba0b9919647baa3250a43e71f38f0a1eaa456210a41e41890662b08ab291ba4b60f9a6120a38302490889ea3092250f9c3e650f43ff1ea99b20ff952650f43ff66c87ce3c2a4560f9cabe4d04397a5089710cfea76002431f0eb83ba6ca42f30ab969907ac4b21eba09d06dd10a00240cb00b83960bc831e0cf80ca0068822572933249c83b60eb80360ec83ba00a91ca07a81b61609d1e1989d390ead12200243a398493dd0e5c2f20c7833e032859e0e583aa47da8be3d483a10eac59e0eb83ba0bb926a0d8929a3d4abc66ca8e6e58a43a34a6836249a43970c7833e0bc859e0e583a2a7883aa8aa93c10e8c59e3d6a8be941921646787aa0d09aba0d892124928f661c591fe20e922d0e5c33e0bc859e0e583aaa7883a24f043ab1c987aa54b43a31c983ae0ee884a092828e76194ba76843970c7a3fa0cf831e0bc859e0e592a6492836248543970c7833e0bc859e006839657291ee0d891c10e5c31e0e592429ab8a1a48b439730983ae30083ba6b7838f5a682ae39e43631ea96fd032c3ae00f801a0ee999a0d183624588396032878a0e386ea4a9a52a1d58e1a8da43978ba8b2e00f801a66691620d1a6b22ec83963608f16261a4b90e5e2ea25da6b10e3c03e0d1802e25c87890d8e6b20908256597433f00b833e4e587fa4cc433f1f887ce4ca431f00b93e60c787e24d2431f00b93e60c782f216783620e3833e1f4883d0cfc02e4f982f2167833e0e3c7aa4ec433f) (packedGroup 6 0x5a299c21de800a0d080a10fbd7a6641403b1058f5600e999a03084a6689803a006977606a82aa0a782ae0fb84be688956268689fa4e091dd129cf52105449b5dda38689a85720aa829e029a6b212fa4e1105c03a94a87be5dd80c20ca9a2a4fb99b26888b0e39599c26438f7615c8f0a66692a63a0a58e558828e0aa829e279918212fa28e68697022a3432b5dda52a0638bc266c8856216801a666a6b202b80a602e80f213981b26a0403b030973600e8f625d840af068849900ec0c25cd8f565da80ae1de803a3918e560ca40af04194b25db975a10580ae5ca44170a38bae3a08e561e99b7224987322798a0627e8c9e5ad974634d974d02bd76e5d68bae1d382d604194b24a483260dc801e6be974602b8a06a5a432b9599759074c2ae0ca40c320a85820b584a65bd87e21618f529ed8b521d78e9e89aa3865d8975a0c681d252c926669a96b696686264028722030882210541d32eb8b0626ba24643d956e41a81d1161c582129976a1ca96f61f8882a5ca88221ea836286485b21d596b5160c4a65bd877a1be8e925ca9da69c787aa1fa44a720aa52a206882a15c977694a8bba0068582666a6b24a98b460aa829e05189ca12f804658f80be2a787561b4863216d84a66c19af61ea98f636399dd160c01a5dd83463dda26a8e180a624a829115cc01a085448f1238ef915bc7ae4c9456b6a19a8d11fd41205382c906ccf2206c445f4a9800a0d983720d3832a262941206cc2ca5b8a6d1033c472120847e1178412033874a06c84ce8a8a2ee29f856a21585727ad86f64e28a7e6da856e841a00a226809a1ac960e41c456f29f9eae22690724009e1215b83a515ce0d2857a1626fba016859889a15b927e41c41b311c80ce1d284ce8bb84ce06c8572135850a23da82288da542a6ea6d281a866a83045731338572a08a236950a9ba9b4a9a115cc4ce06c438f133838d15ac4ce232801201f8552059454f1539a61159c35a8dd455b06383f9155dc4e1429c65036d46e57080da58c45530c386c9153da5e67ea8ea5da452f13ca051139c18e136e33ea07a84e9998369054c15213684f2642935683844db817a04a3aca05501dcdc67ae9dea1409e51007c01e01d44d30079ac90fac01e0fa44c3007995912fc01ea0044ab0079515129c01e563449b00790d5125c01e55644930078d1d056c01e05644370078435123c01e906446f007901d115c01e350444f007a76d112c01e6054447007917d110c01e936443f0078aed10bc01ea63410b0078109109c01eac9442300795b5107c01e22e42e300782e1106c01e3ba440f007a9e50b7c01e0b7440b00788c1100c01e9d943ff007a5110fbc01e76743e700796c50f0c01e44f43bb007a6690e1c01e9054317007a56d0a4c01e9034263007a3c9096c01e8a641f30078d49070c01e30b4047007804505bc372a08a2a29d341171bd859eab9410705b801e04187621848862045ab960a49d9e209416f041876218481160a4818e03cab960fd811b00781ee9034107007801a07b81062d4876a4aaa40e04a41070638ffa8c0a96e0068252041811a600980a1a1810604682ee063800a1d397ba5f486420704107007816e0068252046a96e07b8ffa0418b726f981f25ec97b60a386f639587a5041e96e096801a0948106046818e00282625ff97fa5fbaaa25e78a026f74263a5b811a096810609898066b097cd098e96e046825a09897f26b097c1098e96e046825a098abba5f242633958bae84c425b05b801a0948106046a8ae08596ae5ad96b25a88bae3958b725aa416fa5b801e096811a006816eacf96b1096c11a006825205ba96e5fe96365f2416f0068252041811a05b97fe08596b658d97cd085c01eacf416f1c18e8656e801e046818e002801a0948706acf96ae0858cb605b42530079f69085d6ae5fbaaa22028a9105bc01e006ab8a0469be60a389225f1415384d816e83c414b6e29f1a10c9f3d046c18e04681521da8b520c98412125814a0418f56085423b145823a6ff841a6ec423b111841e80a414b45b8149054c23a054937606581520468106104818e00293e2085825a0f08455054c1960988252046823a041818e0028316054885e0e187b25e499d632b99f90e1c11a29184910c5c4120638fcd054d0da0548036144852e7d54263046823a0418412063800a33d8cfe065825a054803629182620f0a8b27d5425b0418412ab7823a0638cf6002825a12f8409096c23a217818e33d8f2243a425308e8412063800a094825a0c5a84e7fd43170ef851682ea22234690fd096c11a08e8412063800a21793e209684e21458316111a1aa131a0750c5dc2a1319bc5096c23a217818e10493e277d4253104818e002825221793e22da83ba13b851214b9f49094c18e0029cee1478512888a81e7fd411b08e82520fb801e08e825209683860468c6203a84220ec8f020da411b0e18316046823a1048f56af343bb7359c86138852e4094387063800a08e825200b823a063a82d))) (q (q (packedGroup 6 0x22d877a0638762139abc60a382ae7b187b267e892267a40e73168f1e39e8a7615940c3041801a0638bc20d182ce92b977666c999a9ac832a22d83e21a381460aa829e077964602b8a3a2639b2a02980ba214855e042902a12840a30088106006818e2d48f561da8d8a08d8866209855e9ac925e02b402303099c203980c204a956206e811e68a80a200841bb03093ee085973504ac0e603180c204a973600e834692b99b200887be6889a2a2eb8c4904ad87a2eba7de68890dea21a68a68240e70308bbe8fe92a62d180e60359a2a27983760748e82688abe228f8a6a2c39a1a68281ba2318b2667081fa96382c64609186462877a8a38296427ac2eaa390222d7abbd030c406030837604a8bbe8fe8b46035801a07484ce0b58b2615e87aa17286f60cb90d213493261758181172c7aa8ed457b4a989e62ef80d62d199fa67a872a4229152af89faa67744cf04a81d2101a3fa030877a0b187d61be947e67e987e67a412b006812912ace963a681f30ee81f23cc412b10180c20318f7612a83762c9812a9ed87aa67a954a9ebabd263d412b9ed812a1d787b61ea877a184908e67a44ab10180c20318f760dd8b2612aa7b633c884616784ce67aa246437857a63d412b2d48129133cb529ed8c42018904e279877a18e838a069899a26882d628a81321298b922e18d2631b44ab9ed8b5233c884617585a6172993a2c18bae22a987a1de954a49997cd04ac12a046d2aa0464407a2f84060088c95101c02200287b61ec99c1008c0c6008801a9ed877a12a840667a8b062eb87da22a972a085868a55287b65f9440710184ab1de99c218f868a22da815101c58e1de40233a7a3fe1d782d6335a38689a82aa0a7912e12a86ee008877e10142bb3d482b906cc4ce06c445f133845d136c4ce1364553133855114ec4ce9b44273133827105bc4ce05b402b133802903cc4ce03c41631338161002c53a00246df35680091b4cd66002418f06380091b2c4ce63646c713392ed0fec4ce0fe46c34cb80091afe75200246bb13388c91acc4ce20443df13383dd1abebda00246a71338eed1a3c4ce48c468b89080091a1e5ea002467b133a27119bc4ce6a645cf13385cd0c3c4ce0c34663133a599197c4ce8c6465b1338cf5195c4ce61c46531339011193c4ceaad464bad98009191c4ce84f462f133a54118ac4ce7b346272b58009188c4cea08461f1339105184da6a002460f13394e1180e88e00245ff133a2f10f1c4ce0f145eb13388f5177c4ce96745d3133a231171c4ce8bf45b7133910116cc4ce25541f307c800916ac4ce88d454315080090f2c3ca0024587133a32514cc532002453f14f8009151c54600241a70698009067c19e002453714d8009149c526002452b14a8009160c4ce188456b1338625157c4ce18a44bb183800912bc60200244a715780090f3c3ce002444b13384b9105c5fe00243ef5e380090e2cd7200240e703997350aee73a39ba3662608f35035c0c68fe80d5064c44a277415398483d5035c0ca03180d6558959e552a946461905a05481d262183d5054d562552a946463a3c6461905a3a094862caa8829298e4652ca6b20d599720f540e7105a635035ec0603140cb031a3e6b01818e002a96e3d89f26054959e5a59a4a03591466e080e658baae615484760324153031ac068f98f6285490b20f89f26a5b81525529642674972a5c28a1a6774153031a3e63d8a15242ca3720f889e62c0a96e0ae838a054968656c8a1aa8f967a460918a231a28e427aa8e2d781910e2c0c60aeac068f98f6285490b28dc83e22c0a96e52183d652c8a6a0e243e3063800a9ac881226281dd0e2ce8203182bea8f91862869352430415305480c50aecf627c9a96e59b81533a0a9fe05441930648e463cda4fe2628369064ca8e0a383666598371054d0b23d89f26a5ba3e6b01801a0ae94b25da97465ca8a1a5d387de5bd40c7031818e002944a67c87b2054842e5d887fe0d0a1c23d59a623a08aea6504153031818e00299f21ec87be0649ec63d58856698a58e460904a054838612b87961e8863e0d0864e5d84387215818e002835e50b9a8a15a8f1a3c8856612d4153063800a05b818661c81a23bba57e315a9d63cc8152a4d91be08b8fc9064c0c6063800a1c699f1031c0c65a399f268987aa1f38f0a1c9ab6e4ce9a620a6819269540c70e18376031438767c941e68999f20e1ab6e698438768999f21ea875e0e198061c89e890e1ce9e67c83ee5d842f3133a04e6a69106483891d064e6120a397e1031d7620319a2603080c694a881a67ca52a1ef82ce68981922888362698875e3a7a26a8ff8cd68e183e244b82f23b986ed064d44a08540c719381925a380c667c419319381c667c40a33d48f5600e9a269ed9a220289562891938643740a33d58f52689a7b66888bae2c18a6a006803a12981921de880a02899c1064c03a3d584a6006838689a40a30d08e92028a65ea84800a46389e60e28192b08811a40b9a19129e386) (packedGroup 6 0x41c85a217851a18a818e17e9c8a10c8366041a3820bf814208e41070d9885a217851a18a818e3d78432041822e0bf903508bc36608b912e0a08f1a1e28ace263a4b918ac66e06345fb07da12610b458b1b3818d146c18e10c851a1b3457f0a48b52497451b146818d10cc18e10c84e611d85fa162885e216843213985fa18a845a063863e19c84f249d9e1e06384ee13c86763e4857e401868273986a688546773de818d19cc5fa0638432501463f10c85fa491818d18ec90a355805a70f462b11e818e491818e501818e13c9f01181dc2a70484f26f145fb0fd914e06345f317a8f3110cc18e10c851b0da834e112443343f80e72fd8655007c0e60aa801d0fdc08601f837103eddf27bc85167ac40e703e80e508ec51a44d414b0fd957e08e85d6052843213c9f2d175db8a13c9b9d172e0be87b84e27fe457b191864e8e58449153cba614dc6ce19e802d073c36a0d381cd14bcd1a04041670598a39146c51a13c84e27f6451b7d18516828450b01a807a0c945031938f2d0e3c4b2a5541cf0e39875059c1ce95f816513fc75e10d44fb1f6884a4179066910a4b6a0fa439115dec67c3851678044372d48f4e10d8cc22fd8c1611542f316987ae12c82f1070c8a293597da22b8e6625881c1043cbf6043448f006848d13dc4ae1b744235829179030c05a03040cf033818d003cb1200343631f383610eccb321bc40bb0ec80b9040cdce06340eb04080ea09683660da829e10844d70c386c5001c4de00144cf06386c1129c1ca36387c50d5cd9a0d544971f38f0a1c9829a1ea933911beb6e5c7445711583ba3cb446724784a5113c3b63018c1634688a5110c80e36386b63d1416b0618169101c132188942d034c0d250c43f756f83f67cf851681e43f713884f27eb43e70f984fa1459b010f9db221409af50e5c3e60fd83966e343f7140850a6e543e76f89b9e13e9c150e5c5166f443870e18aa214184fd0e1caa2794851277743572388cca17c433b0c3853502ec14602e80450cbd7961ca94890cac64626642eb7ac9c5e1449df10a5d5361fe950502ad6ea02a42370a582350b7c2aa0a498c611342c738eaacd0a5c2967f786767e142971a7a17d08dddaa7648672773421707998ea55841fb07e8a0e281974507ed4a628094b1079c1e668589fe55741e728389f655541d70d087ca66f905e609a4a106ec39651b41930ac8a6e103849202f849505dc7e23b6416330c8c7a10e8cb904ac12a058a122135a0a1058c50a14b412b86da082137a101043cc062588401042cf7a26440c330d890a320404b04295b2030804aaf88ad22d0a2a65a5964206aab59012c0c6042804a56c40c304295b203080c6012d64261e80622eb804a1de40c359e8bbe89f80d659ba3fa04295b2043965a5a580c22c88779042d6420d1810e596924204a80c6035999a9acac061ab807a06187ae17584920f19402042a04d04ac34604a877a0b9839206a96160128bae2c1810e59687ce3c287aa058aa3259e86daa29918a184901a18a8799058e2b255b412b043858e596410f0639642043969604a877a1fcaa161ec938904ac10e2f080c256c410f3d5964206387b258583dea15410b12c9615032c1a60e292bd030c04a030965a0328bae61e9641030d696030aa3e59040c30128a7eaa191864168355012c0225a180c2008804a042802a56c410b03080224908bc20b9965a012948665f833e075a45e18a87be11096420d89695030c02203180ca03582ba59682025a580c29e996428ac87be0d840c303280c6008965a0ae96961ca80d656cabd2585404b00880c201295b1030c02259080222f0965a0b98bba1eaab6e5a58e9e377961633881be419967a92d88d69a2966d012c02200696429f787fe437a93e9a2967a59b8a1625788d62cca776228a286265894606180a6103402b00a83760088b2601280c26709642afb87268ab99fa9858891030c02200a804a0dd8b2600680c2a0a8b1e0af9ad28b19562977a7de4639a2a4378f429848e6e2f48d760a982b293589e60648339030c02200a804a0dd8b26006965a52187aa33c8c42adb904e21089e65a5863a1bda6123a7a8c20aca8e64a88af625b82dd012c04a030a8ea5a140c3a0aa8ea688404b67099ea04e964100ac02200a804a67a96422eb829a65581e6043404b06387b20dd8bbe0088fd261e854e2ebaa5a5a1403ba3a954900ac022a01802a52185fa567402b07b818e065816e11286cd008c0a200880ca030803a00a851a1de402b008874e5db80c202880ca063802a13d810a0a390d23e3810e1ec9aa20588049043d9fa5df99e9042c01a06383720d9832619b834a0d3806a0e1846e3e7402b1d3818e216860604183720c9846600a41071d382aa1818106006818e15783f6039c25a02b8369030c0a20088106006818e030976e1d3886621b83de157810a039810eab3912e94f410f0c9810e03d83e5042c18e1ae964666540e7af19b2a0ba835e0398175030c02203280a2030ab0e)) (q (packedGroup 6 0x3c880d20d68f162d1811a2f892a62ec81a60618ca20f986a613485ce6b140d32d18126119925e58040bb02e80b22d18bb219082c63a897a20c695de0b740bb02c86ea02e836a43484d2060814e6a540bb02c82aa0d3a666134a34502ccb462ec83720d9a9ce6be832614280b1009c3ae0ed82c9007d1ca007955e02e83d6009822e0108b1e0a5828e0b695520349522182a46e439889e2c59561034c0263a782da554829608b804202e83d62cd801e55791ca2c5a36639b95620c7889e439a44e91b89ba034875a336a36233383ba3cc83ee260862226382e90b6c0ba0f5a8c2009429702e83d6984802508bc0ba0f5a7b6009c0ba0f5801e55791ca55980262c699b290b82ae130a566528834e0d2955239195361079bea32c94c502ec0ba007c3da8fe801d068c80e129402706880260f541a3559801e08b834647281a22ee83da3a0955e0b68a42554827e0a59555068c01e559822e0f6955e0108b2a3a08b9e96a97963918ec255981a265742db4728bba0d1827e5558d5e96f95520a5e742541427f29b8a1e257a89aa278401068d1ca03cc7be10b4027559801e0b680f1007d56255991ca068802609f801e02b80f26bf83d60a59551068d56247280420e794a20d1a6b206886ae061849206a95363dc95050e7ce82a7f9535009d56255991ca09f955e3dd802602b801e6bfa95a5c58b3e554401f559956209f955e472828e0ab97720f59b721e9831e1bd801d02bc0ae049427f4a989e609f42db08b83da009429732988ee36d8e823ab955e0c7a8969a490e65e5905a9138b3a0ab8e6909fcb46af8a27e555839e554422f01094a20f6955e3ed9cc503cc0f255995223ee953503ce3fa02ed55e2eb955e54d91ca61e94a210b80262064033206842d009c02654d834655791ca0b9829654183923c281aa13884be555a8a6460918e1ab999a0da904a92d866e12ca4e202e963e08b984a02f859e16894c600c86ae1e2aa220ec8b6609f40331d580f1009c0320b695060098a7a54d83460d982a63f586ae16c84b21ec822e8278f4e3c5977282644e3534a6b1068c1a20da443309695de10344230dc83669bd82590f8d57617585161389bc908ecf32200881e3c4853a08e43a37f08e1a7f5438f16485c90d8c5c626842672eb82650d7ca0665b432f0a692090bdc10619442e3444907635540df010873a1c394bd036c0de03641eb42789c1037c0de4aca80d045c1a6267406f069a6b1010c2e251c806e51881ea0458f5e51b87fe01080ce1b2885251a83de3b140433d78042139823f0f7a87a08f835d045d46e012811601b946207a82f60cb948a1ffa58e462914251a8f7235f81aa1088fde8a194750cbc2f60b8947207a8f560cb84e615786c90cbc2e251c8f5607a876621987b251a83de0e342f707a804a16b9469045c2e251c806e51894823d8a3e685490b27c9948a51da4f60f68a1a012947a51b8ca627b8116ab842e301b946207a946e0b894820f6804a176856d0b8c1ea0b8946d05ad5ba0f5406f51b806e520832e51ca3fa8548f620f890b101bc2f651c828207a82f651c919e10ba6b219b806e12c9a8e0d88b9e666807a0d1835e03384e6010804a3dc81aa05a84910d8e6b266683462eea37617c835d0bdc1ea0b8c7ce1eb82e20f58bae2c182f50b8d19e0d8948a2c582e10d8c1ea1eb982a51a41eb46783620e883da00f8f4e2c594823cb8f360f5946e3918bae45d987a0a3946207a83710e8c18e51c82e30b880490d8d48a06396ee51c432f52083da0cb42e336d82e20cbd4828ac946e8fe836252242e336d946a8ac87e20b8a4428f0946d0b8d0de417882a212a24622783d651da8c20cb41eb0d1919e3c4946e14484320d982e201e84920e881ea51c43a3063806e0e8a83507ad46e0d1946a34881ea1ab451351b8f063d58f4e51c804a1ea92f110cc34657740a7029804502cc0b2096427f09f9551101d57a27a958505dc17654041530a381510bdd69e55b422b3d383463a7822a7dfa26a8e198eea3d42b72b2853e0bd8aca01f843229b8a7a15d82b610144ef11e856910ccaca14f84722e686620d9400730c8c7a00144072e683650bfc4327d185120bf42831018d1a0a08559101c18e13b828210182820dc44ef0418282063837212d85ea53b44b70a0858910cd62613b82ff5899ca61389c81033c0ce1394283131814a08fc4c695f819908bd40278a85a616b9561042d14e042414b0419a9606341070418196146410712d8282041851a10c885e063814a08b823e0518bd62ababf223984a23ea8de640d423f40d895e5ef8d160bf422f0a08432063822e157414b0a081061468432216885e0639c8a94a8bc20788566157823e5718e0608e814a42a4567216997e2bd84b6041861610b8faa3048c1e36844b70638282146843226290350bfc9d627688e237d8da10a0c18e19b851908bce0640d4107146862a063843208b83660418b922e18b9e159903508bc85e146862a06384320d690363c884b5) (packedGroup 6 0x68083ea55499b25928b1e68299ba437a44263fa3c266d411f00593ce0149a022c59a0e05582a203a99b25928b1e1cd8bba0d183ea554811e88e90e6416986e3928e523918e823b2a46e437a44236d93d24f2827e357a5aa0a68f063ce8c723618f8643291264448d3232e9eba19fa799047c01609f835d014c01605582a22c18bae29f80ea89190e28a3811e68380523918a8e0a3883204a405300599b6005811e68381560a8a246439a46e437a4422c18bae03a98ca65a98fe8f086d6682955208a8f4e014964a0cb97d5047c1560a8a246438a28e5a0895203ac01603a95525cc81560a893ce66d8ab661e87fe6828baea4f9a020a68a6ea268d5e2578a1e2b1864a2ed815a4ae8f322ea8f7aab2aa7903ac0165cc811e63f99b600581560a893ce61e80622eb996a03a9a025928b168b39a09047c0160479a0d055c0160558a1a0c59732009964ab0195520f69a0a17d9a0e3a08a3663f415700583165cc83da682ac06554829a00582760554317005802659283da68299b6071996a0b998fe8a081aa3dc806d07bd74a15c957901ac01a89aa3863a7831a0a781ee5dd806a0da41ef52981ee0c542cf5dd81e20c7419b0b3846e3ab82a2066818d0c9d6329fe98e50c7c1aa0c742cf0a8801a0c9833aadb82ce1f898e50b3c3ea54e872aaf782ce212433badb99c90c9c72a3a095ba0a8431f38a8299078d77693c999a07882910c4c1ca11042a36738016681940a0a895720c497420d186129ac81ee062844624f82f2647431300582a255c9a060c4aa5269143130059a060c7801668182a255c940a6ae80ea66242a30059a061ea82a20c497410a8c0160a89a460c9940a5dda52a9ac999a0a7806a5c442a30058326681a946463a3c60ce97420a8991d0cec01668199b268fa7c65ea43270059a0659a8f0a1f383265d083461ea872690d93390c9c016a0a9a050c7e82a59a4313593991d0c1c7e631742ff005940103ac0ea89a42cf16f98e50a6c29a68c82ce8fe9a390b3c0160b3429b005829a68e82cf67fab6e671429b00582fe5ce93fe67f829a68b8bae0c196625dd85720b3999a9ac956a0a7806a89aa1f2645998217897e90c1c0160a69a2e67f8496671429b00582fe5ce93fe67f99b22c583ea5989a3655a87260a699150bfc01667f99c6a0a9662a3aab6e68ba7b668e42eb1c384f90b7c46614e82c90b6c01615a42ab1f982a90b1c0161ea881a87042c31ed92e90aaccf2212429b17b87e235f884a2be90662d884850a5c0161dc42833e88db9076c7aa1c8a191066c7b6076418f00581a61ab868a0e283729d384ce4b9a8523dd41670aa818210641030058815039c61e02a40cf152a9a501fc14e0398dcd005c18e04083de040819a059818e04086ba13980ce01f80863ca85b60f48015059c1020638166040818e15486b200486ba7ce423f3cc85ea0db40ef259ab3102ac23e06582820ea86d620880aa03b423f0ea8a620a58d5e08f429740d83a908fc23e0a0c3aa12d903508fd4020ea423b37d8da908ddfce876a1e63ff9c1908bc026012421723b8d6907dcd6a82941e70d6837d000c21e00041df01f85862fd853a6a541d3074866e40d41d302d864e3cc40a72e68579011c0460f5406b01a814602941cf3028bfa0ee83ed070c4ee15041070418025067c3724468369041c19e0638106195810208f419f040a8be71481060638bb20dc836a174854d052da7e09841070a08bf6063a3e6040a81aa54836a14e81dd040c1c2052814e041818e14b807601f819e04041c3041818e893818e04181b20e1836a0d3833906cc1b27ae9e621419c6506cc1b2147855506cde521439c55067cbf616140b36e480b23748dc288140b302ca20104ada020a69649046cb3697640bf007872601040bb08581e603140b3372a209024ca422cc81c22288cc625040470a68041009cb4694292a602e80460c1898a009404704680ba02ca8be4a982ee2ec81d201183660da829e36980be262847e0e58f16328898602b8d920f980920b09ac66b5845218e40bf02c80460d983120aa836a04680ba8fe8b4616a8622198862e161853a1d58f0e2fc8eaa2c280be5dd88022078129011c11a02e8ba60d380460dc862e61d40470d68346067880258e834a0d381d204680ba02c8b468fea8be1dd864280780460fd81b208d419f04680ba02ca3fa1d581ce136835a1174187069838a9d3411b04681d289f81a60e2a3229d341270698371046c0ba034c38a069846502ec0d202e838903bc2fe58940d3a2f92a68ad80d202c875625c80ee07d40bf4a980be271a4e204940d302c801a0748472118848a1d5a3fa034811a06083aa1ab84ca5b8a665046e5e22b78af65dd81d2046836a04980b60d3a9b6135411ba2f92a62ec835a08e8f1632840d302c801a118848a2d1a9ca04980ba060819e0f040bb2d18be250040b300680d202c829e0aa804602e8b462f8811a5008181034cb4600680ba02c811aa2f92a6497a2b502ec0b202ea8be)))) (q (q (q (packedGroup 6 0x35801e8fe80261d0a7fa04494969e987be540819295e4113007a3fa00981125eb41938fe802604180421ea950235fa0aa89f800d044c3468fe80262ef83da035801e0ce842e59f839a46da12627994aaa67800d03fc0fe003410f0698131042c3462cd83660da8146064407b0ab8b3a8078421014d4ce530a8ea5234027009810601083da07081a2072824601495321c38dd6553405307280260f681a2014a8a20bf954e0f1822e546405300983da070824601e958635e805252d407b01ea8a206880260f681c207285da04287b604180421c9883e0a3824a52d407b07280260f681c247b81a201e810a0a982b212f87b6323410b00983da07081a207285da66694b615b954d01ec1aa00981a204180420f5807a666810d01ec02604180420f58b1201ea99e042410f52d9f360448fe501ec28e00983da07081a207285da041804201ea6b21ed872652d82be98b410b07280260f68bb247b895e286888e079835a2e591ba04382fe3c6810a0b741cb072806e52d40530149519072c026041804206883da070951a1c989b5009c1a256681ca567802608c94b609c80425538c42a3a89e60f582ae1b4427308c94b650881a108cc06e009c1a24b181a24b0959a06880260108b1e08c81ca56791ee55b88462eb90660f5a4b602480f22b1840688e402708c802654c81a255381d63fb94b5075c33a94a402708c954e0b581ca56781a207594b64a59ec654680267ae41d756681a2075951908cc7b606841cb36d815a566959e47b81a2072804208c958607894b60b0800908cc23252d977666c81aa2f683d508ccd7a27d81a29c383820f5a88600341cb08c81c9091d2c206841cb068959a2c7951a1f8959e06881ca5468d7e09f42331c981a108bc7ae12c85a681341c32ef80d5005c01607040bf00580bd08ac0163f6401f005801d02ec01602e41fb005827107bc01656041eb0058b25077c0162d241d3005a9f5072c01639041bf005858106bc01618c41a30059565066c016686418f0058781056c0163dd4157005882104ec016643412b0059735048c01668a411f00599c103ccf7a03c81220478d6903ccf7a03c9ade04e8a7638f812a0da898e074413b3de80f2ab39add04acb8e0d68535047cf7a0488a9a04780aa5b8828a37341230d9969a0d2a2f5047cf7a3d380aa357850103cc0f27b09dea1a79d6d03cc0f277f869a75740f31a5869275f40eb01d81de06c406b005858214940530688b7e07281a20de93da2dd8fea2ae81e900ce776003402738182f200f400f00382a2b01800e0a8a3fa03a8026675957a04a8069009c01603a800e0a880520098326005803200382a2009a4f603a80521ca80f25ea83d503ccd4601440eb01480ea03c800e0a883da08a80d60c7a4e903cc00e0a883da67440eb00382a28fe83da692403300382a28fe80522cb8be200c9a4aadb99d100cc01600382a28fe805200c99d6009832500cc05200c85eeadb87aa4c9806b00382a28fe80ea5d2403300382a28fe8052adb9579003c05200c800e01a80f2891a23e04781220f588369844123003803203ca23a27d829a279a246006806a04e81221b5973d04ece6e8d983fe40b8b9e25e411f003803203ca23a27d829a279a23e891801a672953a98183fd03cc00e014811e0cb8032014811e1c990f641a801a0aa884a03c971d047d0f641a90e691b90de910800e36d805200c8f0a1f3a7de4c0a28a047806e01481fa06b411f00c8b1e014a3f2091400f003806b0148bbe06699d600c82ee05594425d287aa2548711003c05200c800e67484961c987aa690a6161c4400f01480323d39ec61ea939e2c599ca89190e691b82ee1c9813a1ed800e08c9ea65c7833e0c6875a03640330148bbe066803201a963259c804a3d387aa7b1406b00c80522ef819a008806a04787e6056822e063415b0058f4e00684feae1411f01a80522ef819a5c7927a5d287ce3d384fe0b1406b00580522ef819a0dda52a9ac999a5dd801a01e829e12f829a20684fe07b81be6494033047803201496321ea815a5814033005801a36d80522ef82ce1ea8c96005801a0b380529ed82fa01a8032190857220791165c142fb01487aa1f382fa056991900cc016529806a00c42cf0148bbe06699d65c7a7b60b3a432672411f014811e04b89b61ea98e5048c05233c87e636d99ca85e8c422ad9a4e1a183d5047c05236d82c20148bbe066818204787aa9eb99d658ca7b6672411f005801a1bd805243487e60dd8bbe0668c967aa881e0d09632a3a904e04781210d0c57e8e142c317682c10cec016206432f17098e50c7c5be648431b014995212599850c5c436028427f2128b6e2be42770e281a69b5422f01499d61eb87ce0d0856e18d904a1e88d5e1379eb908ac0160f6822d056c7e24cf8abe1708ab22d8956d055c052a0a99d504ac3423c28fe2649411f59c8e6e59940eb8fe99d60058052009967217b8f0a31399920b99926166806d014c016055811e0a880ea4f38052) (packedGroup 6 0x874a1ea87e82e236e4007014807a001805102dc0527e99406014845a00482da1838e0a00e400711e82d9000c412116847211e8006000401300480dd020c0f20bf4003000a1a1004c0ea0428012020808e11280b5042c0ea042811a291819626692e6447823e19180a9046e32222f80aa2fd81960fe410b03a88a204241134b996760db410b07da66694640eb263861e3de86cd037c0f2036c2fe01440bf253800d014c05206580bd030c4c629840bf02f801e6da8f7e79440bf03a898a014c1b2893865e0144037290800d001c0360018986290800e00fdb6a7ad890a7ab40370018e027ae8df23868db600f8a5200780366da9e520869cd67378c32342842901adcce0309cd500fc0063808e1a06c40376eaa00a0869c91001c036001826e00e80f209a400700d801e00f803a01aa57e7ae8db603c853202f8006843a00a8428d0e8134007089a03a875800682240bf6f49baa70480066ee403f00d801e084806a051849e00f8e260b285fe069406b01a80be842821e72d40bf089821a734406b6f49c0e0889b3d00dc0be00d81be00781a6573405787a9c1e10ea04500dc03a03c84ad000c6f601e8036015803a00081be3de84a1000c07a0f680360159ec63819eba37d8db612b80027ac801e28189f206992ba5fd40030009c1231f9c19000c06a810a03a80f8dba00091127248ff614f83227c8406b7ad801e058910e44490023fd83a60c880da564806a7f040db5738c3214f852a08d81727d0405700d807a36d89e63868e0a37ea1ea707a0467aea1fa31e8c3201584ae0338dba32f910e82790020fc86aa177a175033c0f250e40577ae9c1e36d81be015871e0e84057149853e827813e738403701e84ba186805638682563828a5e00d800e1719439015c61a12e820201e8db600e85c602fa1ea707a0468779fd62438c3a0158c8102fc61a12e803a1718042381802d029d06e0298369028dbaa7069c0e3eb9b4d024dd562429d4d01ece127b140636f59cba0819d35014c25e1a8801d00fc042069803e19b8051010c04209a805201884c601d406309a818a3e740530338a61011e0862849d2d010c17a09a81ee381844a501403f06f854500ec94a0d4800d009c2d2096843e0da401f044803e009805255180429ed83d62eb8b06007951e07588aa527401f00f8026006804200e876e0c5a7b60f58b520148112551801e06a949e9c38d7e54040430148112551801e0108b1e1c980620f58046891a3da2eb90de4398e46910a46e0c092ca550a28a1ed8f060fb406300e803e00980621d68e9e014801e1c98112551801a2c58e6e2cd811a552a30a3368cce00383ba2279eca0fb4063014801e044954600f8026a65951e3a48e2243387b6279a4c20f58e6e0fb81a60e2911d014c03e0098112007807a01480421ea81c602f809254a405301e803e00981129ed81d60f58062014407b006803e009803a044801e1d6807a0c587aa01087268688f4e03180933bc81521c4407b00f802600e807a024800e8c28e4639b83d645d828e8a78045024c07a00787ce006889e28090de310a442410a3c2525950a1ea9e96078804101ecf0a044801e1ea8abe544403f02891c20248e8200e801e00f872a01e816900fc01e028872a0248b1a3a0804200fa996547abde657909a210403f02880920078042afb949e2eea9020f5872a03691c22c68e8200e92ca54081fe9fe8e46552803e13d8f323c183ba9b883563a9918e54fa4b69d08bd200389e610940db028809200787b605d409304480a2551403b044801e00e80264d780de04283d666c803a063802600780421d08112024815a86887b6002409304283d6036801a02440db00e802600780de04283d666c8042adb94c2063874200381360368de232c9c066fd954a2fb9bfa20b8e126f3410b00e80263a08112007ab6e1ca95ba55140df00e8026044801e08a80de52795465308f8a2c6873e07f995e391908a06e40df00e8026028eb6e007406301892d252b4053044949a547a8ea54a403b014801e00ea99604480a2526951e54a94be33c87aa4c540a3044801e1be858e5279546244812e5e1866a199804245da7b60f5405300e833a00e81d60a5801e0378042a658112864a1a61ea8f4e5479546530954a2c785e60ba403b006803a126803a02883d600792ca01440a30b9801a3a783460428391014c01e01087260288e9e044849655194c2891826643d80da41aa6c621285e6552403b028822a06483d6014803a3d381567b741938d9a3360a190d1014c22a044801e29f80521c885e6434875e0108046125884a092949d00ec112031803a52c40a3006819201084fe2d4875e02881aa007811239b83d6014872206841ab0d19776078836a58fa0d5068ce6e0f58112007822a01485e6068949e0aa9545068c15607641930bb8e6e0f58e4604480460649176551419339b83d6125801d044c11204180422ef83da035801e8fe80260c196529a5828e1768e46189411304180422ef83da)) (q (packedGroup 6 0xd805d002c06a000a6661ab400701a800202a8006003800a424950e00583ce0188115005c06a02a800a424800200f400b02a8002002ac46049400b02a800e00083ca002800204181a6067400b02a8c6a003800600083ca01881a6002806a000813212b899e2578065003c00200380ba0038b362cb806a0008f360568e1a043400f01a800e999a4ba2618369003c06a00081a601b8a9a9d3400b01a800202980a204c400700d800602d800a013805692e80aa00cac4601a80b629b80020068f1607481a603b840e04c804a03f847a02f4007001804600081263f080aa00081a6005400701c80aa021803a00380360018c6ab11807601f806a006815a031807202a808600e800e00d800631aac4601d807e0568ed201a81de000804203040770068f123c38f160ee8e7a05280423a68081001c0aa01a8002006809601d8f36424815a001803f8cd8115001cf12021800200683ce102800600f848e010808309e8b0901cc09201c803600e815a02040730208f1600d800e01a801a01c80c70988daa34a40733b780aa01080c6023807202f40c70108ede3b4800e02a806a000aa6a030c10e116a8ce3264083000808218040bb2a5812502dc0568d940af03d80ad01bc0020494023008800201b40670808065017c20206b401f017801d029c26a00740a3105801d027c002059400b0008009026c002034409700081cd024c002189408300081b501fc06a3cb407b000818101dc0020fb406b0008389019c8ee299406323b88bd003ca16003405b24d800d015c8a2003405324c800d013cb32003404b237800d010c8da003403f00084a900ac252007402300f802a00880d6014804900ac02200f804a080802a01090de01380562e9805a3d48002069838a57e9f261808d6a3cd405b00f804a01581ea00a811e6c98ff24648f069b88121015c03e00a82020128042437804e01581223a0813a00080ca0c48199015c0023d486bd010c04a0afa2e2010404f00080c688e89e609d80b9010e30e04e402b00f802201282be01087e61c9a9e2015877a0168f520318b1e8aba86e0138029016c15a6528bbeaf480d5015c022012978699180c603585be3d49949014d78600a8779013c0660c24043000868900fc04e008804a04a8726000972a07a87aa12580420ae803d013c12a5daab6e5ca404367aa5a65d6403f1c980c65509e969158b6627988ea5d681a60e2811100eca3e003402f018802e083821a70e402f6d0820a6d4400707c8003001800201d802e0018002030402f015800705b807e6a5800300080061b3800205b4007193800200180a60ad823e2e38579001c03e000c002053819600e800205385b200b8f321a9800603e403b0bd855100bc002053830d000c19606f803a02a847a11d805295f800e02a800600b8f7a010800100ec03a38281f900ec1fa386804e3cd402f82ca21a13ca1d5001c00600b83da0bf402f016800e001801e2828a0606f89e60318d5e03c899219180aa11e8476000802e181803a24184f282b4007279800605f844a01a89e6001805a00380aa3de8d9501ac9e6001817e11280aa11e8a5a0d840072798006039405b279805a01a805219b80a901ac05a279806a014c082014406b01689e601a8d5e0bf406b0ca80a9016c9e600180aa065844e0fe40570da8b9a2e3854d014c1be11d847a252404f1a98455011cb4e00340436f084f216ea20d00edc2a241a21100bc90e2409c2213c9bbd005c3ae0dc80ae0fd843206740070658006268838a057808645389a1001c00606580134b98369001c08e4538389000c01201480060058a5a00e82560bf805200580060048a5a00e825600081bd005c052001801615880a9005c052001801200b803a095801613182f6140402f014802e01e82fd00bc05200182420958016010841211a84c67ae802e0289c1a36f9c0d00bc0160148006095804243f8d061319eba11a841209080127af802e8719d4e80d8dbe16540430109ec500bdeba09082567ac8a12742401700b801601482fe065800500bddea00180527ae838e13aa09e00b82560bd402f7ae84ea014801200183e2827803a8228e1201182420bf400700b800600fcd1a0fe40077158006a7a402f001802d005c01200f8051001c0120148006005803f3828dfe00e4017004805203680161968039005c9e6014859e0ef800634b8016148901644e9b6a02d9c920268012733805a080824e70d804e735806a242843a0388f9a400809e37640170149b6a001803e0058012014803a01580da0938091015c00e29182fd00fdb6a0048206007805600e803e017ca46003403f004803d015c006013c01601440076da80b600480060149eba00e80567b1803e0179cce80da1ca0bf843a026804e003820228b828208ea1cd017c00e0bf82020938a2e025805e4208fa60339d56748843a44a40cf01790823e9a9f210482d9025c05a70d9cd6724809610e828208e9cdd015c012001803a0148dfa3869eba02d9b6a01580ce) (packedGroup 3 0x2380060028056067400b00e800a00081a60858371001c00e00e808e0028c6a0068006007802a0184007002800e31a803a023801601e8005005c0462ce8061001c01a00081a6003803a8cd80ae0238006149806a005a9c6666ab9a0098332120802e2878022040814236b80b100bc142040a8e200b4017006800e00ea336041808e0028c6a2a682160a480360058032497403b0008185003c002069806a9d38002069800a01b8a9a022819e0028c66026800e01b8a9a085808a0148016016803a00084ae006809e0cd80333b88159005c07601f400f00081a60dc800a085801e))) (packedGroup 1 0x1a800600081a6004400700081a6003803a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s13530 : Store4 := (N (N (N (N (L 75399 121541 211265 34421718636) (L 19662099985422 8670640303869078 26213899294 34404333610) (L 63005352 64869095 10878089968664 63005352) (L 16543263 60983 16520352668716 16543263)) (N (L 9808654857 107089 214359 31981100046) (L 85543 65389273 26222821420 85543) (L 24878343847 8742248285049000 12528165345310 24878343847) (L 25953923248 9024343486091448 8459666921144374 25953923248)) (N (L 27690344070 59089609 218023 27963465776) (L 24876765863 115423 14182435036224 24876765863) (L 16257413657 29138479 14591099689000 16257413657) (L 20746823 67498737 131283 20746823)) (N (L 41758355 61017 221567 131132) (L 8737021485 120549 26862442512 8737021485) (L 17068248617112 34557254321 15417615608876 17068248617112) (L 28104298121 214297 15352406777904 28104298121))) (N (N (L 18106885 11757088458443790 222127 67178504) (L 29846224534 31765077 13770109259806 14317294483504) (L 48064147 16270021161 13214557427736 48064147) (L 25954184863 64874167 17070915889196 25954184863)) (N (L 26883461766 13040393745 211297 23933772836) (L 6587436581 65385113 28505319468 6587436581) (L 14970393 61707947 14589757511710 14970393) (L 36419 9024343214502072 55396388 36419)) (N (L 91795 16522794081480 214393 24742752306) (L 6588487205 24202299093072 17070130262094 6588487205) (L 33470902967 16524813913294 24441805868 33470902967) (L 60658375 67494593 15348108648484 60658375)) (N (L 48049799 60951 26222821392 7329778860313636) (L 15183667759 124651 32241637392 15183667759) (L 91306 125557 14182002491436 91306) (L 8177644761352328 210207 34415140912 8177644761352328))) (N (N (L 39657095 28105873039 214345 6203875186985992) (L 87715 25473561 16518888349726 34405906480) (L 30696997 33481412265 16513104893976 30696997) (L 8740172337 13237654830231608 16517131430958 8740172337)) (N (L 10611335695 15187874321 218465 32792176676) (L 14105727527 47643 26894700590 14105727527) (L 16255315481 121579 17063668112414 16255315481) (L 100933 131308 58548272 100933)) (N (L 55652498 124627 221561 25549634616) (L 14641550885 47270113360 21217950736 14641550885) (L 25952604825 123505 28476202028 25952604825) (L 102985 34559345345 16246159497252 102985)) (N (L 19253271211016 111303 32263430160 7330466055086116) (L 15183667757 8530729332999330 14592978742288 15183667757) (L 8740695599 64349909 17068231524396 8740695599) (L 120523 220447 28374507580 120523))) (N (N (L 70153 8389164252632262 216399 8174887233413128) (L 44124834 59093717 26220194860 44124834) (L 30702117 32407655081 8738251655375896 30702117) (L 21998972465200 33485083321 8738942876680246 21998972465200)) (N (L 41492102 63283919 199021 31720003626) (L 7661177353 38427 33337176110 7661177353) (L 14963225 122479 12529507522600 14963225) (L 30791799493 51303214142 61974124 30791799493)) (N (L 14433815 11970670340647506 211867 51415100) (L 14645748269 34418834640 16515252375568 14645748269) (L 17068248624296 12955629020815408 13218583964716 17068248624296) (L 5911824443228325896 216337 15349185540144 5911824443228325896)) (N (L 14868143221896 126675 14182424550424 34402760740) (L 15183667729 64342725 14596199980048 15183667729) (L 17071663 17075377129684 16519547359276 17071663) (L 121547 214327 16385220598864 121547)))) (N (N (N (L 99975 31730013380 215361 34422242926) (L 19662099983374 111193 12528863702046 12668021796912) (L 63013041 60657319 11565284741144 63013041) (L 16539167 65400563 17070110579756 16539167)) (N (L 22722974343 13040393801 217431 67181582) (L 24606232199 59093657 26886311980 24606232199) (L 8668436978551958 29153899 13215362734110 8668436978551958) (L 17618139967664 9024343486083256 8742241411588150 17618139967664)) (N (L 9575653213215752 63283913 219505 31721576496) (L 23800925833 114383 14596229081166 23800925833) (L 16255308313 32409245391 15415736555560 16255308313) (L 27038279 67498721 131295 27038279)) (N (L 48049811 45591 26212315152 32803711056) (L 6589012497 117443 27669321744 6589012497) (L 49898666 32407659185 16517131430956 49898666) (L 8177645701663940 217369 15972895346736 8177645701663940))) (N (N (L 18619911 11759150178276366 209221 5851894024521736) (L 18979 23374361 14182426123294 15966568216624) (L 16654588003474 15194165801 13764315338776 16654588003474) (L 50163359 127609 16522768597036 50163359)) (N (L 26887663753 15187877393 213345 24739082276) (L 5513169417 47699 30107549740 5513169417) (L 31748663 121453 15414394378270 31748663) (L 101059 67496685 58542116 101059)) (N (L 78483 43603 215971 46692402) (L 8200149547 24202299093072 17072546181216 8200149547) (L 24878338713 32275027150 25786604588 24878338713) (L 52792967 67486401 28362962980 52792967)) (N (L 78361 12041175985327126 27700010000 8174203796737060) (L 15179472401 120515 33317476368 15179472401) (L 17070637 30729813 14594320924716 17070637) (L 8177645701663880 215327 34418286640 8177645701663880))) (N (N (L 43851399 32132931271 216393 8174200038640648) (L 91811 31765065 17068644167710 8177091625394224) (L 16020005 33481411241 17062862805016 16020005) (L 21998972991544 13237654827085880 17070110579758 21998972991544)) (N (L 10615529999 15192072721 220075 67192868) (L 14103629321 63059 27700010030 14103629321) (L 17068585 63298277 8456777481874462 17068585) (L 13578310213 125164 108092 13578310213)) (N (L 77335 108179 199555 32797419576) (L 14645746219 17622443339984 14589757504528 14645746219) (L 33470902953 15195757161 30089960492 33470902953) (L 14114132551 17694254547136 15348109172774 14114132551)) (N (L 19253279339030 126681 33337176080 8174890991509540) (L 8737018385 26511909 16517131430928 8737018385) (L 8740695583 65399525 14183076237356 8740695583) (L 61710027 208165 31730751548 61710027))) (N (N (L 5509489161 7825252091006094 221519 17616917786632) (L 30645766818 56994505 25786603555 30645766818) (L 21181183848498 33481396905 8738938850148376 21181183848498) (L 34544647865 34559355625 8458017653690422 34544647865)) (N (L 27690344070 30253883081 211313 67195946) (L 14103628297 63003 14182432414774 14103628297) (L 31748649 29679183 13216704911400 31748649) (L 60140229 51303210046 61980268 60140229)) (N (L 41759383 64334533 215423 60870716) (L 14645746213 17622443339984 12081168 14645746213) (L 17068248624280 12955628752379952 13768341875756 17068248624280) (L 5912387942937561096 220433 28366108720 5912387942937561096)) (N (L 81439 108183 13422887981086 7330466323521574) (L 32397157033 64342693 15421642156048 32397157033) (L 17071647 126583 17069305270316 17071647) (L 62235333 219447 16795926849616 62235333)))) (N (N (N (L 99987 10892381711 219457 23657996296) (L 10066995192540174 25473621 13424767036446 7331017421516848) (L 32262677160 119401 20413175832 32262677160) (L 50691767 65400551 15421642156076 50691767)) (N (L 27017941639 15187877449 218455 22860026916) (L 15828072088710 65385161 26894700588 15828072088710) (L 94777 62248619 13765120645150 94777) (L 34410429624 8777846451450040 58530830 34410429624)) (N (L 18702447682062 63292113 211321 31990012976) (L 8175441434724488 114335 15420862808142 8175441434724488) (L 25952612009 32409243343 16515252377640 25952612009) (L 5876288089845695494 67498689 15346766466084 5876288089845695494)) (N (L 41758343 60999 26213891088 67233908) (L 8737021481 120551 28476200976 8737021481) (L 97458 34557239985 17066889341996 97458) (L 7614145052117128 218393 16246162642992 7614145052117128))) (N (N (L 37556871 11759150178274318 209223 6203737748031496) (L 84643 25473609 14594742986782 16241447172144) (L 16016933 16267907625 14588952205336 16016933) (L 25819966622 16271069753 17072526508076 25819966622)) (N (L 73231 15192072777 215393 43022372) (L 14103629349 47691 30115938348 14103629349) (L 8739122713 25028547102764 16513910200350 8739122713) (L 102083 67234028 55399466 102083)) (N (L 109203 109267 217465 32795846706) (L 14642600491 47270115416 20412641296 14642600491) (L 33468804777 32275025102 26862443564 33468804777) (L 60661447 34559353569 14527769911332 60661447)) (N (L 7656975881 111315 28496930832 17615046071332) (L 8737020457 120483 24441805840 8737020457) (L 42429610540 31779413 15418957791276 42429610540) (L 8177645701662856 217375 16385214307384 8177645701662856))) (N (N (L 52240007 32132931215 210255 6486037360566280) (L 11817509 23368217 22591330344 17620149510192) (L 30702137 33483510473 7893826718952472 30702137) (L 21998972991536 13237654558650424 16522768597038 21998972991536)) (N (L 10615537167 54894281 221537 23666909226) (L 6587435529 42523 30115938350 6587435529) (L 17068569 123629 8739901728136222 17068569) (L 11406619796866052 67234028 114236 11406619796866052)) (N (L 8139287 109141 213919 67203128) (L 8200149541 30257295568 22560133136 8200149541) (L 33468797593 15195230801 32241638444 33468797593) (L 14112034313 222127 15972892725286 14112034313)) (N (L 9857679021583368 111255 13421544225816 17615851380772) (L 15183667753 61196965 14594320924688 15183667753) (L 17071671 65399509 14595394670636 17071671) (L 107211 212277 67223100 107211))) (N (N (L 9804456457 8389164252630158 212309 23659569166) (L 30645766818 65385173 25812566060 30645766818) (L 5588619561984091158 8742248285587624 11566090047518 5588619561984091158) (L 34544647857 34559355577 8458429970553910 34544647857)) (N (L 54075014 32401366729 215409 24742228016) (L 14105727497 58303690 16517144830006 14105727497) (L 31748633 29679151 13766462822440 31748633) (L 15696547384002 51302161470 62504558 15696547384002)) (N (L 40185479 16796599297220 217471 61921340) (L 14911036967 6381115388755739682 24441804816 14911036967) (L 17067308306584 32409246441 14180660309036 17067308306584) (L 5912387943877872648 211225 29976721456 5912387943877872648)) (N (L 19657937923086 126687 21918930974 8174891259944998) (L 50422440 60132005 16521157978128 50422440) (L 8470158879 62071 14596199980076 8470158879) (L 107205 208189 34415157328 107205)))) (N (N (N (L 26080781446 11759150178276422 220481 27952979976) (L 29838093454 23374409 13426109218846 8386548592046128) (L 91699 16270021193 12527360038936 91699) (L 50691743 65400503 16521157978156 50691743)) (N (L 27022144137 15192072783 221527 23665336356) (L 8104935117636742 56988313 28496930860 8104935117636742) (L 17068599 62772907 14177439078430 17068599) (L 35395 9024343482937528 16385203297294 35395)) (N (L 9575653213215752 32405562057 213369 67199024) (L 61429410 115297 16520374444110 61429410) (L 25952611993 16524813913294 17065010288680 25952611993) (L 54366919 67494625 14523474927652 54366919)) (N (L 48053911 36375 51141648 6203878945082404) (L 8737021457 118467 30089959440 8737021457) (L 97450 64349875 13769684058156 97450) (L 8177095005538440 220441 16383601597488 8177095005538440))) (N (N (L 43848327 11759150042745870 211273 8174062599686152) (L 85667 31769177 15419376713758 16378886649904) (L 30702131 33481412297 15413589071896 30702131) (L 98881 13237654830239832 17074673999916 98881)) (N (L 6316368399 13040390673 217441 31718430756) (L 6587436553 63069 26220194862 6587436553) (L 16257413687 63298283 17063668111390 16257413687) (L 104131 131316 55402544 104131)) (N (L 109209 108227 219513 48265272) (L 8199099941 47270115408 14588952195088 8199099941) (L 33468804761 32139496654 27669322796 33468804761) (L 54365831 34559353537 15972892200996 54365831)) (N (L 19248976243720 114393 28505319440 12116655366180) (L 8737020433 124611 28476202000 8737020433) (L 97855 65399539 16518473613356 97855) (L 106187 218399 34418290744 106187))) (N (N (L 52252295 27836386959 215375 7330462296989704) (L 5263725831013024772 31765017 26216519720 17624176057392) (L 30700069 33483510441 8456776676568088 30700069) (L 21998972989488 34559356661 8457467897872438 21998972989488)) (N (L 27824823943 59089615 197987 44595242) (L 14105727525 63051 32263430190 14105727525) (L 31752761 121573 22560659496 31752761) (L 55939781 51303214190 55409726 55939781)) (N (L 14430743 11969020535546948 210303 49839164) (L 14642600485 34418834648 14591099686928 14642600485) (L 13219017609368 12955629021876304 33317477420 13219017609368) (L 5912387943877872708 211217 14524551819312 5912387943877872708)) (N (L 19253279339016 108231 26212325400 7331015810904100) (L 15179469329 62245541 14595394670608 15179469329) (L 8740691487 64342741 15420031537196 8740691487) (L 62232261 210231 15972903735376 62232261))) (N (N (L 9808650761 8389164117101710 214357 27954552846) (L 59853474 59093705 25787400236 59853474) (L 5588619561984085014 8742248285573288 21218482206 5588619561984085014) (L 34544644785 34559349433 8458842287417398 34544644785)) (N (L 54082703 32405562063 216433 46168112) (L 14107824649 25475669 16518894641206 14107824649) (L 16257413673 15195741743 14178781255720 16257413673) (L 101959 26267245665342 131155 101959)) (N (L 48050839 45639 219519 64022588) (L 90673 118501 25786603536 90673) (L 8738943295639704 34557254353 14592978742316 8738943295639704) (L 31327621831 213273 14527773057072 31327621831)) (N (L 19662099985430 102039 26213898270 17615852953642) (L 32262677160 27577927 17070915889168 32262677160) (L 16543279 31780407 15420836846636 16543279) (L 121553 209815 34418303056 121553)))))
set_option maxRecDepth 524288 in
private def p13530 : Prog := (q (q (q (packedGroup 6 0x1e5854628182620ae8ca9026c0ce2a3851e29c809a28e80b20c0892a28182620afc0e60af87b924ac0ce2a3851e0278a821fbc49615f8a361b68d59026c0ce2a3851e04c8a7224a892e1628c7a28180ae09880e61ee87c222c88961fb885a36f8a360b78a82044809a032800d31ec1321d0c0b638a45a71dc848f37a88890afc8b21f488ae34e82b315d8dd506ec582123853e169413329c80ce2a38a7609781320af8caa31e8a8629c8a7606e8a3a0338a8e0978132281852e0b980b238588b203987d21f08d3a2258562216859904cca720338a8e29d825e24a809e2a081320ac8c561b68c9e0868ca61d08c9129ec57e1b68da906eca720338a8e29d825e29e82be32a81ba31ec78e26a8a762a2820a07c8c7906eca860338a7629e82be2818a720338a8e097852e02b86fe0ba8ca238588b21fb88ae1dc855e166886a06e880f204880d29ec58a29d8e321518a7a16b4e3b28d8862219889e38dc6da1c84e332a180ce26a858a02d811229c8a8e29d825e1bf8e3222c88ae0338a8e14782de1dc855e16688622198a6e20281ce0cb4e332148a3638c4dc722e8833220883129ec0b6162811215185aa29c80ce2a386fe1e38a8a37188ae22c8a7a1448e330278a81371c2de3714a7b29c80ce2a3825e1bf888a1c9860e1208a79377c03a03a4dbf0338a8e1bf8e2a0c380a602d82ca281820e098823936ec79616b4db31498da71838725033cdb2369878a0334a7f0c18ddd164c30a0d043bf146845a16441ff1288579033c0ce13684de36f80d315e83f21d940cf07f8a3a29d82f636e8a7224a892e03380c703180d200340cf29d81fe28e82f638c8a0629f8da61e08a8a36e8a721c380ce36f874a182852226a820a07c8d361198b5e320885a14088960df83be2088a7a00e83b929fcda61e08a8a1618a7e19d85ca2de4e3307f8a3a3698a760bd809e2a0857e28d8daa218886620287822a289aa08281f20cb822a31f41ff1628dd2369878207f8a711d1c70e1d14e2f13380e138ac58a0c38111371cdc61de4dfb200880a22c88661f4886237e80fd07fca8a0338a7629b81fe074824e31e4e2737280aa21a80fe1f8c8121f8422f3278cbe08b8c59033c0ce1e28da51fcc8961fc4e1b0398e032168dcf22587c136ecdce37588ae22f88b221988521f78e021588d39033ca760338a3a3698db20bd824a3868a0602a8522388832e1e08db9388c80220288b221987d221880fe387c5621664dcf15d855e34e8dce3804e1b0bd824a0a78a721c080b238783260278a8215f8a3636a88520878e1322c87ee08e4da736f8cca24a8cc208c813231940cf38480ce1e18a85362cd8a22b40cf384858a29d8da6386811203382ad386c24a0b7831629b8a72387832e0748e19369ca76384858a09280b60a7811229c82de26a8da6387c80220288b221988ae2188de21578e01386c7822a24e171ee80e5384ca7629b89aa07e81ce32341bb0b783160cb8a7229b870202b877a06e823d373cdce1f44dff37f80fd383c36e12e4e0328d859a2a085223804e0b12684b9381c8662184e030278a0537fcd4e0394dfb131859937dc05e29b4df3074832d377c67a1dd4dcf22c88510c4c58a0c48dcd36fc6ea2a08dbe1b48d963774da70cb878207c8a891efc26a1ef483b145849636947bf125851602a80e61ee87be22c88aa1f4883a03f856212c4def152862a1d34daf160854236b4deb22c88ad379c66a1d84de31c082ea1dc4ddf36a8a85376c85228d4dd71c083021dc4dd30c58dcf033811136ecdba2a24dcb1488599371c67a29b4dc3025800d36fc57e36c4dbb0748a6d36dc58216b4db32a18d971608d95356cd5a12c4daf1e885ad20fc89620f4dab125850a12c8d5a28d4da712c80e620e88aa1ef4da335480fd365c5423654d9f1b786e61784d9b21987dd365c78616b4d9321888662274d8f1f48d8b22c880135ec58235e412f004812d181c28214b80e900bc11e181802d229c89e01cc8661f2402301c8022140421704986ce08541830fc8579053c182053460318085e121cc396003486f14d850100bc02e05347431b38d31139c74213987511f3c0ea1eac7aa1f345bb16e8872229886d361c5f6046c11a04d4d83034824535fc64a063413f046813d000c0020e580a215383d517ec11a04c413b04685fa04e464f193818d35ec53216a4d7722c87d135cc4d61f588962104d6f2a386162bd4d6b1be8726359c32e226c8922258805190c89a18fc88220945bf19085be18f4c1f07581c62b7479b0588152307443716085421e685ad0f6c58211b83de10d43cf0f684e20f34d6304685fa04f4d5f15380f1356c856355c8aa20e4d5313487711a6c5860e383de11a84351a5c3de10145cb1a685ca1a54d4f1f488b21ee4d4b0a7855203c4d471dc87de21988bd350c18e194857934fc66219b85e12ccc2e634e4a37142857e1664a3328c826a0948b3128cca360938a3134ec0b203f4d37119852216845db17685c204f4d330248215) (packedGroup 6 0x33bc53e052483f09e80dd139cca22b8429b2848516373883e0a684e612c47cb02a80621f24cd320c87d9324c4821b48c91328c5222194c9309e80e613487210f4c36218283d1213c40e18fc56e1db44d735d8dea0acc2b220443db1be8a1226f803a14b860e11880aa1258dbe213805a0188ad20f6837e135863e0ee469b01680621a6484f213810530dc8321054bb31be876d229cbae2298bb10ecc53a1ba8e0a038836213383b130bc52230ac60e307ce2e0ee4bc31be8771205c57e19a8a1214889be1148ad20f78406166885635588152ecc26238c4baf02b826203a492f15b841122cc05a02381d62a548af26f8a96081836a30b48ab35380f9225cd562158599219c57e21948931068dc61dd40c3030800d220c0a602a810e291487b0f78395219c5962158d561f34863284852215f85963808299213cd9a22f8d8e1de41470518d81212cd92168484721685a11f3c6da12c429b0108a12092829a1f3484319e82fe1de481b1ba8e09205c36212b47ff1c387491fac38e0f1402f2f0802d1f0c122350479b15f8da9076c1da324412f179812d057c15e1e6436b0738c1d0d3c34e0da44b312584b113fc86613f47b322087b116ac89616a4753225889116fc8aa1fa438b1ff838916dc7fe20544d721184d516cc84e13545ab21084d513fc84a135438b2068389120c536328443f02d811110ec55238e44331608db90dec3560de43cf16085b1052c58216a411f04781490f0c58216d418f048818d0e5c58610c439316184390abc58610f42870498d3106ec0be352410f162810d05fc53e120414f154860a05f816605d817a0f383d604e84fe0e5839233b8ce23348d4a05340430108a12026828626f803606e80561e38c110a1cd962b8809a2b78612284828626f820a00d81ee0ab805616f8c310abc52e160853e04d8892225887a16a844233d86b104dc6fa1c940430108136284809a09c8a1202689be00d8ada0f087c230d8056152862a1d387521c38ab202b82ae1ba8ad51f0cada1e083c3284809a26f80361488ade0828d3607b84662168bb235f8d0a30a8bae225854a0f087c203a80a602b85021c38ab1044c58a04447cf24b80e5010cada01081351f2c0fa186c57210442af148861a28d4043284809a0ab8ace010824a14880de1f0889621685a21bbc45e26f461b1f388690edc5221b486ea2b58373125857e12c42af152824a28482ae0dc8ad61ba8ca10dcc52228d885a22587c203980aa0b0cc7a29141370b08ada04d84de13a8372284809a2b38ae2186828614886fa1c98e46222889202a88b22258a4622b885a166855e1dc82de044437314d86ee2b541372848ada0ed809a2b8828624e86ee2b5837204d87ca2b786121488e4a218885a219889622787c238f4e4b34d89bd1f2c6fa14887ca168844219a836e10183de2b4845226f47cb0a188622168866225889e1f08726037817631546ef2b886fa2b6809a284828629b437312686ee0dc43b70268a122b88ada2b3861a1f283b62b547cb2b38ae2284809a1f28a35120c58212085a933dc58219d8ad211d85a924bc0ae2ac482707b86b1139c6d213947cb218885a219889622787c233d44bb24b87290edc49a010852e0a18e4a13484ca03a87c61f28882219882622783b61ca83621b484b9393c88213288260ee4cf714b8286010861a33d4e4b14b8286186872622788661f280dd391c52e0a180421868e4303a88a61c94e3f1c984d20394e0f02a80fd208c8962084cf738380e916bc5821e385ad169c5a61c94bbf22c88ae1dc402f2ef8cf600b850138ec70e0a7874d19fc67e2a54e331bf872512bc49612b4e17162854616b4e0f134872537dc6121868af1375c3820ee4dd300c89be07b808d36fc3062a5469b1a68ad1363c67a2a5464f048864d34ec0aa03948130c08d391edc8121ed482b22c882935fc09a0158c2a00d803e2854d5b1be8d5903bc12235f40df03b84c603741bb1e381b9356c67a21dc6b21de8dea21d4d470398dce2014ca31268e0d21fc88221f43730dc84b9072c1ca0bc832d324c1ea0728aa92a3c8020cb4a8b1e08de52a1c66a1d94a830828d2128ec52e28e47df24b87211f4c30601787d204188b21f78852219859a22f855e1dc4a770f7857929bc51e38e47d31f488ae03f89ab15d8771026c9aa281809928ec0e62298721281c58236e8796136892b0608761033cd4603f409b26a809a0c48a3a2a180ce2a3851e24a8a0602a827a328492b24a8a8526acd5a26a85322a084da3248a3a29b8a0602a8a760338a8e0a0852e16080e61ee88b21f48a8a15882f603f4a8b20e86d20344a6f356854626acd5a16085aa16b8c9229d878e26a8a6e2a24d5b2a18c9228e892a28180aa29d80ce2a382821478ca303987ba1f088b222587d2216859a15880fa37d89a9324c09a31ec58a3744a7303f8d8e0cb4a6f08281f226a8a3a29b805e19e8c3a322842a01f492f355888d04cc26e38d409b04c80ce2a38a720268a861608dba)) (q (packedGroup 6 0x206c6821dd468b14e88190e6c68a0e683950ddc3de11c86660dd8405220c51a168417b1be888105dc87e2174167059816e058817a305416705981760568c21059c166306466f19b876124dc09a37d8d6e2c748bb1ed88690aec2a20ae41670598ccd17bc5ee04648b314c8db522bc416225c55a165406f01b800d1a4c5ce17586911ccc0b21bf851e0c0873204ec13a166484b147845a2128da51bbc4821b486ed039c52e039450f14b850d103c56e10346ef1bf86ed220c722123876d174c5d21bc48671e48de506ece1a16640cb15f81b9030c0ca03048631a08c410e1c3861c9484f17d813d211c60e356462b18a80e520fc0aa37f483b1de848e1c947df15785991d1c19e06a8cfd088c7de088821e1d1482f17b813d205c0ae03947df32f87de32642a30a882a6192c64a02480a1192c2ca0cd8649204ccae0cd8cc11ffc72236485951b3c6ce0a147e703b82d11f7c21a318474708c8c51088c222325447f11f83cd088c222316464b02880921d182d206385d219286f21d64747170818e0b44733158855e03346ef02b8a391b9c46616746d70b980b23888325013c04e0a580be35746270a4870e189403700d80dd1a6c66a101462b373885a28d43c7152862a0f146970a4874519fc67a1de465b075867a1ac4653075808d191c3062a846430c18a0918cc3062a4434709e8a6d07dc28a07d8345189c79e37b44ff0c184fd16ec57e16545b7075805e023450f00e860e22942fb0be84ff017810512ec57a0b384af194818d111c0aa09480e620e87ba1588d7620443671fd87f236688b60ac41731be8721029c06205c8415010c5b61f94003010809e2b584960108002151817e0528ace110848a11b850e2b78ad20e08d962b8860e1be8676029882e22d884d029c75220885aa1c983ba029824a0d9438713f889d0dec06230f436b0958721000c04202780010d9c03203c402f0e38395000c02e0008ace2b68ad615f850a0d98ae20da84b235588561bb85950dac6da2b543672b38ad615f850a0d986d21b984b2355885616584462b4866a0de814d0d9c7821d741bb22584b1053c4721a5402f0008ace2b68ad62b7845a0538ada0008ace2b589be1428ade15f83be2158d5612b84b20d9885e21f886a1ed885a2088042154845a24f89361b5802e29180b6043805a2a5836a06e809a0aa80f200c808506ec61600f83ba1ad86b20e1864616e865900bc0421428ade15f83be217887e21a87b621688222148dea35d845a24e894200b809a0ac8ab206e804637043d718985e100bc03e18581ee0ee808e1ac837e0e0805a19c8ad20f782ad000c02e2b6804224e8942000804a37043d302d810d000c94224e80420f4863212180010f4cad615f850a0268ad6010893a2508486000860a18a8ae21b6827612e84b1000c002370402f2b78ada2b589be119802e053c1362b8402f00b8ad904ec4d6214402f010813a29180b6043802e006804224e8942370402f010813a29180b6043805a2b789be119854e35782aa02685fa07b802e11a8ad219f857e14285962148856217882a355887e10684ae1ac837e0f4402f2b789be0108d5e0aa809a07b820a06e854e24e88ae338814e0558d261cc802d04ecade26f846615f850a165885221a8d7620a87b604e436302e8dc104ecade26f8466010869a19083d62b4846a0d881390f5c6761068416133817315c80f904ec9be2b78042153813a0f58636026820a07b8d2904ec8ae26f8ade010854e19083ca0f586361cf809a082813a07b8d0a05c8ce1190c37e0e38ad219d84190d8c04e374809904dc50a21940d30d886d2382404304d80d201082c31e3829b12283cd010cada26f829a01085362b3845e284803a1908ae204d85a22168dce20f40430a68ada04d80d20b089be010844211784522b38ad218c836e1fa42c328486422b8827a2b68136168885a37380e602b80aa0b08ab1190c29a04d80d218bc7820f6c6ea1d7429b2b68ad604d80d20a68442205429b15f813616588562168d5612c829a1b68ae10a6c13603480421e0862e0a64137284852214b8ada3658ae1034cade03483da35e8a123658ae209e8135139c83222e877904dcd962b888b226f8a1205f846e2b38ad200e860e0e0813619083b90f6cad62b780d22848d962b8817e2b3860e26f803a2298ab20f682c10edc7de12c40d32b788b226f8a122b680d20ed8ae2168885a2088dce1398ace00e8c29139cada28480d22b783b62b888b2168885a1d48dce32443b726f8a1222c86ea1208ace00e88462088dce0ec40d32b584e628489be034854a2b3803a2b68ade22c857e165886a1ed885a3738881034cada26f8a122b788b215f85962168dce208885635580d22b3803a30b8ae20ed88620388c1e02b860a1ff8ab1034cade2b688b215f85962158d5603484e72848ade22c84e62b640d328488b201083b618d88621d284f213e80d130dcc3622e48b311089be11984622b68cee2b3488303888b22204cf701b810d) (q (packedGroup 6 0x28f411f04788ae000411f09586fe0b18a3e162811e28280ae0d18aa212687c20b382d20b7820e08e81ba1fc855e22d8bc1047c51e0478b26223411f0da811d22bc0ca28f84f7162830e38a84f612e40cb0328a0a09e86fa17d8a3a0b781871b482ce03b8765032c0ca22b8a0a06188562c9cd5602787ce2a848af30b8001061ca36047c09e2a8401f03c8342007818604740cb0278aa21b6809e2a8839e2a98512032459f0bd8dea35d8c51131c10604084c62ca40a720a8d7602944bf1f688ae20c84be10640fb16785a215680f921ec45218688522ea43af0eb87d90aec2ba0ad4373142837106ec52206e44471458445104c51a1178062104469714e86951ddc36e1a244ff0c184fd1a5c78a1ba869517cc2f628d86821dd43e328484f213e870a1c1857a2b68d3e0f88c4111cc0620178b25053c3de284866a11c887a053876617c8b4d310cd9e1d94b630998d0513fcd762d884fd2eac0621148c42168856215684be0408cd22ea40fb13180f92d8c05e2d84c9b158859d03ec06203e8415325c50a08a80c90cac32a21a44130e08411324c4521864c53040810615d8d51220c45e2204c43114859e18688511ddc85203fcd7637a87761de857603f47df0bd88022028e2237a8e061f78d5113fcdea35d830635484fd30fc70a1d34bfb214859d17ac5ea04f4bd7213882e1d94b771b48799276c7ba3738d7621689d92dace0636689db372856238340cf14880aa0c0870204e8ace15880cd21ec68621e461b20a8d76018810604084ce186487b16183de11c89da21e4b3307389e51f3c51e1f347b31b487b11b5c51e1b544db1368b6917dcace02a851e1be85f62cc4b6b13787c12acc51e2dd42e709782e60cb4a7711389f1225c46616846af18386ad1bcc6560fc83fe2ac8bfa15e45df17185de1bc46ef09e86ed0dac6da0da47cf15f87cd1fbc51e1fb8b3d199c3de27682ad197c4661148b390e6c49a07fc58629d414f16183de11c839a053866619781fd1f4c7d22c843eb0fa8579029c06202984ce106446b0f7846a00b44131f68d7620c885222584112d3c5860e681ff07f85e12cac56216548af1f68d7620c885222b49b31b48a39068c1a231b475b1be875a194483f1b687bd1f5c45a16846d722286d6227460720f8d3a1588b69169c6fa16943ab0a080aa14986fa1d682f6033888a1ee8e0e159872618183aa1f548371e98ca91acc88a1578bd505dc1761ac47f7147880220286d737a8e0626c42c709b851e0b986d62ca821e1fd412704981220b142ef0bb8df103ec8361f880f90e1c52e09886fe0e149b31f78bc10cac80e0ca41db0768b4e07a89b130cc06201f8c4530bc51e0bd86fa02a875a2b38b332148e1e03349db13b8579138c46e13888791fdc6fe02c823a1fd8e0636689d92cacb2a222889e35d8e06276ce1e2cc47ff14787fd09fc1f227640d318385261d480d21328db1079c27e079832d30ac78e24e43230838321309c6d221c43c314f84760f0487335987211ecc26e1c8472b0d688710ccc1e20b583310eac3aa16a408f1eb808d194c88a36c43af01787b219440d31d488221ca80d20eb47c7201832d056c15a39387c5308c19233c4b2b1bf825e1c841c307081d20788aa5070cb2a0708b15307c88a0838e11306c26e2d545f735d8dea17d4c1714b8d450edc5120ed40570158c112efc30a2ef80a1300c3660c082392fac3562b684de3824bc71838bc52f7c2d20b280ee0cd87612f5cdea2f04bc70758d59123c48e36c4bbf02482c92ebc42215e4a3b02a8a392eac0621044ba735d81090afc3020af486f3408cfe06a8cd90e3c5860e3886d07dc79207d4b9f1e4875d2e4c0c20444b8b25e897e003436b1bf83692ddc27a34e4b6b3808dc92d8c5760404b5707486fa19e82f22504b4f07681de02641eb07a81e20264a7302a8a721d6cd7637a87592b5c2d607783310afc0ae0af4a731ee8ad5242c6fa0bd832e29c880215d8bbd1d6c2f617dcbc215d8e0d056c52e056411b17b811a17d8759241c51238d45d3241890a00345c317085d1229c53e11d8149138c4e2052484314b88a50e2c70221042fb02c82f90d4c52e2eb412f0d48389045c11604b439f15184310e4c3920e7800d21bc49a21b4ae31628579194c03a194416b14c8e09059c5862b6415f19d868225b415705981560578cd605a8c2503fc4d203f469b11c86992b7c4421a6c3560d786992b6c35e1278579055c16630c8ce60558cf90f1c3560d683c51c3c552127835a1c380be1404ad70a080e50d1c6fa0d147eb11e87e90f5c6220f54ad32b48a9e01789c52b4c06a01889b52b3c55e15d8e252accbfe0ff8c012a5c06a1a08b4d291cb6a2dd81b62d54a1304981220b449bf2d88b6a06a8b55250c32e362877924fcb562dd81ae2d843230c682c905bc3222fa41630188b49056c0aa390415305681522e2816e2ea415305881522e7415b2e48bc60568ba50c8cbde0c88bd51aec5861ae85c916ec50a16e493b1518db5) (packedGroup 6 0x19c85322798c922ce446b099832d10fc5ee2cb82f60c68b4214889da17b8b2e0fec26a34e431b17b8b2e10f8a2e05a8a660c6878629c8b450c6c16a29985ee2cb82f610f8a2e17b8b2e36588b22d1883e2cf416b3658b4610f8a2e16085ee25e897e1be8b920b78b2205a8bc2153855e1a0846a2ce8b3e1268d7a2eb80c20c6416b3658b461be85ee2cb843e28b826a22d875215a83461b48b3e05a83fa35e443f3658b461868a6610f82de17b8b2e09b809e2c880962cf8b8a0d184c211d888a1578b3a37a8819186c5ee2cb8d962d1826e07884420bd89e611b8b3a18688022b58ac5187c0aa0a08909184c2f22c8460b37387c517bc9e61828a6617b8a2e02a86122d08dae2d1852e05f8b3600e80e21ee84fe2c8461317b8a2e148860a29980aa184878a2d186fa1f446132e18549182c30e25e897e2e445ef0e78b4217882162d143630d880f1178c09e1fb442b10a85c9153c6fa1de45430bc86821be88390bbcc6a31f819e313420b19e820a0bb45331618665130c26e1be86da0ed447702e8cf511ac6da09e83b5109c61220943ff2d582c1036cb3203643471be89050b1c67a1a08b010b0caa601cc2c6282817e2a6852a0b08aaa01c8db60f389b6150844211b803a2ab8a9e1838382375881e35d882a1f28a3e11d800208181f232340730b08aaa01c8aae15087a2052834600040730b08aaa0b18a0a1e580710b1c39e000831e26d8c2a2aa820607c82c500bc68600b43cb1a0806630d876d0ccc28e16442370c2878a0d242171e287621d786de0a187e5082c0fe20041d30748845078c546052412b15c8851047c8021f78dfa37a84c226a411b0c5843d012c9ca08d89fa01289ea078811a27f86fa04a899e14b8282082811e1e989e21d782ea309420b01289ea14c811a27f804a27a812a267828214b89ca08d89fa0788d6a183817e27b412b04689fe1be89ca08d89fa01289ea078820a04a854605f814a27b844211b860e27c867621d420b0b782f6153412b012823604687a627289fa27a89fe27d875e1b4851e1be81e209b8871046c04a27a811a267812a278825a0ba89ca08d89fa078832e2008dea0e289dd04ac11a365811f267823627e804a27a89f604789a60bd8ace2da88be29f89dd047c04a27a899e27d852208d89fa27283160b3864e09a83322028e061f585a227b844e11a89f1046c236012820608d804a04689fa27a89ca07882d604a811e36585523418d222ed8bba093872e1cd87562788d1634680be1a986aa1408d1e34484260138491047c9ca27a82d627e81e2047412b1ce82aa2a0411b272823627e804a27a81e204682aa26b820a0b5812a33785ee1d9411b0468765047c9ae0828b61046cd9615489ca08d89fa01289ea07888de23686560468d3e12887061d2860a36589f608d89fa0fc83fe19b81fe29d411b27d85521c2874a182861e27b851a11686b62218e061f5404b08d89fa046839e27d88de236841e2f589a60258dc2178878a27f83ca1d986d2085804a27b811e0c189dd012c0ba0128d5d085c28e0858bdd047c51e1be860e04786b21c743cb23788da1d584020fc83fe0f289ee183845a19b8b9a2fd82322f8466f07f857a27c8bee1ae86762fc45e3046809608d89fa0e789f623788da1d884021bc83fe11683ca27b411b267811a0b788de236841e0b289a60c089e216fc212028411b23788da04689fe10789a617d8a0627d454b2e08929046c78a36b89f616f89ee152878a27288de236875e1d883e219b86de19885e2187874e0a989ae046812a31945bf08d89fa11686f21d8423719a87661b482c22a2886627f89ea27d851e1be89ca09b82d61c8888e16f823608382ca0b786d5153c43e26945330bc89dd0c6c10e0c6450f096881513ac52a37743cb153872a003804a0f2405700e8055006c01a01e447f1e3847d133c2f613f81ce2a3427f1c08c0108ec67615c408b22e8089047c51e18383be364871d044cc5a0648c6d036c27e2c840d314a84ce03683b901cc0720348aa101cc11e00082821be81122a68db208e889e2a4807202b80e5044c0021a888a6044423b0a0875a08e411f00082821be8a6e2a940d3034811e2a944771e582d336d84ea38a40d335e88b21a8879600080d22a68476044c9b608182d1034c8b21e5800235e844214c849a16086fa149860e1438a0a09b80d222d811228f82f626d842307c8d69044c0b6044810e15e877a10886762a7450f0a0875a28f8c7a2a4850e26d463f1628ad916ac51e168457320a8dea042456b14b82821c8427709c827628945670c7826e28c423f1c0823d134c2f219f441f0c38b91042c41a10584ca18f4107041877222d88be16a8d9a15a8109041c5761598d7204240fb1a082f20738941029c452029885232680f9040c10604084ce134857215d841e371877d12fc45232484be131c85213142c715185ae052846e0b18aa90d1c9b6081846e0b4c1f20b1ca9e172867632241130b78111047c11e2a480ca08ecc7a)))) (q (q (packedGroup 6 0x28891626c8e0902bc5822b6407f1e2807e25d829216d407f01f8dae262407f01f80ae23c898615f850a04e874224541032b7898e11988d502bc98614280ae094862903ac1a2069408f144836901fc3561a2407337a84d1015c05601f808e3658796000878e04280ea151814a040879600082ea151814a11080b604287021e3810e01680722c7846e2c1838219d831901cc796000824e02d810e016809e151814a110810a1e380722c3834611b888a2c0882a37a838224b8de101cc072042410311080b61c089d6274810e0978db211b805a222823a27140eb0428796000878e365858e04080ea27589d20ba848e19c867613889c503ac2ea10d80e9040c10a2668a2628880731188071023c05601f808e0b48001023ce16365808e26689d602b810a22c83ce01284960a689d2183846e27183820e1408f0a6808d03ac0ae03a408f16382c2073831e10c407f023810200089ba3658aca042807e1e38ac61188a9101fc93a01f410302387960e78d962b288b2283827a0ae8ca903ac03a14a825a18280e901fc8b20784057023805615185ae0e78002365810a01f89d626889ba1be89d2097853d01fc546052844216b839e000807e29080da040846e2ae407f15185ae0e7800204283a2365807e2978a5a131852609782ea108407f151814a11085ae0e78002365810a0bd807e2c7810211b8b0501fc0b214986fe01f846e2c08382018810501fc6fe09781f236c889a0b94057365808e07480562898a02283853201f87961e3800205f8a2101fc5821524057074810a0e88d9614a803a0158a5e29080ae0d488421bf87aa131878e11f8b7e1408a4d015c1d20428d960a583ce110807e0158aca2c780720eb82f901fc47e01f8ad23114057074829604283a201583ce11088b2042803a365858e05680020a88caa09882c210f85ed0a5cd9604287961e3815a00041d3365810a27589a226689ba14982620a583ce1e5878e00089d20ea82f618381d10a5cd9627582621bf810a122853e274415b0a580da0568ac90a5c0aa135825a0d941e30ae856632a41d70e0844a19d840e2ec41d315d85a5023c08e07481d61e3893a0a541d7074858e0b082960e781e2365820611089d62c781d619e83c20468a5d0f0c05e10a42973658a25074c58e0b081d200087960e78312280810a0f38306110829a2888bc626641d316382c20f0878e0748c1a28841d30c7820616382c2078844204281d20e88526274826e073846e1c582c61728b0234385420a589350f0c93a16382c20c7899a073829a288820619e8d2e17284620f08a15118c462074408f1538c7a16382c20428d9616889d6073808e11084620f3878e2c745a30a08c7a16382c216885e21848a72268461313381ce296878e32345e30a086fa0c7858e0b081be081861e11f89a203e8a4d023ca5e275805e13f803a023454f000879603588b22ef448f1be8282123854d074c2f207445a30a08b5514fc4d619441170458dd90d9c7ba13a423f02c836608f450f14885a221684e7373850d0ffc456040417f07c825e242410b05f8109040c2f6040410b0ff810a0e78001042c3fe151810a16b8af1042c3fe07884423658af60428a4a02d809e0438aea11b805a2b9826e0d1867615c8889042c3fe07884420bd89c211b8ae6040c676042806204044330818c8d0ffc432000817e28583fe2bd84e605f858e10c8002270843707382c10ffc17e0ff84362bc44e70a0861e2928c7a2ad82ea139832d0ffc17e2858432000858e36583fe2bd44d313482c10ffc2820ff4433178853e10c45e3270894625285e21078a49178c0f61e583ce11b8c322b941d727581d62c744c72968a5e1838a49104c0621048c9213145b70c28349129c4a612680a114cca0e02c8a01140c38216c442b30e8c8a10a8c81069cc4a31781a631642ef16087a5068c2ee06d81a10bbcc720678cb9066c19a044c5020bb819604441932d781922d445030668c6a31281aa31b419b20b85020668c720658cb9066c1b20668c6d140cc6a32181a631f415b02a852e0a0860e118803a05684e9139c0ae30541170bd80fd042c7e223087da20c806219d8109010c04204540c3030850110fc4fe1eb85b50b5c5520b5441b1a088910c6c4e6106412b1a0812a16e42d70aa80f10adc1ce09782d50a1c10e001807905ac6e20a182c9038c6821df40d303780e21c680d1036c0da10f8a65036c0da05a8b41036c2b62d183e203642b716385ee1c587a60ad851e17b8b2e03686f616a885a1d487b21d742b70ad865e27942b703684f207f40db17b8b2e0368b4614c8a2e0a0831a0ad883514cc31a2d080da1788b450b5c7f60cb40db17b8b2e14c80da0b5453317b82050b5c2d6154843e29980b6043858a25e897e2d7850200a8dc10b5ca2e14c8b3e17b8b2e09a831a2d08a3621a880e18485ee2cb83260b58ac514cc49a1a286ea10f8a6616283ef15e83ee1d9443f0c68b4217b8b2e0bd843e28b809e2cf8a36214859e03f805a) (q (packedGroup 6 0xf88a8a17282c603082062f340330358032000807201d80e62c64033035806213d8a5602a80fa2b0830209484d6014816a05b87ba050821e13a82be03780361118aee1418032026801e0a98636054818901cc0d600080762958c7a2b082ea1c0812a2a28b1607c832e01c8801018c0d62c680620008076039c0f229540632c6827a035895a129804229580aa039886607f87ba2c58afe018819503ccc7a2b089ce256804200080f20b04077287807629c8b1901dc0f6040807503dc31e03d8a1e2b0825a0c88051040ca1e0bd826a05e87be37386d2201875e0cb8782070407701d801d03ecbbe01dca1e01d8696000407709a862e2c581060b0406b1e283d9012c4520bc8102157855a05284ca0f2401f00780562c2401f0078a5231e8abe01a80020938952253870201d8a1a0128aa203e8afa11d8dc101dc01e2948c7a2af806a000850e01284661148b0e01d8af901ac01e13d8a51007c01e00081d60698b11007c01e2af81d62c480be0c08bd609380520c9820e0868222319873a315401f0758b12007806a28681cb0bd80bb276815901ac1a6000401f0758b12007806a000401f0758b1202f82f602e87822c3801e02681ea11a401f2c38aa203f8852007804e2ba40bb02f81d62c4829e1548952253875e1d886de07280ba34f41cb02682660728aa1075c04a1cc8abe19185f61fd8a1a0758002079809a0138aea220885213f8aa1075c04a191887a2be87322af830a2db81fd074c30e28f81cf02b8aad071c1c606a81b632141c731381b231741bb2dd814d069c06a08540470118dc102ec62230f404701180b9068c0aa22a8011021c05a021417f364889505dc1ee05d40e300f817d019c452019868216e885220a8dea105856e03841030198101055c73e05541770ef845a1858175040c4521a08101038c7020bf80e102fc2f620080be35d8dea158855e36841971158239008c022030c58a030412b09a812905ec5160fe416f2048c9d031c0c60e3416b0c0823d001c0060e4402f11e802d034c52603441670bc82b5058c472298806629a415b09a801104ac24e28a40f3073852e0a082e20cb84e620140bb02e80f100dc27200d407b01e86e5049c0ee05640ff0c1867a03f407b07c8329010c41e0c3812500ac02a04a8079002c042002415f20b884e1da415b21b815a3088d21056c7460658ce9001c35a0d783960014153358884e382408b119808a34d414f08b814e08c822a315414f3298226318414b019841904fc49a15e412b16184ee10b8579047c71218041070bd8209032c16600140bf0bd811d02bc0ca0b0400b179800900bc3e600b40a707381c6000408309e81b901fc52a0ec40771a6814d014c0b209f401f14687d5004c52234e400b004834d001c052020800a03d801e001807621981a6234405302b808201f808200280f6014871600780062b6807619a81621d985de30b809e231407f1718ada379807e19a895a04f893d020c5d6173868e0078ada0578b79002c63e007805202b891e020800a24386fa027817a09b891a15f86da1ff400b00280820148b9e1c5809e177408302b801e014800a247817a23a891e379879224386fa16a885a1d4856a1b48bea3288919002c00a007892217585ce1a3867602f400b00780ae014800a248891e113809e24685ba21687522148dea20a851e075815a244814a23d400b00780ae247892211380521c585ce17188ea1a487a619d8ada002830a0b2827a3288bda246833e090828a2fa863a23d8d86054400b2b688ea1c5800a00185d20988bda0cd864a05a8be9014c0a6365805218f891e00785d617380062b6896a020869e2a5410315c8bf902fcc062b6406b0a48235014c0a601488ce0d5868a012863e232801e01a80be2348866041812902fc63e232801e0d5868a17c8049014c0a6014800602f8076007816e2d2870e007810205b800601d85ce175869e218410305b890225784520c084be1048676258810225b416f018816d014c052007835e12780062b88ada01d816223a4053029835e1278ae20018076007845216385d617381d201481de1a384920de81a1077c452069891223f803a3038c121e786ca24381de30241d317585ce040868e001807600781a2069c1622b641a324886762de8ad905fc61637540a702b80a618f8925029c01e26588e6029868225c417b11488c905bc066240415b113809e24685ba217887e2328676109414b027891a0028006013836a174410f1a08179042c1f20cb4107114844e238407f1b286c201f410312183c501fc3560d78405007c0ae01f88f20078982262852218f89160bd826a181407f01f80ae26240bf02d828501fc07e264809e29e898501fc07e18f891501fc09e261810216e885235d8dea00789820ac811625d870e01f898e19e896501fc29e1e0843a05b86c62ff401f04188f21d089160e7898a01f89921cc89760a380be0c285ce2b684de13e801e091410701f89921be835600280d609e8ada18f84de) (packedGroup 6 0x2d9400f006800e00080ee00a8015008c762001c0ee00680ee20b8005006c00e0668001003c33a0cf878a0b3801a04884ae06380ee00882ca1d98212170800e04f84fa051402f29187c22dc8b5206d8b6500ac5da06340270098b8e2e881b22e5402700981aa06d8bc9009cbe606b8bb5002c2aa00240230b382ca03b86ce1d9401f0648b59006c34a0d0879208040170718cba31681ae31f401303283d5003c0ca003400b1548749001c0023308c660678c75000c002002800601a801d000c02600c80020bd80ba00080161b4801226680260bd803202f8006007800a14e815218b814e288824a0424017001801e004899a00c800a1ba868a3328782288846633183f61d94013001809e007400b001801e027800a289801209c809a0928016000802600c80ce2b289d6006849a0c2859207d81be2c7808a07f8161004c0160008026001801e027800a28989d600c8012373885a2198d362c74017001801e027800a28980260728031002c006007809e0098032002800230b826e26684ce02b400b0028032009851e001801e027801609e8226266802e1e48a22225885213f80ad005c31e001801e027802600c80221b48232005802a1e4802f0578c65005c6fa14780aa2ac808237387aa0b68562155885a22885b21fe81a216a872617f801610283a604b402b00c86fa001801e288884a1208a15008c6fa00c851e001801e027802628e817200886d5002c6fa00c851e001801e0278026330879200a800a28e8172266817e288400b001801e32f84b632c884e316809e09d800900ac6d200a824a1c6814e17a8cb500ac02605b830602b4027006800600780260278a01009c01a2688006007803200a8a4a00e845e220885a2088dce009807e297402709e802500ac01a001801e00a8776297402b001801e00c852209e802a16a885a1d481721b4848100ac006007853600689a223e88fe00c84661148a5a29386ee0db83761fa802e290811e0314027148803a117888221687522088dce0348171008c01a1908a01006c01a1628006007849a009401b0088006007801a0278a0d006c02a0008022001801e00c801a027899a2828166289402b0088006007809e23b8041008c4f600080221be87161628006007849a00c858e12e82de1b5856a1b4875e2a187a5008c022275800200c8006007839a2c1804a2ab40270c584b9008c006007801b1ba868a162849a0fb400700c800612a879a1b4876620b80a20248221001c00600f800200c857e0068bd61308a5e008829e06e4023006800600f800200c857e1308a5e01389a20118a8a296401b00f800200c857e13080b60f4858a00f80320328096284806e00680360088aae27580662c140232848096032800e009802a2f580021548a8a0f882d6008836208181da02681562f4403728480ca31e803e26e8aca2a480a600d40070018032142857e00f8002166885a373813a02f82f601486d2015815a283875e1e08bd603681ba09282aa07a832d015c0521b4800600c84aa2f581ba088829e16f40531e68031001c032142857e166885635580061b48371001c032142857e00f8002166885a1d480520018032142857e00f8002166885a373817a289400700f800200c850a15f859a214859e016811619c858e1d9875e0258a121e986be001803e0008032142857e16688522b4859d014c6fa04c404f0bd82ea2904047142857e166886a20381f201e8c960cb403f011805200f8032142857e270859a21484fe2a6404701180560a3804e17e81ba00c405701184aa2ef4053011831200c850a15f89a20148a5a11985962158d560c480560698a5d014c0460c4803e292862629780522158d56015c7ce00c40470118032142857e04e84f6014885a1d48046069808e297405328d8031011c03228d89ba21480522838742011405324c803206980422b28a4218c85f5011ca9213f8a4100fc03e00c857e01183be217887e2158d562148dea116850a06984b21b487661958186074838a19e86ae2b2403f01186a212a803e080805100fc03e0c2803215f80460ef885212a82a20d280fe1e281cd00fc30a00c857e01183be0c4885e21f845a1a883a212a89a200f809a0a8834a28f865a1e284c500fc9a200c857e0ef886a1ed885a208845a14281ee18580e205d803e29386720ee837e0f780860ab40530cc8bbd011c86601181a62c7404700c813611789d100cc056273803228780521d08a560118ac201882de0b0805e1c0874229580b2027801e0698b1a1b6825602383b622285622e940631d08a56027801e02c81a62c687020b282560238302307404700c8a1e014830a0a3834a0cc895625687920b382021368045014c2c2029805229580622c680022a28b16081807207f83fe2bf40732ed84ce0898bd62e340630b08052295800209b84cd014c00200c8a1e255895a04683d22b082c202980522c6825e027809600784c201b85121b6855e0438afd014c2c2255895a00dc5520f4802a025806e))) (q (packedGroup 2 0xc818213c84a2129801200240331d787822f5802226f401b2f580320fc8019007c82e007400f00382ed00bcd62100802e03a403300381f9005c84e0054023081800f0038021001c002044803219a800500cc0ea0004007081800200180e900ac7562138125006c9be15e8b522d781aa) (q (packedGroup 1 0x384ae101400f0028de61d5884e1b2893e00983e9001c00a2138005002c76619a800a1d9875e003818203b8022007400b1d98662284801a) (packedGroup 0 0x8006008800a00a8015001c00a3798756001802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13530 : (runProg 5 (evenMask 217) (s13530,get4 s13530 0) p13530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h26 h63 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 11 (by decide)
  have Xab:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xac:=zu 30 0 [26,14,62] (by decide)
  have Xad:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xae:=zu 19 1 [18,23,27] (by decide)
  have Xaf:=zu 27 0 [31,11,59] (by decide)
  have Xah:=zu 23 0 [22,21,31] (by decide)
  have Xai:=zl 27 1 [25,31,19,11,59] (by decide)
  have Xaj:=zu 35 1 [34,39,3] (by decide)
  have Xak:=zu 30 1 [31,26,14] (by decide)
  have Xal:=zu 19 0 [18,17,23] (by decide)
  have Xam:=zu 27 0 [26,25,11] (by decide)
  have Xao:=zu 21 0 [20,23,17] (by decide)
  have Xap:=zu 27 1 [26,31,59] (by decide)
  have Xar:=zu 23 0 [22,31,55] (by decide)
  have Xas:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xat:=zu 25 0 [24,17,57] (by decide)
  have Xau:=zu 31 0 [29,27,23] (by decide)
  have Xav:=zu 19 0 [18,23,51] (by decide)
  have Xaw:=zu 27 0 [26,11,59] (by decide)
  have Xax:=zs 33 (by decide)
  have Xay:=zu 21 0 [20,17,53] (by decide)
  have Xaz:=zu 27 1 [31,19,11] (by decide)
  have XaA:=zs 35 (by decide)
  have XaB:=zu 23 0 [21,31,55] (by decide)
  have XaC:=zu 30 0 [31,26,22] (by decide)
  have XaD:=zu 36 1 [37,44,52] (by decide)
  have XaE:=zl 17 1 [16,19,21,25,1] (by decide)
  have XaF:=zu 25 0 [29,17,57] (by decide)
  have XaG:=zl 31 0 [29,27,23,15,63] (by decide)
  have XaH:=zu 19 0 [17,27,3] (by decide)
  have XaI:=zu 27 0 [25,19,11] (by decide)
  have XaJ:=zu 33 1 [35,41,49] (by decide)
  have XaK:=zu 21 0 [23,29,53] (by decide)
  have XaL:=zl 27 1 [26,25,31,19,59] (by decide)
  have XaM:=zl 35 0 [34,33,39,43,3] (by decide)
  have XaN:=zu 23 0 [31,7,55] (by decide)
  have XaO:=zu 30 0 [31,22,62] (by decide)
  have XaP:=zu 37 1 [36,53,5] (by decide)
  have XaQ:=zl 23 1 [22,21,31,7,55] (by decide)
  have XaR:=zu 30 0 [22,14,62] (by decide)
  have XaS:=zu 18 1 [19,26,2] (by decide)
  have XaT:=zl 26 1 [27,30,18,10,58] (by decide)
  have XaU:=zu 19 1 [18,23,3] (by decide)
  have XaV:=zu 27 0 [19,11,59] (by decide)
  have XaX:=zu 23 0 [22,21,7] (by decide)
  have XaY:=zl 35 1 [34,33,39,43,51] (by decide)
  have XaZ:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xba:=zu 19 0 [18,17,3] (by decide)
  have Xbb:=zu 27 0 [26,25,59] (by decide)
  have Xbd:=zu 21 0 [20,23,29] (by decide)
  have Xbe:=zu 27 1 [26,19,11] (by decide)
  have Xbg:=zu 23 0 [22,7,55] (by decide)
  have Xbh:=zu 29 0 [31,25,21] (by decide)
  have Xbi:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xbj:=zu 25 0 [27,29,17] (by decide)
  have Xbk:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xbl:=zc 10 (by decide)
  have Xbm:=zu 19 0 [18,3,51] (by decide)
  have Xbn:=zu 27 0 [25,31,19] (by decide)
  have Xbo:=zu 33 0 [35,41,49] (by decide)
  have Xbp:=zc 0 (by decide)
  have Xbq:=zu 21 0 [20,29,53] (by decide)
  have Xbr:=zu 27 1 [31,19,59] (by decide)
  have Xbs:=zu 35 0 [34,39,51] (by decide)
  have Xbt:=zu 23 0 [19,31,7] (by decide)
  have Xbu:=zu 30 0 [31,26,14] (by decide)
  have Xbw:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xbx:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xby:=zu 31 1 [30,27,63] (by decide)
  have Xbz:=zu 19 0 [17,3,51] (by decide)
  have XbA:=zu 27 0 [25,19,59] (by decide)
  have XbB:=zu 33 1 [37,41,49] (by decide)
  have XbC:=zu 21 0 [17,29,53] (by decide)
  have XbD:=zl 27 1 [26,25,31,11,59] (by decide)
  have XbE:=zl 35 0 [34,33,43,51,3] (by decide)
  have XbF:=zu 23 1 [19,31,55] (by decide)
  have XbG:=zu 30 0 [31,14,62] (by decide)
  have XbH:=zu 37 1 [39,33,53] (by decide)
  have XbI:=zl 23 1 [21,19,31,7,55] (by decide)
  have XbJ:=zl 18 1 [19,16,22,2,50] (by decide)
  have XbK:=zs 27 (by decide)
  have XbL:=zl 31 1 [30,29,27,15,63] (by decide)
  have XbM:=zl 19 1 [18,17,27,3,51] (by decide)
  have XbN:=zu 27 1 [26,31,19] (by decide)
  have XbO:=zl 34 0 [35,32,38,50,2] (by decide)
  have XbP:=zu 23 0 [22,19,31] (by decide)
  have XbQ:=zl 35 1 [34,33,39,43,3] (by decide)
  have XbR:=zu 25 0 [24,29,17] (by decide)
  have XbS:=zu 19 0 [18,17,51] (by decide)
  have XbT:=zu 27 0 [26,31,11] (by decide)
  have XbV:=zu 21 0 [20,23,53] (by decide)
  have XbW:=zu 27 1 [26,19,59] (by decide)
  have XbY:=zu 23 0 [21,19,31] (by decide)
  have XbZ:=zl 29 0 [28,31,21,13,61] (by decide)
  have Xca:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xcb:=zu 25 0 [27,29,57] (by decide)
  have Xcc:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xcd:=zu 19 0 [17,23,3] (by decide)
  have Xce:=zu 27 0 [25,31,11] (by decide)
  have Xcf:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xcg:=zu 21 0 [23,17,29] (by decide)
  have Xch:=zu 27 1 [19,11,59] (by decide)
  have Xci:=zu 35 0 [34,51,3] (by decide)
  have Xcj:=zu 23 0 [19,31,55] (by decide)
  have Xck:=zu 30 0 [31,26,62] (by decide)
  have Xcl:=zu 37 1 [36,39,5] (by decide)
  have Xcm:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xcn:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xco:=zu 31 1 [30,23,63] (by decide)
  have Xcp:=zu 19 0 [23,3,51] (by decide)
  have Xcq:=zu 27 0 [25,11,59] (by decide)
  have Xcr:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xcs:=zu 22 0 [23,18,54] (by decide)
  have Xct:=zl 27 1 [26,25,19,11,59] (by decide)
  have Xcu:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xcv:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xcw:=zu 30 0 [26,22,14] (by decide)
  have Xcx:=zu 37 1 [39,33,5] (by decide)
  have Xcy:=zs 24 (by decide)
  have Xcz:=zl 18 1 [19,16,26,2,50] (by decide)
  have XcA:=zu 27 0 [26,25,31] (by decide)
  have XcC:=zl 20 1 [21,22,16,4,52] (by decide)
  have XcD:=zu 27 1 [26,31,11] (by decide)
  have XcF:=zu 23 0 [22,31,7] (by decide)
  have XcG:=zl 35 1 [34,33,39,51,3] (by decide)
  have XcH:=zu 25 0 [24,29,57] (by decide)
  have XcI:=zs 31 (by decide)
  have XcJ:=zu 19 0 [18,23,3] (by decide)
  have XcK:=zu 27 0 [26,31,59] (by decide)
  have XcM:=zu 21 0 [20,17,29] (by decide)
  have XcN:=zu 27 1 [26,11,59] (by decide)
  have XcP:=zu 23 0 [21,31,7] (by decide)
  have XcQ:=zs 30 (by decide)
  have XcR:=zu 36 1 [37,38,44] (by decide)
  have XcS:=zu 25 0 [27,17,57] (by decide)
  have XcT:=zl 31 0 [30,27,23,15,63] (by decide)
  have XcU:=zu 19 0 [17,23,51] (by decide)
  have XcV:=zu 27 0 [25,31,59] (by decide)
  have XcW:=zu 33 1 [35,37,41] (by decide)
  have XcX:=zu 21 0 [23,17,53] (by decide)
  have XcY:=zl 27 1 [26,25,31,19,11] (by decide)
  have XcZ:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xda:=zu 23 0 [19,7,55] (by decide)
  have Xdb:=zu 30 0 [31,22,14] (by decide)
  have Xdc:=zu 37 1 [36,33,53] (by decide)
  have Xdd:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xde:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xdf:=zu 31 1 [27,23,63] (by decide)
  have Xdg:=zu 19 0 [27,3,51] (by decide)
  have Xdh:=zu 27 0 [31,19,59] (by decide)
  have Xdi:=zs 34 (by decide)
  have Xdj:=zs 23 (by decide)
  have Xdk:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xdl:=zu 30 0 [26,22,62] (by decide)
  have Xdm:=zu 37 1 [39,53,5] (by decide)
  have Xdn:=zc 5 (by decide)
  have Xdo:=zl 13 1 [12,15,9,29,45] (by decide)
  have Xdp:=zl 13 1 [12,15,5,29,45] (by decide)
  have Xdq:=zs 9 (by decide)
  have Xdr:=zu 37 1 [33,53,5] (by decide)
  have Xds:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xdt:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xdw:=zs 39 (by decide)
  have Xdy:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xdz:=zl 59 1 [58,57,63,51,27] (by decide)
  have XdA:=zu 39 1 [37,35,47] (by decide)
  have XdC:=zu 54 0 [62,38,22] (by decide)
  have XdD:=zu 63 1 [61,59,55] (by decide)
  have XdH:=zu 55 1 [53,63,23] (by decide)
  have XdI:=zb 11 2 (by decide)
  have XdJ:=zl 38 0 [39,36,34,46,6] (by decide)
  have XdK:=zl 14 1 [15,12,10,30,46] (by decide)
  have XdM:=zu 51 0 [55,59,19] (by decide)
  have XdO:=zu 39 0 [38,47,7] (by decide)
  have XdR:=zl 59 1 [57,63,51,43,27] (by decide)
  have XdT:=zl 39 1 [38,35,47,55,7] (by decide)
  have XdU:=zl 47 0 [46,45,43,39,63] (by decide)
  have XdV:=zl 54 1 [55,52,50,38,22] (by decide)
  have XdW:=zu 63 1 [61,55,31] (by decide)
  have Xea:=zs 57 (by decide)
  have Xeb:=zb 14 0 (by decide)
  have Xee:=zu 51 1 [50,59,19] (by decide)
  have Xef:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xeg:=zu 39 0 [35,55,7] (by decide)
  have Xei:=zu 53 1 [52,61,37] (by decide)
  have Xej:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xek:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xem:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xen:=zs 55 (by decide)
  have Xeo:=zu 63 1 [59,47,31] (by decide)
  have Xep:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xer:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xes:=zu 57 1 [56,61,41] (by decide)
  have Xet:=zb 14 5 (by decide)
  have Xeu:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xew:=zu 51 1 [55,35,19] (by decide)
  have Xex:=zu 59 1 [58,51,27] (by decide)
  have Xey:=zu 39 1 [38,37,55] (by decide)
  have XeA:=zs 54 (by decide)
  have XeB:=zl 62 0 [63,60,58,46,30] (by decide)
  have XeD:=zl 41 0 [40,43,45,57,9] (by decide)
  have XeE:=zl 47 1 [46,45,39,63,15] (by decide)
  have XeF:=zl 55 0 [54,51,63,39,23] (by decide)
  have XeG:=zb 7 3 (by decide)
  have XeH:=zl 11 1 [10,15,3,27,43] (by decide)
  have XeK:=zl 57 1 [56,59,49,41,25] (by decide)
  have XeL:=zl 37 1 [36,39,33,45,53] (by decide)
  have XeM:=zl 14 0 [15,10,6,30,46] (by decide)
  have XeN:=zs 43 (by decide)
  have XeQ:=zu 39 0 [38,35,47] (by decide)
  have XeT:=zl 59 1 [58,57,63,43,27] (by decide)
  have XeU:=zl 7 0 [6,5,3,23,39] (by decide)
  have XeV:=zu 39 1 [37,35,55] (by decide)
  have XeX:=zu 54 1 [55,52,38] (by decide)
  have XeY:=zu 63 1 [61,59,47] (by decide)
  have Xfc:=zu 55 1 [51,39,23] (by decide)
  have Xfd:=zb 11 3 (by decide)
  have Xfe:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xfh:=zu 51 0 [55,35,19] (by decide)
  have Xfi:=zs 59 (by decide)
  have Xfj:=zu 39 0 [38,55,7] (by decide)
  have Xfl:=zs 53 (by decide)
  have Xfm:=zu 61 1 [63,57,53] (by decide)
  have Xfn:=zu 9 1 [8,11,13] (by decide)
  have Xfp:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xfq:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xfr:=zu 63 1 [61,47,31] (by decide)
  have Xfs:=zs 11 (by decide)
  have Xft:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xfv:=zu 57 0 [56,41,25] (by decide)
  have Xfw:=zb 14 2 (by decide)
  have Xfz:=zu 51 1 [49,59,19] (by decide)
  have XfA:=zl 59 0 [58,63,51,43,27] (by decide)
  have XfB:=zu 39 0 [47,55,7] (by decide)
  have XfD:=zu 53 1 [55,49,37] (by decide)
  have XfE:=zl 61 1 [60,57,53,45,29] (by decide)
  have XfF:=zs 10 (by decide)
  have XfH:=zl 47 1 [46,45,43,39,63] (by decide)
  have XfI:=zu 55 0 [54,53,51] (by decide)
  have XfJ:=zl 63 1 [62,59,55,47,31] (by decide)
  have XfK:=zl 11 0 [10,9,15,27,43] (by decide)
  have XfN:=zu 57 1 [59,61,49] (by decide)
  have XfO:=zb 17 5 (by decide)
  have XfP:=zl 38 1 [39,36,34,46,6] (by decide)
  have XfR:=zu 51 1 [59,35,19] (by decide)
  have XfS:=zu 59 1 [57,63,51] (by decide)
  have XfT:=zu 39 1 [38,35,47] (by decide)
  have XfV:=zu 54 0 [55,62,38] (by decide)
  have XfW:=zl 62 0 [63,60,54,46,30] (by decide)
  have XfY:=zu 41 1 [33,57,9] (by decide)
  have XfZ:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xga:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xgb:=zb 7 5 (by decide)
  have Xgc:=zs 14 (by decide)
  have Xgf:=zs 58 (by decide)
  have Xgg:=zu 38 0 [39,34,6] (by decide)
  have Xgh:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xgj:=zs 51 (by decide)
  have Xgl:=zu 39 0 [38,35,55] (by decide)
  have Xgo:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xgp:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xgq:=zu 39 1 [37,47,55] (by decide)
  have Xgs:=zu 54 1 [55,50,38] (by decide)
  have Xgt:=zu 63 1 [61,59,31] (by decide)
  have Xgx:=zu 55 1 [63,39,23] (by decide)
  have Xgy:=zb 11 4 (by decide)
  have Xgz:=zl 38 0 [39,34,46,54,6] (by decide)
  have XgC:=zu 51 0 [59,35,19] (by decide)
  have XgD:=zu 59 0 [57,51,27] (by decide)
  have XgE:=zu 39 0 [35,47,55] (by decide)
  have XgG:=zl 53 0 [52,49,61,37,21] (by decide)
  have XgH:=zl 61 1 [60,63,57,53,45] (by decide)
  have XgI:=zu 9 1 [8,13,41] (by decide)
  have XgK:=zl 47 0 [46,45,43,63,15] (by decide)
  have XgL:=zl 54 1 [55,50,62,38,22] (by decide)
  have XgM:=zu 63 1 [59,55,47] (by decide)
  have XgN:=zu 11 0 [10,3,27] (by decide)
  have XgQ:=zu 57 0 [59,41,25] (by decide)
  have XgR:=zb 14 3 (by decide)
  have XgS:=zu 38 1 [39,54,6] (by decide)
  have XgT:=zu 17 0 [19,21,25] (by decide)
  have XgV:=zu 51 1 [55,59,35] (by decide)
  have XgW:=zl 59 0 [57,63,51,43,27] (by decide)
  have XgX:=zu 39 1 [38,37,35] (by decide)
  have XgZ:=zu 53 1 [55,61,37] (by decide)
  have Xha:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xhc:=zs 41 (by decide)
  have Xhd:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xhe:=zu 55 0 [53,51,39] (by decide)
  have Xhf:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xhi:=zu 57 1 [59,61,41] (by decide)
  have Xhj:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xhl:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xhm:=zu 59 1 [57,63,27] (by decide)
  have Xhn:=zu 39 1 [38,35,55] (by decide)
  have Xho:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xhp:=zu 54 0 [55,62,22] (by decide)
  have Xhq:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xhs:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xht:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xhu:=zu 55 1 [54,53,51] (by decide)
  have Xhv:=zb 11 0 (by decide)
  have Xhw:=zl 14 0 [15,12,10,6,46] (by decide)
  have XhA:=zl 38 0 [39,36,34,46,54] (by decide)
  have XhB:=zl 14 1 [15,12,10,6,46] (by decide)
  have XhD:=zu 51 0 [55,59,35] (by decide)
  have XhF:=zu 39 0 [38,47,55] (by decide)
  have XhI:=zl 59 1 [58,63,51,43,27] (by decide)
  have XhJ:=zl 7 0 [6,3,15,23,39] (by decide)
  have XhK:=zu 39 1 [35,47,55] (by decide)
  have XhL:=zs 47 (by decide)
  have XhM:=zl 54 1 [55,52,50,62,38] (by decide)
  have XhN:=zu 63 1 [61,55,47] (by decide)
  have XhS:=zb 11 5 (by decide)
  have XhT:=zl 38 0 [36,34,46,54,6] (by decide)
  have XhW:=zl 59 0 [58,57,63,51,43] (by decide)
  have XhX:=zu 39 0 [35,47,7] (by decide)
  have XhZ:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xia:=zu 9 1 [11,13,41] (by decide)
  have Xic:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xid:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xie:=zu 63 1 [59,55,31] (by decide)
  have Xif:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xii:=zu 57 1 [56,59,61] (by decide)
  have Xij:=zb 14 4 (by decide)
  have Xik:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xim:=zu 51 1 [55,59,19] (by decide)
  have Xin:=zu 59 1 [58,57,63] (by decide)
  have Xio:=zu 39 1 [38,37,47] (by decide)
  have Xiq:=zu 53 1 [49,61,37] (by decide)
  have Xir:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xit:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xiu:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xiv:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xiw:=zb 7 0 (by decide)
  have Xix:=zl 11 0 [9,15,3,27,43] (by decide)
  have XiA:=zu 57 1 [61,49,41] (by decide)
  have XiB:=zl 38 1 [36,34,46,54,6] (by decide)
  have XiD:=zl 51 1 [50,55,59,35,19] (by decide)
  have XiE:=zu 59 1 [63,51,27] (by decide)
  have XiF:=zu 39 1 [38,47,55] (by decide)
  have XiH:=zu 54 0 [55,38,22] (by decide)
  have XiI:=zl 62 0 [60,58,54,46,30] (by decide)
  have XiM:=zu 55 1 [53,63,39] (by decide)
  have XiN:=zb 11 1 (by decide)
  have XiO:=zl 14 0 [15,12,10,30,46] (by decide)
  have XiS:=zc 2 (by decide)
  have XiT:=zs 5 (by decide)
  have XiU:=zu 5 1 [4,13,37] (by decide)
  have XiV:=zu 5 1 [7,13,37] (by decide)
  have XiW:=zu 5 1 [13,21,37] (by decide)
  have XiY:=zu 3 0 [11,19,35] (by decide)
  have XiZ:=zl 6 1 [4,2,14,22,38] (by decide)
  have Xjb:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xjd:=zu 6 0 [7,14,38] (by decide)
  have Xje:=zs 3 (by decide)
  have Xjf:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xjh:=zu 3 1 [2,11,19] (by decide)
  have Xjj:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xjl:=zu 6 0 [7,22,38] (by decide)
  have Xjm:=zu 3 0 [7,11,19] (by decide)
  have Xjn:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xjp:=zu 3 1 [2,11,35] (by decide)
  have Xjr:=zs 6 (by decide)
  have Xjt:=zu 6 0 [14,22,38] (by decide)
  have Xju:=zu 3 0 [7,11,35] (by decide)
  have Xjv:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xjw:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xjx:=zu 3 1 [11,19,35] (by decide)
  have Xjz:=zu 6 0 [7,14,22] (by decide)
  have XjB:=zu 6 1 [2,14,38] (by decide)
  have XjC:=zu 3 0 [7,19,35] (by decide)
  have XjD:=zl 6 1 [7,4,14,22,38] (by decide)
  have XjE:=zl 18 1 [19,16,22,26,50] (by decide)
  have XjG:=zu 35 0 [33,39,51] (by decide)
  have XjH:=zu 23 1 [21,19,55] (by decide)
  have XjJ:=zu 21 1 [23,17,53] (by decide)
  have XjK:=zu 53 1 [52,55,61] (by decide)
  have XjL:=zu 7 1 [6,5,23] (by decide)
  have XjM:=zl 24 1 [25,26,28,16,8] (by decide)
  have XjN:=zl 56 1 [57,58,60,40,24] (by decide)
  have XjP:=zu 19 1 [17,27,51] (by decide)
  have XjR:=zu 22 0 [20,18,6] (by decide)
  have XjS:=zu 41 0 [33,57,9] (by decide)
  have XjT:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XjU:=zb 0 1 (by decide)
  have XjV:=zu 51 1 [50,55,59] (by decide)
  have XjW:=zu 55 0 [54,53,23] (by decide)
  have XjX:=zu 30 0 [31,28,26] (by decide)
  have XjY:=zb 8 1 (by decide)
  have XjZ:=zs 19 (by decide)
  have Xkb:=zu 21 0 [17,29,5] (by decide)
  have Xkd:=zu 23 1 [19,31,7] (by decide)
  have Xke:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xkf:=zu 55 1 [51,63,23] (by decide)
  have Xkg:=zu 11 1 [10,9,27] (by decide)
  have Xki:=zu 31 1 [30,27,23] (by decide)
  have Xkk:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xkl:=zu 53 1 [55,49,61] (by decide)
  have Xkm:=zu 7 1 [5,3,23] (by decide)
  have Xkn:=zu 25 0 [24,27,29] (by decide)
  have Xko:=zu 39 1 [37,55,7] (by decide)
  have Xkp:=zu 57 0 [59,49,25] (by decide)
  have Xkr:=zu 19 1 [23,3,51] (by decide)
  have Xks:=zu 33 0 [35,41,1] (by decide)
  have Xku:=zu 22 0 [18,30,6] (by decide)
  have Xkv:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xkw:=zu 9 0 [8,11,41] (by decide)
  have Xkx:=zu 25 0 [29,17,9] (by decide)
  have Xky:=zl 41 0 [40,43,33,57,9] (by decide)
  have Xkz:=zu 28 0 [30,24,20] (by decide)
  have XkB:=zu 51 1 [49,55,59] (by decide)
  have XkC:=zu 23 0 [21,19,55] (by decide)
  have XkD:=zu 55 0 [53,51,23] (by decide)
  have XkE:=zu 26 1 [27,30,58] (by decide)
  have XkF:=zu 17 1 [19,1,49] (by decide)
  have XkG:=zl 30 1 [31,28,22,14,62] (by decide)
  have XkH:=zl 21 0 [23,17,29,5,53] (by decide)
  have XkI:=zl 35 0 [33,39,43,51,3] (by decide)
  have XkK:=zu 39 1 [38,37,7] (by decide)
  have XkL:=zl 55 1 [54,53,51,63,23] (by decide)
  have XkM:=zu 11 1 [3,27,43] (by decide)
  have XkN:=zu 22 0 [23,20,18] (by decide)
  have XkO:=zu 53 1 [55,61,21] (by decide)
  have XkP:=zl 7 1 [6,5,3,15,39] (by decide)
  have XkQ:=zu 39 1 [47,55,7] (by decide)
  have XkR:=zu 57 1 [56,59,41] (by decide)
  have XkS:=zl 13 1 [12,15,9,5,45] (by decide)
  have XkT:=zu 51 0 [49,59,35] (by decide)
  have XkU:=zu 23 0 [22,21,19] (by decide)
  have XkV:=zl 37 1 [39,33,45,53,5] (by decide)
  have XkW:=zl 54 1 [55,52,50,62,22] (by decide)
  have XkX:=zu 9 1 [8,11,41] (by decide)
  have XkY:=zl 41 1 [40,43,45,33,9] (by decide)
  have XkZ:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xlb:=zb 3 4 (by decide)
  have Xlc:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xld:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xle:=zb 14 1 (by decide)
  have Xlf:=zu 19 0 [18,27,3] (by decide)
  have Xlg:=zu 31 0 [30,27,23] (by decide)
  have Xli:=zu 21 1 [20,17,5] (by decide)
  have Xlj:=zu 35 1 [33,39,43] (by decide)
  have Xlk:=zl 53 0 [52,55,49,61,37] (by decide)
  have Xll:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xln:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xlo:=zu 19 1 [17,23,27] (by decide)
  have Xlp:=zs 32 (by decide)
  have Xlr:=zu 22 0 [23,18,6] (by decide)
  have Xlt:=zu 53 1 [61,37,21] (by decide)
  have Xlv:=zu 57 1 [59,49,41] (by decide)
  have Xlw:=zl 13 1 [15,9,5,29,45] (by decide)
  have Xlx:=zu 63 1 [55,47,31] (by decide)
  have Xly:=zu 20 0 [21,22,28] (by decide)
  have Xlz:=zu 33 1 [35,41,1] (by decide)
  have XlA:=zu 9 1 [13,1,41] (by decide)
  have XlB:=zu 26 0 [24,30,18] (by decide)
  have XlC:=zu 29 0 [28,25,21] (by decide)
  have XlD:=zu 35 0 [34,33,51] (by decide)
  have XlE:=zl 23 0 [22,21,19,31,55] (by decide)
  have XlF:=zu 39 0 [38,35,7] (by decide)
  have XlG:=zu 55 1 [54,63,39] (by decide)
  have XlI:=zl 18 0 [19,16,26,2,50] (by decide)
  have XlJ:=zu 30 0 [28,26,62] (by decide)
  have XlK:=zu 21 0 [23,29,5] (by decide)
  have XlL:=zu 35 0 [33,39,3] (by decide)
  have XlM:=zs 52 (by decide)
  have XlN:=zu 23 1 [21,31,7] (by decide)
  have XlO:=zl 11 0 [10,9,3,27,43] (by decide)
  have XlP:=zs 60 (by decide)
  have XlQ:=zu 21 1 [23,5,53] (by decide)
  have XlR:=zu 7 1 [6,5,39] (by decide)
  have XlS:=zl 24 1 [25,26,28,16,56] (by decide)
  have XlT:=zu 39 1 [37,35,7] (by decide)
  have XlU:=zu 12 1 [13,14,44] (by decide)
  have XlV:=zu 19 1 [17,3,51] (by decide)
  have XlW:=zu 22 0 [20,18,54] (by decide)
  have XlX:=zu 54 0 [52,62,38] (by decide)
  have XlZ:=zu 25 0 [27,17,9] (by decide)
  have Xma:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xmb:=zu 28 0 [29,30,24] (by decide)
  have Xmd:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xme:=zu 51 1 [50,55,35] (by decide)
  have Xmf:=zu 38 1 [39,34,6] (by decide)
  have Xmg:=zu 55 0 [54,51,39] (by decide)
  have Xmh:=zu 26 1 [27,24,30] (by decide)
  have Xmi:=zl 59 0 [58,57,51,43,27] (by decide)
  have Xmj:=zu 30 0 [31,28,22] (by decide)
  have Xmk:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xmm:=zu 11 1 [9,3,27] (by decide)
  have Xmn:=zu 27 0 [26,19,11] (by decide)
  have Xmo:=zu 61 1 [60,63,57] (by decide)
  have Xmp:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xmq:=zu 7 1 [5,23,39] (by decide)
  have Xmr:=zu 25 0 [24,27,17] (by decide)
  have Xmt:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xmu:=zu 19 1 [27,3,51] (by decide)
  have Xmv:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xmw:=zu 22 0 [18,6,54] (by decide)
  have Xmx:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xmy:=zu 9 0 [8,25,41] (by decide)
  have Xmz:=zu 41 1 [43,57,9] (by decide)
  have XmA:=zl 28 0 [29,30,24,20,12] (by decide)
  have XmC:=zu 51 1 [49,55,35] (by decide)
  have XmD:=zu 26 1 [27,18,58] (by decide)
  have XmE:=zu 59 1 [58,63,27] (by decide)
  have XmF:=zu 47 1 [43,39,63] (by decide)
  have XmG:=zu 19 0 [18,23,27] (by decide)
  have XmH:=zl 30 1 [28,26,22,14,62] (by decide)
  have XmJ:=zu 21 1 [20,23,17] (by decide)
  have XmK:=zu 35 1 [34,33,51] (by decide)
  have XmL:=zl 55 1 [54,53,51,39,23] (by decide)
  have XmM:=zl 11 1 [10,9,15,3,27] (by decide)
  have XmN:=zu 22 0 [23,20,6] (by decide)
  have XmO:=zu 36 1 [37,44,4] (by decide)
  have XmP:=zu 53 1 [55,37,21] (by decide)
  have XmQ:=zl 7 1 [6,5,15,23,39] (by decide)
  have XmR:=zu 25 0 [24,29,9] (by decide)
  have XmS:=zl 19 1 [18,23,27,3,51] (by decide)
  have XmT:=zu 33 1 [35,37,49] (by decide)
  have XmU:=zs 38 (by decide)
  have XmV:=zs 26 (by decide)
  have XmW:=zl 41 1 [40,43,45,57,9] (by decide)
  have XmZ:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xnb:=zb 3 5 (by decide)
  have Xnc:=zu 21 0 [20,17,5] (by decide)
  have Xnd:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xne:=zu 59 1 [57,51,27] (by decide)
  have Xnf:=zu 19 0 [18,27,51] (by decide)
  have Xnh:=zu 21 1 [20,17,53] (by decide)
  have Xni:=zu 35 1 [33,39,3] (by decide)
  have Xnj:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xnk:=zu 39 1 [38,47,7] (by decide)
  have Xnl:=zu 19 1 [17,23,3] (by decide)
  have Xnm:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xnn:=zu 25 0 [24,9,57] (by decide)
  have Xno:=zl 20 0 [21,22,16,4,52] (by decide)
  have Xnp:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xnq:=zu 23 0 [22,19,7] (by decide)
  have Xnr:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xns:=zu 59 0 [51,43,27] (by decide)
  have Xnt:=zu 21 0 [20,5,53] (by decide)
  have Xnu:=zu 35 0 [34,33,3] (by decide)
  have Xnv:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xnw:=zl 23 0 [21,19,31,7,55] (by decide)
  have Xnx:=zu 55 1 [54,63,23] (by decide)
  have Xny:=zu 11 0 [9,3,27] (by decide)
  have Xnz:=zu 30 0 [28,22,14] (by decide)
  have XnA:=zb 17 1 (by decide)
  have XnC:=zu 35 0 [33,51,3] (by decide)
  have XnD:=zu 23 1 [21,31,55] (by decide)
  have XnE:=zu 55 1 [53,39,23] (by decide)
  have XnF:=zu 27 0 [26,31,19] (by decide)
  have XnH:=zu 19 0 [17,27,51] (by decide)
  have XnJ:=zu 21 1 [17,5,53] (by decide)
  have XnK:=zu 53 1 [52,61,21] (by decide)
  have XnL:=zu 7 1 [6,3,39] (by decide)
  have XnM:=zu 57 0 [56,59,25] (by decide)
  have XnN:=zu 12 1 [13,8,44] (by decide)
  have XnO:=zu 19 1 [23,27,3] (by decide)
  have XnQ:=zu 22 0 [20,30,6] (by decide)
  have XnR:=zu 54 0 [50,62,38] (by decide)
  have XnS:=zl 8 1 [9,10,12,24,40] (by decide)
  have XnU:=zu 28 0 [29,30,20] (by decide)
  have XnW:=zb 0 4 (by decide)
  have XnX:=zl 20 1 [22,16,28,4,52] (by decide)
  have XnY:=zu 51 1 [50,55,19] (by decide)
  have XnZ:=zu 55 0 [54,51,23] (by decide)
  have Xob:=zu 26 1 [27,30,18] (by decide)
  have Xoc:=zu 17 1 [19,21,1] (by decide)
  have Xod:=zu 30 0 [31,28,14] (by decide)
  have Xoe:=zu 19 0 [18,17,27] (by decide)
  have Xof:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xog:=zu 21 0 [17,5,53] (by decide)
  have Xoh:=zu 23 1 [19,7,55] (by decide)
  have Xoi:=zu 11 1 [9,3,43] (by decide)
  have Xoj:=zu 27 0 [26,19,59] (by decide)
  have Xok:=zu 61 1 [60,63,53] (by decide)
  have Xol:=zu 19 1 [18,17,23] (by decide)
  have Xon:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xoo:=zs 36 (by decide)
  have Xop:=zu 53 1 [55,49,21] (by decide)
  have Xoq:=zu 7 1 [3,23,39] (by decide)
  have Xor:=zu 25 0 [24,27,9] (by decide)
  have Xos:=zu 39 1 [35,47,7] (by decide)
  have Xot:=zu 57 0 [49,41,25] (by decide)
  have Xou:=zu 13 1 [12,9,5] (by decide)
  have Xov:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xow:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xox:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xoy:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xoz:=zl 37 1 [36,39,45,53,5] (by decide)
  have XoA:=zu 9 0 [11,25,41] (by decide)
  have XoB:=zu 25 0 [29,9,57] (by decide)
  have XoC:=zl 14 1 [15,12,6,30,46] (by decide)
  have XoD:=zl 28 0 [29,30,24,20,60] (by decide)
  have XoF:=zb 3 0 (by decide)
  have XoG:=zu 21 0 [20,23,5] (by decide)
  have XoH:=zl 38 1 [39,36,46,54,6] (by decide)
  have XoI:=zl 55 0 [54,53,63,39,23] (by decide)
  have XoJ:=zu 26 1 [24,30,10] (by decide)
  have XoL:=zu 21 1 [20,23,5] (by decide)
  have XoM:=zl 52 1 [53,54,60,36,20] (by decide)
  have XoN:=zl 7 0 [6,5,3,15,39] (by decide)
  have XoO:=zl 55 1 [54,53,63,39,23] (by decide)
  have XoP:=zl 11 1 [10,9,15,3,43] (by decide)
  have XoQ:=zu 19 1 [18,23,51] (by decide)
  have XoR:=zl 31 1 [30,29,23,15,63] (by decide)
  have XoS:=zu 22 0 [23,20,54] (by decide)
  have XoT:=zl 7 1 [6,3,15,23,39] (by decide)
  have XoU:=zu 27 1 [31,11,59] (by decide)
  have XoW:=zl 19 1 [17,23,27,3,51] (by decide)
  have XoX:=zu 33 1 [35,37,1] (by decide)
  have XoY:=zu 9 1 [11,13,1] (by decide)
  have XoZ:=zu 26 0 [27,24,18] (by decide)
  have Xpa:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xpb:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xpd:=zu 29 0 [28,31,25] (by decide)
  have Xpe:=zb 5 2 (by decide)
  have Xpf:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xpg:=zu 55 1 [54,53,39] (by decide)
  have Xph:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xpi:=zu 18 0 [19,22,26] (by decide)
  have Xpj:=zu 30 0 [28,26,22] (by decide)
  have Xpk:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xpm:=zu 21 1 [20,5,53] (by decide)
  have Xpn:=zu 35 1 [33,43,51] (by decide)
  have Xpo:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xpp:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xpq:=zu 39 1 [38,55,7] (by decide)
  have Xps:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xpt:=zu 27 0 [31,19,11] (by decide)
  have Xpv:=zu 19 1 [17,23,51] (by decide)
  have Xpx:=zu 22 0 [23,6,54] (by decide)
  have Xpz:=zb 0 0 (by decide)
  have XpA:=zl 20 1 [21,22,16,28,4] (by decide)
  have XpB:=zu 33 1 [37,41,1] (by decide)
  have XpC:=zl 51 0 [50,49,55,35,19] (by decide)
  have XpD:=zu 23 0 [22,19,55] (by decide)
  have XpE:=zl 26 0 [27,24,30,18,58] (by decide)
  have XpF:=zb 7 4 (by decide)
  have XpG:=zl 51 1 [50,49,59,35,19] (by decide)
  have XpH:=zu 23 1 [21,19,31] (by decide)
  have XpI:=zu 55 1 [54,39,23] (by decide)
  have XpK:=zu 18 1 [19,26,50] (by decide)
  have XpL:=zu 30 0 [28,22,62] (by decide)
  have XpN:=zb 17 2 (by decide)
  have XpO:=zl 18 1 [16,22,26,2,50] (by decide)
  have XpP:=zu 21 0 [23,5,53] (by decide)
  have XpQ:=zu 35 0 [39,51,3] (by decide)
  have XpS:=zu 23 1 [21,7,55] (by decide)
  have XpT:=zu 55 1 [51,63,39] (by decide)
  have XpW:=zl 21 1 [20,23,17,29,5] (by decide)
  have XpX:=zu 53 1 [52,37,21] (by decide)
  have XpY:=zu 7 1 [6,23,39] (by decide)
  have XpZ:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xqa:=zu 39 1 [37,47,7] (by decide)
  have Xqb:=zu 12 1 [13,4,44] (by decide)
  have Xqc:=zu 19 1 [23,27,51] (by decide)
  have Xqe:=zu 22 0 [20,6,54] (by decide)
  have Xqf:=zu 25 0 [27,9,57] (by decide)
  have Xqh:=zu 14 1 [10,6,30] (by decide)
  have Xqi:=zu 28 0 [29,24,20] (by decide)
  have Xqk:=zs 21 (by decide)
  have Xqm:=zu 23 0 [21,19,7] (by decide)
  have Xqn:=zu 38 1 [34,54,6] (by decide)
  have Xqo:=zu 26 1 [27,30,10] (by decide)
  have Xqp:=zu 17 1 [19,21,49] (by decide)
  have Xqq:=zu 30 0 [31,28,62] (by decide)
  have Xqr:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xqs:=zu 21 0 [29,5,53] (by decide)
  have Xqt:=zu 23 1 [31,7,55] (by decide)
  have Xqu:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xqv:=zu 11 1 [9,27,43] (by decide)
  have Xqw:=zu 61 1 [60,57,53] (by decide)
  have Xqx:=zu 19 1 [18,17,27] (by decide)
  have Xqz:=zl 21 1 [23,17,29,5,53] (by decide)
  have XqA:=zl 7 1 [6,5,3,15,23] (by decide)
  have XqB:=zu 25 0 [24,27,57] (by decide)
  have XqC:=zu 39 1 [35,55,7] (by decide)
  have XqD:=zl 13 1 [12,15,9,5,29] (by decide)
  have XqE:=zl 19 1 [18,17,23,3,51] (by decide)
  have XqF:=zl 37 1 [36,33,45,53,5] (by decide)
  have XqG:=zu 25 0 [17,9,57] (by decide)
  have XqH:=zl 14 1 [15,10,6,30,46] (by decide)
  have XqI:=zl 28 0 [29,30,24,12,60] (by decide)
  have XqK:=zb 3 1 (by decide)
  have XqL:=zu 23 0 [21,7,55] (by decide)
  have XqM:=zu 26 1 [24,30,58] (by decide)
  have XqN:=zu 31 0 [30,29,23] (by decide)
  have XqO:=zu 21 1 [20,23,53] (by decide)
  have XqP:=zu 35 1 [34,51,3] (by decide)
  have XqQ:=zu 39 1 [38,35,7] (by decide)
  have XqR:=zl 55 1 [53,51,63,39,23] (by decide)
  have XqS:=zl 11 1 [10,9,15,27,43] (by decide)
  have XqT:=zu 19 1 [18,3,51] (by decide)
  have XqU:=zl 31 1 [29,27,23,15,63] (by decide)
  have XqV:=zu 22 0 [23,18,30] (by decide)
  have XqX:=zu 53 1 [49,61,21] (by decide)
  have XqY:=zl 7 1 [5,3,15,23,39] (by decide)
  have XqZ:=zu 25 0 [24,17,9] (by decide)
  have Xra:=zl 13 1 [12,9,5,29,45] (by decide)
  have Xrb:=zs 20 (by decide)
  have Xrc:=zu 23 0 [22,21,55] (by decide)
  have Xrd:=zu 38 0 [39,54,6] (by decide)
  have Xre:=zu 26 0 [27,30,10] (by decide)
  have Xrf:=zu 29 0 [28,31,21] (by decide)
  have Xrg:=zb 5 4 (by decide)
  have Xrh:=zu 21 0 [20,29,5] (by decide)
  have Xri:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xrj:=zu 55 1 [54,53,23] (by decide)
  have Xrk:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xrm:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xrn:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xro:=zu 30 0 [28,26,14] (by decide)
  have Xrp:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xrr:=zu 21 1 [23,17,5] (by decide)
  have Xrs:=zu 35 1 [39,51,3] (by decide)
  have Xrt:=zu 7 1 [6,5,3] (by decide)
  have Xru:=zu 24 0 [25,26,28] (by decide)
  have Xrw:=zs 12 (by decide)
  have Xrx:=zu 19 1 [17,27,3] (by decide)
  have Xrz:=zu 22 0 [20,18,30] (by decide)
  have XrB:=zu 25 0 [27,29,9] (by decide)
  have XrC:=zl 20 1 [21,22,16,28,52] (by decide)
  have XrD:=zl 51 0 [50,49,59,35,19] (by decide)
  have XrE:=zu 55 0 [54,53,39] (by decide)
  have XrF:=zl 59 0 [58,57,63,51,27] (by decide)
  have XrG:=zs 17 (by decide)
  have XrH:=zu 21 0 [23,17,5] (by decide)
  have XrI:=zu 23 1 [21,19,7] (by decide)
  have XrJ:=zu 55 1 [53,51,23] (by decide)
  have XrK:=zu 27 0 [26,25,19] (by decide)
  have XrL:=zl 18 1 [19,16,22,26,2] (by decide)
  have XrM:=zu 30 0 [28,14,62] (by decide)
  have XrN:=zb 31 0 (by decide)
  have XrO:=zp true [14,22] [32] 0 1 (by decide)
  have XrP:=zp false [20,29,63] [] 0 0 (by decide)
  have XrQ:=zp true [11,14,21] [] 0 0 (by decide)
  have XrR:=zp true [21,38,55] [] 0 0 (by decide)
  have XrS:=zb 42 2 (by decide)
  have XrT:=zp false [6,15,54] [] 0 0 (by decide)
  have XrU:=zs 18 (by decide)
  have XrV:=zp true [21,31] [32] 0 1 (by decide)
  have XrW:=zu 26 1 [27,24,18] (by decide)
  have XrX:=zp true [14,21,26] [] 0 0 (by decide)
  have XrY:=zp true [26,47,55] [] 0 0 (by decide)
  have XrZ:=zc 9 (by decide)
  have Xsa:=zp false [15,23,39] [] 0 0 (by decide)
  have Xsb:=zp true [31,38] [32] 0 1 (by decide)
  have Xsc:=zp true [19,21,41] [] 0 0 (by decide)
  have Xsd:=zp false [15,63] [40] 1 0 (by decide)
  have Xse:=zb 62 5 (by decide)
  have Xsf:=zp false [15,29,63] [] 0 0 (by decide)
  have Xsg:=zp true [7,21,35] [] 0 0 (by decide)
  have Xsh:=zp true [21,26,47] [] 0 0 (by decide)
  have Xsi:=zp false [23,39] [46] 0 1 (by decide)
  have Xsj:=zp false [3,15,63] [] 0 0 (by decide)
  have Xsk:=zp true [14,35] [32] 0 1 (by decide)
  have Xsl:=zp false [23,29,39] [] 0 0 (by decide)
  have Xsm:=zu 24 1 [26,28,8] (by decide)
  have Xsn:=zp true [11,21,31] [] 0 0 (by decide)
  have Xso:=zp true [21,41,59] [] 0 0 (by decide)
  have Xsp:=zb 47 0 (by decide)
  have Xsq:=zp false [15,17,24] [] 0 0 (by decide)
  have Xsr:=zp true [21,41] [32] 0 1 (by decide)
  have Xss:=zp true [14,21,41] [] 0 0 (by decide)
  have Xst:=zp false [15,17] [40] 1 0 (by decide)
  have Xsu:=zb 59 2 (by decide)
  have Xsv:=zp false [15,24,27] [] 0 0 (by decide)
  have Xsw:=zp true [38,59] [32] 0 1 (by decide)
  have Xsx:=zp true [21,22,26] [] 0 0 (by decide)
  have Xsy:=zp false [17,23] [46] 0 1 (by decide)
  have Xsz:=zp true [7,31] [32] 0 1 (by decide)
  have XsA:=zp false [17,18,39] [] 0 0 (by decide)
  have XsB:=zp true [7,21,55] [] 0 0 (by decide)
  have XsC:=zl 28 1 [29,24,20,12,60] (by decide)
  have XsD:=zp true [21,31,38] [] 0 0 (by decide)
  have XsE:=zb 35 2 (by decide)
  have XsF:=zp false [3,18,23] [] 0 0 (by decide)
  have XsG:=zp true [14,55] [32] 0 1 (by decide)
  have XsH:=zp false [23,29,63] [] 0 0 (by decide)
  have XsI:=zp true [11,21,55] [] 0 0 (by decide)
  have XsJ:=zp true [22,26,55] [] 0 0 (by decide)
  have XsK:=zb 47 4 (by decide)
  have XsL:=zp false [15,17,57] [] 0 0 (by decide)
  have XsM:=zp true [22,35] [32] 0 1 (by decide)
  have XsN:=zp true [14,22,59] [] 0 0 (by decide)
  have XsO:=zp false [15,23] [46] 0 1 (by decide)
  have XsP:=zb 59 5 (by decide)
  have XsQ:=zp false [15,27,30] [] 0 0 (by decide)
  have XsR:=zp true [7,14,21] [] 0 0 (by decide)
  have XsS:=zp true [21,22,41] [] 0 0 (by decide)
  have XsT:=zp true [7,55] [32] 0 1 (by decide)
  have XsU:=zp false [17,23,39] [] 0 0 (by decide)
  have XsV:=zp true [7,26,41] [] 0 0 (by decide)
  have XsW:=zp true [21,31,59] [] 0 0 (by decide)
  have XsX:=zb 38 3 (by decide)
  have XsY:=zp false [3,23,51] [] 0 0 (by decide)
  have XsZ:=zp true [21,26] [32] 0 1 (by decide)
  have Xta:=zp true [11,26,59] [] 0 0 (by decide)
  have Xtb:=zp true [26,31,59] [] 0 0 (by decide)
  have Xtc:=zb 53 0 (by decide)
  have Xtd:=zp false [15,20,53] [] 0 0 (by decide)
  have Xte:=zp true [22,59] [32] 0 1 (by decide)
  have Xtf:=zp true [19,21,26] [] 0 0 (by decide)
  have Xtg:=zc 6 (by decide)
  have Xth:=zp false [15,29,33] [] 0 0 (by decide)
  have Xti:=zp true [7,19,55] [] 0 0 (by decide)
  have Xtj:=zp true [21,26,31] [] 0 0 (by decide)
  have Xtk:=zp false [23,27] [46] 0 1 (by decide)
  have Xtl:=zp true [11,38] [32] 0 1 (by decide)
  have Xtm:=zp false [17,29,63] [] 0 0 (by decide)
  have Xtn:=zp true [7,38,41] [] 0 0 (by decide)
  have Xto:=zp true [21,35,55] [] 0 0 (by decide)
  have Xtp:=zb 26 2 (by decide)
  have Xtq:=zp false [39,54] [46] 0 1 (by decide)
  have Xtr:=zb 31 2 (by decide)
  have Xts:=zp true [14,26] [16] 1 0 (by decide)
  have Xtt:=zp false [23,27,29] [] 0 0 (by decide)
  have Xtu:=zp true [11,19,21] [] 0 0 (by decide)
  have Xtv:=zp true [21,38,59] [] 0 0 (by decide)
  have Xtw:=zb 42 3 (by decide)
  have Xtx:=zp false [6,15,63] [] 0 0 (by decide)
  have Xty:=zp true [21,35] [16] 1 0 (by decide)
  have Xtz:=zp true [14,21,31] [] 0 0 (by decide)
  have XtA:=zl 31 1 [30,29,27,23,63] (by decide)
  have XtB:=zp true [26,55,59] [] 0 0 (by decide)
  have XtC:=zb 55 4 (by decide)
  have XtD:=zp false [15,23,53] [] 0 0 (by decide)
  have XtE:=zp true [38,41] [32] 0 1 (by decide)
  have XtF:=zp true [19,21,47] [] 0 0 (by decide)
  have XtG:=zp false [15,63] [46] 0 1 (by decide)
  have XtH:=zp true [7,11] [32] 0 1 (by decide)
  have XtI:=zp false [15,39,57] [] 0 0 (by decide)
  have XtJ:=zp true [7,21,38] [] 0 0 (by decide)
  have XtK:=zl 28 1 [29,30,24,20,60] (by decide)
  have XtL:=zp true [21,26,55] [] 0 0 (by decide)
  have XtM:=zb 33 5 (by decide)
  have XtN:=zp false [3,17,18] [] 0 0 (by decide)
  have XtO:=zp true [14,38] [32] 0 1 (by decide)
  have XtP:=zp false [23,29,51] [] 0 0 (by decide)
  have XtQ:=zp true [11,21,35] [] 0 0 (by decide)
  have XtR:=zu 30 1 [28,26,14] (by decide)
  have XtS:=zp true [21,47,55] [] 0 0 (by decide)
  have XtT:=zb 47 1 (by decide)
  have XtU:=zp false [15,17,27] [] 0 0 (by decide)
  have XtV:=zp true [21,47] [16] 1 0 (by decide)
  have XtW:=zp true [14,21,47] [] 0 0 (by decide)
  have XtX:=zp false [15,17] [46] 0 1 (by decide)
  have XtY:=zc 8 (by decide)
  have XtZ:=zp false [15,24,29] [] 0 0 (by decide)
  have Xua:=zp true [47,59] [32] 0 1 (by decide)
  have Xub:=zp true [21,22,31] [] 0 0 (by decide)
  have Xuc:=zp true [7,38] [32] 0 1 (by decide)
  have Xud:=zp false [17,18,51] [] 0 0 (by decide)
  have Xue:=zp true [7,21,59] [] 0 0 (by decide)
  have Xuf:=zp true [21,31,41] [] 0 0 (by decide)
  have Xug:=zp false [23,63] [46] 0 1 (by decide)
  have Xuh:=zb 35 3 (by decide)
  have Xui:=zp false [3,18,51] [] 0 0 (by decide)
  have Xuj:=zp true [14,59] [32] 0 1 (by decide)
  have Xuk:=zp false [23,39,51] [] 0 0 (by decide)
  have Xul:=zp true [11,21,59] [] 0 0 (by decide)
  have Xum:=zp false [15,17,63] [] 0 0 (by decide)
  have Xun:=zp true [22,38] [32] 0 1 (by decide)
  have Xuo:=zp true [14,26,55] [] 0 0 (by decide)
  have Xup:=zp false [15,27,57] [] 0 0 (by decide)
  have Xuq:=zp true [7,14,41] [] 0 0 (by decide)
  have Xur:=zp true [21,22,47] [] 0 0 (by decide)
  have Xus:=zp false [18,23] [46] 0 1 (by decide)
  have Xut:=zp true [7,59] [32] 0 1 (by decide)
  have Xuu:=zp false [17,23,51] [] 0 0 (by decide)
  have Xuv:=zp true [7,26,55] [] 0 0 (by decide)
  have Xuw:=zp true [21,35,38] [] 0 0 (by decide)
  have Xux:=zp false [29,53] [40] 1 0 (by decide)
  have Xuy:=zp false [3,27,63] [] 0 0 (by decide)
  have Xuz:=zp true [21,31] [16] 0 0 (by decide)
  have XuA:=zp true [11,31,59] [] 0 0 (by decide)
  have XuB:=zp true [26,35,55] [] 0 0 (by decide)
  have XuC:=zb 55 0 (by decide)
  have XuD:=zp false [15,20,63] [] 0 0 (by decide)
  have XuE:=zp true [26,38] [32] 0 1 (by decide)
  have XuF:=zp true [19,21,31] [] 0 0 (by decide)
  have XuG:=zb 62 2 (by decide)
  have XuH:=zp false [15,29,51] [] 0 0 (by decide)
  have XuI:=zp true [7,21,22] [] 0 0 (by decide)
  have XuJ:=zp true [21,26,35] [] 0 0 (by decide)
  have XuK:=zp false [23,29] [40] 1 0 (by decide)
  have XuL:=zp true [14,19] [32] 0 1 (by decide)
  have XuM:=zp false [18,23,39] [] 0 0 (by decide)
  have XuN:=zp true [7,41,47] [] 0 0 (by decide)
  have XuO:=zp true [21,35,59] [] 0 0 (by decide)
  have XuP:=zb 26 4 (by decide)
  have XuQ:=zb 31 4 (by decide)
  have XuR:=zp false [3,15,23] [] 0 0 (by decide)
  have XuS:=zp true [14,26] [32] 0 1 (by decide)
  have XuT:=zp false [23,27,39] [] 0 0 (by decide)
  have XuU:=zp true [11,21,22] [] 0 0 (by decide)
  have XuV:=zu 30 1 [31,28,26] (by decide)
  have XuW:=zp true [21,41,47] [] 0 0 (by decide)
  have XuX:=zb 42 4 (by decide)
  have XuY:=zp false [15,17,20] [] 0 0 (by decide)
  have XuZ:=zp true [21,35] [32] 0 1 (by decide)
  have Xva:=zp true [14,21,35] [] 0 0 (by decide)
  have Xvb:=zp false [6,15] [46] 0 1 (by decide)
  have Xvc:=zb 59 0 (by decide)
  have Xvd:=zp false [15,23,54] [] 0 0 (by decide)
  have Xve:=zp true [38,47] [32] 0 1 (by decide)
  have Xvf:=zp true [19,21,55] [] 0 0 (by decide)
  have Xvg:=zp false [17,18] [46] 0 1 (by decide)
  have Xvh:=zp true [7,14] [32] 0 1 (by decide)
  have Xvi:=zp false [15,57,63] [] 0 0 (by decide)
  have Xvj:=zp true [7,21,41] [] 0 0 (by decide)
  have Xvk:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xvl:=zp true [21,26,59] [] 0 0 (by decide)
  have Xvm:=zp false [23,53] [40] 1 0 (by decide)
  have Xvn:=zb 34 5 (by decide)
  have Xvo:=zp false [3,17,23] [] 0 0 (by decide)
  have Xvp:=zp true [14,41] [32] 0 1 (by decide)
  have Xvq:=zp false [23,29,53] [] 0 0 (by decide)
  have Xvr:=zp true [11,21,41] [] 0 0 (by decide)
  have Xvs:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xvt:=zp true [21,47,59] [] 0 0 (by decide)
  have Xvu:=zb 47 2 (by decide)
  have Xvv:=zp false [15,17,29] [] 0 0 (by decide)
  have Xvw:=zp true [21,47] [32] 0 1 (by decide)
  have Xvx:=zp true [14,21,55] [] 0 0 (by decide)
  have Xvy:=zp false [15,20] [40] 1 0 (by decide)
  have Xvz:=zb 59 3 (by decide)
  have XvA:=zp false [15,24,57] [] 0 0 (by decide)
  have XvB:=zp true [7,11,21] [] 0 0 (by decide)
  have XvC:=zp true [21,22,35] [] 0 0 (by decide)
  have XvD:=zp true [7,41] [16] 1 0 (by decide)
  have XvE:=zp false [17,20,63] [] 0 0 (by decide)
  have XvF:=zp true [7,22,26] [] 0 0 (by decide)
  have XvG:=zp true [21,31,47] [] 0 0 (by decide)
  have XvH:=zp false [27,54] [46] 0 1 (by decide)
  have XvI:=zb 38 0 (by decide)
  have XvJ:=zp false [3,23,27] [] 0 0 (by decide)
  have XvK:=zp true [19,21] [16] 1 0 (by decide)
  have XvL:=zp false [23,39,63] [] 0 0 (by decide)
  have XvM:=zp true [11,26,47] [] 0 0 (by decide)
  have XvN:=zp true [22,47,55] [] 0 0 (by decide)
  have XvO:=zb 47 5 (by decide)
  have XvP:=zp false [15,20,23] [] 0 0 (by decide)
  have XvQ:=zp true [22,47] [32] 0 1 (by decide)
  have XvR:=zp true [14,38,59] [] 0 0 (by decide)
  have XvS:=zp false [15,29] [46] 0 1 (by decide)
  have XvT:=zc 7 (by decide)
  have XvU:=zp false [15,27,63] [] 0 0 (by decide)
  have XvV:=zp true [7,19,21] [] 0 0 (by decide)
  have XvW:=zp true [21,22,55] [] 0 0 (by decide)
  have XvX:=zp true [11,14] [32] 0 1 (by decide)
  have XvY:=zp false [17,23,63] [] 0 0 (by decide)
  have XvZ:=zp true [7,31,41] [] 0 0 (by decide)
  have Xwa:=zp true [21,35,41] [] 0 0 (by decide)
  have Xwb:=zb 25 1 (by decide)
  have Xwc:=zp false [29,63] [46] 0 1 (by decide)
  have Xwd:=zb 41 1 (by decide)
  have Xwe:=zp false [6,15,23] [] 0 0 (by decide)
  have Xwf:=zp true [21,31] [16] 1 0 (by decide)
  have Xwg:=zp true [14,19,21] [] 0 0 (by decide)
  have Xwh:=zp true [26,38,55] [] 0 0 (by decide)
  have Xwi:=zb 55 2 (by decide)
  have Xwj:=zp false [15,23,27] [] 0 0 (by decide)
  have Xwk:=zp true [26,55] [16] 1 0 (by decide)
  have Xwl:=zp true [19,21,35] [] 0 0 (by decide)
  have Xwm:=zp false [15,54] [46] 0 1 (by decide)
  have Xwn:=zb 62 3 (by decide)
  have Xwo:=zp false [15,29,53] [] 0 0 (by decide)
  have Xwp:=zp true [7,21,26] [] 0 0 (by decide)
  have Xwq:=zp true [21,26,38] [] 0 0 (by decide)
  have Xwr:=zp true [14,21] [16] 1 0 (by decide)
  have Xws:=zp false [18,23,51] [] 0 0 (by decide)
  have Xwt:=zp true [7,41,55] [] 0 0 (by decide)
  have Xwu:=zp true [21,38,41] [] 0 0 (by decide)
  have Xwv:=zb 29 5 (by decide)
  have Xww:=zb 31 5 (by decide)
  have Xwx:=zp false [3,15,39] [] 0 0 (by decide)
  have Xwy:=zp true [14,31] [32] 0 1 (by decide)
  have Xwz:=zp false [23,27,54] [] 0 0 (by decide)
  have XwA:=zp true [11,21,26] [] 0 0 (by decide)
  have XwB:=zu 30 1 [31,28,14] (by decide)
  have XwC:=zp true [21,41,55] [] 0 0 (by decide)
  have XwD:=zb 42 5 (by decide)
  have XwE:=zp false [15,17,23] [] 0 0 (by decide)
  have XwF:=zp true [21,41] [16] 1 0 (by decide)
  have XwG:=zp true [14,21,38] [] 0 0 (by decide)
  have XwH:=zb 59 1 (by decide)
  have XwI:=zp false [15,23,63] [] 0 0 (by decide)
  have XwJ:=zp true [38,55] [32] 0 1 (by decide)
  have XwK:=zp true [19,21,59] [] 0 0 (by decide)
  have XwL:=zp false [17,23] [40] 1 0 (by decide)
  have XwM:=zp true [7,22] [32] 0 1 (by decide)
  have XwN:=zp false [17,18,23] [] 0 0 (by decide)
  have XwO:=zp true [7,21,47] [] 0 0 (by decide)
  have XwP:=zl 28 1 [29,30,20,12,60] (by decide)
  have XwQ:=zp true [21,31,35] [] 0 0 (by decide)
  have XwR:=zp false [23,54] [40] 1 0 (by decide)
  have XwS:=zb 35 0 (by decide)
  have XwT:=zp false [3,17,51] [] 0 0 (by decide)
  have XwU:=zp true [14,47] [32] 0 1 (by decide)
  have XwV:=zp true [11,21,47] [] 0 0 (by decide)
  have XwW:=zp true [21,55,59] [] 0 0 (by decide)
  have XwX:=zb 47 3 (by decide)
  have XwY:=zp false [15,17,53] [] 0 0 (by decide)
  have XwZ:=zp true [22,26] [32] 0 1 (by decide)
  have Xxa:=zp true [14,21,59] [] 0 0 (by decide)
  have Xxb:=zp false [15,23] [40] 1 0 (by decide)
  have Xxc:=zb 59 4 (by decide)
  have Xxd:=zp false [15,27,29] [] 0 0 (by decide)
  have Xxe:=zp true [7,11,41] [] 0 0 (by decide)
  have Xxf:=zp true [21,22,38] [] 0 0 (by decide)
  have Xxg:=zp true [7,41] [32] 0 1 (by decide)
  have Xxh:=zp false [17,23,29] [] 0 0 (by decide)
  have Xxi:=zp true [7,22,41] [] 0 0 (by decide)
  have Xxj:=zp true [21,31,55] [] 0 0 (by decide)
  have Xxk:=zp false [27,63] [46] 0 1 (by decide)
  have Xxl:=zb 38 2 (by decide)
  have Xxm:=zp false [3,23,39] [] 0 0 (by decide)
  have Xxn:=zp true [19,21] [32] 0 1 (by decide)
  have Xxo:=zp false [23,54,63] [] 0 0 (by decide)
  have Xxp:=zp true [11,26,55] [] 0 0 (by decide)
  have Xxq:=zp true [26,31,55] [] 0 0 (by decide)
  have Xxr:=zb 48 0 (by decide)
  have Xxs:=zp false [15,20,29] [] 0 0 (by decide)
  have Xxt:=zp true [22,55] [32] 0 1 (by decide)
  have Xxu:=zp true [19,21,22] [] 0 0 (by decide)
  have Xxv:=zp false [15,30] [40] 1 0 (by decide)
  have Xxw:=zb 62 0 (by decide)
  have Xxx:=zp false [15,29,30] [] 0 0 (by decide)
  have Xxy:=zp true [7,19,41] [] 0 0 (by decide)
  have Xxz:=zp true [21,22,59] [] 0 0 (by decide)
  have XxA:=zp false [23,27] [40] 1 0 (by decide)
  have XxB:=zp true [11,21] [32] 0 1 (by decide)
  have XxC:=zp false [17,27,39] [] 0 0 (by decide)
  have XxD:=zp true [7,35,41] [] 0 0 (by decide)
  have XxE:=zp true [21,35,47] [] 0 0 (by decide)
  have XxF:=zb 26 0 (by decide)
  have XxG:=zb 41 2 (by decide)
  have XxH:=zp false [6,15,39] [] 0 0 (by decide)
  have XxI:=zp true [21,31] [32] 0 0 (by decide)
  have XxJ:=zp true [14,21,22] [] 0 0 (by decide)
  have XxK:=zp true [26,41,55] [] 0 0 (by decide)
  have XxL:=zb 55 3 (by decide)
  have XxM:=zp false [15,23,29] [] 0 0 (by decide)
  have XxN:=zp true [26,55] [32] 0 1 (by decide)
  have XxO:=zp true [19,21,38] [] 0 0 (by decide)
  have XxP:=zp false [15,63] [40] 0 0 (by decide)
  have XxQ:=zb 62 4 (by decide)
  have XxR:=zp false [15,29,57] [] 0 0 (by decide)
  have XxS:=zp true [7,21,31] [] 0 0 (by decide)
  have XxT:=zl 27 1 [26,31,19,11,59] (by decide)
  have XxU:=zp true [21,26,41] [] 0 0 (by decide)
  have XxV:=zu 35 1 [34,39,51] (by decide)
  have XxW:=zp false [23,39] [40] 1 0 (by decide)
  have XxX:=zp true [14,21] [32] 0 1 (by decide)
  have XxY:=zp false [20,23,63] [] 0 0 (by decide)
  have XxZ:=zp true [7,41,59] [] 0 0 (by decide)
  have Xya:=zp true [21,38,47] [] 0 0 (by decide)
  have Xyb:=zp false [39,63] [46] 0 1 (by decide)
  have Xyd:=zu 3 1 [1,7,11] (by decide)
  have Xye:=zs 7 (by decide)
  have Xyh:=zu 5 1 [4,13,21] (by decide)
  have Xyi:=zu 6 0 [4,14,38] (by decide)
  have Xyk:=zu 3 1 [1,11,35] (by decide)
  have Xyl:=zu 7 0 [6,3,39] (by decide)
  have Xyo:=zs 2 (by decide)
  have Xyp:=zu 5 1 [7,13,21] (by decide)
  have Xyq:=zu 6 1 [7,4,38] (by decide)
  have Xys:=zu 7 0 [5,23,39] (by decide)
  have Xyv:=zu 5 1 [1,13,37] (by decide)
  have Xyw:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xyx:=zu 6 1 [4,14,38] (by decide)
  have Xyz:=zl 3 1 [2,1,11,19,35] (by decide)
  have XyB:=zl 5 0 [4,7,13,21,37] (by decide)
  have XyD:=zu 6 0 [7,2,38] (by decide)
  have XyE:=zu 3 1 [2,7,35] (by decide)
  have XyG:=zu 3 1 [1,7,19] (by decide)
  have XyH:=zu 7 0 [6,5,3] (by decide)
  have XyK:=zl 2 1 [3,6,10,18,34] (by decide)
  have XyL:=zu 6 0 [2,14,38] (by decide)
  have XyN:=zu 3 1 [7,11,19] (by decide)
  have XyO:=zu 7 0 [6,23,39] (by decide)
  have XyS:=zu 6 1 [7,2,14] (by decide)
  have XyT:=zl 3 1 [2,1,7,11,19] (by decide)
  have XyU:=zu 7 0 [3,23,39] (by decide)
  have XyW:=zl 3 0 [2,1,11,19,35] (by decide)
  have XyY:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xza:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xzb:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xzc:=zu 3 1 [1,7,35] (by decide)
  have Xzd:=zu 7 0 [6,5,23] (by decide)
  have Xze:=zs 1 (by decide)
  have Xzh:=zu 5 1 [7,1,13] (by decide)
  have Xzj:=zu 3 1 [7,11,35] (by decide)
  have Xzk:=zu 7 0 [5,3,23] (by decide)
  have Xzo:=zu 5 1 [7,21,37] (by decide)
  have Xzp:=zu 6 1 [7,2,38] (by decide)
  have Xzs:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xzu:=zu 3 1 [2,7,11] (by decide)
  have Xzx:=zu 5 1 [4,7,13] (by decide)
  have Xzy:=zl 6 1 [7,2,14,22,38] (by decide)
  have XzA:=zu 3 1 [1,11,19] (by decide)
  have XzB:=zu 7 0 [6,3,23] (by decide)
  have XzF:=zu 5 1 [7,1,21] (by decide)
  have XzG:=zu 3 0 [1,11,35] (by decide)
  have XzH:=zu 6 1 [7,4,14] (by decide)
  have XzJ:=zu 3 1 [7,19,35] (by decide)
  have XzK:=zu 7 0 [5,3,39] (by decide)
  have XzO:=zu 5 1 [1,13,21] (by decide)
  have XzP:=zu 6 1 [7,14,38] (by decide)
  have XzQ:=zl 3 1 [2,1,7,19,35] (by decide)
  have XzS:=zu 6 0 [7,4,38] (by decide)
  have XzT:=zu 3 1 [2,7,19] (by decide)
  have XzX:=zu 5 1 [4,7,37] (by decide)
  have XzY:=zu 3 1 [2,19,35] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u38 := (R u102 (zs 37 (by decide)) 102)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u62 := (R u126 (zs 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xag:=bk43.1.1.2.1.2.2
  have Xan:=bk1.2.1.2.2.1.2
  have Xaq:=bk107.1.1.2.2.1.2
  have XaW:=bk43.1.1.2.2.1.2
  have Xbc:=bk65.2.1.2.2.1.1
  have Xbf:=bk107.1.1.2.2.1.1
  have Xbv:=bk109.1.1.2.2.2.2
  have XbU:=bk65.2.1.2.2.1.2
  have XbX:=bk107.1.1.2.2.2.2
  have XcB:=bk1.2.1.2.2.1.1
  have XcE:=bk107.1.1.2.1.2.2
  have XcL:=bk65.2.1.2.2.2.1
  have XcO:=bk107.1.1.2.2.2.1
  have Xdu:=bk113.2.1.2.2.1
  have Xdv:=bk43.2.2.2.2.2.1
  have Xdx:=bk107.2.1.2.2.2.2
  have XdB:=bk107.2.2.1.2.1.2
  have XdE:=bk107.1.1.2.1.1
  have XdF:=bk43.2.1.1.1.1
  have XdG:=bk113.1.1.1.2.2.1
  have XdL:=bk43.2.1.2.2.1.1
  have XdN:=bk107.2.2.1.2.2.2
  have XdP:=bk107.2.2.1.1.1
  have XdQ:=bk113.2.1.2.2.2.1
  have XdS:=bk65.2.2.2.2.1.2
  have XdX:=bk107.1.1.1.2.2.2
  have XdY:=bk43.2.1.1.2.1.2
  have XdZ:=bk113.1.2.1.1.1
  have Xec:=bk65.1.2.2.2.2.2
  have Xed:=bk43.2.1.2.2.1.2
  have Xeh:=bk45.1.2.2.1.2.2
  have Xel:=bk107.1.2.1.2.1.1
  have Xeq:=bk107.1.2.2.2.1.2
  have Xev:=bk107.2.1.2.1.2.2
  have Xez:=bk45.1.2.1.2.1
  have XeC:=bk43.1.1.1.2.2.1
  have XeI:=bk107.1.2.2.1.2.2
  have XeJ:=bk113.2.1.1.1.1
  have XeO:=bk113.2.1.1.1.2.1
  have XeP:=bk107.2.2.2.2.1.1
  have XeR:=bk107.2.1.2.2.1.2
  have XeS:=bk49.2.2.1.1.2.2
  have XeW:=bk107.2.2.1.1.2.2
  have XeZ:=bk107.1.1.2.1.2.1
  have Xfa:=bk43.1.2.2.2.1.1
  have Xfb:=bk113.1.1.1.1.2.2
  have Xff:=bk1.1.2.2.2.1.2
  have Xfg:=bk43.2.1.2.1.1
  have Xfk:=bk45.1.2.2.2.2.1
  have Xfo:=bk43.1.2.1.1.2.1
  have Xfu:=bk113.1.1.2.2.2.2
  have Xfx:=bk65.2.1.1.1.1
  have Xfy:=bk43.2.1.1.2.2.2
  have XfC:=bk45.1.2.2.1.2.1
  have XfG:=bk107.1.2.1.2.1.2
  have XfL:=bk107.2.1.1.1.1
  have XfM:=bk49.1.2.1.1.2.2
  have XfQ:=bk107.2.1.2.1.2.1
  have XfU:=bk45.2.1.1.2.2.2
  have XfX:=bk107.1.1.1.1.1
  have Xgd:=bk107.1.2.2.1.1
  have Xge:=bk113.1.2.2.2.2.2
  have Xgi:=bk43.2.1.2.1.2.2
  have Xgk:=bk107.2.2.2.1.2.2
  have Xgm:=bk107.2.1.1.2.2.2
  have Xgn:=bk113.2.2.1.1.1
  have Xgr:=bk107.2.2.1.1.2.1
  have Xgu:=bk107.1.1.1.2.1.2
  have Xgv:=bk43.1.2.1.2.2.2
  have Xgw:=bk113.1.1.2.1.2.2
  have XgA:=bk65.1.2.2.2.1.2
  have XgB:=bk43.2.1.2.2.2.1
  have XgF:=bk45.1.2.2.2.1
  have XgJ:=bk107.1.2.1.1.2.1
  have XgO:=bk107.1.2.2.2.2.1
  have XgP:=bk113.1.1.2.2.2.1
  have XgU:=bk43.2.1.1.2.2.1
  have XgY:=bk45.1.2.1.2.2.2
  have Xhb:=bk43.1.1.1.1.1
  have Xhg:=bk107.1.2.2.2.1.1
  have Xhh:=bk113.1.2.1.2.2.1
  have Xhk:=bk107.2.1.2.2.1.1
  have Xhr:=bk107.1.1.1.1.2.1
  have Xhx:=bk107.2.1.1.2.1.1
  have Xhy:=bk113.1.2.1.2.1
  have Xhz:=bk43.2.2.2.2.1.2
  have XhC:=bk43.2.1.2.1.2.1
  have XhE:=bk107.2.2.2.1.2.1
  have XhG:=bk107.2.1.1.2.2.1
  have XhH:=bk113.2.2.1.2.2.1
  have XhO:=bk107.1.1.1.2.2.1
  have XhP:=bk43.1.2.1.2.2.1
  have XhQ:=bk113.1.1.2.1.2.1
  have XhR:=bk113.2.2.2.1.2.1
  have XhU:=bk65.1.2.2.2.2.1
  have XhV:=bk43.2.1.2.2.2.2
  have XhY:=bk45.2.1.1.1.1
  have Xib:=bk107.1.2.1.1.2.2
  have Xig:=bk107.1.2.2.2.2.2
  have Xih:=bk113.1.2.1.1.2.2
  have Xil:=bk43.2.2.1.1.1
  have Xip:=bk45.1.2.1.2.2.1
  have Xis:=bk43.1.1.1.1.2.2
  have Xiy:=bk107.1.2.2.1.2.1
  have Xiz:=bk113.1.2.2.1.2.2
  have XiC:=bk107.2.1.2.2.2.1
  have XiG:=bk45.2.2.1.1.2.1
  have XiJ:=bk107.1.1.1.1.2.2
  have XiK:=bk43.1.2.2.2.1.2
  have XiL:=bk113.1.1.1.2.1
  have XiP:=bk107.1.2.1.2.2.1
  have XiQ:=bk49.2.1.2.1.1
  have XiR:=bk43.2.2.2.1.2.1
  have XiX:=bk65.1.1.2.1.2.2
  have Xja:=bk1.1.2.1.1.2.1
  have Xjc:=bk65.2.1.1.2.1.1
  have Xjg:=bk65.1.1.2.1.1
  have Xji:=bk1.2.1.1.2.2.1
  have Xjk:=bk65.2.1.1.2.1.2
  have Xjo:=bk65.1.2.1.1.1
  have Xjq:=bk65.2.1.2.1.2.2
  have Xjs:=bk65.2.1.1.2.2.1
  have Xjy:=bk65.2.1.2.1.1
  have XjA:=bk65.2.1.1.1.2.2
  have XjF:=bk113.1.1.1.1.2.1
  have XjI:=bk49.1.2.2.1.2.1
  have XjO:=bk45.1.1.1.2.2.1
  have XjQ:=bk113.2.1.2.1.2.2
  have Xka:=bk113.1.1.2.1.1
  have Xkc:=bk49.2.2.1.2.1
  have Xkh:=bk109.2.2.2.1.1
  have Xkj:=bk113.1.2.1.2.2.2
  have Xkq:=bk109.1.1.1.2.1
  have Xkt:=bk113.2.1.1.2.2.2
  have XkA:=bk109.1.2.1.2.2.2
  have XkJ:=bk113.2.1.2.2.2.2
  have Xla:=bk109.1.2.1.1.2
  have Xlh:=bk49.1.2.1.2.2.2
  have Xlm:=bk113.2.2.2.1.2.2
  have Xlq:=bk49.2.1.2.1.2.1
  have Xls:=bk109.1.2.1.1.1
  have Xlu:=bk1.2.2.2.2.1.2
  have XlH:=bk107.1.2.1.2.2.2
  have XlY:=bk65.2.2.2.1.2.1
  have Xmc:=bk109.2.1.1.2.1
  have Xml:=bk113.2.2.1.2.1
  have Xms:=bk109.1.1.1.1.2
  have XmB:=bk109.1.2.2.1.1
  have XmI:=bk113.1.2.1.1.2.1
  have XmX:=bk107.2.2.1.2.2.1
  have XmY:=bk1.1.2.2.2.2.1
  have Xna:=bk109.2.1.2.1.1
  have Xng:=bk49.1.2.1.2.2.1
  have XnB:=bk113.1.1.2.2.1
  have XnG:=bk45.2.2.2.2.1.2
  have XnI:=bk113.1.2.2.1.1
  have XnP:=bk113.2.1.2.1.2.1
  have XnT:=bk43.2.2.2.1.1
  have XnV:=bk109.2.1.1.2.2.2
  have Xoa:=bk107.1.1.1.2.1.1
  have Xom:=bk113.1.2.2.2.2.1
  have XoE:=bk109.1.2.1.2.2.1
  have XoK:=bk113.1.1.1.1.1
  have XoV:=bk45.1.2.2.1.1
  have Xpc:=bk1.1.2.2.2.2.2
  have Xpl:=bk49.1.2.1.2.1
  have Xpr:=bk113.2.2.2.2.1.2
  have Xpu:=bk107.2.1.2.1.1
  have Xpw:=bk49.2.1.1.2.2.2
  have Xpy:=bk65.2.2.2.2.2.1
  have XpJ:=bk107.2.1.1.2.1.2
  have XpM:=bk113.1.1.1.2.2.2
  have XpR:=bk49.2.1.2.2.2.2
  have XpU:=bk109.2.2.2.1.2.1
  have XpV:=bk113.1.2.2.1.2.1
  have Xqd:=bk113.2.1.2.1.1
  have Xqg:=bk43.2.2.2.2.2.2
  have Xqj:=bk109.2.1.1.1.2
  have Xql:=bk43.1.1.2.2.1.1
  have Xqy:=bk113.1.2.2.2.1
  have XqJ:=bk109.1.2.1.2.1
  have XqW:=bk109.1.1.2.2.2.1
  have Xrl:=bk107.2.1.1.1.2.1
  have Xrq:=bk49.1.2.2.1.2.2
  have Xrv:=bk113.2.2.2.2.2.2
  have Xry:=bk49.2.1.1.1.2.1
  have XrA:=bk65.2.2.2.2.2.2
  by_cases h93 : (∃ i, (z i).2.val=28 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
    have u29 := (R u93 (zs 28 (by decide)) 93)
    have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
    have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
    have u74 := (R (R (R (R u78 (R Xdo u77 77) 78) u80 80) u94 94) u110 110)
    have u70 := (R (R (R (R u78 (R Xdp u77 77) 78) u80 80) u94 94) u110 110)
    have u66 := (R u74 (R u70 (R u65 (zu 1 1 [0,5,9] (by decide)) 65) 70) 74)
    have u6 := (R u70 XiT 70)
    have u69 := (R u102 (R u78 (R u70 XiU 70) 78) 102)
    have u72 := (R u102 (R u78 (R u70 XiV 70) 78) 102)
    have u86 := (R u102 (R u78 (R u70 XiW 70) 78) 102)
    have u10 := (R u74 Xdq 74)
    have good : Claims4 f s13530 := ⟨⟨⟨⟨⟨XiX,(R u102 (R u70 Xdr 70) 102),XrN,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64)⟩,⟨(R (R Xds u16 16) u47 47),(R u107 Xdt 107),(R XrO u87 87),(R (R XrP u64 64) u94 94)⟩,⟨(R (R (R Xab u72 72) u86 86) u87 87),Xdu,(R XrQ u86 86),(R (R (R Xab u72 72) u86 86) u87 87)⟩,⟨(R u63 Xac 63),(R u63 Xdv 63),(R XrR u86 86),(R u63 Xac 63)⟩⟩,⟨⟨XiY,Xdw,XrS,(R (R XrT u16 16) u80 80)⟩,⟨XrU,Xdx,(R XrV u86 86),XrU⟩,⟨XrW,Xdy,(R XrX u86 86),XrW⟩,⟨(R (R Xad u80 80) u94 94),Xdz,XrY,(R (R Xad u80 80) u94 94)⟩⟩,⟨⟨(R (R XiZ u69 69) u87 87),(R u102 XdA 102),XrZ,(R (R Xsa u16 16) u80 80)⟩,⟨Xae,(R u109 XdB 109),Xsb,Xae⟩,⟨Xaf,(R u63 XdC 63),(R Xsc u86 86),Xaf⟩,⟨Xag,(R u126 XdD 126),(R (R (R Xsd u16 16) u64 64) u80 80),Xag⟩⟩,⟨⟨XdE,XdF,Xse,(R (R (R (R Xsf u16 16) u64 64) u80 80) u94 94)⟩,⟨Xah,XdG,(R (R Xsg u72 72) u86 86),Xah⟩,⟨(R Xai u90 90),XdH,(R Xsh u86 86),(R Xai u90 90)⟩,⟨Xaj,XdI,Xsi,Xaj⟩⟩⟩,⟨⟨⟨Xja,(R XdJ u47 47),Xaa,(R (R (R Xsj u16 16) u64 64) u80 80)⟩,⟨(R (R XdK u77 77) u80 80),XdL,Xsk,(R Xsl u94 94)⟩,⟨(R u93 Xsm 93),XdM,(R Xsn u86 86),(R u93 Xsm 93)⟩,⟨Xak,XdN,(R Xso u86 86),Xak⟩⟩,⟨⟨(R (R Xjb u66 66) u72 72),XdO,Xsp,(R (R Xsq u16 16) u80 80)⟩,⟨Xal,XdP,(R Xsr u86 86),Xal⟩,⟨(R u26 Xam 26),XdQ,(R Xss u86 86),(R u26 Xam 26)⟩,⟨(R u49 Xan 49),XdR,(R (R Xst u16 16) u80 80),(R u49 Xan 49)⟩⟩,⟨⟨(R u74 XdS 74),(R XdT u72 72),Xsu,(R (R Xsv u16 16) u80 80)⟩,⟨Xao,(R (R XdU u47 47) u64 64),Xsw,Xao⟩,⟨Xap,(R XdV u87 87),(R (R Xsx u86 86) u87 87),Xap⟩,⟨Xaq,(R u126 XdW 126),Xsy,Xaq⟩⟩,⟨⟨XdX,XdY,(R Xsz u72 72),XsA⟩,⟨Xar,XdZ,(R (R XsB u72 72) u86 86),Xar⟩,⟨(R (R (R u93 (R XsC u77 77) 93) u94 94) u125 125),Xea,(R XsD u86 86),(R (R (R u93 (R XsC u77 77) 93) u94 94) u125 125)⟩,⟨Xas,Xeb,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Xas⟩⟩⟩,⟨⟨⟨Xjc,(zu 38 1 [39,36,6] (by decide)),XsE,XsF⟩,⟨(R u113 Xec 113),Xed,XsG,(R (R XsH u64 64) u94 94)⟩,⟨(R u26 Xat 26),Xee,(R XsI u86 86),(R u26 Xat 26)⟩,⟨Xau,(R Xef u64 64),(R XsJ u87 87),Xau⟩⟩,⟨⟨Xjd,Xeg,XsK,(R (R XsL u16 16) u80 80)⟩,⟨Xav,Xeh,(R XsM u87 87),Xav⟩,⟨Xaw,(R u126 (R u102 Xei 102) 126),(R XsN u87 87),Xaw⟩,⟨Xax,(R u126 (R (R (R Xej u94 94) u110 110) u125 125) 126),(R (R XsO u16 16) u80 80),Xax⟩⟩,⟨⟨(R (R u74 (R Xek u66 66) 74) u90 90),(R u109 Xel 109),XsP,(R (R XsQ u16 16) u80 80)⟩,⟨Xay,(R (R (R Xem u16 16) u47 47) u64 64),(R (R XsR u72 72) u86 86),Xay⟩,⟨Xaz,Xen,(R (R XsS u86 86) u87 87),Xaz⟩,⟨XaA,Xeo,(zp false [17,53] [40] 1 0 (by decide)),XaA⟩⟩,⟨⟨(R (R Xep u10 10) u16 16),Xeq,(R XsT u72 72),XsU⟩,⟨XaB,(R u113 Xer 113),(R XsV u72 72),XaB⟩,⟨XaC,(R u126 Xes 126),(R XsW u86 86),XaC⟩,⟨(R u109 (R u102 XaD 102) 109),Xet,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u109 (R u102 XaD 102) 109)⟩⟩⟩,⟨⟨⟨Xje,Xeu,XsX,XsY⟩,⟨(R (R (R XaE u66 66) u86 86) u90 90),Xev,(R XsZ u86 86),(R (R (R XaE u66 66) u86 86) u90 90)⟩,⟨(R u26 XaF 26),Xew,Xta,(R u26 XaF 26)⟩,⟨(R (R XaG u16 16) u64 64),Xex,Xtb,(R (R XaG u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Xjf u69 69) u72 72) u87 87),(R u102 Xey 102),Xtc,(R (R Xtd u16 16) u80 80)⟩,⟨XaH,Xez,(R Xte u87 87),XaH⟩,⟨(R u26 XaI 26),XeA,(R Xtf u86 86),(R u26 XaI 26)⟩,⟨XaJ,(R (R u63 (R XeB u47 47) 63) u64 64),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),XaJ⟩⟩,⟨⟨XeC,(R XeD u10 10),Xtg,(R (R (R Xth u16 16) u80 80) u94 94)⟩,⟨XaK,(R (R XeE u80 80) u110 110),(R Xti u72 72),XaK⟩,⟨(R XaL u90 90),(R XeF u64 64),(R Xtj u86 86),(R XaL u90 90)⟩,⟨XaM,XeG,Xtk,XaM⟩⟩,⟨⟨(R XeH u80 80),XeI,Xtl,(R (R Xtm u64 64) u94 94)⟩,⟨XaN,XeJ,(R Xtn u72 72),XaN⟩,⟨(R u63 XaO 63),(R XeK u90 90),(R Xto u86 86),(R u63 XaO 63)⟩,⟨(R u102 (R u70 XaP 70) 102),Xtp,Xtq,(R u102 (R u70 XaP 70) 102)⟩⟩⟩⟩,⟨⟨⟨⟨Xjg,(R (R u102 XeL 102) u110 110),Xtr,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64)⟩,⟨(R (R XeM u16 16) u47 47),XeN,Xts,(R Xtt u94 94)⟩,⟨(R (R (R XaQ u72 72) u86 86) u87 87),XeO,(R Xtu u86 86),(R (R (R XaQ u72 72) u86 86) u87 87)⟩,⟨(R u63 XaR 63),XeP,(R Xtv u86 86),(R u63 XaR 63)⟩⟩,⟨⟨Xjh,XeQ,Xtw,(R (R (R Xtx u16 16) u64 64) u80 80)⟩,⟨XaS,XeR,(R Xty u86 86),XaS⟩,⟨XaT,XeS,(R Xtz u86 86),XaT⟩,⟨(R XtA u94 94),XeT,XtB,(R XtA u94 94)⟩⟩,⟨⟨(R XeU u6 6),(R u102 XeV 102),XtC,(R (R XtD u16 16) u80 80)⟩,⟨XaU,(R u109 XeW 109),XtE,XaU⟩,⟨XaV,XeX,(R XtF u86 86),XaV⟩,⟨XaW,(R u126 XeY 126),(R (R (R XtG u16 16) u64 64) u80 80),XaW⟩⟩,⟨⟨XeZ,Xfa,(R XtH u72 72),(R (R XtI u16 16) u80 80)⟩,⟨XaX,Xfb,(R (R XtJ u72 72) u86 86),XaX⟩,⟨(R (R (R u93 XtK 93) u94 94) u125 125),Xfc,(R XtL u86 86),(R (R (R u93 XtK 93) u94 94) u125 125)⟩,⟨XaY,Xfd,(zp false [23,51] [46] 0 1 (by decide)),XaY⟩⟩⟩,⟨⟨⟨Xji,(R Xfe u47 47),XtM,XtN⟩,⟨(R u49 Xff 49),Xfg,XtO,(R XtP u94 94)⟩,⟨(R XaZ u90 90),Xfh,(R XtQ u86 86),(R XaZ u90 90)⟩,⟨(R u93 XtR 93),Xfi,(R XtS u86 86),(R u93 XtR 93)⟩⟩,⟨⟨(R (R Xjj u66 66) u72 72),Xfj,XtT,(R (R XtU u16 16) u80 80)⟩,⟨Xba,Xfk,(R XtV u86 86),Xba⟩,⟨(R u26 Xbb 26),Xfl,(R XtW u86 86),(R u26 Xbb 26)⟩,⟨(R u113 Xbc 113),(R u126 Xfm 126),(R (R XtX u16 16) u80 80),(R u113 Xbc 113)⟩⟩,⟨⟨(R u78 (R u74 Xfn 74) 78),(R u45 Xfo 45),XtY,(R (R (R XtZ u16 16) u80 80) u94 94)⟩,⟨Xbd,(R (R Xfp u16 16) u47 47),Xua,Xbd⟩,⟨Xbe,(R (R Xfq u87 87) u127 127),(R (R Xub u86 86) u87 87),Xbe⟩,⟨Xbf,(R u126 Xfr 126),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Xbf⟩⟩,⟨⟨Xfs,(R (R u43 Xft 43) u47 47),(R Xuc u72 72),Xud⟩,⟨Xbg,Xfu,(R (R Xue u72 72) u86 86),Xbg⟩,⟨(R u26 Xbh 26),(R u26 Xfv 26),(R Xuf u86 86),(R u26 Xbh 26)⟩,⟨Xbi,Xfw,(R Xug u64 64),Xbi⟩⟩⟩,⟨⟨⟨Xjk,(zu 38 1 [39,34,54] (by decide)),Xuh,Xui⟩,⟨(R u113 Xfx 113),Xfy,Xuj,Xuk⟩,⟨(R u26 Xbj 26),Xfz,(R Xul u86 86),(R u26 Xbj 26)⟩,⟨(R (R Xbk u16 16) u64 64),(R XfA u64 64),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R (R Xbk u16 16) u64 64)⟩⟩,⟨⟨Xjl,XfB,Xbl,(R (R (R Xum u16 16) u64 64) u80 80)⟩,⟨Xbm,XfC,(R Xun u87 87),Xbm⟩,⟨(R u26 Xbn 26),(R u102 XfD 102),Xuo,(R u26 Xbn 26)⟩,⟨Xbo,(R u126 (R (R (R XfE u94 94) u110 110) u125 125) 126),(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),Xbo⟩⟩,⟨⟨XfF,(R u109 XfG 109),Xbp,(R (R Xup u16 16) u80 80)⟩,⟨Xbq,(R XfH u110 110),(R Xuq u72 72),Xbq⟩,⟨Xbr,XfI,(R (R Xur u86 86) u87 87),Xbr⟩,⟨Xbs,(R XfJ u127 127),Xus,Xbs⟩⟩,⟨⟨(R (R XfK u10 10) u16 16),XfL,(R Xut u72 72),Xuu⟩,⟨Xbt,XfM,(R Xuv u72 72),Xbt⟩,⟨Xbu,(R u126 XfN 126),(R Xuw u86 86),Xbu⟩,⟨Xbv,XfO,(R Xux u94 94),Xbv⟩⟩⟩,⟨⟨⟨Xjm,XfP,(zb 38 5 (by decide)),(R Xuy u64 64)⟩,⟨(R (R Xbw u86 86) u90 90),XfQ,(R Xuz u86 86),(R (R Xbw u86 86) u90 90)⟩,⟨(R u26 (R Xbx u10 10) 26),XfR,XuA,(R u26 (R Xbx u10 10) 26)⟩,⟨Xby,XfS,XuB,Xby⟩⟩,⟨⟨(R (R Xjn u69 69) u72 72),XfT,XuC,(R (R (R XuD u16 16) u64 64) u80 80)⟩,⟨Xbz,XfU,XuE,Xbz⟩,⟨(R u26 XbA 26),(R u63 XfV 63),(R XuF u86 86),(R u26 XbA 26)⟩,⟨(R u102 XbB 102),(R (R u63 (R XfW u47 47) 63) u64 64),(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),(R u102 XbB 102)⟩⟩,⟨⟨XfX,(R u74 XfY 74),XuG,(R (R (R XuH u16 16) u80 80) u94 94)⟩,⟨XbC,(R XfZ u80 80),(R (R (R XuI u72 72) u86 86) u87 87),XbC⟩,⟨(R XbD u90 90),(R Xga u64 64),(R XuJ u86 86),(R XbD u90 90)⟩,⟨XbE,Xgb,(R XuK u94 94),XbE⟩⟩,⟨⟨Xgc,Xgd,XuL,XuM⟩,⟨XbF,Xge,(R XuN u72 72),XbF⟩,⟨(R u63 XbG 63),Xgf,(R XuO u86 86),(R u63 XbG 63)⟩,⟨(R u102 XbH 102),XuP,(zp false [39,57] [40] 1 0 (by decide)),(R u102 XbH 102)⟩⟩⟩⟩,⟨⟨⟨⟨Xjo,Xgg,XuQ,(R (R XuR u16 16) u80 80)⟩,⟨(R Xgh u47 47),Xgi,XuS,XuT⟩,⟨(R (R XbI u72 72) u86 86),Xgj,(R (R XuU u86 86) u87 87),(R (R XbI u72 72) u86 86)⟩,⟨(R u93 XuV 93),Xgk,(R XuW u86 86),(R u93 XuV 93)⟩⟩,⟨⟨Xjp,Xgl,XuX,(R (R XuY u16 16) u80 80)⟩,⟨(R XbJ u87 87),Xgm,(R XuZ u86 86),(R XbJ u87 87)⟩,⟨XbK,Xgn,(R Xva u86 86),XbK⟩,⟨(R (R XbL u80 80) u94 94),Xgo,(R (R Xvb u16 16) u80 80),(R (R XbL u80 80) u94 94)⟩⟩,⟨⟨(R (R Xgp u6 6) u16 16),(R u102 Xgq 102),Xvc,(R (R Xvd u16 16) u80 80)⟩,⟨XbM,(R u109 Xgr 109),Xve,XbM⟩,⟨XbN,Xgs,(R Xvf u86 86),XbN⟩,⟨XbO,(R u126 Xgt 126),Xvg,XbO⟩⟩,⟨⟨Xgu,Xgv,(R Xvh u72 72),(R (R (R Xvi u16 16) u64 64) u80 80)⟩,⟨XbP,Xgw,(R (R Xvj u72 72) u86 86),XbP⟩,⟨(R (R (R u93 (R Xvk u77 77) 93) u94 94) u125 125),Xgx,(R Xvl u86 86),(R (R (R u93 (R Xvk u77 77) 93) u94 94) u125 125)⟩,⟨XbQ,Xgy,Xvm,XbQ⟩⟩⟩,⟨⟨⟨Xjq,(R Xgz u47 47),Xvn,Xvo⟩,⟨(R u113 XgA 113),XgB,Xvp,(R Xvq u94 94)⟩,⟨(R u26 XbR 26),XgC,(R Xvr u86 86),(R u26 XbR 26)⟩,⟨(R (R Xvs u87 87) u127 127),XgD,(R Xvt u86 86),(R (R Xvs u87 87) u127 127)⟩⟩,⟨⟨Xjr,XgE,Xvu,(R (R (R Xvv u16 16) u80 80) u94 94)⟩,⟨XbS,XgF,(R Xvw u86 86),XbS⟩,⟨XbT,(R (R XgG u38 38) u62 62),(R Xvx u86 86),XbT⟩,⟨(R u113 XbU 113),(R u126 (R (R XgH u110 110) u125 125) 126),(R (R Xvy u16 16) u80 80),(R u113 XbU 113)⟩⟩,⟨⟨(R u78 (R u74 XgI 74) 78),(R u109 XgJ 109),Xvz,(R (R XvA u16 16) u80 80)⟩,⟨XbV,(R (R (R XgK u16 16) u47 47) u64 64),(R (R XvB u72 72) u86 86),XbV⟩,⟨XbW,(R (R XgL u87 87) u127 127),(R (R XvC u86 86) u87 87),XbW⟩,⟨XbX,XgM,(zp false [17,39] [40] 1 0 (by decide)),XbX⟩⟩,⟨⟨XgN,XgO,(R XvD u72 72),(R XvE u64 64)⟩,⟨XbY,XgP,(R (R XvF u72 72) u87 87),XbY⟩,⟨(R (R (R XbZ u14 14) u29 29) u62 62),(R u26 XgQ 26),(R XvG u86 86),(R (R (R XbZ u14 14) u29 29) u62 62)⟩,⟨Xca,XgR,XvH,Xca⟩⟩⟩,⟨⟨⟨Xjs,XgS,XvI,XvJ⟩,⟨(R u26 XgT 26),XgU,(R XvK u86 86),(R XvL u64 64)⟩,⟨(R u26 Xcb 26),XgV,XvM,(R u26 Xcb 26)⟩,⟨(R (R Xcc u16 16) u64 64),(R XgW u64 64),(R XvN u87 87),(R (R Xcc u16 16) u64 64)⟩⟩,⟨⟨Xjt,(R u102 XgX 102),XvO,(R (R XvP u16 16) u80 80)⟩,⟨Xcd,XgY,(R XvQ u87 87),Xcd⟩,⟨(R u26 Xce 26),(R u126 (R u102 XgZ 102) 126),XvR,(R u26 Xce 26)⟩,⟨(R Xcf u38 38),(R u126 (R (R Xha u94 94) u110 110) 126),(R (R (R XvS u16 16) u80 80) u94 94),(R Xcf u38 38)⟩⟩,⟨⟨Xhb,Xhc,XvT,(R (R (R XvU u16 16) u64 64) u80 80)⟩,⟨Xcg,(R (R Xhd u80 80) u110 110),(R (R XvV u72 72) u86 86),Xcg⟩,⟨Xch,Xhe,(R (R XvW u86 86) u87 87),Xch⟩,⟨Xci,Xaa,(zp false [18,51] [46] 0 1 (by decide)),Xci⟩⟩,⟨⟨(R Xhf u16 16),Xhg,XvX,(R XvY u64 64)⟩,⟨Xcj,Xhh,(R XvZ u72 72),Xcj⟩,⟨(R u63 Xck 63),(R u126 Xhi 126),(R Xwa u86 86),(R u63 Xck 63)⟩,⟨(R u102 (R u70 Xcl 70) 102),Xwb,(R (R Xwc u64 64) u94 94),(R u102 (R u70 Xcl 70) 102)⟩⟩⟩,⟨⟨⟨Xju,Xhj,Xwd,(R (R Xwe u16 16) u80 80)⟩,⟨(R (R Xcm u66 66) u86 86),Xhk,(R Xwf u86 86),(R (R Xcm u66 66) u86 86)⟩,⟨Xcn,Xhl,(R Xwg u86 86),Xcn⟩,⟨Xco,Xhm,Xwh,Xco⟩⟩,⟨⟨(R (R (R Xjv u69 69) u72 72) u87 87),Xhn,Xwi,(R (R Xwj u16 16) u80 80)⟩,⟨Xcp,(R (R (R u109 (R Xho u77 77) 109) u110 110) u125 125),Xwk,Xcp⟩,⟨(R u26 Xcq 26),(R u63 Xhp 63),(R Xwl u86 86),(R u26 Xcq 26)⟩,⟨(R Xcr u66 66),(R (R u63 (R Xhq u47 47) 63) u64 64),(R (R Xwm u16 16) u80 80),(R Xcr u66 66)⟩⟩,⟨⟨Xhr,(R Xhs u110 110),Xwn,(R (R (R Xwo u16 16) u80 80) u94 94)⟩,⟨Xcs,(R u49 Xht 49),(R (R Xwp u72 72) u86 86),Xcs⟩,⟨(R Xct u90 90),Xhu,(R Xwq u86 86),(R Xct u90 90)⟩,⟨Xcu,Xhv,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Xcu⟩⟩,⟨⟨(R (R Xhw u16 16) u47 47),Xhx,(R Xwr u86 86),Xws⟩,⟨(R (R (R Xcv u72 72) u86 86) u87 87),Xhy,(R Xwt u72 72),(R (R (R Xcv u72 72) u86 86) u87 87)⟩,⟨Xcw,(R u63 Xhz 63),(R Xwu u86 86),Xcw⟩,⟨(R u102 (R u70 Xcx 70) 102),Xwv,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),(R u102 (R u70 Xcx 70) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Xjw 65) u66 66) u69 69),(R XhA u47 47),Xww,(R (R Xwx u16 16) u80 80)⟩,⟨(R (R XhB u77 77) u80 80),XhC,Xwy,Xwz⟩,⟨Xcy,XhD,(R XwA u86 86),Xcy⟩,⟨(R u93 XwB 93),XhE,(R XwC u86 86),(R u93 XwB 93)⟩⟩,⟨⟨Xjx,XhF,XwD,(R (R XwE u16 16) u80 80)⟩,⟨Xcz,XhG,(R XwF u86 86),Xcz⟩,⟨(R u26 XcA 26),XhH,(R XwG u86 86),(R u26 XcA 26)⟩,⟨(R u49 XcB 49),XhI,(zp false [6,54] [46] 0 1 (by decide)),(R u49 XcB 49)⟩⟩,⟨⟨(R XhJ u16 16),XhK,XwH,(R (R (R XwI u16 16) u64 64) u80 80)⟩,⟨(R (R (R XcC u69 69) u86 86) u87 87),XhL,XwJ,(R (R (R XcC u69 69) u86 86) u87 87)⟩,⟨XcD,(R XhM u127 127),(R XwK u86 86),XcD⟩,⟨XcE,(R u126 XhN 126),XwL,XcE⟩⟩,⟨⟨XhO,XhP,(R (R XwM u72 72) u87 87),XwN⟩,⟨XcF,XhQ,(R (R XwO u72 72) u86 86),XcF⟩,⟨(R (R (R u93 (R XwP u77 77) 93) u94 94) u125 125),XhR,(R XwQ u86 86),(R (R (R u93 (R XwP u77 77) 93) u94 94) u125 125)⟩,⟨XcG,XhS,XwR,XcG⟩⟩⟩,⟨⟨⟨Xjy,(R XhT u47 47),XwS,XwT⟩,⟨(R u113 XhU 113),XhV,XwU,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94)⟩,⟨(R u26 XcH 26),(zu 51 1 [50,59,35] (by decide)),(R XwV u86 86),(R u26 XcH 26)⟩,⟨XcI,(R XhW u64 64),(R XwW u86 86),XcI⟩⟩,⟨⟨Xjz,XhX,XwX,(R (R XwY u16 16) u80 80)⟩,⟨XcJ,XhY,(R XwZ u87 87),XcJ⟩,⟨XcK,(R u102 (zu 53 1 [52,55,37] (by decide)) 102),(R Xxa u86 86),XcK⟩,⟨(R u113 XcL 113),(R u126 (R (R (R XhZ u94 94) u110 110) u125 125) 126),(R (R Xxb u16 16) u80 80),(R u113 XcL 113)⟩⟩,⟨⟨(R u78 (R u74 Xia 74) 78),(R u109 Xib 109),Xxc,(R (R (R Xxd u16 16) u80 80) u94 94)⟩,⟨XcM,(R (R (R Xic u16 16) u47 47) u64 64),(R Xxe u72 72),XcM⟩,⟨XcN,(R (R Xid u87 87) u127 127),(R (R Xxf u86 86) u87 87),XcN⟩,⟨XcO,Xie,(zp false [17,51] [46] 0 1 (by decide)),XcO⟩⟩,⟨⟨(R (R Xif u10 10) u16 16),Xig,(R Xxg u72 72),(R Xxh u94 94)⟩,⟨XcP,Xih,(R (R Xxi u72 72) u87 87),XcP⟩,⟨XcQ,(R u126 Xii 126),(R Xxj u86 86),XcQ⟩,⟨(R u109 (R u102 XcR 102) 109),Xij,(R Xxk u64 64),(R u109 (R u102 XcR 102) 109)⟩⟩⟩,⟨⟨⟨XjA,(zu 38 1 [36,34,6] (by decide)),Xxl,Xxm⟩,⟨Xik,Xil,(R Xxn u86 86),(R Xxo u64 64)⟩,⟨(R u26 XcS 26),Xim,Xxp,(R u26 XcS 26)⟩,⟨(R (R XcT u16 16) u64 64),Xin,Xxq,(R (R XcT u16 16) u64 64)⟩⟩,⟨⟨XjB,(R u102 Xio 102),Xxr,(R (R (R Xxs u16 16) u80 80) u94 94)⟩,⟨XcU,Xip,(R Xxt u87 87),XcU⟩,⟨(R u26 XcV 26),(R u126 (R u102 Xiq 102) 126),(R (R Xxu u86 86) u87 87),(R u26 XcV 26)⟩,⟨(R u102 XcW 102),(R (R u63 (R Xir u47 47) 63) u64 64),(R (R Xxv u16 16) u80 80),(R u102 XcW 102)⟩⟩,⟨⟨Xis,(R Xit u10 10),Xxw,(R (R (R Xxx u16 16) u80 80) u94 94)⟩,⟨XcX,(R (R Xiu u80 80) u110 110),(R Xxy u72 72),XcX⟩,⟨(R XcY u90 90),(R Xiv u64 64),(R (R Xxz u86 86) u87 87),(R XcY u90 90)⟩,⟨XcZ,Xiw,XxA,XcZ⟩⟩,⟨⟨(R (R Xix u10 10) u16 16),Xiy,(R XxB u86 86),XxC⟩,⟨Xda,Xiz,(R XxD u72 72),Xda⟩,⟨Xdb,(R u126 XiA 126),(R XxE u86 86),Xdb⟩,⟨(R u102 Xdc 102),XxF,(zp false [39,51] [46] 0 1 (by decide)),(R u102 Xdc 102)⟩⟩⟩,⟨⟨⟨XjC,XiB,XxG,(R (R XxH u16 16) u80 80)⟩,⟨(R (R (R Xdd u66 66) u86 86) u90 90),XiC,(R XxI u86 86),(R (R (R Xdd u66 66) u86 86) u90 90)⟩,⟨Xde,XiD,(R (R XxJ u86 86) u87 87),Xde⟩,⟨Xdf,XiE,XxK,Xdf⟩⟩,⟨⟨(R (R (R XjD u69 69) u72 72) u87 87),XiF,XxL,(R (R (R XxM u16 16) u80 80) u94 94)⟩,⟨Xdg,XiG,XxN,Xdg⟩,⟨Xdh,XiH,(R XxO u86 86),Xdh⟩,⟨Xdi,(R u63 (R XiI u47 47) 63),(R (R (R XxP u16 16) u64 64) u80 80),Xdi⟩⟩,⟨⟨XiJ,XiK,XxQ,(R (R (R XxR u16 16) u80 80) u94 94)⟩,⟨Xdj,XiL,(R (R XxS u72 72) u86 86),Xdj⟩,⟨XxT,XiM,(R XxU u86 86),XxT⟩,⟨XxV,XiN,XxW,XxV⟩⟩,⟨⟨(R (R XiO u16 16) u47 47),XiP,(R XxX u86 86),(R XxY u64 64)⟩,⟨(R (R Xdk u86 86) u87 87),XiQ,(R XxZ u72 72),(R (R Xdk u86 86) u87 87)⟩,⟨(R u63 Xdl 63),XiR,(R Xya u86 86),(R u63 Xdl 63)⟩,⟨(R u102 (R u70 Xdm 70) 102),Xdn,(R Xyb u64 64),(R u102 (R u70 Xdm 70) 102)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p13530 ok13530)
  · have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s34929 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 0 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.2.1⟩,⟨(R XjE u87 87),(zp true [35,38] [32] 0 1 (by decide)),(R XjE u87 87),(R XjE u87 87)⟩,⟨Xcw,(zp true [19,41,59] [] 0 0 (by decide)),Xcw,Xcw⟩,⟨XjF,(zp false [3,27,57] [] 0 0 (by decide)),XjF,XjF⟩⟩,⟨⟨Xyd,(zb 48 2 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Xyd⟩,⟨XcX,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),XcX,XcX⟩,⟨XjG,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),XjG,XjG⟩,⟨Xdy,(R (R Xwe u16 16) u80 80),Xdy,Xdy⟩⟩,⟨⟨Xye,(zp true [11,21] [16] 1 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Xye⟩,⟨XjH,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),XjH,XjH⟩,⟨XgE,(zp true [31,35,41] [] 0 0 (by decide)),XgE,XgE⟩,⟨XiM,(R (R (R Xum u16 16) u64 64) u80 80),XiM,XiM⟩⟩,⟨⟨(R XfK u16 16),(zp true [21,38] [32] 0 1 (by decide)),(R XfK u16 16),(R XfK u16 16)⟩,⟨(R u26 Xam 26),(zp true [14,26,31] [] 0 0 (by decide)),(R u26 Xam 26),(R u26 Xam 26)⟩,⟨XeN,Xvm,XeN,XeN⟩,⟨XdR,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),XdR,XdR⟩⟩⟩,⟨⟨⟨Xjo,(zb 26 5 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Xjo⟩,⟨XcU,(zp true [41,55] [32] 0 1 (by decide)),XcU,XcU⟩,⟨(R (R Xbk u16 16) u64 64),XxU,(R (R Xbk u16 16) u64 64),(R (R Xbk u16 16) u64 64)⟩,⟨XjI,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),XjI,XjI⟩⟩,⟨⟨bk1.2.2.1.2.2.2,XxL,(zp false [23,53,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨XjJ,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),XjJ,XjJ⟩,⟨XaY,(R XvN u87 87),XaY,XaY⟩,⟨(R u126 XjK 126),(zp false [6,27,30] [] 0 0 (by decide)),(R u126 XjK 126),(R u126 XjK 126)⟩⟩,⟨⟨XjL,(zp true [11,55] [16] 1 0 (by decide)),XjL,XjL⟩,⟨(R (R XjM u90 90) u93 93),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R (R XjM u90 90) u93 93),(R (R XjM u90 90) u93 93)⟩,⟨(R u102 XeV 102),(zp true [35,41,55] [] 0 0 (by decide)),(R u102 XeV 102),(R u102 XeV 102)⟩,⟨XjN,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),XjN,XjN⟩⟩,⟨⟨XjO,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),XjO,XjO⟩,⟨Xaf,(zp true [14,35,47] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨Xdx,(zp false [3,5,30] [] 0 0 (by decide)),Xdx,Xdx⟩,⟨(R (R u63 (R XfW u47 47) 63) u64 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R u63 (R XfW u47 47) 63) u64 64),(R (R u63 (R XfW u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,XtM,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨XjP,(zp true [7,11,47] [] 0 0 (by decide)),XjP,XjP⟩,⟨(R u113 XbU 113),XsW,(R u113 XbU 113),(R u113 XbU 113)⟩,⟨XjQ,(zp false [5,17,30] [] 0 0 (by decide)),XjQ,XjQ⟩⟩,⟨⟨(R u78 Xyh 78),(zb 62 1 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u78 Xyh 78)⟩,⟨XjR,(zp true [7,38,55] [] 0 0 (by decide)),XjR,XjR⟩,⟨(R u102 XbH 102),(zp true [26,35,38] [] 0 0 (by decide)),(R u102 XbH 102),(R u102 XbH 102)⟩,⟨XiH,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XiH,XiH⟩⟩,⟨⟨XdS,XtO,XdS,XdS⟩,⟨(R u26 Xcb 26),(zp true [11,41,47] [] 0 0 (by decide)),(R u26 Xcb 26),(R u26 Xcb 26)⟩,⟨XjS,(zp false [6,39] [46] 0 1 (by decide)),XjS,XjS⟩,⟨(R u63 Xhz 63),(R (R XvA u16 16) u80 80),(R u63 Xhz 63),(R u63 Xhz 63)⟩⟩,⟨⟨(R (R Xds u16 16) u47 47),(zp true [26,47] [32] 0 1 (by decide)),(R (R Xds u16 16) u47 47),(R (R Xds u16 16) u47 47)⟩,⟨(R Xai u90 90),XxO,(R Xai u90 90),(R Xai u90 90)⟩,⟨(R (R u45 XjT 45) u47 47),(R (R (R Xsj u16 16) u64 64) u80 80),(R (R u45 XjT 45) u47 47),(R (R u45 XjT 45) u47 47)⟩,⟨XjU,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),XjU,XjU⟩⟩⟩,⟨⟨⟨XjA,(zb 42 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),XjA⟩,⟨(R XcC u87 87),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R XcC u87 87),(R XcC u87 87)⟩,⟨Xdi,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Xdi,Xdi⟩,⟨XjV,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),XjV,XjV⟩⟩,⟨⟨Xyi,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Xyi⟩,⟨Xar,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Xar,Xar⟩,⟨(R XhT u47 47),(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),(R XhT u47 47),(R XhT u47 47)⟩,⟨XjW,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),XjW,XjW⟩⟩,⟨⟨Xis,(zp true [19,38] [32] 0 1 (by decide)),Xis,Xis⟩,⟨Xde,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Xde,Xde⟩,⟨XdY,Xvg,XdY,XdY⟩,⟨(R Xef u64 64),(R (R (R XxR u16 16) u80 80) u94 94),(R Xef u64 64),(R Xef u64 64)⟩⟩,⟨⟨(R u26 XgT 26),(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(R u26 XgT 26),(R u26 XgT 26)⟩,⟨XjX,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),XjX,XjX⟩,⟨(R (R XdU u47 47) u64 64),(zp false [3,20,39] [] 0 0 (by decide)),(R (R XdU u47 47) u64 64),(R (R XdU u47 47) u64 64)⟩,⟨XjY,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),XjY,XjY⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 5 (by decide)),Xws,bk65.1.1.1.2.1⟩,⟨XjZ,(zp true [35,55] [32] 0 1 (by decide)),XjZ,XjZ⟩,⟨Xak,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),Xak,Xak⟩,⟨Xka,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Xka,Xka⟩⟩,⟨⟨Xyk,(zb 51 1 (by decide)),(R Xvq u94 94),Xyk⟩,⟨Xkb,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Xkb,Xkb⟩,⟨XcZ,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),XcZ,XcZ⟩,⟨Xkc,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xkc,Xkc⟩⟩,⟨⟨Xyl,(zp true [11,26] [16] 1 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Xyl⟩,⟨Xkd,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Xkd,Xkd⟩,⟨(R Xke u38 38),(zp true [31,38,41] [] 0 0 (by decide)),(R Xke u38 38),(R Xke u38 38)⟩,⟨Xkf,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Xkf,Xkf⟩⟩,⟨⟨Xkg,Xvw,Xkg,Xkg⟩,⟨XcK,Xuo,XcK,XcK⟩,⟨Xfg,(zp false [24,57] [46] 0 1 (by decide)),Xfg,Xfg⟩,⟨(R u126 Xkh 126),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u126 Xkh 126),(R u126 Xkh 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 5 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Xcp,(zp true [47,59] [16] 1 0 (by decide)),Xcp,Xcp⟩,⟨Xki,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Xki,Xki⟩,⟨Xkj,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),Xkj,Xkj⟩⟩,⟨⟨bk65.2.2.1.2.1.1,Xvc,(zp false [24,27,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R Xkk u94 94),(zp true [7,31,35] [] 0 0 (by decide)),(R Xkk u94 94),(R Xkk u94 94)⟩,⟨Xbi,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Xbi,Xbi⟩,⟨(R u126 Xkl 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u126 Xkl 126),(R u126 Xkl 126)⟩⟩,⟨⟨Xkm,XuL,Xkm,Xkm⟩,⟨(R u26 Xkn 26),(zp true [11,31,41] [] 0 0 (by decide)),(R u26 Xkn 26),(R u26 Xkn 26)⟩,⟨(R u102 Xko 102),(zp true [38,41,59] [] 0 0 (by decide)),(R u102 Xko 102),(R u102 Xko 102)⟩,⟨(R u26 Xkp 26),(R (R (R XxM u16 16) u80 80) u94 94),(R u26 Xkp 26),(R u26 Xkp 26)⟩⟩,⟨⟨Xkq,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),Xkq,Xkq⟩,⟨Xap,XvR,Xap,Xap⟩,⟨XdP,(zp false [3,6,30] [] 0 0 (by decide)),XdP,XdP⟩,⟨(R u126 XeY 126),(zp false [17,20,54] [] 0 0 (by decide)),(R u126 XeY 126),(R u126 XeY 126)⟩⟩⟩,⟨⟨⟨Xyo,Xuh,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Xyo⟩,⟨Xkr,XsR,Xkr,Xkr⟩,⟨Xks,Xto,Xks,Xks⟩,⟨Xkt,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Xkt,Xkt⟩⟩,⟨⟨(R u78 Xyp 78),Xse,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u78 Xyp 78)⟩,⟨Xku,XxZ,Xku,Xku⟩,⟨(R (R u102 XeL 102) u110 110),(zp true [26,35,59] [] 0 0 (by decide)),(R (R u102 XeL 102) u110 110),(R (R u102 XeL 102) u110 110)⟩,⟨Xkv,(zp false [9,17,30] [] 0 0 (by decide)),Xkv,Xkv⟩⟩,⟨⟨Xkw,(zp true [14,55] [16] 1 0 (by decide)),Xkw,Xkw⟩,⟨(R u26 Xkx 26),(zp true [11,47,59] [] 0 0 (by decide)),(R u26 Xkx 26),(R u26 Xkx 26)⟩,⟨Xky,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Xky,Xky⟩,⟨(R u63 Xdv 63),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),(R u63 Xdv 63),(R u63 Xdv 63)⟩⟩,⟨⟨(R XhB u80 80),(zp true [26,59] [32] 0 1 (by decide)),(R XhB u80 80),(R XhB u80 80)⟩,⟨Xkz,XwK,Xkz,Xkz⟩,⟨XkA,(zp false [3,17,27] [] 0 0 (by decide)),XkA,XkA⟩,⟨Xbl,(zp false [17,24,54] [] 0 0 (by decide)),Xbl,Xbl⟩⟩⟩,⟨⟨⟨Xjm,XwD,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Xjm⟩,⟨Xao,Xti,Xao,Xao⟩,⟨XbO,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),XbO,XbO⟩,⟨XkB,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),XkB,XkB⟩⟩,⟨⟨Xyq,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Xyq⟩,⟨XkC,(R XuU u87 87),XkC,XkC⟩,⟨Xeu,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Xeu,Xeu⟩,⟨XkD,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),XkD,XkD⟩⟩,⟨⟨Xhr,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),Xhr,Xhr⟩,⟨XkE,Xss,XkE,XkE⟩,⟨Xeq,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Xeq,Xeq⟩,⟨Xin,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Xin,Xin⟩⟩,⟨⟨XkF,(zp true [31,35] [32] 0 0 (by decide)),XkF,XkF⟩,⟨XaC,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),XaC,XaC⟩,⟨(R (R (R Xem u16 16) u47 47) u64 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Xem u16 16) u47 47) u64 64),(R (R (R Xem u16 16) u47 47) u64 64)⟩,⟨Xfd,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Xfd,Xfd⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 1 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨XbS,XwJ,XbS,XbS⟩,⟨(R (R (R XkG u87 87) u93 93) u127 127),(R XsS u87 87),(R (R (R XkG u87 87) u93 93) u127 127),(R (R (R XkG u87 87) u93 93) u127 127)⟩,⟨Xih,(zp false [3,33,53] [] 0 0 (by decide)),Xih,Xih⟩⟩,⟨⟨Xjx,(zb 53 1 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Xjx⟩,⟨XkH,(zp true [7,26,31] [] 0 0 (by decide)),XkH,XkH⟩,⟨XkI,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),XkI,XkI⟩,⟨XkJ,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),XkJ,XkJ⟩⟩,⟨⟨Xys,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Xys⟩,⟨(R Xcv u87 87),XvM,(R Xcv u87 87),(R Xcv u87 87)⟩,⟨(R u102 XkK 102),(zp true [31,41,55] [] 0 0 (by decide)),(R u102 XkK 102),(R u102 XkK 102)⟩,⟨XkL,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),XkL,XkL⟩⟩,⟨⟨XkM,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),XkM,XkM⟩,⟨(R u26 Xbn 26),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u26 Xbn 26),(R u26 Xbn 26)⟩,⟨Xfy,(R Xux u94 94),Xfy,Xfy⟩,⟨(R u126 Xfm 126),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u126 Xfm 126),(R u126 Xfm 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,Xtr,(R XxY u64 64),bk1.1.2.2.1.2.2⟩,⟨Xae,(zp true [7,11,14] [] 0 0 (by decide)),Xae,Xae⟩,⟨(R (R Xad u80 80) u94 94),(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),(R (R Xad u80 80) u94 94),(R (R Xad u80 80) u94 94)⟩,⟨Xiz,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),Xiz,Xiz⟩⟩,⟨⟨bk65.2.1.2.2.2.2,Xvz,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨XkN,(zp true [7,31,55] [] 0 0 (by decide)),XkN,XkN⟩,⟨(R u109 (R u102 XaD 102) 109),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),(R u109 (R u102 XaD 102) 109),(R u109 (R u102 XaD 102) 109)⟩,⟨(R u126 XkO 126),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u126 XkO 126),(R u126 XkO 126)⟩⟩,⟨⟨(R XkP u80 80),Xts,(R XkP u80 80),(R XkP u80 80)⟩,⟨(R u26 XbR 26),(zp true [11,35,38] [] 0 0 (by decide)),(R u26 XbR 26),(R u26 XbR 26)⟩,⟨XkQ,(zp true [47,55,59] [] 0 0 (by decide)),XkQ,XkQ⟩,⟨XkR,(R (R XtD u16 16) u80 80),XkR,XkR⟩⟩,⟨⟨(R (R (R u78 XkS 78) u80 80) u110 110),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R (R u78 XkS 78) u80 80) u110 110),(R (R (R u78 XkS 78) u80 80) u110 110)⟩,⟨Xaz,(zp true [14,47,55] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XhY,(R (R XuR u16 16) u80 80),XhY,XhY⟩,⟨(R u126 Xfr 126),(R Xxh u94 94),(R u126 Xfr 126),(R u126 Xfr 126)⟩⟩⟩,⟨⟨⟨Xji,(zb 38 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Xji⟩,⟨XbM,(zp true [7,14,31] [] 0 0 (by decide)),XbM,XbM⟩,⟨(R u102 XcW 102),XrR,(R u102 XcW 102),(R u102 XcW 102)⟩,⟨XkT,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),XkT,XkT⟩⟩,⟨⟨(R u102 (R u78 Xyv 78) 102),XtH,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u102 (R u78 Xyv 78) 102)⟩,⟨XkU,XrQ,XkU,XkU⟩,⟨(R (R u102 XkV 102) u110 110),XxK,(R (R u102 XkV 102) u110 110),(R (R u102 XkV 102) u110 110)⟩,⟨(R (R XkW u87 87) u127 127),(zp false [9,24,27] [] 0 0 (by decide)),(R (R XkW u87 87) u127 127),(R (R XkW u87 87) u127 127)⟩⟩,⟨⟨XkX,XvK,XkX,XkX⟩,⟨(R u26 Xbx 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Xbx 26),(R u26 Xbx 26)⟩,⟨(R XkY u110 110),(R (R (R XvS u16 16) u80 80) u94 94),(R XkY u110 110),(R XkY u110 110)⟩,⟨XdN,(R (R Xup u16 16) u80 80),XdN,XdN⟩⟩,⟨⟨(R u49 Xff 49),(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R u49 Xff 49),(R u49 Xff 49)⟩,⟨XkZ,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),XkZ,XkZ⟩,⟨Xla,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Xla,Xla⟩,⟨Xlb,(zp false [17,27,30] [] 0 0 (by decide)),Xlb,Xlb⟩⟩⟩,⟨⟨⟨Xyw,XtT,(R Xtt u94 94),Xyw⟩,⟨XcM,XxS,XcM,XcM⟩,⟨XbX,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),XbX,XbX⟩,⟨Xim,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xim,Xim⟩⟩,⟨⟨Xyx,(zp true [7,47] [16] 1 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Xyx⟩,⟨Xbt,XtQ,Xbt,Xbt⟩,⟨XiB,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),XiB,XiB⟩,⟨(R Xga u64 64),(R (R Xsq u16 16) u80 80),(R Xga u64 64),(R Xga u64 64)⟩⟩,⟨⟨Xgu,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),Xgu,Xgu⟩,⟨Xlc,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Xlc,Xlc⟩,⟨XeI,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),XeI,XeI⟩,⟨Xhm,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Xhm,Xhm⟩⟩,⟨⟨(R Xld u90 90),(zp true [31,41] [32] 0 1 (by decide)),(R Xld u90 90),(R Xld u90 90)⟩,⟨(R u63 XaO 63),(zp true [19,31,47] [] 0 0 (by decide)),(R u63 XaO 63),(R u63 XaO 63)⟩,⟨(R (R Xiu u80 80) u110 110),(zp false [3,23,53] [] 0 0 (by decide)),(R (R Xiu u80 80) u110 110),(R (R Xiu u80 80) u110 110)⟩,⟨Xle,(zp false [17,39,53] [] 0 0 (by decide)),Xle,Xle⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,XxF,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Xlf,Xsw,Xlf,Xlf⟩,⟨Xlg,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Xlg,Xlg⟩,⟨Xlh,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Xlh,Xlh⟩⟩,⟨⟨Xyz,(zb 54 5 (by decide)),(R XvL u64 64),Xyz⟩,⟨Xli,(zp true [7,26,59] [] 0 0 (by decide)),Xli,Xli⟩,⟨Xlj,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Xlj,Xlj⟩,⟨(R (R Xlk u38 38) u62 62),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R (R Xlk u38 38) u62 62),(R (R Xlk u38 38) u62 62)⟩⟩,⟨⟨(R Xgp u16 16),Xtl,(R Xgp u16 16),(R Xgp u16 16)⟩,⟨(R Xll u87 87),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R Xll u87 87),(R Xll u87 87)⟩,⟨XiF,(zp true [35,38,47] [] 0 0 (by decide)),XiF,XiF⟩,⟨Xlm,(R (R (R Xxs u16 16) u80 80) u94 94),Xlm,Xlm⟩⟩,⟨⟨Xln,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Xln,Xln⟩,⟨(R u26 XbA 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 XbA 26),(R u26 XbA 26)⟩,⟨XfQ,Xtq,XfQ,XfQ⟩,⟨(R u126 (R (R XfE u94 94) u110 110) 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u126 (R (R XfE u94 94) u110 110) 126),(R u126 (R (R XfE u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 0 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Xlo,(zp true [7,11,31] [] 0 0 (by decide)),Xlo,Xlo⟩,⟨Xlp,XsD,Xlp,Xlp⟩,⟨Xlq,(zp false [5,17,23] [] 0 0 (by decide)),Xlq,Xlq⟩⟩,⟨⟨(R (R XyB u14 14) u38 38),(zc 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R (R XyB u14 14) u38 38)⟩,⟨Xlr,(zp true [7,35,47] [] 0 0 (by decide)),Xlr,Xlr⟩,⟨Xls,(zp true [26,31,41] [] 0 0 (by decide)),Xls,Xls⟩,⟨(R u126 (R u102 Xlt 102) 126),(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u126 (R u102 Xlt 102) 126),(R u126 (R u102 Xlt 102) 126)⟩⟩,⟨⟨Xlu,(zp true [14,31] [16] 1 0 (by decide)),Xlu,Xlu⟩,⟨(R u26 Xat 26),(zp true [11,35,59] [] 0 0 (by decide)),(R u26 Xat 26),(R u26 Xat 26)⟩,⟨(R u109 Xib 109),(zp false [5,17] [46] 0 1 (by decide)),(R u109 Xib 109),(R u109 Xib 109)⟩,⟨Xlv,(R (R (R XtZ u16 16) u80 80) u94 94),Xlv,Xlv⟩⟩,⟨⟨(R (R (R (R u78 Xlw 78) u80 80) u94 94) u110 110),(zp true [26,35] [32] 0 1 (by decide)),(R (R (R (R u78 Xlw 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Xlw 78) u80 80) u94 94) u110 110)⟩,⟨(R XcY u90 90),Xtf,(R XcY u90 90),(R XcY u90 90)⟩,⟨XgY,(R (R Xwx u16 16) u80 80),XgY,XgY⟩,⟨Xlx,(zp false [17,23,53] [] 0 0 (by decide)),Xlx,Xlx⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,XxG,(zp false [20,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Xly,(zp true [7,14,55] [] 0 0 (by decide)),Xly,Xly⟩,⟨Xlz,Xso,Xlz,Xlz⟩,⟨XgC,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),XgC,XgC⟩⟩,⟨⟨XyD,(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),XyD⟩,⟨XbP,(zp true [11,14,55] [] 0 0 (by decide)),XbP,XbP⟩,⟨(R XhA u47 47),XtB,(R XhA u47 47),(R XhA u47 47)⟩,⟨(R (R Xid u87 87) u127 127),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R (R Xid u87 87) u127 127),(R (R Xid u87 87) u127 127)⟩⟩,⟨⟨(R u78 XlA 78),(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R u78 XlA 78),(R u78 XlA 78)⟩,⟨XlB,(zp true [14,19,47] [] 0 0 (by decide)),XlB,XlB⟩,⟨XdF,(R (R Xwm u16 16) u80 80),XdF,XdF⟩,⟨XgD,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),XgD,XgD⟩⟩,⟨⟨(R u113 XhU 113),(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R u113 XhU 113),(R u113 XhU 113)⟩,⟨(R u26 XlC 26),(zp true [19,26,41] [] 0 0 (by decide)),(R u26 XlC 26),(R u26 XlC 26)⟩,⟨(R u109 XdB 109),(zp false [3,18,53] [] 0 0 (by decide)),(R u109 XdB 109),(R u109 XdB 109)⟩,⟨Xiw,(zp false [17,27,54] [] 0 0 (by decide)),Xiw,Xiw⟩⟩⟩,⟨⟨⟨XyE,Xbl,(zp false [23,27,53] [] 0 0 (by decide)),XyE⟩,⟨Xbq,XwO,Xbq,Xbq⟩,⟨XlD,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),XlD,XlD⟩,⟨Xhl,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Xhl,Xhl⟩⟩,⟨⟨(R Xjv u87 87),Xut,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Xjv u87 87)⟩,⟨XlE,XsI,XlE,XlE⟩,⟨XlF,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),XlF,XlF⟩,⟨XlG,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),XlG,XlG⟩⟩,⟨⟨XgN,XrV,XgN,XgN⟩,⟨XaT,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),XaT,XaT⟩,⟨XlH,Xtk,XlH,XlH⟩,⟨Xdz,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Xdz,Xdz⟩⟩,⟨⟨XlI,(zp true [31,55] [32] 0 1 (by decide)),XlI,XlI⟩,⟨(R u63 XlJ 63),(zp true [19,35,47] [] 0 0 (by decide)),(R u63 XlJ 63),(R u63 XlJ 63)⟩,⟨XiL,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),XiL,XiL⟩,⟨Xet,(zp false [17,51,57] [] 0 0 (by decide)),Xet,Xet⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R XbJ u87 87),(zp true [35,41] [32] 0 1 (by decide)),(R XbJ u87 87),(R XbJ u87 87)⟩,⟨(R u63 Xdl 63),(zp true [19,47,55] [] 0 0 (by decide)),(R u63 Xdl 63),(R u63 Xdl 63)⟩,⟨Xgw,(R Xuy u64 64),Xgw,Xgw⟩⟩,⟨⟨XyG,(zb 48 4 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),XyG⟩,⟨XlK,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),XlK,XlK⟩,⟨XlL,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),XlL,XlL⟩,⟨XlM,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),XlM,XlM⟩⟩,⟨⟨XyH,XxB,(zp false [30,51,54] [] 0 0 (by decide)),XyH⟩,⟨XlN,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),XlN,XlN⟩,⟨XhX,(zp true [31,35,47] [] 0 0 (by decide)),XhX,XhX⟩,⟨XdH,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),XdH,XdH⟩⟩,⟨⟨XlO,XwF,XlO,XlO⟩,⟨(R u26 Xbb 26),(zp true [14,26,35] [] 0 0 (by decide)),(R u26 Xbb 26),(R u26 Xbb 26)⟩,⟨Xgi,XwR,Xgi,Xgi⟩,⟨XlP,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),XlP,XlP⟩⟩⟩,⟨⟨⟨(R u65 Xjw 65),(zb 28 0 (by decide)),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u65 Xjw 65)⟩,⟨XaH,(zp true [41,59] [32] 0 1 (by decide)),XaH,XaH⟩,⟨(R (R Xcc u16 16) u64 64),Xsh,(R (R Xcc u16 16) u64 64),(R (R Xcc u16 16) u64 64)⟩,⟨XfM,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),XfM,XfM⟩⟩,⟨⟨bk65.2.2.1.2.1.2,XrZ,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.2⟩,⟨XlQ,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),XlQ,XlQ⟩,⟨XbQ,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),XbQ,XbQ⟩,⟨(R u126 (R u102 Xei 102) 126),(zp false [6,27,54] [] 0 0 (by decide)),(R u126 (R u102 Xei 102) 126),(R u126 (R u102 Xei 102) 126)⟩⟩,⟨⟨XlR,(zp true [11,55] [32] 0 1 (by decide)),XlR,XlR⟩,⟨(R (R XlS u90 90) u93 93),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R (R XlS u90 90) u93 93),(R (R XlS u90 90) u93 93)⟩,⟨(R u102 XlT 102),(zp true [35,47,59] [] 0 0 (by decide)),(R u102 XlT 102),(R u102 XlT 102)⟩,⟨Xea,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Xea,Xea⟩⟩,⟨⟨(R u109 (R u78 XlU 78) 109),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u109 (R u78 XlU 78) 109),(R u109 (R u78 XlU 78) 109)⟩,⟨XaV,(zp true [14,35,55] [] 0 0 (by decide)),XaV,XaV⟩,⟨XeR,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),XeR,XeR⟩,⟨(R (R u63 (R Xhq u47 47) 63) u64 64),(zp false [17,20,30] [] 0 0 (by decide)),(R (R u63 (R Xhq u47 47) 63) u64 64),(R (R u63 (R Xhq u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,Xvn,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨XlV,(zp true [7,11,55] [] 0 0 (by decide)),XlV,XlV⟩,⟨(R u113 XcL 113),Xuw,(R u113 XcL 113),(R u113 XcL 113)⟩,⟨Xdu,(zp false [5,17,51] [] 0 0 (by decide)),Xdu,Xdu⟩⟩,⟨⟨(R u102 (R u78 XiU 78) 102),XuG,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R u102 (R u78 XiU 78) 102)⟩,⟨XlW,(zp true [7,38,59] [] 0 0 (by decide)),XlW,XlW⟩,⟨(R u102 Xcx 102),(zp true [26,35,41] [] 0 0 (by decide)),(R u102 Xcx 102),(R u102 Xcx 102)⟩,⟨(R u63 XlX 63),(zp false [9,17,24] [] 0 0 (by decide)),(R u63 XlX 63),(R u63 XlX 63)⟩⟩,⟨⟨XlY,Xvp,XlY,XlY⟩,⟨(R u26 XlZ 26),(zp true [11,41,55] [] 0 0 (by decide)),(R u26 XlZ 26),(R u26 XlZ 26)⟩,⟨Xma,(R (R Xst u16 16) u80 80),Xma,Xma⟩,⟨XiR,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XiR,XiR⟩⟩,⟨⟨(R (R XeM u16 16) u47 47),Xwk,(R (R XeM u16 16) u47 47),(R (R XeM u16 16) u47 47)⟩,⟨Xmb,Xsc,Xmb,Xmb⟩,⟨Xmc,XtN,Xmc,Xmc⟩,⟨XiS,(zp false [17,24,30] [] 0 0 (by decide)),XiS,XiS⟩⟩⟩,⟨⟨⟨XyK,XrS,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),XyK⟩,⟨(R Xmd u93 93),(zp true [7,19,31] [] 0 0 (by decide)),(R Xmd u93 93),(R Xmd u93 93)⟩,⟨Xag,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Xag,Xag⟩,⟨Xme,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Xme,Xme⟩⟩,⟨⟨XyL,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),XyL⟩,⟨Xbg,(zp true [11,19,31] [] 0 0 (by decide)),Xbg,Xbg⟩,⟨Xmf,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Xmf,Xmf⟩,⟨Xmg,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Xmg,Xmg⟩⟩,⟨⟨XeC,(zp true [19,47] [32] 0 1 (by decide)),XeC,XeC⟩,⟨Xmh,Xtz,Xmh,Xmh⟩,⟨(R (R u43 Xft 43) u47 47),XwL,(R (R u43 Xft 43) u47 47),(R (R u43 Xft 43) u47 47)⟩,⟨Xmi,(R (R (R (R Xsf u16 16) u64 64) u80 80) u94 94),Xmi,Xmi⟩⟩,⟨⟨Xik,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Xik,Xik⟩,⟨Xmj,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),Xmj,Xmj⟩,⟨(R (R Xfp u16 16) u47 47),(zp false [3,20,51] [] 0 0 (by decide)),(R (R Xfp u16 16) u47 47),(R (R Xfp u16 16) u47 47)⟩,⟨Xhv,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Xhv,Xhv⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 21 1 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Xal,(zp true [35,59] [32] 0 1 (by decide)),Xal,Xal⟩,⟨(R (R Xmk u87 87) u93 93),(R Xub u87 87),(R (R Xmk u87 87) u93 93),(R (R Xmk u87 87) u93 93)⟩,⟨XdZ,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),XdZ,XdZ⟩⟩,⟨⟨XyN,(zb 51 4 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),XyN⟩,⟨XbC,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),XbC,XbC⟩,⟨XaM,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),XaM,XaM⟩,⟨Xml,(R (R XrT u16 16) u80 80),Xml,Xml⟩⟩,⟨⟨XyO,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(zp false [33,53,57] [] 0 0 (by decide)),XyO⟩,⟨XbF,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),XbF,XbF⟩,⟨(R u102 XgX 102),(zp true [31,38,47] [] 0 0 (by decide)),(R u102 XgX 102),(R u102 XgX 102)⟩,⟨Xfc,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Xfc,Xfc⟩⟩,⟨⟨Xmm,(zp true [21,55] [32] 0 1 (by decide)),Xmm,Xmm⟩,⟨Xmn,(zp true [14,26,59] [] 0 0 (by decide)),Xmn,Xmn⟩,⟨XgB,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),XgB,XgB⟩,⟨(R u126 Xmo 126),(R (R (R Xvi u16 16) u64 64) u80 80),(R u126 Xmo 126),(R u126 Xmo 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,Xwv,(zp false [20,23,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Xdg,Xua,Xdg,Xdg⟩,⟨Xby,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Xby,Xby⟩,⟨Xhh,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Xhh,Xhh⟩⟩,⟨⟨bk65.2.2.1.2.2.1,XwH,(zp false [24,27,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R Xmp u94 94),(zp true [7,31,38] [] 0 0 (by decide)),(R Xmp u94 94),(R Xmp u94 94)⟩,⟨Xca,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Xca,Xca⟩,⟨(R u102 XfD 102),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u102 XfD 102),(R u102 XfD 102)⟩⟩,⟨⟨Xmq,Xwr,Xmq,Xmq⟩,⟨(R u26 Xmr 26),(zp true [11,31,47] [] 0 0 (by decide)),(R u26 Xmr 26),(R u26 Xmr 26)⟩,⟨XhK,(zp true [41,47,55] [] 0 0 (by decide)),XhK,XhK⟩,⟨(R u26 XgQ 26),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),(R u26 XgQ 26),(R u26 XgQ 26)⟩⟩,⟨⟨Xms,(R Xxt u87 87),Xms,Xms⟩,⟨Xbe,(zp true [14,41,47] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨Xmt,(zp false [3,6,51] [] 0 0 (by decide)),Xmt,Xmt⟩,⟨(R u126 Xgt 126),(R XvE u64 64),(R u126 Xgt 126),(R u126 Xgt 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,XvI,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Xmu,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Xmu,Xmu⟩,⟨(R Xmv u38 38),XuO,(R Xmv u38 38),(R Xmv u38 38)⟩,⟨XeO,(zp false [5,20,23] [] 0 0 (by decide)),XeO,XeO⟩⟩,⟨⟨(R u102 (R u78 XiV 78) 102),(R (zp true [22] [16,32] 0 1 (by decide)) u87 87),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u102 (R u78 XiV 78) 102)⟩,⟨Xmw,(zp true [7,47,55] [] 0 0 (by decide)),Xmw,Xmw⟩,⟨(R (R u102 Xmx 102) u110 110),Xwh,(R (R u102 Xmx 102) u110 110),(R (R u102 Xmx 102) u110 110)⟩,⟨XeX,(zp false [9,17,57] [] 0 0 (by decide)),XeX,XeX⟩⟩,⟨⟨(R u26 Xmy 26),XsG,(R u26 Xmy 26),(R u26 Xmy 26)⟩,⟨(R u26 XaF 26),(zp true [11,55,59] [] 0 0 (by decide)),(R u26 XaF 26),(R u26 XaF 26)⟩,⟨Xmz,(R (R Xxb u16 16) u80 80),Xmz,Xmz⟩,⟨XeP,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),XeP,XeP⟩⟩,⟨⟨(R XdK u80 80),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R XdK u80 80),(R XdK u80 80)⟩,⟨XmA,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),XmA,XmA⟩,⟨XmB,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),XmB,XmB⟩,⟨Xaa,(zp false [17,24,57] [] 0 0 (by decide)),Xaa,Xaa⟩⟩⟩,⟨⟨⟨Xju,(zb 44 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Xju⟩,⟨Xbd,(R XuI u87 87),Xbd,Xbd⟩,⟨XcE,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),XcE,XcE⟩,⟨XmC,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),XmC,XmC⟩⟩,⟨⟨XyS,Xuc,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),XyS⟩,⟨XcP,XwA,XcP,XcP⟩,⟨XfP,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),XfP,XfP⟩,⟨(R Xiv u64 64),(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),(R Xiv u64 64),(R Xiv u64 64)⟩⟩,⟨⟨XiJ,(zp true [21,26] [16] 1 0 (by decide)),XiJ,XiJ⟩,⟨XmD,XtW,XmD,XmD⟩,⟨XfL,(zp false [17,33] [40] 1 0 (by decide)),XfL,XfL⟩,⟨XmE,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),XmE,XmE⟩⟩,⟨⟨(R XaE u90 90),(zp true [31,35] [32] 0 1 (by decide)),(R XaE u90 90),(R XaE u90 90)⟩,⟨Xbu,(zp true [19,31,35] [] 0 0 (by decide)),Xbu,Xbu⟩,⟨XmF,(zp false [3,23,30] [] 0 0 (by decide)),XmF,XmF⟩,⟨Xgy,(R (R Xtm u64 64) u94 94),Xgy,Xgy⟩⟩⟩⟩,⟨⟨⟨⟨XiX,(zb 23 4 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),XiX⟩,⟨XmG,(zp true [38,59] [16] 0 0 (by decide)),XmG,XmG⟩,⟨(R (R (R XmH u87 87) u93 93) u127 127),(R Xur u87 87),(R (R (R XmH u87 87) u93 93) u127 127),(R (R (R XmH u87 87) u93 93) u127 127)⟩,⟨XmI,(zp false [3,39,53] [] 0 0 (by decide)),XmI,XmI⟩⟩,⟨⟨XyT,(zb 53 2 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),XyT⟩,⟨XmJ,XsV,XmJ,XmJ⟩,⟨XmK,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),XmK,XmK⟩,⟨XdQ,(zp false [6,18,30] [] 0 0 (by decide)),XdQ,XdQ⟩⟩,⟨⟨XyU,(zp true [11,35] [16] 1 0 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),XyU⟩,⟨(R Xdk u87 87),Xxp,(R Xdk u87 87),(R Xdk u87 87)⟩,⟨XfT,(zp true [31,47,55] [] 0 0 (by decide)),XfT,XfT⟩,⟨XmL,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XmL,XmL⟩⟩,⟨⟨(R XmM u80 80),(R XwZ u87 87),(R XmM u80 80),(R XmM u80 80)⟩,⟨(R u26 Xce 26),(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),(R u26 Xce 26),(R u26 Xce 26)⟩,⟨XgU,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),XgU,XgU⟩,⟨(R u126 (R XgH u110 110) 126),XsA,(R u126 (R XgH u110 110) 126),(R u126 (R XgH u110 110) 126)⟩⟩⟩,⟨⟨⟨Xja,XuQ,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Xja⟩,⟨XaU,XvB,XaU,XaU⟩,⟨(R (R XbL u80 80) u94 94),(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),(R (R XbL u80 80) u94 94),(R (R XbL u80 80) u94 94)⟩,⟨XeJ,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),XeJ,XeJ⟩⟩,⟨⟨bk65.2.2.1.1.1,Xxc,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨XmN,(zp true [7,31,59] [] 0 0 (by decide)),XmN,XmN⟩,⟨(R u109 (R u102 XmO 102) 109),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R u109 (R u102 XmO 102) 109),(R u109 (R u102 XmO 102) 109)⟩,⟨(R u102 XmP 102),(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u102 XmP 102),(R u102 XmP 102)⟩⟩,⟨⟨(R XmQ u80 80),XuS,(R XmQ u80 80),(R XmQ u80 80)⟩,⟨(R u26 XmR 26),(zp true [11,35,41] [] 0 0 (by decide)),(R u26 XmR 26),(R u26 XmR 26)⟩,⟨XdT,(zp false [3,17] [46] 0 1 (by decide)),XdT,XdT⟩,⟨(R u126 Xes 126),(R (R Xvd u16 16) u80 80),(R u126 Xes 126),(R u126 Xes 126)⟩⟩,⟨⟨(R (R (R (R u78 Xdo 78) u80 80) u94 94) u110 110),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (R (R (R u78 Xdo 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Xdo 78) u80 80) u94 94) u110 110)⟩,⟨Xbr,(zp true [14,47,59] [] 0 0 (by decide)),Xbr,Xbr⟩,⟨Xeh,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),Xeh,Xeh⟩,⟨XgM,(zp false [17,23,30] [] 0 0 (by decide)),XgM,XgM⟩⟩⟩,⟨⟨⟨Xjq,(zb 39 2 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Xjq⟩,⟨XmS,(zp true [7,14,35] [] 0 0 (by decide)),XmS,XmS⟩,⟨(R u102 XmT 102),Xtv,(R u102 XmT 102),(R u102 XmT 102)⟩,⟨XhD,(zp false [5,20,30] [] 0 0 (by decide)),XhD,XhD⟩⟩,⟨⟨(R u102 (R u78 XiW 78) 102),Xvh,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R u102 (R u78 XiW 78) 102)⟩,⟨Xah,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Xah,Xah⟩,⟨XmU,(zp true [26,41,59] [] 0 0 (by decide)),XmU,XmU⟩,⟨(R XdV u87 87),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R XdV u87 87),(R XdV u87 87)⟩⟩,⟨⟨(R u78 XgI 78),Xxn,(R u78 XgI 78),(R u78 XgI 78)⟩,⟨XmV,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),XmV,XmV⟩,⟨(R XmW u110 110),(R (R Xxv u16 16) u80 80),(R XmW u110 110),(R XmW u110 110)⟩,⟨XmX,(R (R (R XvU u16 16) u64 64) u80 80),XmX,XmX⟩⟩,⟨⟨(R u49 XmY 49),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R u49 XmY 49),(R u49 XmY 49)⟩,⟨XmZ,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),XmZ,XmZ⟩,⟨Xna,XsF,Xna,Xna⟩,⟨Xnb,XxC,Xnb,Xnb⟩⟩⟩,⟨⟨⟨XyW,Xvu,(zp false [23,27,30] [] 0 0 (by decide)),XyW⟩,⟨Xnc,Xsg,Xnc,Xnc⟩,⟨XcO,(R (R (zp true [22,28,35] [] 0 0 (by decide)) u87 87) u93 93),XcO,XcO⟩,⟨Xew,(zp false [5,33,53] [] 0 0 (by decide)),Xew,Xew⟩⟩,⟨⟨XjB,(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),XjB⟩,⟨Xcj,(zp true [11,21,38] [] 0 0 (by decide)),Xcj,Xcj⟩,⟨Xdw,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),Xdw,Xdw⟩,⟨Xhu,(R (R XtU u16 16) u80 80),Xhu,Xhu⟩⟩,⟨⟨XhO,Xuz,XhO,XhO⟩,⟨Xnd,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Xnd,Xnd⟩,⟨Xgd,Xus,Xgd,Xgd⟩,⟨Xne,(R (R (zp false [15,33,54] [] 0 0 (by decide)) u16 16) u80 80),Xne,Xne⟩⟩,⟨⟨(R Xdd u90 90),(zp true [31,47] [16] 1 0 (by decide)),(R Xdd u90 90),(R Xdd u90 90)⟩,⟨(R u63 XbG 63),(zp true [19,31,55] [] 0 0 (by decide)),(R u63 XbG 63),(R u63 XbG 63)⟩,⟨(R (R XeE u80 80) u110 110),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R (R XeE u80 80) u110 110),(R (R XeE u80 80) u110 110)⟩,⟨Xfw,(zp false [17,39,57] [] 0 0 (by decide)),Xfw,Xfw⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Xnf,(zp true [41,47] [16] 1 0 (by decide)),Xnf,Xnf⟩,⟨Xau,Xtj,Xau,Xau⟩,⟨Xng,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Xng,Xng⟩⟩,⟨⟨XyY,XuC,(zp false [23,51,53] [] 0 0 (by decide)),XyY⟩,⟨Xnh,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Xnh,Xnh⟩,⟨Xni,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Xni,Xni⟩,⟨(R Xnj u62 62),(zp false [6,23,30] [] 0 0 (by decide)),(R Xnj u62 62),(R Xnj u62 62)⟩⟩,⟨⟨(R XhJ u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R XhJ u16 16),(R XhJ u16 16)⟩,⟨XbI,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),XbI,XbI⟩,⟨Xnk,(zp true [35,38,55] [] 0 0 (by decide)),Xnk,Xnk⟩,⟨XhR,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),XhR,XhR⟩⟩,⟨⟨(R XeH u80 80),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R XeH u80 80),(R XeH u80 80)⟩,⟨(R u26 Xcq 26),(zp true [14,31,55] [] 0 0 (by decide)),(R u26 Xcq 26),(R u26 Xcq 26)⟩,⟨Xhk,(R Xyb u64 64),Xhk,Xhk⟩,⟨(R u126 (R (R Xha u94 94) u110 110) 126),(zp false [17,20,23] [] 0 0 (by decide)),(R u126 (R (R Xha u94 94) u110 110) 126),(R u126 (R (R Xha u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Xnl,(zp true [7,11,35] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨(R u49 XcB 49),Xuf,(R u49 XcB 49),(R u49 XcB 49)⟩,⟨XiQ,(zp false [5,17,24] [] 0 0 (by decide)),XiQ,XiQ⟩⟩,⟨⟨(R (R Xza u14 14) u38 38),XvT,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Xza u14 14) u38 38)⟩,⟨Xcs,(zp true [7,35,55] [] 0 0 (by decide)),Xcs,Xcs⟩,⟨(R u102 Xcl 102),(zp true [26,31,47] [] 0 0 (by decide)),(R u102 Xcl 102),(R u102 Xcl 102)⟩,⟨XeA,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),XeA,XeA⟩⟩,⟨⟨Xnm,Xwy,Xnm,Xnm⟩,⟨(R u26 Xnn 26),(zp true [11,38,47] [] 0 0 (by decide)),(R u26 Xnn 26),(R u26 Xnn 26)⟩,⟨(R u109 Xel 109),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u109 Xel 109),(R u109 Xel 109)⟩,⟨(R u126 XiA 126),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),(R u126 XiA 126),(R u126 XiA 126)⟩⟩,⟨⟨Xgc,XuE,Xgc,Xgc⟩,⟨(R XaL u90 90),(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),(R XaL u90 90),(R XaL u90 90)⟩,⟨Xip,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),Xip,Xip⟩,⟨(R XfJ u127 127),(zp false [17,23,57] [] 0 0 (by decide)),(R XfJ u127 127),(R XfJ u127 127)⟩⟩⟩,⟨⟨⟨Xjc,(zb 41 4 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Xjc⟩,⟨Xno,(zp true [7,14,59] [] 0 0 (by decide)),Xno,Xno⟩,⟨(R u102 XbB 102),XtS,(R u102 XbB 102),(R u102 XbB 102)⟩,⟨Xnp,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Xnp,Xnp⟩⟩,⟨⟨Xjz,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Xjz⟩,⟨Xnq,(zp true [11,14,59] [] 0 0 (by decide)),Xnq,Xnq⟩,⟨(R XdJ u47 47),(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),(R XdJ u47 47),(R XdJ u47 47)⟩,⟨Xen,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Xen,Xen⟩⟩,⟨⟨(R Xek u90 90),(zp true [19,31] [16] 1 0 (by decide)),(R Xek u90 90),(R Xek u90 90)⟩,⟨Xnr,(zp true [14,19,55] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xfa,(R (R (R XxP u16 16) u64 64) u80 80),Xfa,Xfa⟩,⟨Xns,(R (R (R XuH u16 16) u80 80) u94 94),Xns,Xns⟩⟩,⟨⟨(R u113 Xec 113),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R u113 Xec 113),(R u113 Xec 113)⟩,⟨(R u26 Xbh 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Xbh 26),(R u26 Xbh 26)⟩,⟨(R u109 XeW 109),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u109 XeW 109),(R u109 XeW 109)⟩,⟨XeG,(zp false [17,27,57] [] 0 0 (by decide)),XeG,XeG⟩⟩⟩,⟨⟨⟨Xjh,XvO,Xwz,Xjh⟩,⟨Xnt,XsB,Xnt,Xnt⟩,⟨Xnu,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u93 93),Xnu,Xnu⟩,⟨Xnv,(zp false [6,9,24] [] 0 0 (by decide)),Xnv,Xnv⟩⟩,⟨⟨(R XjD u87 87),(zp true [11,14] [16] 1 0 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R XjD u87 87)⟩,⟨Xnw,Xul,Xnw,Xnw⟩,⟨XhF,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),XhF,XhF⟩,⟨Xnx,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Xnx,Xnx⟩⟩,⟨⟨Xny,Xty,Xny,Xny⟩,⟨XbK,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),XbK,XbK⟩,⟨XiP,(R XuK u94 94),XiP,XiP⟩,⟨XeT,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),XeT,XeT⟩⟩,⟨⟨XaS,(zp true [31,59] [16] 1 0 (by decide)),XaS,XaS⟩,⟨Xnz,(zp true [19,38,47] [] 0 0 (by decide)),Xnz,Xnz⟩,⟨XdG,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),XdG,XdG⟩,⟨XnA,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),XnA,XnA⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xzb 1),(zb 18 5 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u1 Xzb 1)⟩,⟨Xcz,(zp true [35,47] [16] 1 0 (by decide)),Xcz,Xcz⟩,⟨(R u63 Xac 63),(zp true [19,47,59] [] 0 0 (by decide)),(R u63 Xac 63),(R u63 Xac 63)⟩,⟨XnB,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),XnB,XnB⟩⟩,⟨⟨Xzc,(zb 48 5 (by decide)),(R Xsl u94 94),Xzc⟩,⟨XaK,(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),XaK,XaK⟩,⟨XnC,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),XnC,XnC⟩,⟨XeS,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),XeS,XeS⟩⟩,⟨⟨Xzd,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),(zp false [30,53,54] [] 0 0 (by decide)),Xzd⟩,⟨XnD,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),XnD,XnD⟩,⟨Xeg,(zp true [31,35,55] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨XnE,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),XnE,XnE⟩⟩,⟨⟨(R Xhf u16 16),Xsr,(R Xhf u16 16),(R Xhf u16 16)⟩,⟨XnF,(zp true [14,26,41] [] 0 0 (by decide)),XnF,XnF⟩,⟨XhC,(R Xug u64 64),XhC,XhC⟩,⟨(R u63 XnG 63),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u63 XnG 63),(R u63 XnG 63)⟩⟩⟩,⟨⟨⟨Xze,(zb 28 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Xze⟩,⟨XnH,(zp true [47,55] [16] 1 0 (by decide)),XnH,XnH⟩,⟨(R (R XcT u16 16) u64 64),XtL,(R (R XcT u16 16) u64 64),(R (R XcT u16 16) u64 64)⟩,⟨XnI,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),XnI,XnI⟩⟩,⟨⟨bk65.2.2.1.1.2.1,XtC,(R Xxo u64 64),bk65.2.2.1.1.2.1⟩,⟨XnJ,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),XnJ,XnJ⟩,⟨XcG,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),XcG,XcG⟩,⟨(R u126 XnK 126),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u126 XnK 126),(R u126 XnK 126)⟩⟩,⟨⟨XnL,(zp true [11,59] [16] 1 0 (by decide)),XnL,XnL⟩,⟨(R XaZ u90 90),(zp true [11,31,35] [] 0 0 (by decide)),(R XaZ u90 90),(R XaZ u90 90)⟩,⟨(R u102 Xgq 102),(zp true [35,55,59] [] 0 0 (by decide)),(R u102 Xgq 102),(R u102 Xgq 102)⟩,⟨(R u26 XnM 26),(R (R (R XuD u16 16) u64 64) u80 80),(R u26 XnM 26),(R u26 XnM 26)⟩⟩,⟨⟨(R u109 (R u78 XnN 78) 109),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u109 (R u78 XnN 78) 109),(R u109 (R u78 XnN 78) 109)⟩,⟨XbN,(zp true [14,35,59] [] 0 0 (by decide)),XbN,XbN⟩,⟨Xgm,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),Xgm,Xgm⟩,⟨(R u63 (R XiI u47 47) 63),(zp false [17,20,51] [] 0 0 (by decide)),(R u63 (R XiI u47 47) 63),(R u63 (R XiI u47 47) 63)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,XwS,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨XnO,(zp true [7,11,59] [] 0 0 (by decide)),XnO,XnO⟩,⟨Xax,Xwa,Xax,Xax⟩,⟨XnP,(zp false [5,17,53] [] 0 0 (by decide)),XnP,XnP⟩⟩,⟨⟨(R u78 Xzh 78),Xwn,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R u78 Xzh 78)⟩,⟨XnQ,XuN,XnQ,XnQ⟩,⟨(R u102 Xdm 102),(zp true [26,35,47] [] 0 0 (by decide)),(R u102 Xdm 102),(R u102 Xdm 102)⟩,⟨(R u63 XnR 63),(zp false [9,17,27] [] 0 0 (by decide)),(R u63 XnR 63),(R u63 XnR 63)⟩⟩,⟨⟨XnS,(zp true [14,47] [16] 1 0 (by decide)),XnS,XnS⟩,⟨(R u26 XcS 26),(zp true [11,41,59] [] 0 0 (by decide)),(R u26 XcS 26),(R u26 XcS 26)⟩,⟨Xit,(R (R XtX u16 16) u80 80),Xit,Xit⟩,⟨(R u63 XnT 63),(R (R (R Xxd u16 16) u80 80) u94 94),(R u63 XnT 63),(R u63 XnT 63)⟩⟩,⟨⟨(R Xgh u47 47),XxN,(R Xgh u47 47),(R Xgh u47 47)⟩,⟨XnU,XtF,XnU,XnU⟩,⟨XnV,(zp false [3,17,20] [] 0 0 (by decide)),XnV,XnV⟩,⟨XnW,(zp false [17,24,39] [] 0 0 (by decide)),XnW,XnW⟩⟩⟩,⟨⟨⟨Xje,Xtw,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Xje⟩,⟨(R (R XnX u87 87) u93 93),Xxy,(R (R XnX u87 87) u93 93),(R (R XnX u87 87) u93 93)⟩,⟨XaW,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),XaW,XaW⟩,⟨XnY,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),XnY,XnY⟩⟩,⟨⟨Xjt,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Xjt⟩,⟨XbY,(zp true [11,19,35] [] 0 0 (by decide)),XbY,XbY⟩,⟨XgS,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),XgS,XgS⟩,⟨XnZ,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),XnZ,XnZ⟩⟩,⟨⟨Xoa,(zp true [19,55] [16] 1 0 (by decide)),Xoa,Xoa⟩,⟨Xob,Xva,Xob,Xob⟩,⟨XgO,Xsy,XgO,XgO⟩,⟨(R XfA u64 64),(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),(R XfA u64 64),(R XfA u64 64)⟩⟩,⟨⟨Xoc,(zp true [31,35] [16] 0 0 (by decide)),Xoc,Xoc⟩,⟨Xod,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),Xod,Xod⟩,⟨(R (R (R XgK u16 16) u47 47) u64 64),(zp false [3,20,53] [] 0 0 (by decide)),(R (R (R XgK u16 16) u47 47) u64 64),(R (R (R XgK u16 16) u47 47) u64 64)⟩,⟨XiN,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),XiN,XiN⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 22 3 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Xoe,XtE,Xoe,Xoe⟩,⟨(R (R (R Xof u87 87) u93 93) u127 127),(R XvC u87 87),(R (R (R Xof u87 87) u93 93) u127 127),(R (R (R Xof u87 87) u93 93) u127 127)⟩,⟨Xfu,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Xfu,Xfu⟩⟩,⟨⟨Xzj,(zb 51 5 (by decide)),(R (R XsH u64 64) u94 94),Xzj⟩,⟨Xog,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Xog,Xog⟩,⟨XbE,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),XbE,XbE⟩,⟨Xgn,(R (R (R Xtx u16 16) u64 64) u80 80),Xgn,Xgn⟩⟩,⟨⟨Xzk,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [39,51,53] [] 0 0 (by decide)),Xzk⟩,⟨Xoh,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Xoh,Xoh⟩,⟨(R u102 Xio 102),(zp true [31,38,55] [] 0 0 (by decide)),(R u102 Xio 102),(R u102 Xio 102)⟩,⟨Xgx,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Xgx,Xgx⟩⟩,⟨⟨Xoi,(zp true [21,59] [16] 1 0 (by decide)),Xoi,Xoi⟩,⟨Xoj,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Xoj,Xoj⟩,⟨XhV,XvH,XhV,XhV⟩,⟨(R u126 Xok 126),(zp false [17,18,20] [] 0 0 (by decide)),(R u126 Xok 126),(R u126 Xok 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,Xdn,(zp false [20,23,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Xol,(zp true [55,59] [16] 1 0 (by decide)),Xol,Xol⟩,⟨Xco,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Xco,Xco⟩,⟨Xom,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),Xom,Xom⟩⟩,⟨⟨bk65.2.2.1.2.2.2,Xsu,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.2.2⟩,⟨(R Xon u94 94),XvZ,(R Xon u94 94),(R Xon u94 94)⟩,⟨Xoo,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Xoo,Xoo⟩,⟨Xop,(zp false [6,39,54] [] 0 0 (by decide)),Xop,Xop⟩⟩,⟨⟨Xoq,XxX,Xoq,Xoq⟩,⟨(R u26 Xor 26),(zp true [11,31,55] [] 0 0 (by decide)),(R u26 Xor 26),(R u26 Xor 26)⟩,⟨Xos,(zp true [41,47,59] [] 0 0 (by decide)),Xos,Xos⟩,⟨(R u26 Xot 26),(R (R Xsa u16 16) u80 80),(R u26 Xot 26),(R u26 Xot 26)⟩⟩,⟨⟨(R u78 Xou 78),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R u78 Xou 78),(R u78 Xou 78)⟩,⟨XbW,(zp true [14,41,55] [] 0 0 (by decide)),XbW,XbW⟩,⟨Xfk,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Xfk,Xfk⟩,⟨(R u126 XhN 126),(zp false [17,23,24] [] 0 0 (by decide)),(R u126 XhN 126),(R u126 XhN 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,Xxl,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Xov,(zp true [7,14,26] [] 0 0 (by decide)),Xov,Xov⟩,⟨Xow,Xwu,Xow,Xow⟩,⟨Xox,(zp false [5,20,24] [] 0 0 (by decide)),Xox,Xox⟩⟩,⟨⟨(R u102 Xzo 102),(zp true [26] [16,32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u102 Xzo 102)⟩,⟨Xoy,(zp true [7,47,59] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨(R (R u102 Xoz 102) u110 110),(zp true [26,38,59] [] 0 0 (by decide)),(R (R u102 Xoz 102) u110 110),(R (R u102 Xoz 102) u110 110)⟩,⟨Xgs,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Xgs,Xgs⟩⟩,⟨⟨(R u26 XoA 26),(zp true [14,59] [16] 1 0 (by decide)),(R u26 XoA 26),(R u26 XoA 26)⟩,⟨(R u26 XoB 26),Xwg,(R u26 XoB 26),(R u26 XoB 26)⟩,⟨XfY,(R (R XsO u16 16) u80 80),XfY,XfY⟩,⟨Xgk,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Xgk,Xgk⟩⟩,⟨⟨(R XoC u80 80),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R XoC u80 80),(R XoC u80 80)⟩,⟨XoD,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),XoD,XoD⟩,⟨XoE,XwT,XoE,XoE⟩,⟨XoF,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),XoF,XoF⟩⟩⟩,⟨⟨⟨XjC,(zc 4 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),XjC⟩,⟨XoG,Xwp,XoG,XoG⟩,⟨Xaq,(R XsJ u87 87),Xaq,Xaq⟩,⟨Xfz,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Xfz,Xfz⟩⟩,⟨⟨Xzp,XvD,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Xzp⟩,⟨XaB,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),XaB,XaB⟩,⟨XoH,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),XoH,XoH⟩,⟨(R XoI u64 64),(R (R XuY u16 16) u80 80),(R XoI u64 64),(R XoI u64 64)⟩⟩,⟨⟨XdE,XsZ,XdE,XdE⟩,⟨XoJ,Xvx,XoJ,XoJ⟩,⟨Xhg,(zp false [17,53] [46] 0 1 (by decide)),Xhg,Xhg⟩,⟨Xex,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),Xex,Xex⟩⟩,⟨⟨(R Xbw u90 90),Xsb,(R Xbw u90 90),(R Xbw u90 90)⟩,⟨(R u63 Xck 63),(zp true [19,31,38] [] 0 0 (by decide)),(R u63 Xck 63),(R u63 Xck 63)⟩,⟨(R XfH u110 110),Xxm,(R XfH u110 110),(R XfH u110 110)⟩,⟨XhS,(zp false [17,30,53] [] 0 0 (by decide)),XhS,XhS⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,Xwb,(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨XcJ,(zp true [38,59] [16] 1 0 (by decide)),XcJ,XcJ⟩,⟨XcI,(R XvW u87 87),XcI,XcI⟩,⟨XoK,(zp false [3,51,53] [] 0 0 (by decide)),XoK,XoK⟩⟩,⟨⟨Xjb,(zb 53 4 (by decide)),Xuk,Xjb⟩,⟨XoL,(zp true [7,26,47] [] 0 0 (by decide)),XoL,XoL⟩,⟨Xaj,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Xaj,Xaj⟩,⟨XoM,(zp false [6,18,54] [] 0 0 (by decide)),XoM,XoM⟩⟩,⟨⟨(R XoN u16 16),(zp true [11,35] [32] 0 1 (by decide)),(R XoN u16 16),(R XoN u16 16)⟩,⟨(R Xab u87 87),Xta,(R Xab u87 87),(R Xab u87 87)⟩,⟨Xhn,(zp true [31,55,59] [] 0 0 (by decide)),Xhn,Xhn⟩,⟨XoO,(R (R XvP u16 16) u80 80),XoO,XoO⟩⟩,⟨⟨(R XoP u80 80),(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(R XoP u80 80),(R XoP u80 80)⟩,⟨(R u26 XcV 26),(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),(R u26 XcV 26),(R u26 XcV 26)⟩,⟨Xil,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Xil,Xil⟩,⟨(R u126 (R (R XhZ u94 94) u110 110) 126),Xud,(R u126 (R (R XhZ u94 94) u110 110) 126),(R u126 (R (R XhZ u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,Xww,(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨XoQ,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),XoQ,XoQ⟩,⟨(R (R XoR u80 80) u94 94),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R (R XoR u80 80) u94 94),(R (R XoR u80 80) u94 94)⟩,⟨Xge,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Xge,Xge⟩⟩,⟨⟨Xzs,XsP,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Xzs⟩,⟨XoS,(zp true [7,35,38] [] 0 0 (by decide)),XoS,XoS⟩,⟨Xbv,(zp true [26,31,35] [] 0 0 (by decide)),Xbv,Xbv⟩,⟨(R u126 (R u102 Xiq 102) 126),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R u126 (R u102 Xiq 102) 126),(R u126 (R u102 Xiq 102) 126)⟩⟩,⟨⟨(R XoT u80 80),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R XoT u80 80),(R XoT u80 80)⟩,⟨(R u26 XcH 26),(zp true [11,35,47] [] 0 0 (by decide)),(R u26 XcH 26),(R u26 XcH 26)⟩,⟨(R u45 Xfo 45),(zp false [3,18] [46] 0 1 (by decide)),(R u45 Xfo 45),(R u45 Xfo 45)⟩,⟨(R u126 XfN 126),(R (R (R XwI u16 16) u64 64) u80 80),(R u126 XfN 126),(R u126 XfN 126)⟩⟩,⟨⟨(R (R (R (R u78 Xdp 78) u80 80) u94 94) u110 110),(zp true [26,31] [16] 1 0 (by decide)),(R (R (R (R u78 Xdp 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Xdp 78) u80 80) u94 94) u110 110)⟩,⟨XoU,(zp true [14,55,59] [] 0 0 (by decide)),XoU,XoU⟩,⟨XoV,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),XoV,XoV⟩,⟨Xie,XsU,Xie,Xie⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 0 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨XoW,Xuq,XoW,XoW⟩,⟨(R u102 XoX 102),XuW,(R u102 XoX 102),(R u102 XoX 102)⟩,⟨XdM,(zp false [5,20,51] [] 0 0 (by decide)),XdM,XdM⟩⟩,⟨⟨Xjr,(zp true [7,19] [16] 1 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),Xjr⟩,⟨XaX,(zp true [11,14,41] [] 0 0 (by decide)),XaX,XaX⟩,⟨Xgg,XrY,Xgg,Xgg⟩,⟨(R (R Xfq u87 87) u127 127),(zp false [9,24,30] [] 0 0 (by decide)),(R (R Xfq u87 87) u127 127),(R (R Xfq u87 87) u127 127)⟩⟩,⟨⟨(R u78 XoY 78),(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),(R u78 XoY 78),(R u78 XoY 78)⟩,⟨XoZ,(zp true [14,19,35] [] 0 0 (by decide)),XoZ,XoZ⟩,⟨(R Xpa u110 110),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),(R Xpa u110 110),(R Xpa u110 110)⟩,⟨(R Xpb u127 127),(R (R (R Xxx u16 16) u80 80) u94 94),(R Xpb u127 127),(R Xpb u127 127)⟩⟩,⟨⟨(R u49 Xpc 49),(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),(R u49 Xpc 49),(R u49 Xpc 49)⟩,⟨(R u26 Xpd 26),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u26 Xpd 26),(R u26 Xpd 26)⟩,⟨(R (R u109 Xho 109) u110 110),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R u109 Xho 109) u110 110),(R (R u109 Xho 109) u110 110)⟩,⟨Xpe,(zp false [17,27,51] [] 0 0 (by decide)),Xpe,Xpe⟩⟩⟩,⟨⟨⟨Xzu,XwX,XuT,Xzu⟩,⟨Xay,XtJ,Xay,Xay⟩,⟨Xpf,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),Xpf,Xpf⟩,⟨XfR,(zp false [5,51,53] [] 0 0 (by decide)),XfR,XfR⟩⟩,⟨⟨(R Xjf u87 87),XsT,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xjf u87 87)⟩,⟨Xda,Xvr,Xda,Xda⟩,⟨XeQ,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),XeQ,XeQ⟩,⟨Xpg,(R (R (R Xvv u16 16) u80 80) u94 94),Xpg,Xpg⟩⟩,⟨⟨XdX,Xwf,XdX,XdX⟩,⟨Xph,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Xph,Xph⟩,⟨Xhx,(zp false [20,39] [46] 0 1 (by decide)),Xhx,Xhx⟩,⟨XiE,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XiE,XiE⟩⟩,⟨⟨Xpi,(zp true [31,47] [32] 0 1 (by decide)),Xpi,Xpi⟩,⟨Xpj,(zp true [19,35,38] [] 0 0 (by decide)),Xpj,Xpj⟩,⟨(R XfZ u80 80),(zp false [3,24,27] [] 0 0 (by decide)),(R XfZ u80 80),(R XfZ u80 80)⟩,⟨XgR,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),XgR,XgR⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,Xtp,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Xbm,(zp true [41,47] [32] 0 1 (by decide)),Xbm,Xbm⟩,⟨(R Xpk u16 16),XuJ,(R Xpk u16 16),(R Xpk u16 16)⟩,⟨Xpl,(zp false [5,6,30] [] 0 0 (by decide)),Xpl,Xpl⟩⟩,⟨⟨Xjj,(zb 55 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Xjj⟩,⟨Xpm,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Xpm,Xpm⟩,⟨Xpn,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Xpn,Xpn⟩,⟨(R Xpo u38 38),(zp false [6,24,30] [] 0 0 (by decide)),(R Xpo u38 38),(R Xpo u38 38)⟩⟩,⟨⟨(R Xpp u16 16),(zp true [11,47] [16] 1 0 (by decide)),(R Xpp u16 16),(R Xpp u16 16)⟩,⟨Xcy,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Xcy,Xcy⟩,⟨Xpq,(zp true [35,38,59] [] 0 0 (by decide)),Xpq,Xpq⟩,⟨Xpr,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Xpr,Xpr⟩⟩,⟨⟨(R Xps u80 80),(R XsM u87 87),(R Xps u80 80),(R Xps u80 80)⟩,⟨Xpt,(zp true [14,35,38] [] 0 0 (by decide)),Xpt,Xpt⟩,⟨Xpu,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),Xpu,Xpu⟩,⟨(R (R u63 (R Xir u47 47) 63) u64 64),(zp false [17,20,24] [] 0 0 (by decide)),(R (R u63 (R Xir u47 47) 63) u64 64),(R (R u63 (R Xir u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 33 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Xpv,(zp true [7,11,38] [] 0 0 (by decide)),Xpv,Xpv⟩,⟨(R u49 Xan 49),XvG,(R u49 Xan 49),(R u49 Xan 49)⟩,⟨Xpw,(zp false [5,17,27] [] 0 0 (by decide)),Xpw,Xpw⟩⟩,⟨⟨(R u78 Xzx 78),Xxw,(zp false [24,30,53] [] 0 0 (by decide)),(R u78 Xzx 78)⟩,⟨Xpx,(zp true [7,35,59] [] 0 0 (by decide)),Xpx,Xpx⟩,⟨(R u102 Xdc 102),Xxq,(R u102 Xdc 102),(R u102 Xdc 102)⟩,⟨(R u63 XfV 63),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u63 XfV 63),(R u63 XfV 63)⟩⟩,⟨⟨Xpy,(zp true [14,35] [16] 1 0 (by decide)),Xpy,Xpy⟩,⟨(R u26 Xbj 26),(zp true [11,38,55] [] 0 0 (by decide)),(R u26 Xbj 26),(R u26 Xbj 26)⟩,⟨(R u109 XfG 109),(zp false [5,53] [46] 0 1 (by decide)),(R u109 XfG 109),(R u109 XfG 109)⟩,⟨(R XeK u90 90),(R (R (zp false [15,24,33] [] 0 0 (by decide)) u16 16) u80 80),(R XeK u90 90),(R XeK u90 90)⟩⟩,⟨⟨(R (R Xhw u16 16) u47 47),(zp true [26,41] [32] 0 1 (by decide)),(R (R Xhw u16 16) u47 47),(R (R Xhw u16 16) u47 47)⟩,⟨(R XbD u90 90),XuF,(R XbD u90 90),(R XbD u90 90)⟩,⟨Xez,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xez,Xez⟩,⟨Xpz,(R XvY u64 64),Xpz,Xpz⟩⟩⟩,⟨⟨⟨Xjk,(zb 41 5 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Xjk⟩,⟨(R (R XpA u87 87) u93 93),XvV,(R (R XpA u87 87) u93 93),(R (R XpA u87 87) u93 93)⟩,⟨(R u102 XpB 102),Xvt,(R u102 XpB 102),(R u102 XpB 102)⟩,⟨XpC,(zp false [5,23,30] [] 0 0 (by decide)),XpC,XpC⟩⟩,⟨⟨Xjd,(R XwM u87 87),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Xjd⟩,⟨XpD,Xtu,XpD,XpD⟩,⟨(R Xfe u47 47),(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),(R Xfe u47 47),(R Xfe u47 47)⟩,⟨XfI,(zp false [9,27,57] [] 0 0 (by decide)),XfI,XfI⟩⟩,⟨⟨XfF,(zp true [19,31] [32] 0 1 (by decide)),XfF,XfF⟩,⟨XpE,(R XxJ u87 87),XpE,XpE⟩,⟨Xgv,(R (R (R Xsd u16 16) u64 64) u80 80),Xgv,Xgv⟩,⟨(R XhW u64 64),(R (R (R Xwo u16 16) u80 80) u94 94),(R XhW u64 64),(R XhW u64 64)⟩⟩,⟨⟨(R u113 Xfx 113),(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(R u113 Xfx 113),(R u113 Xfx 113)⟩,⟨(R (R XbZ u14 14) u62 62),(zp true [19,26,59] [] 0 0 (by decide)),(R (R XbZ u14 14) u62 62),(R (R XbZ u14 14) u62 62)⟩,⟨(R u109 Xgr 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 Xgr 109),(R u109 Xgr 109)⟩,⟨XpF,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),XpF,XpF⟩⟩⟩,⟨⟨⟨Xjp,Xxr,(zp false [23,27,57] [] 0 0 (by decide)),Xjp⟩,⟨Xcg,Xue,Xcg,Xcg⟩,⟨Xbs,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Xbs,Xbs⟩,⟨XpG,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),XpG,XpG⟩⟩,⟨⟨(R Xzy u87 87),XvX,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xzy u87 87)⟩,⟨XpH,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),XpH,XpH⟩,⟨XdO,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),XdO,XdO⟩,⟨XpI,(R (R XwY u16 16) u80 80),XpI,XpI⟩⟩,⟨⟨(R Xif u16 16),XuZ,(R Xif u16 16),(R Xif u16 16)⟩,⟨(R u26 XcA 26),(R XsN u87 87),(R u26 XcA 26),(R u26 XcA 26)⟩,⟨XpJ,XxW,XpJ,XpJ⟩,⟨Xgo,(R (R XtI u16 16) u80 80),Xgo,Xgo⟩⟩,⟨⟨XpK,(zp true [31,59] [32] 0 1 (by decide)),XpK,XpK⟩,⟨(R u63 XpL 63),(zp true [19,41,47] [] 0 0 (by decide)),(R u63 XpL 63),(R u63 XpL 63)⟩,⟨XpM,(zp false [3,27,51] [] 0 0 (by decide)),XpM,XpM⟩,⟨XpN,(zp false [17,53,54] [] 0 0 (by decide)),XpN,XpN⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 1 (by decide)),XuM,bk65.1.1.1.1.2.1⟩,⟨(R XpO u87 87),(zp true [35,47] [32] 0 1 (by decide)),(R XpO u87 87),(R XpO u87 87)⟩,⟨(R u63 XaR 63),(R Xsx u87 87),(R u63 XaR 63),(R u63 XaR 63)⟩,⟨XhQ,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),XhQ,XhQ⟩⟩,⟨⟨XzA,(zb 51 0 (by decide)),(R XtP u94 94),XzA⟩,⟨XpP,(R Xxi u87 87),XpP,XpP⟩,⟨XpQ,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),XpQ,XpQ⟩,⟨XpR,(R (R XxH u16 16) u80 80),XpR,XpR⟩⟩,⟨⟨XzB,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [33,39,53] [] 0 0 (by decide)),XzB⟩,⟨XpS,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),XpS,XpS⟩,⟨XfB,(zp true [31,35,59] [] 0 0 (by decide)),XfB,XfB⟩,⟨XpT,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),XpT,XpT⟩⟩,⟨⟨(R Xix u16 16),XtV,(R Xix u16 16),(R Xix u16 16)⟩,⟨XbT,(zp true [14,26,47] [] 0 0 (by decide)),XbT,XbT⟩,⟨XdL,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),XdL,XdL⟩,⟨(R u126 XpU 126),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u126 XpU 126),(R u126 XpU 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 4 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Xbz,(zp true [47,55] [32] 0 1 (by decide)),Xbz,Xbz⟩,⟨(R (R XaG u16 16) u64 64),Xvl,(R (R XaG u16 16) u64 64),(R (R XaG u16 16) u64 64)⟩,⟨XpV,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),XpV,XpV⟩⟩,⟨⟨bk65.2.2.1.1.2.2,XiS,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.2⟩,⟨(R XpW u94 94),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R XpW u94 94),(R XpW u94 94)⟩,⟨Xas,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Xas,Xas⟩,⟨(R u102 XpX 102),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u102 XpX 102),(R u102 XpX 102)⟩⟩,⟨⟨XpY,(zp true [11,59] [32] 0 1 (by decide)),XpY,XpY⟩,⟨(R (R XpZ u90 90) u93 93),(zp true [11,31,38] [] 0 0 (by decide)),(R (R XpZ u90 90) u93 93),(R (R XpZ u90 90) u93 93)⟩,⟨(R u102 Xqa 102),(zp true [38,41,55] [] 0 0 (by decide)),(R u102 Xqa 102),(R u102 Xqa 102)⟩,⟨(R u26 Xfv 26),(R (R Xwj u16 16) u80 80),(R u26 Xfv 26),(R u26 Xfv 26)⟩⟩,⟨⟨(R u109 (R u78 Xqb 78) 109),(R XvQ u87 87),(R u109 (R u78 Xqb 78) 109),(R u109 (R u78 Xqb 78) 109)⟩,⟨XcD,(zp true [14,38,55] [] 0 0 (by decide)),XcD,XcD⟩,⟨XhG,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),XhG,XhG⟩,⟨(R u126 XdD 126),(zp false [17,20,53] [] 0 0 (by decide)),(R u126 XdD 126),(R u126 XdD 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,XsE,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Xqc,(zp true [7,14,19] [] 0 0 (by decide)),Xqc,Xqc⟩,⟨Xbo,XxE,Xbo,Xbo⟩,⟨Xqd,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Xqd,Xqd⟩⟩,⟨⟨XzF,XxQ,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),XzF⟩,⟨Xqe,Xwt,Xqe,Xqe⟩,⟨(R u102 Xdr 102),XuB,(R u102 Xdr 102),(R u102 Xdr 102)⟩,⟨(R u63 XdC 63),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u63 XdC 63),(R u63 XdC 63)⟩⟩,⟨⟨Xdq,XwU,Xdq,Xdq⟩,⟨(R u26 Xqf 26),(zp true [11,47,55] [] 0 0 (by decide)),(R u26 Xqf 26),(R u26 Xqf 26)⟩,⟨XeD,(R (R Xvy u16 16) u80 80),XeD,XeD⟩,⟨(R u63 Xqg 63),(R (R XsQ u16 16) u80 80),(R u63 Xqg 63),(R u63 Xqg 63)⟩⟩,⟨⟨Xqh,(zp true [26,59] [16] 1 0 (by decide)),Xqh,Xqh⟩,⟨Xqi,Xvf,Xqi,Xqi⟩,⟨Xqj,Xvo,Xqj,Xqj⟩,⟨Xdn,(zp false [17,24,53] [] 0 0 (by decide)),Xdn,Xdn⟩⟩⟩,⟨⟨⟨XzG,XuX,(zp false [23,24,27] [] 0 0 (by decide)),XzG⟩,⟨Xqk,(zp true [7,19,47] [] 0 0 (by decide)),Xqk,Xqk⟩,⟨Xql,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Xql,Xql⟩,⟨Xee,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Xee,Xee⟩⟩,⟨⟨XzH,Xsz,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),XzH⟩,⟨Xqm,(zp true [11,19,47] [] 0 0 (by decide)),Xqm,Xqm⟩,⟨Xqn,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Xqn,Xqn⟩,⟨Xhe,(zp false [9,30,57] [] 0 0 (by decide)),Xhe,Xhe⟩⟩,⟨⟨XfX,(zp true [19,55] [32] 0 1 (by decide)),XfX,XfX⟩,⟨Xqo,XwG,Xqo,Xqo⟩,⟨Xig,(zp false [17,24] [46] 0 1 (by decide)),Xig,Xig⟩,⟨(R XgW u64 64),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),(R XgW u64 64),(R XgW u64 64)⟩⟩,⟨⟨Xqp,(zp true [31,35] [16] 1 0 (by decide)),Xqp,Xqp⟩,⟨(R u63 Xqq 63),(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),(R u63 Xqq 63),(R u63 Xqq 63)⟩,⟨(R (R (R Xic u16 16) u47 47) u64 64),XvJ,(R (R (R Xic u16 16) u47 47) u64 64),(R (R (R Xic u16 16) u47 47) u64 64)⟩,⟨XdI,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),XdI,XdI⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 22 4 (by decide)),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.2⟩,⟨Xba,Xve,Xba,Xba⟩,⟨(R (R Xqr u93 93) u127 127),(R Xxf u87 87),(R (R Xqr u93 93) u127 127),(R (R Xqr u93 93) u127 127)⟩,⟨XgP,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),XgP,XgP⟩⟩,⟨⟨XzJ,Xtc,(zp false [23,30,51] [] 0 0 (by decide)),XzJ⟩,⟨Xqs,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Xqs,Xqs⟩,⟨Xcu,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Xcu,Xcu⟩,⟨XhH,(zp false [6,17,30] [] 0 0 (by decide)),XhH,XhH⟩⟩,⟨⟨XzK,(zp true [11,31] [16] 1 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),XzK⟩,⟨Xqt,(zp true [11,26,41] [] 0 0 (by decide)),Xqt,Xqt⟩,⟨(R u102 Xey 102),(zp true [31,41,47] [] 0 0 (by decide)),(R u102 Xey 102),(R u102 Xey 102)⟩,⟨Xqu,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Xqu,Xqu⟩⟩,⟨⟨Xqv,(zp true [21,59] [32] 0 1 (by decide)),Xqv,Xqv⟩,⟨Xaw,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Xaw,Xaw⟩,⟨Xed,(R Xxk u64 64),Xed,Xed⟩,⟨(R u126 Xqw 126),XwN,(R u126 Xqw 126),(R u126 Xqw 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,XrN,(zp false [20,23,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Xqx,(zp true [55,59] [32] 0 1 (by decide)),Xqx,Xqx⟩,⟨Xdf,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Xdf,Xdf⟩,⟨Xqy,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),Xqy,Xqy⟩⟩,⟨⟨bk65.2.2.2.1.1,XtY,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨(R Xqz u94 94),(zp true [7,31,47] [] 0 0 (by decide)),(R Xqz u94 94),(R Xqz u94 94)⟩,⟨(R u109 (R u102 XcR 102) 109),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),(R u109 (R u102 XcR 102) 109),(R u109 (R u102 XcR 102) 109)⟩,⟨(R u126 (R u102 XgZ 102) 126),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u126 (R u102 XgZ 102) 126),(R u126 (R u102 XgZ 102) 126)⟩⟩,⟨⟨(R XqA u80 80),(R XrO u87 87),(R XqA u80 80),(R XqA u80 80)⟩,⟨(R u26 XqB 26),XuA,(R u26 XqB 26),(R u26 XqB 26)⟩,⟨XqC,(zp true [41,55,59] [] 0 0 (by decide)),XqC,XqC⟩,⟨(R u126 Xii 126),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),(R u126 Xii 126),(R u126 Xii 126)⟩⟩,⟨⟨(R (R (R u78 XqD 78) u80 80) u94 94),(R Xte u87 87),(R (R (R u78 XqD 78) u80 80) u94 94),(R (R (R u78 XqD 78) u80 80) u94 94)⟩,⟨XcN,(zp true [14,41,59] [] 0 0 (by decide)),XcN,XcN⟩,⟨XgF,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),XgF,XgF⟩,⟨(R u126 XdW 126),(zp false [17,23,27] [] 0 0 (by decide)),(R u126 XdW 126),(R u126 XdW 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,XsX,(R (R XrP u64 64) u94 94),bk1.2.1.1.2.1.2⟩,⟨XqE,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),XqE,XqE⟩,⟨(R Xcf u38 38),Xya,(R Xcf u38 38),(R Xcf u38 38)⟩,⟨Xgj,(zp false [5,20,27] [] 0 0 (by decide)),Xgj,Xgj⟩⟩,⟨⟨(R u78 XzO 78),(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u78 XzO 78)⟩,⟨Xdj,(zp true [7,55,59] [] 0 0 (by decide)),Xdj,Xdj⟩,⟨(R (R u102 XqF 102) u110 110),(zp true [26,41,47] [] 0 0 (by decide)),(R (R u102 XqF 102) u110 110),(R (R u102 XqF 102) u110 110)⟩,⟨(R XhM u127 127),(zp false [9,23,39] [] 0 0 (by decide)),(R XhM u127 127),(R XhM u127 127)⟩⟩,⟨⟨(R u78 Xfn 78),Xuj,(R u78 Xfn 78),(R u78 Xfn 78)⟩,⟨(R u26 XqG 26),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R u26 XqG 26),(R u26 XqG 26)⟩,⟨(R Xhs u110 110),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),(R Xhs u110 110),(R Xhs u110 110)⟩,⟨XhE,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),XhE,XhE⟩⟩,⟨⟨(R XqH u80 80),(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R XqH u80 80),(R XqH u80 80)⟩,⟨XqI,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),XqI,XqI⟩,⟨XqJ,(zp false [3,17,53] [] 0 0 (by decide)),XqJ,XqJ⟩,⟨XqK,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),XqK,XqK⟩⟩⟩,⟨⟨⟨XiY,Xsp,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),XiY⟩,⟨XbV,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),XbV,XbV⟩,⟨Xbf,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Xbf,Xbf⟩,⟨XgV,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),XgV,XgV⟩⟩,⟨⟨XzP,Xxg,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),XzP⟩,⟨XqL,Xsn,XqL,XqL⟩,⟨Xhj,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Xhj,Xhj⟩,⟨(R XeF u64 64),(R (R XwE u16 16) u80 80),(R XeF u64 64),(R XeF u64 64)⟩⟩,⟨⟨XeZ,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),XeZ,XeZ⟩,⟨XqM,Xxa,XqM,XqM⟩,⟨Xiy,(zp false [17,57] [46] 0 1 (by decide)),Xiy,Xiy⟩,⟨XfS,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XfS,XfS⟩⟩,⟨⟨Xcm,(zp true [31,41] [16] 1 0 (by decide)),Xcm,Xcm⟩,⟨Xdb,(zp true [19,31,41] [] 0 0 (by decide)),Xdb,Xdb⟩,⟨(R (R Xhd u80 80) u110 110),XsY,(R (R Xhd u80 80) u110 110),(R (R Xhd u80 80) u110 110)⟩,⟨Xeb,(zp false [17,30,57] [] 0 0 (by decide)),Xeb,Xeb⟩⟩⟩⟩,⟨⟨⟨⟨Xjg,(zb 25 4 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Xjg⟩,⟨Xav,(zp true [38,59] [32] 0 0 (by decide)),Xav,Xav⟩,⟨XqN,(R Xxz u87 87),XqN,XqN⟩,⟨(R u113 Xer 113),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u113 Xer 113),(R u113 Xer 113)⟩⟩,⟨⟨XzQ,(zb 53 5 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),XzQ⟩,⟨XqO,Xuv,XqO,XqO⟩,⟨XqP,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),XqP,XqP⟩,⟨Xfl,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Xfl,Xfl⟩⟩,⟨⟨XeU,(zp true [11,38] [16] 1 0 (by decide)),XeU,XeU⟩,⟨(R XaQ u87 87),(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),(R XaQ u87 87),(R XaQ u87 87)⟩,⟨XqQ,(zp true [35,38,41] [] 0 0 (by decide)),XqQ,XqQ⟩,⟨XqR,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),XqR,XqR⟩⟩,⟨⟨(R XqS u80 80),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R XqS u80 80),(R XqS u80 80)⟩,⟨(R u26 XaI 26),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R u26 XaI 26),(R u26 XaI 26)⟩,⟨Xev,(R (R Xwc u64 64) u94 94),Xev,Xev⟩,⟨(R u126 (R (R Xej u94 94) u110 110) 126),(zp false [17,18,53] [] 0 0 (by decide)),(R u126 (R (R Xej u94 94) u110 110) 126),(R u126 (R (R Xej u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,Xaa,(zp false [20,24,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨XqT,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),XqT,XqT⟩,⟨(R (R XqU u80 80) u94 94),XwQ,(R (R XqU u80 80) u94 94),(R (R XqU u80 80) u94 94)⟩,⟨Xhy,(zp false [5,17,20] [] 0 0 (by decide)),Xhy,Xhy⟩⟩,⟨⟨XiT,Xbp,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),XiT⟩,⟨XqV,XxD,XqV,XqV⟩,⟨XqW,(zp true [26,31,38] [] 0 0 (by decide)),XqW,XqW⟩,⟨(R u126 XqX 126),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u126 XqX 126),(R u126 XqX 126)⟩⟩,⟨⟨(R XqY u80 80),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R XqY u80 80),(R XqY u80 80)⟩,⟨(R u26 XqZ 26),(zp true [11,35,55] [] 0 0 (by decide)),(R u26 XqZ 26),(R u26 XqZ 26)⟩,⟨(R u109 XgJ 109),(zp false [3,23] [46] 0 1 (by decide)),(R u109 XgJ 109),(R u109 XgJ 109)⟩,⟨(R u126 Xhi 126),(R (R Xsv u16 16) u80 80),(R u126 Xhi 126),(R u126 Xhi 126)⟩⟩,⟨⟨(R (R (R u78 Xra 78) u94 94) u110 110),(zp true [26,31] [32] 0 1 (by decide)),(R (R (R u78 Xra 78) u94 94) u110 110),(R (R (R u78 Xra 78) u94 94) u110 110)⟩,⟨Xch,(R Xxu u87 87),Xch,Xch⟩,⟨XfC,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u80 80),XfC,XfC⟩,⟨Xeo,Xuu,Xeo,Xeo⟩⟩⟩,⟨⟨⟨Xjy,Xwd,(zp false [20,33,51] [] 0 0 (by decide)),Xjy⟩,⟨Xrb,(zp true [7,14,47] [] 0 0 (by decide)),Xrb,Xrb⟩,⟨XaJ,XwC,XaJ,XaJ⟩,⟨Xfh,(zp false [5,20,53] [] 0 0 (by decide)),Xfh,Xfh⟩⟩,⟨⟨XzS,(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),XzS⟩,⟨Xrc,(zp true [11,14,47] [] 0 0 (by decide)),Xrc,Xrc⟩,⟨Xrd,(zp true [26,47,59] [] 0 0 (by decide)),Xrd,Xrd⟩,⟨(R (R XgL u87 87) u127 127),(zp false [9,24,57] [] 0 0 (by decide)),(R (R XgL u87 87) u127 127),(R (R XgL u87 87) u127 127)⟩⟩,⟨⟨(R u78 Xia 78),(zp true [19,26] [32] 0 1 (by decide)),(R u78 Xia 78),(R u78 Xia 78)⟩,⟨Xre,(zp true [14,19,41] [] 0 0 (by decide)),Xre,Xre⟩,⟨XiK,(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),XiK,XiK⟩,⟨Xfi,(R (R (R Xth u16 16) u80 80) u94 94),Xfi,Xfi⟩⟩,⟨⟨(R u113 XgA 113),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u113 XgA 113),(R u113 XgA 113)⟩,⟨Xrf,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Xrf,Xrf⟩,⟨XiG,Xui,XiG,XiG⟩,⟨Xrg,(zp false [17,27,53] [] 0 0 (by decide)),Xrg,Xrg⟩⟩⟩,⟨⟨⟨XzT,XsK,(zp false [23,27,51] [] 0 0 (by decide)),XzT⟩,⟨Xrh,Xvj,Xrh,Xrh⟩,⟨XaA,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),XaA,XaA⟩,⟨Xri,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Xri,Xri⟩⟩,⟨⟨Xjn,(zp true [7,59] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Xjn⟩,⟨XaN,XwV,XaN,XaN⟩,⟨Xgl,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Xgl,Xgl⟩,⟨Xrj,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),Xrj,Xrj⟩⟩,⟨⟨Xfs,XxI,Xfs,Xfs⟩,⟨Xrk,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Xrk,Xrk⟩,⟨Xrl,XxA,Xrl,Xrl⟩,⟨Xrm,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),Xrm,Xrm⟩⟩,⟨⟨Xrn,(zp true [31,55] [16] 1 0 (by decide)),Xrn,Xrn⟩,⟨Xro,(zp true [19,35,41] [] 0 0 (by decide)),Xro,Xro⟩,⟨(R u49 Xht 49),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u49 Xht 49),(R u49 Xht 49)⟩,⟨Xij,(zp false [17,51,53] [] 0 0 (by decide)),Xij,Xij⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,XuP,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Xcd,(zp true [41,55] [16] 1 0 (by decide)),Xcd,Xcd⟩,⟨(R Xrp u64 64),Xwq,(R Xrp u64 64),(R Xrp u64 64)⟩,⟨Xrq,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),Xrq,Xrq⟩⟩,⟨⟨bk1.2.2.1.1.2.2,Xwi,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.1.2.2⟩,⟨Xrr,(R (zp true [7,28,38] [] 0 0 (by decide)) u93 93),Xrr,Xrr⟩,⟨Xrs,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Xrs,Xrs⟩,⟨(R (R XgG u38 38) u62 62),(zp false [6,24,54] [] 0 0 (by decide)),(R (R XgG u38 38) u62 62),(R (R XgG u38 38) u62 62)⟩⟩,⟨⟨Xrt,(zp true [11,47] [32] 0 1 (by decide)),Xrt,Xrt⟩,⟨(R u26 Xru 26),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u26 Xru 26),(R u26 Xru 26)⟩,⟨(R u102 XdA 102),(zp true [35,41,47] [] 0 0 (by decide)),(R u102 XdA 102),(R u102 XdA 102)⟩,⟨Xrv,(R (R Xtd u16 16) u80 80),Xrv,Xrv⟩⟩,⟨⟨Xrw,(R Xun u87 87),Xrw,Xrw⟩,⟨Xdh,(zp true [14,35,41] [] 0 0 (by decide)),Xdh,Xdh⟩,⟨XiC,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),XiC,XiC⟩,⟨(R (R u63 (R XeB u47 47) 63) u64 64),(zp false [17,20,27] [] 0 0 (by decide)),(R (R u63 (R XeB u47 47) 63) u64 64),(R (R u63 (R XeB u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 4 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.2⟩,⟨Xrx,Xxe,Xrx,Xrx⟩,⟨(R u113 Xbc 113),Xxj,(R u113 Xbc 113),(R u113 Xbc 113)⟩,⟨Xry,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Xry,Xry⟩⟩,⟨⟨(R u102 XzX 102),Xtg,(zp false [24,30,57] [] 0 0 (by decide)),(R u102 XzX 102)⟩,⟨Xrz,Xtn,Xrz,Xrz⟩,⟨(R u102 XaP 102),Xtb,(R u102 XaP 102),(R u102 XaP 102)⟩,⟨(R u63 Xhp 63),(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u63 Xhp 63),(R u63 Xhp 63)⟩⟩,⟨⟨XrA,Xsk,XrA,XrA⟩,⟨(R u26 XrB 26),(zp true [11,38,59] [] 0 0 (by decide)),(R u26 XrB 26),(R u26 XrB 26)⟩,⟨Xhc,(R (R Xvb u16 16) u80 80),Xhc,Xhc⟩,⟨Xgf,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Xgf,Xgf⟩⟩,⟨⟨(R (R XiO u16 16) u47 47),(zp true [26,47] [16] 1 0 (by decide)),(R (R XiO u16 16) u47 47),(R (R XiO u16 16) u47 47)⟩,⟨(R Xct u90 90),Xwl,(R Xct u90 90),(R Xct u90 90)⟩,⟨XfU,(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),XfU,XfU⟩,⟨Xbp,(zp false [17,24,27] [] 0 0 (by decide)),Xbp,Xbp⟩⟩⟩,⟨⟨⟨Xjs,(zb 42 0 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Xjs⟩,⟨(R (R XrC u87 87) u93 93),(zp true [7,19,26] [] 0 0 (by decide)),(R (R XrC u87 87) u93 93),(R (R XrC u87 87) u93 93)⟩,⟨Xcr,XwW,Xcr,Xcr⟩,⟨XrD,(zp false [5,23,53] [] 0 0 (by decide)),XrD,XrD⟩⟩,⟨⟨Xjl,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Xjl⟩,⟨XcF,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),XcF,XcF⟩,⟨(R Xgz u47 47),(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),(R Xgz u47 47),(R Xgz u47 47)⟩,⟨XrE,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),XrE,XrE⟩⟩,⟨⟨Xhb,(zp true [19,35] [32] 0 1 (by decide)),Xhb,Xhb⟩,⟨Xcn,XrX,Xcn,Xcn⟩,⟨XhP,(R (R (R XtG u16 16) u64 64) u80 80),XhP,XhP⟩,⟨(R XrF u64 64),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R XrF u64 64),(R XrF u64 64)⟩⟩,⟨⟨XrG,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),XrG,XrG⟩,⟨XcQ,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),XcQ,XcQ⟩,⟨XhL,(zp false [3,20,33] [] 0 0 (by decide)),XhL,XhL⟩,⟨Xgb,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Xgb,Xgb⟩⟩⟩,⟨⟨⟨XzY,(zb 48 1 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),XzY⟩,⟨XrH,(R XvF u87 87),XrH,XrH⟩,⟨Xci,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Xci,Xci⟩,⟨XiD,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),XiD,XiD⟩⟩,⟨⟨(R XiZ u87 87),(zp true [11,19] [16] 1 0 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),(R XiZ u87 87)⟩,⟨XrI,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),XrI,XrI⟩,⟨Xfj,(zp true [31,35,38] [] 0 0 (by decide)),Xfj,Xfj⟩,⟨XrJ,(R (R XsL u16 16) u80 80),XrJ,XrJ⟩⟩,⟨⟨(R Xep u16 16),(zp true [21,38] [16] 1 0 (by decide)),(R Xep u16 16),(R Xep u16 16)⟩,⟨(R u26 XrK 26),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u26 XrK 26),(R u26 XrK 26)⟩,⟨(R u107 Xdt 107),Xsi,(R u107 Xdt 107),(R u107 Xdt 107)⟩,⟨XhI,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XhI,XhI⟩⟩,⟨⟨(R XrL u87 87),(zp true [35,38] [16] 1 0 (by decide)),(R XrL u87 87),(R XrL u87 87)⟩,⟨(R u63 XrM 63),(zp true [19,41,55] [] 0 0 (by decide)),(R u63 XrM 63),(R u63 XrM 63)⟩,⟨Xfb,(zp false [3,27,53] [] 0 0 (by decide)),Xfb,Xfb⟩,⟨XfO,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),XfO,XfO⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
