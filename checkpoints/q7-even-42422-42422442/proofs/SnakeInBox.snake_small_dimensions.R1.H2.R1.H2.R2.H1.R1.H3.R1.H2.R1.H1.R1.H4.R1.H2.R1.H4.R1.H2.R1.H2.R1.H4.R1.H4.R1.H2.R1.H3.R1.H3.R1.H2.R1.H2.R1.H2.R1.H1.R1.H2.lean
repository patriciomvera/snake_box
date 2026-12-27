import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388927) (lf 8781713142954398154832) (lf 57349)) (node (lf 104464276209806) (lf 17047249022) (lf 104464276209806) (lf 104464276209806)) (node (lf 1107989974220062870) (lf 9371810779537410097204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 792710503989641228) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499207) (lf 3162411) (lf 110510650499207) (lf 110510650499207)) (node (lf 127555161342088) (lf 711652306021744664) (lf 127555161342088) (lf 127555161342088)) (node (lf 34638576082975) (lf 950357387305697292) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 6567806583544469602324) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 864777994168942620) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704851525) (lf 116010288349232) (lf 5704851525) (lf 5704851525)) (node (lf 892973) (lf 9445795905419894161444) (lf 892973) (lf 892973))) (node (node (lf 117110136283269) (lf 107212584484888) (lf 117110136283269) (lf 117110136283269)) (node (lf 92484965266054652776169490) (lf 7084369466302363254814) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858267791) (lf 639585917903945736) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 882803388063350834) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1335435) (lf 3162371) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 864770297587531792) (lf 319523) (lf 319523)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 1071933684510556172) (lf 1007691) (lf 1007691))) (node (node (lf 1006739467) (lf 3326259) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7600770210677578252312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200686117047) (lf 1071972719321268238) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241445) (lf 1153002877057695764) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3162467) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015240155307) (lf 1144009971319816220) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165191) (lf 116011630624824) (lf 13893165191) (lf 13893165191)) (node (lf 140203773485231) (lf 801734195918815274) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282175639) (lf 954870333990141982) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286643) (lf 136350046027806) (lf 33538930286643) (lf 33538930286643)) (node (lf 663625) (lf 8707655911099364409352) (lf 663625) (lf 663625)) (node (lf 16712130791) (lf 129749620326456) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 9371720687753653223440) (lf 12148056197) (lf 12148056197)) (node (lf 1126004372998078618) (lf 9150485886046581620800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761941) (lf 8707800028486463782924) (lf 761941) (lf 761941))) (node (node (lf 3020038157) (lf 3277117) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 9371810785588751548574) (lf 950352990869733412) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040911047) (lf 765702100364902436) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458746023) (lf 954865381221548060) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668971721) (lf 134154579509308) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 9003074050948594499626) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122707067016) (lf 954870335600754742) (lf 84122707067016) (lf 84122707067016)) (node (lf 33538661720085) (lf 139649520484396) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 7231763265011608305676) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 1071961172301299772) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 100065222246416) (lf 15503646887) (lf 15503646887)) (node (lf 11658617006051033448476) (lf 139651802185806) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 876645) (lf 765690006005432334) (lf 876645) (lf 876645))) (node (node (lf 43432789794823) (lf 3293511) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318390243469) (lf 9150449835259330035736) (lf 97318390243469) (lf 97318390243469)) (node (lf 8657575993) (lf 1044951123167608870) (lf 8657575993) (lf 8657575993)) (node (lf 7315742763) (lf 882795691481956388) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 17046683676) (lf 4362477585) (lf 4362477585)) (node (lf 7315529741) (lf 1062977069569114216) (lf 7315529741) (lf 7315529741)) (node (lf 7852679219) (lf 1098975073886765104) (lf 7852679219) (lf 7852679219))) (node (node (lf 4093878299) (lf 1117002671837872200) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930803) (lf 7822284274044454305838) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 7674584201973245181964) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 1153055653616320572) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 155655) (lf 1153061708850118846) (lf 9003083092232709718120) (lf 155655)) (node (lf 2080612369) (lf 6420151563962208682000) (lf 2080612369) (lf 2080612369)) (node (lf 66524279136309) (lf 113261777895476) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885013) (lf 8560081960708442816524) (lf 16711885013) (lf 16711885013))) (node (node (lf 84122371432581) (lf 3375405) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831877675) (lf 819738698689249304) (lf 58827831877675) (lf 58827831877675)) (node (lf 69823216672815) (lf 1044951121422778380) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 792714902036152340) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060943) (lf 783720896249823260) (lf 61026184060943) (lf 61026184060943)) (node (lf 117111478853765) (lf 1071972721602969648) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906717868) (lf 801731997163995174) (lf 15906717868) (lf 15906717868))) (node (node (lf 7822230218758660702340) (lf 900827138058944536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816619602099) (lf 7822257243650597011486) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071971074416656582) (lf 6567779555349635563528) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1117027414004367540) (lf 1153019369732112434) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1143993478645252112) (lf 1368227) (lf 1368227)) (node (lf 34638576115755) (lf 139650191573046) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 882782497342455820) (lf 1810643) (lf 1810643))) (node (node (lf 10403029131) (lf 3408183) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 6420241640352802766872) (lf 26941055131685) (lf 26941055131685)) (node (lf 105015911309487) (lf 950356288330924052) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443547845) (lf 1071938082557100052) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524477583) (lf 954862082686615580) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 130856044576824) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773255855) (lf 93462515351594) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224791) (lf 13087637548) (lf 12282224791) (lf 12282224791)) (node (lf 33538661834789) (lf 6715425585324827770924) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 1062924286098341896) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 936853181466918968) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 7084333429808762830864) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026805) (lf 9371873836529263165504) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 9003056020057410568204) (lf 778319) (lf 778319))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 7379517368183718068248) (lf 33538124849165) (lf 33538124849165)) (node (lf 1581121) (lf 950363985986175012) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 792723698129174564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559501) (lf 3252619) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 900825483422728220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560226109437932765320) (lf 1062965523287736382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726417) (lf 8707664940288851722288) (lf 7315726417) (lf 7315726417))) (node (node (lf 118757524684936) (lf 878307492936286266) (lf 118757524684936) (lf 118757524684936)) (node (lf 93089501971846011145191444) (lf 7600869301964008489006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 9445372553860781031436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284712) (lf 1044949469739221052) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 11208417415) (lf 11208417415)) (node (lf 11208532105) (lf 7379562399781945344016) (lf 11208532105) (lf 11208532105)) (node (lf 35738356244527) (lf 950352988990685192) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 1062927584633225230) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81605370723245044590043142) (lf 3457353) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 792728653582860428) (lf 9371846792941266337816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12953567408) (lf 950357389318963242) (lf 12953567408) (lf 12953567408)) (node (lf 16846266603) (lf 1153011673150717988) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526737) (lf 6715398556030482104350) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124497688330010636) (lf 1099008065611399276) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16577880243) (lf 8560172052492199690288) (lf 16577880243) (lf 16577880243))) (node (node (lf 4093878285) (lf 13825761358) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123407855654) (lf 9150512897748741242926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728711) (lf 6494001588452941152268) (lf 1728711) (lf 1728711)) (node (lf 115457138711704186634747998) (lf 8560226106682844512324) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 9445804952201567518828) (lf 1204357)) (node (lf 4362330129) (lf 9150269686876188377104) (lf 4362330129) (lf 4362330129)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777817) (lf 801717703244398604) (lf 1777817) (lf 1777817))) (node (node (lf 110511187370117) (lf 3457327) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 954846689523630104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 96114251527134608856825886) (lf 950350790370050062) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7047258149) (lf 801722101559345172) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574514024582) (lf 3473751) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049810447) (lf 954857684640038940) (lf 61026049810447) (lf 61026049810447)) (node (lf 8412670170696942895236) (lf 950367285460631602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960527) (lf 1153012772662378534) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080579607) (lf 94568939094044) (lf 2080579607) (lf 2080579607)) (node (lf 102816619585683) (lf 7600923336363444011038) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071970524325265550) (lf 8707610875103090622472) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 1098976173398392882) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 7084261372214724771856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 94905178124558541550665770) (lf 105565599039546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728715) (lf 1071933684510588940) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3178809) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898341) (lf 7822203197156533583896) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200551866543) (lf 950363984912433172) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449944167) (lf 7674728321559367811092) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3457387) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221903) (lf 837769590141796380) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 116011227922492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144045712696787118) (lf 855777391849996330) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 31337759301641) (lf 11677319203) (lf 31337759301641) (lf 31337759301641)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912791167120) (lf 8707908112678497615880) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528440393785) (lf 1098992666072973368) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1105927) (lf 3457297) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 6715425569931664982032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 33539064504349) (lf 113263120072776) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248788689) (lf 9445795892225754628108) (lf 17248788689) (lf 17248788689))) (node (node (lf 94567664820362) (lf 3473729) (lf 94567664820362) (lf 94567664820362)) (node (lf 90673421184014633310388236) (lf 9371765728147973521432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4362592313) (lf 1071972720797663268) (lf 4362592313) (lf 4362592313)) (node (lf 13282196222757368004680) (lf 801730897383931940) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 26941189365777) (lf 1144019866924613660) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663051) (lf 1062965523690389572) (lf 1663051) (lf 1663051)) (node (lf 7315529777) (lf 1062946276330897456) (lf 7315529777) (lf 7315529777))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 134702322573461) (lf 6863008546213539004462) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 8559955859918876213260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410180968664) (lf 1062977062656868412) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733513) (lf 9150485859658302554128) (lf 15637733513) (lf 15637733513)) (node (lf 35738356211743) (lf 950363984107126792) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 9002947934765865107470) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 3490125) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 9371873814539030609944) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 140750441922736) (lf 950367284923760682) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040943819) (lf 1071946878650122276) (lf 16040943819) (lf 16040943819))) (node (node (lf 83417800140907063963435012) (lf 878307490117713936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 9150368773764572102686) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806735) (lf 6272523563778688778248) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528306159701) (lf 8781587024572645507120) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080563215) (lf 1144030866671910996) (lf 2080563215) (lf 2080563215)) (node (lf 105015642841239) (lf 9372062977818008420398) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 765688906225369100) (lf 1630359) (lf 1630359)) (node (lf 115457101795695841518534718) (lf 8781695121958818873412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 4362280977) (lf 774698303697944592) (lf 4362280977) (lf 4362280977)) (node (lf 11511056563710617616408) (lf 9371783759039157452854) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761931) (lf 9445534683447366664204) (lf 761931) (lf 761931))) (node (node (lf 13490069641) (lf 3244337) (lf 13490069641) (lf 13490069641)) (node (lf 102816082649227) (lf 6641539518842936737816) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115691405471) (lf 116008006647822) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778560549) (lf 81367887446036) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3440987) (lf 26939175854093) (lf 26939175854093)) (node (lf 61027123585039) (lf 819750793317302300) (lf 61027123585039) (lf 61027123585039)) (node (lf 98531217785703672605851654) (lf 1071972721737187378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 792726996664057898) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691175943) (lf 116561319460892) (lf 3691175943) (lf 3691175943)) (node (lf 8929043885775664726162) (lf 109961766567966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465169) (lf 8560054936911655288840) (lf 5436465169) (lf 5436465169)) (node (lf 8523800679) (lf 104457765879864) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 9371657637358869921808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 7674728317161321299980) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 6715425574329711493144) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200551833759) (lf 1062965520469164052) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577798375) (lf 9445795896623801139220) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3441009) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105904783) (lf 954863182198259740) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147913) (lf 127550328823868) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 1153014971685634090) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825410057) (lf 1116991674574110772) (lf 3825410057) (lf 3825410057)) (node (lf 64325524332597) (lf 109962706092076) (lf 64325524332597) (lf 64325524332597)) (node (lf 1745107) (lf 6051171644292049518604) (lf 1745107) (lf 1745107)) (node (lf 70926621024313) (lf 1153051255569743928) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738221912093) (lf 139651399532616) (lf 35738221912093) (lf 35738221912093)) (node (lf 17181671640) (lf 738668408241160206) (lf 17181671640) (lf 17181671640))) (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577771) (lf 102264782405656) (lf 130304007577771) (lf 130304007577771)) (node (lf 70922862567481) (lf 116009617260582) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241481) (lf 8781451909986754379812) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 3288719377) (lf 13825064988) (lf 3288719377) (lf 3288719377)) (node (lf 13893197963) (lf 1044951125986181200) (lf 13893197963) (lf 13893197963)) (node (lf 8657707057) (lf 882802288551755824) (lf 8657707057) (lf 8657707057))) (node (node (lf 12550660251) (lf 12885450816) (lf 12550660251) (lf 12550660251)) (node (lf 134152566751380) (lf 7084387489496965791790) (lf 134152566751380) (lf 134152566751380)) (node (lf 974919) (lf 6493992581253686394892) (lf 974919) (lf 974919)) (node (lf 8255266875) (lf 1071986461069115452) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 9740205143287027277830) (lf 3227943) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815433) (lf 116557896908816) (lf 15637815433) (lf 15637815433)) (node (lf 69823350956063) (lf 950340894631034892) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 738671706776043540) (lf 1892547) (lf 1892547))) (node (node (lf 113810124972175) (lf 3457359) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994347) (lf 136349643374616) (lf 34637904994347) (lf 34637904994347)) (node (lf 1614019) (lf 1071972721200316458) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 8781587017975575740452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 10939924496) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 7379508364282998194206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929465358) (lf 8707493781512778776584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 9003074054247129382960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 105014032031887) (lf 16644595832) (lf 105014032031887) (lf 105014032031887)) (node (lf 855784546461073558) (lf 9150422829054728552500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 8560054939110678544396) (lf 5973385289) (lf 5973385289)) (node (lf 141304358953151) (lf 9445795923012080205892) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 90117) (lf 1153061709118619886) (lf 8781713156148537688168) (lf 90117)) (node (lf 104464276177038) (lf 684626310076760080) (lf 104464276177038) (lf 104464276177038)) (node (lf 9076653868811560468630) (lf 9150485879449511854132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 792710504258076684) (lf 8120901657) (lf 8120901657))) (node (node (lf 10268778631) (lf 3195179) (lf 10268778631) (lf 10268778631)) (node (lf 127555161325704) (lf 774702701744455704) (lf 127555161325704) (lf 127555161325704)) (node (lf 69823216705583) (lf 116007872430092) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 765693304271880212) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3424597) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060967) (lf 900806791724777500) (lf 61026184060967) (lf 61026184060967)) (node (lf 6778593349) (lf 116010288382000) (lf 6778593349) (lf 6778593349)) (node (lf 15906717924) (lf 765703200144965670) (lf 15906717924) (lf 15906717924))) (node (node (lf 810731505810817156) (lf 878301993096364056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 92487031319406406334308386) (lf 100066161770526) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 6272559592575707807752) (lf 131405666967695) (lf 131405666967695)) (node (lf 134705544077493) (lf 1062947375842525234) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 3195139) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 34638710399027) (lf 113261912113206) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 1098955282677432332) (lf 614427) (lf 614427))) (node (node (lf 2885787659) (lf 3391797) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 9150296712871999160344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691307167) (lf 950349691261059092) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443613413) (lf 936830091722719252) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288473615) (lf 3195235) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 819754091852234780) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486430125394151096454) (lf 116012436029496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411798191) (lf 801734196187250730) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579237) (lf 9372062969021915398174) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 801715504221143048) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 130849266171960) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 6641611572038928285712) (lf 15369412773) (lf 15369412773)) (node (lf 1126004372998013082) (lf 109964048269376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820701) (lf 8781587004781436207116) (lf 6241820701) (lf 6241820701))) (node (node (lf 3020136461) (lf 3309885) (lf 3020136461) (lf 3020136461)) (node (lf 33538393350157) (lf 9371756720948718764056) (lf 33538393350157) (lf 33538393350157)) (node (lf 9371810785588751483038) (lf 950357388916310052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040911015) (lf 765702100633337892) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559503) (lf 3195253) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384938639) (lf 1116994970222805020) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 950373883335802942) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657952817) (lf 9445795908718429044778) (lf 8657952817) (lf 8657952817))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325524299813) (lf 6715425586424339398702) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 8559928838321111941132) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 936856480001851452) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 9371765723749927010320) (lf 100617059360903) (lf 100617059360903)) (node (lf 11658630518499183001628) (lf 136353669906516) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 876647) (lf 792711603769704462) (lf 876647) (lf 876647))) (node (node (lf 43433863667727) (lf 3375433) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 105563317338136) (lf 130304007577765) (lf 130304007577765)) (node (lf 8657575985) (lf 1062965521677123622) (lf 8657575985) (lf 8657575985)) (node (lf 7449960491) (lf 1062939679261130788) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 6715389548831227346974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7315431437) (lf 1071984268823871592) (lf 7315431437) (lf 7315431437)) (node (lf 16577896691) (lf 1153018270220517424) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944730714125) (lf 13423108168) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 8560027917512914272268) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 7674728344649111994430) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443678910) (lf 9445804950002544263272) (lf 77978150488493595035746308)) (node (lf 4362330141) (lf 6641512492847125954576) (lf 4362330141) (lf 4362330141)) (node (lf 35737953558553) (lf 116560312827956) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 8707655913298387664908) (lf 14564368537) (lf 14564368537))) (node (node (lf 9731907717) (lf 3391789) (lf 9731907717) (lf 9731907717)) (node (lf 32438747488267) (lf 837753097467166744) (lf 32438747488267) (lf 32438747488267)) (node (lf 69823216672799) (lf 1062965519932293132) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 792714902304587796) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743847) (lf 819749693805658140) (lf 34637770743847) (lf 34637770743847)) (node (lf 1026937276696404162) (lf 1098994319367241776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307833233580) (lf 1062940778772758566) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954862087049461892) (lf 954870333587488792) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617462112403) (lf 102265185058846) (lf 100617462112403) (lf 100617462112403)) (node (lf 936862535504150670) (lf 738665109437841416) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9150688575524852891828) (lf 855781789896507442) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 6346391609265000529936) (lf 1400995) (lf 1400995)) (node (lf 67624193450027) (lf 7379562422871689527354) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810635) (lf 936825693676208140) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3424567) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350187) (lf 94568200896536) (lf 33538393350187) (lf 33538393350187)) (node (lf 105015911309471) (lf 950357387842568212) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547813) (lf 1098959680723976212) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221927) (lf 1116991671687872540) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 134154579509304) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983758) (lf 855777391849963562) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 819750794189783086) (lf 12282159239) (lf 12282159239)) (node (lf 33538661834773) (lf 98967589650476) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858284177) (lf 936823494652952584) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783927) (lf 1062953972912341048) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9150368766067990708240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026797) (lf 116561118134336) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 9445777877827245113356) (lf 1040479) (lf 1040479))) (node (node (lf 774698310208405636) (lf 3375425) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723173) (lf 7822239225953552613400) (lf 59927477723173) (lf 59927477723173)) (node (lf 35738356260921) (lf 950373881590972452) (lf 35738356260921) (lf 35738356260921)) (node (lf 1908841) (lf 792723698397610020) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559497) (lf 3375481) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 954868679756480540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262138234951729288) (lf 1071972722542493758) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726385) (lf 9002812845468741419056) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757524668552) (lf 900827140340645946) (lf 118757524668552) (lf 118757524668552)) (node (lf 93091568025198314593337364) (lf 7822230230848925761582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 6493920523659648335884) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284696) (lf 1062963868517138492) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 105562780467216) (lf 15637733541) (lf 15637733541)) (node (lf 35738356244511) (lf 950356287525617672) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1062927584633257998) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062946280693907620) (lf 7822347312344609701912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 140750441922736) (lf 116009885696042) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726091) (lf 936838887815741476) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 878285499884830736) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 6862972508620426952734) (lf 12953460911) (lf 12953460911)) (node (lf 12249124504285802479628) (lf 1153055659186454644) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846315699) (lf 8707746005082144538672) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 93696104730989123407855638) (lf 113261375242286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 8707610877302113878028) (lf 2023635) (lf 2023635)) (node (lf 115457138711704186634616894) (lf 8707800059272789360708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 8658083905) (lf 9445831973799331790956) (lf 1335429)) (node (lf 1946361873) (lf 83572547584016) (lf 1946361873) (lf 1946361873)) (node (lf 66524816023605) (lf 7084387493895012302902) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 801717703512834060) (lf 16711885001) (lf 16711885001))) (node (node (lf 13490004101) (lf 3522863) (lf 13490004101) (lf 13490004101)) (node (lf 102816082665643) (lf 1116976278524887064) (lf 102816082665643) (lf 102816082665643)) (node (lf 96114251527134608588390430) (lf 950352989393338382) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7315693605) (lf 8707664924895688933396) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 1116987273641295900) (lf 34637770711055) (lf 34637770711055)) (node (lf 1026937276495052932) (lf 950373882530496562) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 8707718977986822127654) (lf 7449960495) (lf 7449960495))) (node (node (lf 3691192343) (lf 107214866432028) (lf 3691192343) (lf 3691192343)) (node (lf 133603213631667) (lf 7822284265248361283614) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 765686707202113544) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 1153019369732145202) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 7379409277394614468624) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 94905178124558541550665754) (lf 9371810782835944980538) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 1098955282677465100) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 9150368770466037219352) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200551866527) (lf 950367283447365652) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274535) (lf 8781587009179482718228) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 105015105904807) (lf 864791188308672540) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 104459980488764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712428351662) (lf 936842186350624810) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677893641) (lf 11678277678) (lf 1677893641) (lf 1677893641)) (node (lf 64324987412501) (lf 9371765739143089799212) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 8781713103371979554824) (lf 696403) (lf 696403)) (node (lf 70926621122665) (lf 1062977062656868408) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 7084360451406527102992) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 33539064438813) (lf 116561655005256) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248755921) (lf 9445804899425009385484) (lf 17248755921) (lf 17248755921))) (node (node (lf 94567463469188) (lf 3506497) (lf 94567463469188) (lf 94567463469188)) (node (lf 90673421238059478307651596) (lf 7084387477402337886232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4362592305) (lf 950352991003951142) (lf 4362592305) (lf 4362592305)) (node (lf 16712016103) (lf 801730897652367396) (lf 16712016103) (lf 16712016103))) (node (node (lf 936845489248256136) (lf 3473785) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288719405) (lf 1117002666804314140) (lf 3288719405) (lf 3288719405)) (node (lf 647243) (lf 1071972722945146948) (lf 647243) (lf 647243)) (node (lf 8657903697) (lf 1071953475719856176) (lf 8657903697) (lf 8657903697))) (node (node (lf 3959676955) (lf 927847081589628992) (lf 3959676955) (lf 3959676955)) (node (lf 134702322458773) (lf 7084369475098456277038) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 8707529812508821061644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 1071984262045827132) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9739988966106397196292) (lf 3326245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 109960827043856) (lf 11879620745) (lf 11879620745)) (node (lf 69823350956087) (lf 950373879711924232) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 8781713106670514438158) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387271) (lf 3359055) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062946280693858444) (lf 9150539907251877609496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 17181450416) (lf 950373881993625642) (lf 17181450416) (lf 17181450416)) (node (lf 16040943787) (lf 1098968476816998436) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371656237060) (lf 1116982327450206224) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 95668115193886) (lf 11879686289) (lf 11879686289)) (node (lf 43435743043599) (lf 6493884492663606050824) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306045013) (lf 8707908134668730171440) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 4228112399) (lf 16643981347) (lf 4228112399) (lf 4228112399)) (node (lf 135802505322675) (lf 139649654702126) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 765688906493804556) (lf 2023575) (lf 2023575)) (node (lf 141304358985967) (lf 9445777908613570691140) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335431) (lf 17249067201) (lf 1335431) (lf 1335431)) (node (lf 1297071879068254224) (lf 783705503086903312) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 11511308769138242404404) (lf 7600923349557583544374) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007709) (lf 76969840934924) (lf 1007709) (lf 1007709))) (node (node (lf 13490135177) (lf 3162419) (lf 13490135177) (lf 13490135177)) (node (lf 129205167022219) (lf 6715326495137909162008) (lf 129205167022219) (lf 129205167022219)) (node (lf 140200686117051) (lf 116008006680590) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906709733) (lf 1062930883168108564) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3490139) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122169870) (lf 837765192095219740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893181639) (lf 1153037515030003762) (lf 13893181639) (lf 13893181639)) (node (lf 7449731119) (lf 792726996932493354) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 1335324) (lf 10268893331) (lf 10268893331)) (node (lf 8929061900174174208146) (lf 9150512888952648220702) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465225) (lf 8707628889501600137224) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 107756703416376) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 6715389541134645952528) (lf 12148121765) (lf 12148121765)) (node (lf 138001528610987) (lf 136351925076026) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 8707745985290935238668) (lf 2056347) (lf 2056347))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7084360455804573614104) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200551768223) (lf 1071972719723921428) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257863) (lf 9445831925420820168724) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458746027) (lf 12214255644) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035269) (lf 127557509644348) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976881) (lf 8707718980185845383210) (lf 7449976881) (lf 7449976881))) (node (node (lf 84628054252196339615170568) (lf 1116999922052169780) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 113261241024556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 6124958620587021942796) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943320) (lf 1153055653616320568) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 9371756716550672252944) (lf 12282355879) (lf 12282355879)) (node (lf 33538661785629) (lf 116562057658446) (lf 33538661785629) (lf 33538661785629)) (node (lf 17181671632) (lf 8707601871202370748430) (lf 17181671632) (lf 17181671632))) (node (node (lf 43432789811215) (lf 3195205) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 9371783742546483036184) (lf 95119232770189) (lf 95119232770189)) (node (lf 4362575921) (lf 116009617293350) (lf 4362575921) (lf 4362575921)) (node (lf 16712016073) (lf 9002812838871671652388) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 14227767324) (lf 35737416605713) (lf 35737416605713)) (node (lf 1053955576127045770) (lf 1062965524495695952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380159482921549904) (lf 1044931877553012784) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 1098977826827436180) (lf 9150422825756193669166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 6567779557548658819084) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 1099008059235991612) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740205143287027277828) (lf 3260711) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96768164659336) (lf 136349106503696) (lf 96768164659336) (lf 96768164659336)) (node (lf 34638576148527) (lf 950350790235832332) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 8707601874500905631764) (lf 1892515) (lf 1892515))) (node (node (lf 113811198713999) (lf 3490127) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349391) (lf 9372062965723380514840) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630403) (lf 1098994318964588586) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707908128071660404772) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 9664225296) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 9150395795362336374814) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 9445363544462503018504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 9445795912016963928112) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014031999119) (lf 1144050655733727352) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107989974220161190) (lf 102266661453876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 8707628891700623392780) (lf 8120901717) (lf 8120901717)) (node (lf 141304358887615) (lf 9445804930211334963268) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155653) (lf 1153061709118619838) (lf 9003074085033454960744) (lf 155653)) (node (lf 855771350710796430) (lf 5829855753602429288464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777877) (lf 7231916387398939181068) (lf 1777877) (lf 1777877))) (node (node (lf 110511187370119) (lf 3244331) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 783709901133414424) (lf 1400875) (lf 1400875)) (node (lf 69823216705567) (lf 116007872462860) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 9002776801278559600660) (lf 1990819) (lf 1990819))) (node (node (lf 113811198828687) (lf 3473749) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 954849988058529820) (lf 34637904994319) (lf 34637904994319)) (node (lf 4899512325) (lf 950367285326413872) (lf 4899512325) (lf 4899512325)) (node (lf 130307833233580) (lf 792724797909237798) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954846693886673028) (lf 878304192119652376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031301390908245950482) (lf 9371765731446508404766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 666607515668217864) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498644) (lf 1071954575231483954) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 1116971880478375952) (lf 417827) (lf 417827)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 1152998479011184652) (lf 1007643) (lf 1007643))) (node (node (lf 2885804043) (lf 3506485) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 86871619387416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200686117039) (lf 950350790772703252) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676933) (lf 1044916484390223892) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957263) (lf 3309923) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221931) (lf 864790088797028380) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646665) (lf 127557509644344) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 8707664936990316838954) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 31339638579221) (lf 139648580960286) (lf 31339638579221) (lf 31339638579221)) (node (lf 663569) (lf 801715504489578504) (lf 663569) (lf 663569)) (node (lf 17114783987) (lf 134148203708472) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 6715398548333900709904) (lf 15369281669) (lf 15369281669)) (node (lf 1126002723126591642) (lf 9150512907644345892928) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761885) (lf 8707908114877520871436) (lf 761885) (lf 761885))) (node (node (lf 80999653353768227677749252) (lf 3162431) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477755949) (lf 6863008534118911098904) (lf 59927477755949) (lf 59927477755949)) (node (lf 9371810785588483047582) (lf 116009483042852) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781927) (lf 8707628904894762926116) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 3277173) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458745999) (lf 12482723868) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443769540) (lf 1044939574134595646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449747505) (lf 801737494453698608) (lf 7449747505) (lf 7449747505))) (node (node (lf 118757524684948) (lf 13087719478) (lf 118757524684948) (lf 118757524684948)) (node (lf 64325524299797) (lf 6862999539014284247086) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 8707502790911056789516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283625) (lf 1062957271447273532) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8707655914397899292686) (lf 942183) (lf 942183))) (node (node (lf 81604190059559036492267526) (lf 3408201) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 9371810764144247308312) (lf 130304007577741) (lf 130304007577741)) (node (lf 96718788228421268288241712) (lf 1071972720931880998) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 109412288176133265261412394) (lf 1071946878650089508) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 9150359766565317345310) (lf 11879702701) (lf 11879702701)) (node (lf 12249124504285802479684) (lf 1099005866588143720) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16846332147) (lf 8707718983484380266544) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946329101) (lf 13423370312) (lf 1946329101) (lf 1946329101)) (node (lf 34638441930791) (lf 9371810776238875213870) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 8707601870102859120652) (lf 2023641) (lf 2023641)) (node (lf 1144052310303654074) (lf 8781532989073698357310) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 9445831971600308535400) (lf 1106053)) (node (lf 2080579601) (lf 6715299469142098378768) (lf 2080579601) (lf 2080579601)) (node (lf 66524816023607) (lf 136351522422836) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777865) (lf 8781442889593360089100) (lf 1777865) (lf 1777865))) (node (node (lf 110510650499205) (lf 3506477) (lf 110510650499205) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 864774695634042904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216607263) (lf 1098994316951322636) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 8707655917696434176020) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842271574581174410) (lf 3408215) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 25841409253391) (lf 837764092583575580) (lf 25841409253391) (lf 25841409253391)) (node (lf 954873085387358340) (lf 116010422599730) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906668716) (lf 1044926379994873894) (lf 15906668716) (lf 15906668716))) (node (node (lf 954862087250813060) (lf 10939990040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816485367955) (lf 9371783745845017919518) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071971074416656526) (lf 8707601867903835865096) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1103514964915290292) (lf 1062947375842558002) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 32439015923739) (lf 7600923351756606799930) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056413) (lf 1044912086343712780) (lf 2056413) (lf 2056413))) (node (node (lf 13624254603) (lf 3506487) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 6641611576436974796824) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200551866551) (lf 116008409301012) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 1153002877057728532) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 12080021532) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485877828) (lf 140751649374264) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696983726) (lf 1062942977796014122) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6715326495144419672198) (lf 864786790463569966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299827) (lf 6863008545114027376684) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 1062924286098374664) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 1153029265336860728) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 136352327729216) (lf 35738222026781) (lf 35738222026781)) (node (lf 778271) (lf 8781713105571002810380) (lf 778271) (lf 778271))) (node (node (lf 79174300680324) (lf 3408193) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403915789) (lf 9150404799263056248856) (lf 59926403915789) (lf 59926403915789)) (node (lf 35738356260913) (lf 1044951123033391140) (lf 35738356260913) (lf 35738356260913)) (node (lf 8121032807) (lf 8707655926492527198244) (lf 8121032807) (lf 8121032807))) (node (node (lf 792713258540826760) (lf 3408249) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715618958) (lf 1116998268757737500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 950373883738456132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657936465) (lf 96761050234928) (lf 8657936465) (lf 8657936465))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 9150395804158429397038) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 666609714423037964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 1071971067906097212) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637129) (lf 9371810759746200797200) (lf 11879637129) (lf 11879637129)) (node (lf 69823350956091) (lf 950357387037261832) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 1071934784022216718) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3391821) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 9150512885654113337368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 17181450430) (lf 116009885728810) (lf 17181450430) (lf 17181450430)) (node (lf 15906726059) (lf 1044925280483246116) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 107212047613968) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702673) (lf 7084333437505344225310) (lf 11879702673) (lf 11879702673)) (node (lf 12249124504285802430476) (lf 5239505895649074839560) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9224480056519836713138) (lf 8560226095687728234544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 93696104730989123407757334) (lf 116559910174766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 8781397853597086302220) (lf 1728663) (lf 1728663)) (node (lf 115457138711704186097745982) (lf 8781587035567761784900) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 9445831974898843418734) (lf 1597573)) (node (lf 4362313753) (lf 9371630615761105649680) (lf 4362313753) (lf 4362313753)) (node (lf 66524279119897) (lf 9150422830154240180278) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564270233) (lf 8707664920497642422284) (lf 14564270233) (lf 14564270233))) (node (node (lf 10268844169) (lf 3178801) (lf 10268844169) (lf 10268844169)) (node (lf 102815948431499) (lf 10200776728) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691405495) (lf 950356287928270862) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585063) (lf 11543085084) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630279) (lf 1044951123972915250) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 8781713119864653971494) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691175955) (lf 107215269134364) (lf 3691175955) (lf 3691175955)) (node (lf 6863008549520194945170) (lf 105563719991326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465225) (lf 765686707470549000) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 8707718984583891894322) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 9150296708473952649232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 94905178124558541550600218) (lf 109963645616186) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 1152998479011217420) (lf 1728667) (lf 1728667))) (node (node (lf 11476885643) (lf 3326265) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 95667712540696) (lf 59926403964965) (lf 59926403964965)) (node (lf 105015642808479) (lf 950373880517230612) (lf 105015642808479) (lf 105015642808479)) (node (lf 7449927719) (lf 9002947938064399990804) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957257) (lf 3375473) (lf 5435957257) (lf 5435957257)) (node (lf 96218744414351) (lf 900819985864507420) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 116011630624828) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976937) (lf 1062942977796046890) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410069) (lf 11677491246) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 102266124582956) (lf 33538930286629) (lf 33538930286629)) (node (lf 942163) (lf 9003074032256896827400) (lf 942163) (lf 942163)) (node (lf 70926621122617) (lf 1071986461069115448) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 7379508356586416799760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738221977645) (lf 136352864600136) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752254075088) (lf 9445831921022773657612) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 94567664820356) (lf 3522881) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390292645) (lf 7379535382582227583000) (lf 97318390292645) (lf 97318390292645)) (node (lf 35738222010417) (lf 950356289538883622) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257865) (lf 7231925407792333471780) (lf 15638257865) (lf 15638257865))) (node (node (lf 936845489248239752) (lf 3506553) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622097) (lf 13422362652) (lf 35737416622097) (lf 35737416622097)) (node (lf 7181295691) (lf 1098994320709419076) (lf 7181295691) (lf 7181295691)) (node (lf 8657903665) (lf 1098975073886732336) (lf 8657903665) (lf 8657903665))) (node (node (lf 10671579283) (lf 12885426211) (lf 10671579283) (lf 10671579283)) (node (lf 99517749035156) (lf 9150404811357684154414) (lf 99517749035156) (lf 99517749035156)) (node (lf 974937) (lf 9445399575458545303564) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 1099005860212703292) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 9150512881256066826256) (lf 15637815461) (lf 15637815461)) (node (lf 35738356146207) (lf 1062965519663857672) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 6567779561946705330196) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431687) (lf 3408207) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 565315) (lf 1044951123436044330) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 1153011673150750756) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190675) (lf 1116999919636250640) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 6715425577628246376478) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465414) (lf 630578718380752904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528305913909) (lf 8781695110963702595632) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572064459407374) (lf 16644333688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015642742935) (lf 6863008549512073887796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 7010528436916257636364) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141304358985919) (lf 8781713136357328388164) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1597575) (lf 17249018049) (lf 1597575) (lf 1597575)) (node (lf 1297071878934036496) (lf 810727101253779472) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 11511308765289750364184) (lf 105565330604086) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 680011) (lf 1044912086343680012) (lf 680011) (lf 680011))) (node (node (lf 7379382255801213173892) (lf 3195187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6862972516324592599178) (lf 7084261376612771282968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691372719) (lf 950363984509779982) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443580645) (lf 1071938082557067284) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 3318163) (lf 1140973577) (lf 1140973577)) (node (lf 91277957943850287122137102) (lf 864786790262095900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512007) (lf 14160461880) (lf 13490512007) (lf 13490512007)) (node (lf 69826438094895) (lf 8707655929791062081578) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671562903) (lf 1597468) (lf 10671562903) (lf 10671562903)) (node (lf 8929061901273685835922) (lf 113260301500446) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 9002776794681489833992) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 114354578489400) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 7600833256674315042832) (lf 11611185285) (lf 11611185285)) (node (lf 855786745484361882) (lf 139650460008506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1126020867216195738) (lf 8781532961585907662860) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 24740957921293) (lf 3178813) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 7379508360984463310872) (lf 33538393350181) (lf 33538393350181)) (node (lf 7084410014100092207262) (lf 1098994317488193556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638257831) (lf 8707610890496253411364) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 3482023) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971407) (lf 1144014369366392860) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 129756532932668) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657952873) (lf 8707800044979138199594) (lf 8657952873) (lf 8657952873))) (node (node (lf 84122774184073) (lf 12080930868) (lf 84122774184073) (lf 84122774184073)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 6493893502061884063756) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950943288) (lf 1044939574134423612) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 6863008529720864587792) (lf 11745419399) (lf 11745419399)) (node (lf 95507501207548606221221916) (lf 136353267253326) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17181638864) (lf 747675607495917582) (lf 17181638864) (lf 17181638864))) (node (node (lf 43433863553039) (lf 3260741) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 8657575997) (lf 950363986120392742) (lf 8657575997) (lf 8657575997)) (node (lf 1117020816129425608) (lf 9445534696641506197540) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 16643981340) (lf 4362477613) (lf 4362477613)) (node (lf 7315529797) (lf 1071972723750453328) (lf 7315529797) (lf 7315529797)) (node (lf 13577380159482921353264) (lf 1062946276330930224) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 12550627467) (lf 1144021520621748288) (lf 12550627467) (lf 12550627467)) (node (lf 134152566636692) (lf 102266258800686) (lf 134152566636692) (lf 134152566636692)) (node (lf 974871) (lf 738667308461096972) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 1153051255569743932) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 84122371432583) (lf 3309863) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555161342116) (lf 9372062961325334003728) (lf 127555161342116) (lf 127555161342116)) (node (lf 34638576148511) (lf 950352989259120652) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 9002749779680795328532) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3539279) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060971) (lf 139648178307096) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663171) (lf 1153037514493132842) (lf 1663171) (lf 1663171)) (node (lf 893035) (lf 8781713118765142343716) (lf 893035) (lf 893035))) (node (node (lf 117108257235077) (lf 13087408144) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439284441139) (lf 98966650126366) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644899552838074382) (lf 6272532570977943535624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 9003083061446384140336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87421510402190) (lf 1144050657881211000) (lf 87421510402190) (lf 87421510402190)) (node (lf 1107989974220161174) (lf 7822284277342989189172) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 9445498654650347634700) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 8707908152260916215888) (lf 140204578889919) (lf 140204578889919)))))) (node (node (node (node (node (lf 90119) (lf 1153061709118554302) (lf 9445795942803289505896) (lf 90119)) (node (lf 2080612377) (lf 6346364587667236257808) (lf 2080612377) (lf 2080612377)) (node (lf 31339772813337) (lf 9150512901047276126260) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 7674638245168773726220) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490004103) (lf 3309867) (lf 13490004103) (lf 13490004103)) (node (lf 32438747504683) (lf 810731499300290584) (lf 32438747504683) (lf 32438747504683)) (node (lf 34638307647519) (lf 950367282910494732) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 6567833605142233874452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3490133) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123601455) (lf 10603446300) (lf 61027123601455) (lf 61027123601455)) (node (lf 97926681115941660810297348) (lf 1062965522348212272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307833233580) (lf 8707655927592038826022) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954862087250813074) (lf 878307490654584856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 92487031319405306755432466) (lf 7084387480700872769566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 8707529810309797806088) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117027414004498612) (lf 1098976173398360114) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 855760899175579660) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9597722763) (lf 3359031) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 9371657641756916432920) (lf 1417261) (lf 1417261)) (node (lf 140200686117023) (lf 950352989795991572) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 1062930883168141332) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957193) (lf 3342691) (lf 1140957193) (lf 1140957193)) (node (lf 105015240155303) (lf 900818886352863260) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120437257) (lf 129756532932664) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 9002812842170206535722) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 11544059948) (lf 10671546503) (lf 10671546503)) (node (lf 64325255864371) (lf 95669054717996) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 74770817679368) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 140746078781496) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 6862972500923845558288) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227823600260169882) (lf 113262583201856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 8781695091172493295628) (lf 1810645) (lf 1810645))) (node (node (lf 95117487743115) (lf 3277119) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 59926672416781) (lf 59926672416781)) (node (lf 9371806279240076607646) (lf 116009483075620) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15503777959) (lf 6567833613938326896676) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 3342709) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 1144016568389681180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7969930299079227113608) (lf 1044951124778221630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657936489) (lf 801737494722134064) (lf 8657936489) (lf 8657936489))) (node (node (lf 972861642219094152) (lf 1144021519950659638) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8781289767206029213708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812360920) (lf 1153029265336860732) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 13355835527) (lf 13355835527)) (node (lf 11879637157) (lf 102264245534736) (lf 11879637157) (lf 11879637157)) (node (lf 35738356244535) (lf 139654620758136) (lf 35738356244535) (lf 35738356244535)) (node (lf 942187) (lf 801718803024461838) (lf 942187) (lf 942187))) (node (node (lf 81605370723237347941498886) (lf 3424585) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 141300197744817) (lf 950356289807319082) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1098968476816965668) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 94568603549726) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249052440094292082700) (lf 1071986467847127148) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16443662515) (lf 8781505959779352690736) (lf 16443662515) (lf 16443662515))) (node (node (lf 4093878293) (lf 1144024269602144328) (lf 4093878293) (lf 4093878293)) (node (lf 93694038668630720082395158) (lf 109962840309806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777815) (lf 9445471633052583362572) (lf 1777815) (lf 1777815)) (node (lf 2089087) (lf 8781587032269226901566) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 8658083961) (lf 9003083094431732973676) (lf 1138821)) (node (lf 4362330137) (lf 7084234350616960499728) (lf 4362330137) (lf 4362330137)) (node (lf 66524279136281) (lf 9372062981116543303732) (lf 66524279136281) (lf 66524279136281)) (node (lf 2040025) (lf 9002803818478277361676) (lf 2040025) (lf 2040025))) (node (node (lf 10268778629) (lf 3359023) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 900803493189877784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 96111964126363120197550110) (lf 950340894765252622) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258181) (lf 801722101290909716) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581174406) (lf 3424599) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049810471) (lf 900814488306286620) (lf 61026049810471) (lf 61026049810471)) (node (lf 1026930679425286276) (lf 950363986925699122) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 1062940778772791334) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 133603213615283) (lf 7379562407478526738462) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416623758) (lf 6272640657369000624136) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1117027413064843444) (lf 1071954575231516722) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 94902964506261946789871642) (lf 7822284280641524072506) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810587) (lf 1062926485121630220) (lf 1810587) (lf 1810587))) (node (node (lf 10403045515) (lf 3522871) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 7084333434206809341976) (lf 59926672416811) (lf 59926672416811)) (node (lf 105015911243935) (lf 116008409333780) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 8781505944386189901844) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 131404458762415) (lf 1144013269854748700) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135164195684672269221896) (lf 104459175182396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1076488969238724782) (lf 1098971775351849002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1253401) (lf 954870335063883822) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 8707718961494147710984) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 1071971067906097208) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7231862348606289805445) (lf 3375377) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 9371729694952907980816) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064504365) (lf 139650862661696) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832836817) (lf 9003074034455920082956) (lf 14832836817) (lf 14832836817))) (node (node (lf 774698310208405636) (lf 3440961) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723149) (lf 100065759117336) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362592317) (lf 1062965521542905892) (lf 4362592317) (lf 4362592317)) (node (lf 8121032777) (lf 9002803831672416895012) (lf 8121032777) (lf 8121032777))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1450033) (lf 12885426204) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 1044951125180874820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657936433) (lf 855780690384846896) (lf 8657936433) (lf 8657936433))) (node (node (lf 2080612379) (lf 12483584058) (lf 2080612379) (lf 2080612379)) (node (lf 134702322573477) (lf 98967723868206) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 666609714691473420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315186392) (lf 1098992666072973372) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1122313) (lf 3260709) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 7600959357463881646096) (lf 15637815463) (lf 15637815463)) (node (lf 35738356211759) (lf 116007604027400) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 1152999578522845198) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431691) (lf 3457357) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062946280693907596) (lf 113259898847256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 140750441922736) (lf 950363986388828202) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846282987) (lf 1062939679261163556) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 878304191582781456) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783057) (lf 7600842271570151194654) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 8707800048277673082928) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 105015642841255) (lf 136351119769646) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 6494019602851450667020) (lf 2023623) (lf 2023623)) (node (lf 115457138711701987074490430) (lf 8707908145663846449220) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138823) (lf 17249067257) (lf 1138823) (lf 1138823)) (node (lf 4362313745) (lf 711647907975233552) (lf 4362313745) (lf 4362313745)) (node (lf 66524816023577) (lf 102266795671606) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711884953) (lf 8781451896792614846476) (lf 16711884953) (lf 16711884953))) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 1143997876691763224) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691405487) (lf 950357387439915022) (lf 106115691405487) (lf 106115691405487)) (node (lf 7852564517) (lf 9445534687845413175316) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973581) (lf 3391835) (lf 1140973581) (lf 1140973581)) (node (lf 61026049777679) (lf 810743593928343580) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302198343) (lf 1062965522482430002) (lf 5302198343) (lf 5302198343)) (node (lf 8523735119) (lf 9445795906519405789222) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691241495) (lf 116559171977244) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273753084066) (lf 9371810767442782191646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 663631) (lf 7010528434717234380808) (lf 663631) (lf 663631)) (node (lf 8523800691) (lf 9445795913116475555890) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 86871082516496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105015911276715) (lf 113262180548666) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 8707718963693170966540) (lf 2056395) (lf 2056395))) (node (node (lf 13624500363) (lf 3359035) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 9371729699350954491928) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200551833775) (lf 1044951121959649300) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040927463) (lf 9003074038853966594068) (lf 16040927463) (lf 16040927463))) (node (node (lf 82209907429028706310520840) (lf 3408241) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971431) (lf 927841584031383580) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 116012436029500) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657952877) (lf 1071950177185005610) (lf 8657952877) (lf 8657952877))) (node (node (lf 31337759285257) (lf 13087653934) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286613) (lf 105564659515436) (lf 33538930286613) (lf 33538930286613)) (node (lf 679955) (lf 9445795890026731372552) (lf 679955) (lf 679955)) (node (lf 66528306077753) (lf 1099008059235991608) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 9150395787665754980368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738221977629) (lf 9372062992111659581512) (lf 35738221977629) (lf 35738221977629)) (node (lf 14765719760) (lf 6567779558648170446862) (lf 14765719760) (lf 14765719760))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 9150422813661565763608) (lf 97318390292621) (lf 97318390292621)) (node (lf 4362575929) (lf 950357389050527782) (lf 4362575929) (lf 4362575929)) (node (lf 16712016101) (lf 8707664933691781955620) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 4362477615) (lf 1117005965339246620) (lf 4362477615) (lf 4362477615)) (node (lf 15772278987) (lf 1153037516237963332) (lf 15772278987) (lf 15772278987)) (node (lf 7047094321) (lf 855780690384879664) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671579275) (lf 12886237248) (lf 10671579275) (lf 10671579275)) (node (lf 134152566751396) (lf 100067235512366) (lf 134152566751396) (lf 134152566751396)) (node (lf 680007) (lf 6272631652368769122316) (lf 680007) (lf 680007)) (node (lf 8255332411) (lf 1153049056546455612) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 9740205143286557491204) (lf 3211559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 113259361976336) (lf 15637717129) (lf 15637717129)) (node (lf 69823350956079) (lf 1071972718918615048) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 738671706507608084) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 3440975) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189349415) (lf 9371900836136794882072) (lf 26941189349415) (lf 26941189349415)) (node (lf 581699) (lf 1062965521945559082) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 8707800041680603316260) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 9663963152) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 7084360459103108497438) (lf 12953460881) (lf 12953460881)) (node (lf 100948774286038799349235726) (lf 630578718649188360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087124272316468) (lf 8781713125362212110384) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 87421577519247) (lf 16643981379) (lf 87421577519247) (lf 87421577519247)) (node (lf 135802505322663) (lf 100067638165556) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7674611223571009454092) (lf 1777753) (lf 1777753)) (node (lf 141304358953199) (lf 9003074065242245660740) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204363) (lf 141304291852480) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 819734300642738192) (lf 303139) (lf 303139)) (node (lf 11511308769138242387992) (lf 9371810780636921724982) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1007699) (lf 1062926485121597452) (lf 1007699) (lf 1007699))) (node (node (lf 1138699) (lf 3277107) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 7379409281792660979736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115691372703) (lf 1062965520066510862) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241477) (lf 1098959680723943444) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524510375) (lf 11677319196) (lf 97318524510375) (lf 97318524510375)) (node (lf 15503843527) (lf 116011227922488) (lf 15503843527) (lf 15503843527)) (node (lf 140203773485263) (lf 8781442906086034505770) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893319) (lf 864777994370547742) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 792708305234821128) (lf 5436465169) (lf 5436465169)) (node (lf 17114800375) (lf 127550328635448) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 94567664025616) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998078634) (lf 7822320312737077985344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 9445615748240659480588) (lf 1810525) (lf 1810525))) (node (node (lf 1946296333) (lf 3244349) (lf 1946296333) (lf 1946296333)) (node (lf 26941055082509) (lf 9150395792063801491480) (lf 26941055082509) (lf 26941055082509)) (node (lf 9371810785588751548590) (lf 1153037513016737812) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577847527) (lf 6494019616045590200356) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3506545) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015105872015) (lf 864793387331960860) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 130856044576828) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 8707908131370195288106) (lf 7449944145) (lf 7449944145))) (node (node (lf 119307280490633) (lf 13087703092) (lf 119307280490633) (lf 119307280490633)) (node (lf 64325255864341) (lf 136350985551916) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 639588116927201292) (lf 1728659) (lf 1728659)) (node (lf 113643749955258445950812216) (lf 1062953972912341052) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 11208302727) (lf 11208302727)) (node (lf 12282290311) (lf 9150404794865009737744) (lf 12282290311) (lf 12282290311)) (node (lf 11658630518499585720364) (lf 9372062995410194464846) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 843877) (lf 8707610878401625505806) (lf 843877) (lf 843877))) (node (node (lf 43432789794827) (lf 3342661) (lf 43432789794827) (lf 43432789794827)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362543153) (lf 950367284655325222) (lf 4362543153) (lf 4362543153)) (node (lf 1925227) (lf 90163980468260) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 1144050653250650140) (lf 3288702993) (lf 3288702993)) (node (lf 5436383245) (lf 1098994321514725456) (lf 5436383245) (lf 5436383245)) (node (lf 13577380159482652917808) (lf 1071953475719888944) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 837756402512576650) (lf 954873085252239432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1499191) (lf 7600923345159537033262) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 738667308729532428) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 1153052355081388092) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9731907719) (lf 3326247) (lf 9731907719) (lf 9731907719)) (node (lf 127554490237064) (lf 139647641436176) (lf 127554490237064) (lf 127554490237064)) (node (lf 69823216705591) (lf 950356287794053132) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 6494019607249497178132) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3375445) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994343) (lf 819741997224149020) (lf 34637904994343) (lf 34637904994343)) (node (lf 1613893) (lf 950357389721616432) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 9003074047650059616292) (lf 893029) (lf 893029))) (node (node (lf 117110136316053) (lf 83567380234264) (lf 117110136316053) (lf 117110136316053)) (node (lf 63225878470707) (lf 6863008537417445982238) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967751) (lf 6493893499862860808200) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641205941) (lf 97860561862706) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 104464276209814) (lf 17046986878) (lf 104464276209814) (lf 104464276209814)) (node (lf 1107986125593821334) (lf 105565196386356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 6567833600744187363340) (lf 8120901705) (lf 8120901705)) (node (lf 140204578824383) (lf 8781695128555888640080) (lf 140204578824383) (lf 140204578824383)))))))
set_option maxRecDepth 524288 in
private def p30414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462e30a809702aa054c05380d3008e010c2a385f10385241e48f8906a313184432c518780ce042a479c95f11e5450e0ce9142a30b192c3c99184a23308ac88c51858e321d7c3f79183a22e24d28c0c5b30bf605bc3ba86430b9124ee49e893aa1ef0e2487b517f8f3e20128bec4b321e945ee0ce81fd03920714075817500f9224e46b8892a2f32594448c93d112117462dc85d087f745b43df43f987f217cc1fd51778c1607128bac62d0c5e1102875c4ad21d545ce2c1810ca2e318bc88f516f812e41028b6d03f129901f6044807d005145ae30a81c4a2d310cc454c8a922cf256c45c51658b6614042e251638076033a453c95f114d1c86390915ea2c3445c4a5490b92be242c2ef515f8f4a1ea434348d591ae23528aec96511f324f447c50258f2a1024812515b8be607fa8acc37d0395455e3a28f5ca2ab12cc81445d182fe17428a9c5ff0d9e1f028a8c7a30f95453e24f914f00b6080a8a7c49f224243c48a6c1d50051452e2f99149893240a283ac5b920e9451e0eb81fca28b07f48a1c141039122ae4a888aa90af254442b50f9a1f225728a0c4a7100a18ec0ff513f8fba1f6c343513d8086060c89dc01f01a544e62de87db0ed944de1888f5ea26b1f7c259880aa26703e42c551318b7217422e6c5b90b9944be0af8394a25b1c843938686a2571df43bf8686a2530e2421e512786fa3e2a892c6170389448e20383eaa243127c88fc1a903fd447630b90faa237075c07581fc915f235c45751198dda0a8288bc95f12b944563d181a922270e241fe511183b240a422081a303520e62886c6090c8e4432887c51b0a99443640e8658a21714cc480c90111cb256c47251098c2e43fa883c4ab035240a2882c95b12c1440e3ef879f1032126c40251018c1e20143168658a1ff06740e250fd8d6e200a87dc1a10389218e48f886290b7256c42d50f992be232a87bc1a10f560ff287ac19d205143ce30487caa1e3075c0ff4235807208d2877c5592069418e055833720c521d603a86c790ea255c41746c58d8e1b142fa50ed8de61cb2875c7df21d31eac40250e78086034a872c0ab0195438e34d8706a1c304ec06550df8dda02ac16f82a2a1930f9435a90c8a16f1a8c385509f816a18f2837c0ab20dd035611690b681a3034400780d490db427c43650dd830a06bc20f50db8c2e071a83cc6c30de641e413250d982be060a867c22d219d435e3548786a1ab1b042c550d38dc60c44052828e9107015c186821f1106095432f8663046643148664883843e21d443b895712b221a444182330cc24332460c933118143461048a8ca19f057c1e89070a19b0294186828ea197184c36d87cca193087c18a8252a18f00340c150c38162430a862c88110d1430e19182a0a18321e443450bf83d2031285ec15f0086060a85dc4f50b86141a85cc22d0cea19f41328019073942de00b801f04ca19dc1ce50b58142046406246078c0e17d2822c15f128f012c2e5818a9057012c82247d19056251a3e4c7c90bca1f42859c1dd03b600a2858c223084a1334842483d92b220f2857c885104a4052856c67d0e0542ae0968362a15319f439648219042002a853c33500ca0a8433a8264a14b1adc84750a384420f8c1c150a190ea255c44a83629047208c005509f929222fa84ec1fb020d426e02280d2a1331bd431e489b92ae226a84bc7fb097d42560f4845ca12704b4062406b80d617d2848c6f30d6e0cec847c7fb0e5925164998944a107420c22f451389f2144a832c22720c94186113906090f3255c43a4825904a21e2493c6691056249a433c93310cd423627d80670b0e1b0429146eb8e061ba4375863ca117089c3558767049600441cc50898ece1e1a843c877113f25644414827904e227a842c1eb01460adc22e828d2107220445e50819136255c458507f89f20134356850ea0fb13e402686ad0a2141ee27c804d0d5a144a440c957110122764ac889ca0f3005c15050778bce1002421c91d108541d632385d0a0e7135c5a750718ece0e6a837c321053941b6170906b808a032a834c94910d9419e37b80b70545419635587670736004412550638de60a82830c395072e0044337824a8e1b191c30286568e131c24336870ca02b088c02b830d04a9043e35b86dc821b043400b810ea01b1d9c1e7878a94df16842d2859714dd40268049015200a1cdc8065009a02a402282fc0550d66095280ad05f0e8e1cd480a505fa01e1cf4809505d850209ec35086dca0b71d9c34e8784a0b302c437682a4a0af254c474c93d11d1415630685af0cad414e2dc86050be9414619b904f8de61cba826c437073a19f4152504b8dea0a82824c445208f1f8c3f086868a9f075c01445498a9e178c2a4504589f2172c35485128ddf1bc4377863ca08718540e350418c2a072281fc95b120140f60eb80b89207240c4a8885ca077154c2b348fb8ab21642416c82d11f540e61498442a06f16a42c7c51b0b1d40d628d85a90b1540ce3ef8806a063191c5cf47338de60a92398c7330cea1cc221fc6170391072e0e88451086507060e585e7038110f621f863b087940be0d181d5040940b61a18264a0571a7436e502983b207fa813c40508ce40961be83eaa0470df422483caa043180c20787bea03f1cfc39c8fd0a03b02a4056863ca037057c1cc5019843e08d280bc0430199) (ReplayFast.packedGroup 6 0x1aac3c2527d892e13aa93dc6d70f9149e6365875ea4ef12943948808a4eb1adc89f52738d6e1a7434351f3890647ca938d13f100549be2f385e5092a444a936c045049549ae12d827ca4d31b5436c868684bb097413d52678d4649963738686a31f20648c7526386d613aa930c7df0881497e36d87cea4bb1c9438f8686a4b705bc8d052598052495e0eb80ff03f948de36785ff0f26192c2a985170e2e15d447b88f9246e259430f87e8a4ab40b40e052538a4617d2928c16f1d59493e30881c4a49b17148e8856ca4971714924d16d0f7548de46b890f0a62063c91b4955921a2552923c69d2056491633b8786a4871aa42855241902e463a91fc7650f0d48f620487bea4771f7c4055239834248de03781c8a46b1aec81552338a361622918c1a1039148be310856aa45b0cf4827522b808e1432914c5172199489e07a8028a44b03f40808028923f019448f5223812a0702910c79f1005487e0b3806f0381487604a81c887270e4c3b6521b8dae1a1a82dc3d520b60f7290cc5f30391485e0ce81c8a42b1c3c40552138dce1c1a908c05f04f9483e27f876f0b99483625c81fea41723e44b287eea2171404320910b0b8d48261fd85c8a40f192c0c9879b121a259c3f452058aea45743f45203a05a0a0a900c0a7019d47fe0d487ab09720ff28fec041013947ee3d584b9101547e636d86d70a1d47c63c991f0a3ef12cc8fac7df1009218647c8860a3e71c643f651f18e2e1fa28f7c5ef0f9d47b602180caa3d712d48c251e98c421fa28f3c2990885257e302895ea3cb1f8c86151e38b6615342a4851509fe238481f85c4a3c300f404e51df803e060a8eec69d2056476e33b8784920324042e251a9a3521712377c03b019e005c04e45858dde16142ad5197881e465a8ecc5170aed475e020850c92b706ac4ad50ef81de43ba8ead15d0ae9474e28085c70aca47464778904a39f06cc6d451cd8af645743f651a18c8214048d085c68eb715d43ad893f905a24fa472c52d11ca15928e5c1a30051472631c8590a38f07f40ec84be8f1f1aa428747898f1e19bc3c451c58d2240628e1c1a302c924660058918a3831f543f551ad8d3e143a8d5c7350ae9461612d8400a1a343443dd45338d9e14ca8a7c04d0d5a092a868c5d90a5943362a98574a1630f3413583fea14f0e241fc50858096143a83cc71909121fba837c7170ae941363d187cca05b00f402085cea04701842fa495f8c8e19524adc1a5005123ae2b2857511e623aa4acc60b2355255e407918492a306a48a7494f844642124a4c20d21a1250e17c90b0927b08b48264933880a408a498c3c5235908d634c8234925f08ac853492585ae41ba491c22121992486115907884a30884128491f845240b21c2c22507090e0e1128382870f08941c34381844a0e0212ac22104a90966110825884a70884129428f84460a3a146c22305190a4611182908a0f13d42834233843e08ca11cc21f047115de32485768b9316cc2e445c58b6617123f5c64b0fd507d632681f48fdb192c3f647e98c961fa23f8c64b0fe115f6324857c8af719242bd45758c9215d22bcc6490af108de10f82368463087c1184915923e2452486c91f1219214e4a4885290672524419491792b2245a411c959104524764ac894291b7256446d486b92b221aa372c93d0dc923be49e88ee90a324f4428490f92a2243a48dc951129d24464ad891091db256c47648a392b6228a445c95b1115244e4af8912916f257c45b488f92be223a464c8c9125d237e46488de8a33247428c484d923a213241bc91d106d231e49988c6916724cc459485592662152334c9570cd120864ab8820918b255c462484592ae2112372c9310dc919a64908668923324943344917924619a2313c9190c4d245648d8626922724543134911922e189a2efc9110bbd243e48785de921b244c2ef48e1921a177a28cc8e10a3146fe35982578442095a8dec437053e19f414e801f073546ee0ce81fe8fdf192c3f750218f2a40828cdc617233544be116912ea1a7088c86950c38456430a831c22b20c541661159058a01b1aac8065071845a41c2832c3cf20c9422e1e7908aa0a31b0c828504b8456412a399c22b0e65092e113824a8a1713e4285451189f214423b6c5bd0ed905962df816484cb08a4132429d84560a722e7c5b90b9d174e2dc85d28ab713f42ad450d89f21432287c4f90a1d148e27d8522854b08ac152429f84560a7a151c22b05450a8611582a0873708b41cd439d845a0e721ccc22d07310e561168394872f08b41cb501b845a406a8dcc1a1087d44e63d29138a1bf08ac86f50678456419a8dbc60d0cb146d63078658a36703dc0ec84af040146c625c9170a1fb064c1f647a98f5243f28d7c5f3038946b61df83c71dbd46ae0e281c902ee01f28d4c4ff0a8d469e2e18d0aa34b025c8d1c19d208123c648f88f0a2cb17e48b248e591ca23b28d0c9010a5903ae07580f10051467e2f8854c91cf43e427248d792a2239a42fc8d710bd25763e0894b12be192c4ae87eaa20b1f54325847f0f361faa45cd10511714676037843ea3371e8c3e751998faa11fc8ac51338a3616ac89951978f2a1f028cac4b921d1464e47988e28b1f04142c745c78b66171a8c8c5170a61463e3cf87ca90531404296400b8016247441450f7895a43da8c6c69b0d0d)) (q (ReplayFast.packedGroup 6 0x42cc8238440a6bb08ec1eb455981de15642c546e9a6ba1c0c37488028c4b145c32286010a0205ac2e391a111fe23cc8d545cb8c8e173a218c5cb0a2110be2188625085d486e369921aa53702c4379936ca1bf20342794bb38c064a6c8cb4b6397662d8c2428bac85bf02ac16f849721bd4f060068017019d4efe02386a50a254ef60da8a82a77702ac16f53b9845a08ac22253b7841e2a3a82fc22120bd4ed611582a30cfe00a29d9c01301a54ec6055829ca18b43149ba53af8ec20e1a9d6c871106e01ca9d5c075275320dc43853a78cea1c1a9d2c20713494e8e24e84e8a5a74b4c11c53a1890a304a9cfc6e1051d4e765f18c4f0e3a311a9cdc71717d54e660298074a72f04540298072a72b0dd427447c58f8a1e129c9d0c127014e4634b87610eed4e3e23c847308da2dfa969d2d301894e36245847f170d4e2e0f980e4a71301549be538787ca094a9c2c05504ad044602d8110a7071b8c147538180ae0c5c9be537f837201ca9bec6b504a94dee04a8282a6f3283c518820714414dde0588732a5334a641b15375806a08c29b9c6170f9d0fa61db83bb1de50f9e1f485dd07cd06b60de81aca6e302c419a82a0a6df00bc80c5299a5320a3a9b6c33d05414dae05182f7051d3a3e9b58e8f07823b429b5c3ab075239da454c40711514b9e25192e6a6d31c743f653678f26203c3f4536586de13a21fac5f310062014361834107ea09929b1c76707314d8633b877b205507ee0fd84f0a6bf00ec09c931c9f071a7435b86f320561dec3434ed79f060eec1d28ed69f073b8c1d78f82a6bb1b9c381453f8a7e1a7c0208510a49b17e4926535b8d361a8c3e340af82ba02bc01451f38faa47ca9acc1a9093e080a9abc71720de1e6c90553558c1602240be81c2a6a7380c76582cd1eb94d4614f82a501560bca851c76121454d3e020869f0a7e143a9a6c6ed0d4e0b74383509b85b6426a8b0c79322c14d2e19282a0a6930d9c27753478a4a1b729a2c6f325094d0e1ee934182be0e7299ad341266a37cc15a8ddea66b0aec99a53419c5e3bbc1598f34a67f4cfc15b82c91d894cfe6fd82b11bc94cf615d8fcaa67704ec0a4858aa673003c00f81849e63003400c81849c4f008c00a80d29beb389c6fa8f3b056e38da6fac2b9059e37d2713cfbf1e620aec71353379c361ee471a5335859a3b0a999c337265d4cc6192932f8de60a7a996c08f010600a2995c01f03154ca6021818aa64f191406181ec923f1b0c48f53258c8e181432c53238d721eb28f2c1d9088210f48f28200a643012c01451c18f26470207fc10301fe00a298fc047263b029c066531b81560332026c049009a173a98cc6790cfe1cba98bc67300261a140c1878722614c56336872ea6271c045d553118c4215d2987c96511f241ba984c6050c8e4c1c3b3901b26114c363518786a617181432393058b9a4c1489853098f0e1aa42e75307a26217340af93058096060a981c62d0c5e110a8b0c7bf22c21fa2980c00d01994bfe33a86dca5fb12248af51d58086011c2e7515f8e3a145c2a991d50fe103ae97980eb034f4bcc1018201034e153a079d15f101103b607680f300514bee045807f00514ade02292b6a5f3029c0854721900a1c8440352f783b2080297ac5e70be2152a950d105115e4a82979c1d5034607fa8e1c1d5238522b623e8197114a074c456886303e94bc624c8200a5df068c8a443cba30205bc228837d0795466641b892c9173466445c9104a5db00ec06652eb8aa615e2974c2930879474e3b58398a397069c8e5506f8b42154c28b906ea35716842a991ab23a54b9e07b8200a5cb081c5d0516986fa11f48b488a4a283206c8a04aff8326064457f52e38f2a1e4c59e5141a2b619642f285e7228125564aa87c0a5c318342d7854ca5bf203c53f515b8c5e18b4253915b094e201296ec21314b14b6e30685af0cb94b660828200914b065c45252d78ab618f296ac0e325174a2c0fa524d8c82140492648a588fa40921e5c8a507954b4e834883ea5a31e543c98c28a59f179c32c52c9a5924b449678f1b059237ba968c2a9057e0af46f952cf85620acc70152c9a5923b2c6ec82b71d7d4b269648dd705863b0a966c2a905820af479a52cb85620ad47ae52c9855a0aac6ef41ad82b606b2963c049258b1aac12552c3a58612342418b7ea5872da42428bd0a57f4afc23f848b16d54b063678956a57f121c23d848917194af60258512a57703ec0a952b98c82154c8d0874723a515063f791610f8114d62a085350be92de635d86b90be92af62c583450b11295652a8abd041a2de2436c86d08c54ade35382e704954ad607c81fca5671e4c3ca8a62a56330945cf848b18c94a9655f92a516f54abe3ba864124114ab628085c6a5571dd452c52a986d60a82953c441209610f2952c20d14ad4a8e05282fb05190b7e16f9118a073125c81c490786e20bca457c8af12d1229648388a4a54311fc812529f8eea2bd294ed0212537458488248a983260df423f879b233222a41f55299913e225a941c09b034241028bad2830a89063624a838922e9061e0c68011030d4a5e35e8264a52b003c04e51518c1e4542949c5f923a54a4638c87eea51f02c4014528d810e00a2497c0b1125d4a2e430857aa51318ac32a52878faa120c3f5528581560a82941c0410a254a0627e863ca4ff) (ReplayFast.packedGroup 6 0x19e434187ad281d3ffe341867f09fa3ffaa3dc6710cf21b725bccb790db94f4633c84fb0cfe13f49e8467b8ce619ec11482270dba09f2904c5fb241151e63108566a8ef0ccc13e42d985b21c22a3ac05b020d51ce20083f90f4e0e6aa38c6ed054951be20a840f17ed51b63c987d5090a2572a35c099050151a611d83dca6874d0c1eb5467814e041aa32c15f0735518e33986810e0d021e90880870505255e3678956a8c34b1ca2fd07f27a551769e987630f0e19ac3d65361a35a4d849e9545b8c0a41d43c785caa39f14f4816850e8c33252c88b90788adb02dc152451d8a3a161212ec07f04b915a62b486190ad9361e6c391cea8b308ec17454579e9a0eac7a25455850609ec35e902aa85b206ca165453886e0baa4abc35912ad241e11d8906a35b14ec8d6545186d613a2a27c37109e551363768702a8971a6c36e86758cea1c0a9b0c69d26c21e1aa24c3672745511e336867d0f0d5116856930ca1d3206c25090e8a88719b433e87849b0f06d40dc8d86a88306d47534ed787de0e7274dc2e30e11098e13184008d531aa402385129d2742b4a1c4e7b9dae3a6c73d83a31d2550fe3d58808a15b19bc85651cfa39e3a6a975c71d01ba4baaa1ec6ed053d50ce14a9432a44f1a9c12540ef81de489aa1dc295088550e63518784a86f103c3ca891b115640841f5876f06f60f62a1ac0fb0b1950ce12f8028a067126c8195211a4220a0aa18c5e520ed50be778823b2423484404e542d893613b27a0cf411e7d50ae24291c0a853126c8fa523d8f2a48f2a13c6ab0f0d509611383d4a84712749b254218126090413d541f850e10d2a0ec24307b9506e0378167280d4e3e81681c291a30d5c234871b09ca1d7c49d88d095530d5c1ae8aa8983311c42358c18970b4e3c5c28b8ca8331c6c975528d801a003c083510f8c1a16a4887522f8c3648ba37fd2690c1a16a428d85450a9a010494646fd8dfe1bf448b54178952429aa0ac603082e1f02a09c5530a2e4fdaa08cecd257e3c727cac7950f26307a79dcbff0eea312a792cd071ac21d046b3442988523cec7ca84271f7d10a62148f3508463c92214c429084a3e327a0cf2d0f6e3d02a07c4fb0b7617d2a06c7010eb9502e06380c900514abe195832710150e361c692aea81317842f681c29c1f383c2e18dcaa55f066c0b251af8bc217b40e251a98bca46ba7ddc19f00d93d86116822907fd3d662f585bd07360ffa7a7cf591ec2170c74544cf899e135c26884df1ead133e2678f4f09b63e62267c4d3099e3d32750cfbb1d42170c7d64b8588d62e124cbc54d0a8e1a7c289490192c2459c21947bf8b66190448847bd932e26640144565920214b203dc17f244501e62fd8775255e1efc0b3894d038640fc2f891a8800301e4000807a8a07168437f85030ac917563de85d50f85501e2d086cf221550163c994038e2e50063f7915d25d54ffe0d0921ca30b12dc3d581a123094ff61ee83d50ece0e729fdc9a3134a00a21fdc5ff0c8214043ba83faa7f312bc81452cf8402080c31792cea7ef1e4c3ea871724094fd632685530a2e14b447188f3121607c42bb53f388960d7427252158c1a16a432b49138a2e154c2d986410a0214b447188f3122615d43e99214a7e3080c10085e70c5e195a9f7c46d08ce2cf29f6c1a9096a080a9f5d1310b961dbc27f87c320ae14b29f4c5ad0cae178c2f3858b0c7207f29f3c64125594e3633d822904561a043958348970b119c2368b84a2d3074c8b4510b8bf2442a8d0c5f923414dae239938ca5970ab49b550a3874e428a83cc79b20f1068e0d181fca5871a4411943e9877e0fa295fc2a92595465e96187e7257d1466301919689ef13dc28c4949842225229f1c81127c510c6354843087eb01a41fa41ad80ba06b29a5c6f32695426e055909aa2a320748a852418c1e4902906c1a9241908d610f8234924b08ac4924921866e24829f2c19d2291172e30285caa58f0f4c96353e38faa11b430353e18342493a303c7930fd509861c48243048209822c2c5b90c0d0fee1fd85c4816718f4059858491d7154c47553df87ba0f543b38784a7bb07640fe53d9833a072488d807c9fd316ec27d86170f3e17d27cdcfa11c36158c7cd4eff9dfe3fa41dc83c31dc53fa67d08fdb077a3bba7dbc70113513bfe7db8eff076a3f6a738c0db1ce13da67b493dc869b12741a64f69a7be4f647b4881b1fd14f4e30286470b993fc627e867f09f619e42d693d30b153fa67f78ff11fd227ba7f8c64727aa4f6a7f7c4f909f618342d780990a8d3fa650089f909f219fc33c86710dba27942d085010d9e3fa42d689eb0e561c5c7f84f6989f219e4338932525b61b744fc89ef13ca1b3c2808fef1fe61d3c3808f6906ea26a29efc81d279e4f764be820913394f6e4ce8207131d4f6633f86710e054f5e25284f0a7ab13e434186710c16173c2e6817f0f0d3ffe3f2863c837b06f42fa4ffd9ffa3db439d8ffea7a703ec3968588a7a31cb42c853cf86ee13ca97ad2f520814f361ba84f2a79708bc99a82cb267d4f2621c863ca78f4d4417553c58b7613ec7c2c7ab1f094f0e30485ce9f47185c2dd84fb0f463e160d085f49de308ec1b882828c27184c92f4ee584ea1f2276cced91de23b941d48fa29de30e8c1d08ef09db33b647c283b51f1d4db64f3850113e109861fc825f04c2))) (q (q (ReplayFast.packedGroup 6 0x4ae62cd92b89f0708ac7c1515f8b2a457a97ec79b25f9496e2fc925aa223037c88846258b2e189283bd0770f9d543e1e791ef8ece1e325f4c5e323dd036e06d80d917d1543620884071839542e258923aaa131aac3c64ddf858e377a3d0c7a10f9d541e35095058092092a3f1c7e10fc6486c82387a10f99540e2df85bd073109761b6825caa031a9c11d8706a9fb1afc3d645338a0214caa5cc045297112062408c12a9ef1dd45e752818b764a0293fd27f07a9521ea438c5aa84b08b4a12523d8eea48f2562c417158953960718a7686370d6406c848d0e320c6a495c8db125552ee1438f18a8371eac2508808a2db1dd48c0916d0ba9492e1b680ed029927664ec8960a49349242e452198eea4342905c45b264d479e38b920b2199265e0e081c90be2265c0258546a3c71f542da5075a166479c0144c1982d61722282c0bb0a09187e2d0906f0e2e154c28b88f7240a187c48749d9a2ce10d24eac02f0d2608da4aec06f050111d630893fe8863012c218447188e211d23c7c5e52431193614090b104f516de2e7878f226116d63c9895c8aeb145c2cd857483b705d40ed45098c2a05f42844505829a055406b85930aed140e23c8c1881c30dcc0a940df845a08ac21e407980f253dc4ed89d715c6037c62580e118861b3c30890d10b423cec04a922329ae07240b381750be2067c8d080290a2e311c2d6855881c301e40708c1d01be312ca7b8ae3012e18542d790550c7e478ca728f3a81c301e406f8c4b29ee2b8c30894fd188648c4a0d90fa81bf53dc03c8ae313aa2764326870d0b2616bc2d68c43188e2d3c2ff86cf0a2e154c322924b183a065c3ca90750ede1eec4a5894d12a623cc48588ed11d248a42bb85b50b6e140c29687150e22037c0708504a0eb30743ca86cf0bfe182c83a93d302fe13fca5d90578a5a415c8a9524b80f253dc571860b27fd478e04b85af0bf616cc308864d032e1e548f195010d96492aa72d4d729c9540604b87bb0d9653fe8b785f125c114be28b85950a5d4956323860502fe4954a2d54a78d9e154ca5354fd834245ba925d24b129613fc48585150a8d53ee35286a30b9953e638d8574a9ef01e41038b4ea9eb010c0c2528b8b36145c071928aa9e708ec1b982f28a0b141448c49558c06103c3ca8954a9e3502c17454ef832e07d2945c4810e364a2aa76c71b063553161bb84e880f308441058a27041e082c54a861100f21034a6240798416083c54a807929da05fc5ad85fb02f6059c30892ad29ce2d52956c5a1255953b6107820b24462a52a75c81f25b553a602d8028a9cf16bc04b94e5932e17c48b754e38d9e2a3aa70c191032e2b3aa6fc02f046d53765ad850116a90e3653c850114e5076e0ed838ca9b70d5c1b08a4ca5874b0c86091bea9b302541b981c9050609ec0cf9296a9af023ca6ac17b0381534e3159034a9a32fac06d8a4c88eb11d45e854cf8d2208e2a66c5f10391532e11d8a82a993019408345c58a02171491454c7a3aa0332284c509205a4754026804ea453165491454c384b61eac25b8400a983207c8c453eb8b361d7a86bc5af0e193ef630886569a8b029c0aa4d3988ae2d122bac75f127e15ea12fc7ab034248ec0f8c57f0be901e62ba807909921ebca4a82110416289c12f820f0416104c03c87af0c9a1c3430286470b5a164c2d78a95168a2d645aa846b0892154c2ff86cf0a2e1f0c9f588d111ee05f458f857726c207c47de8d3912aa12dc3ca8b3a91a7173c86b91308f2342342fa425f84be15d61058b2c84bf01e426487af0c9a104c108820b041e289c54a94950e1a181432385930b5e16b45aa8b590bfe1b3c3e185530a2e4fac47b857502fa15dc12f870f26c207cc0f88b1f096248ec6a2879112a91f0e36785ff12361f0c2ec9152905b20b446943fb8b2e2d6203cd4c1298601e4108820b144e2d5459684130c220fec3ca94c5a7fe2cea868c5a121a101e603c94c38416083c54a407980f253061058b5aa97f059c8b540798c821854108820b144e2cb42d78097082601e43ca9283167552f61499302a90f1dd460453a189164e822e2d4870b89434632085010d9e4342a5dcbff081230722e2c5fb0c821712a3cc8ff120a445c47794790fd552e616d90e4a96f1eac256923aa96b1a9428550d18bfe4342a59c51b0b56265aa58d0f927e521964198864a2f345e418d524b8bf6492aa57c79303a612143ea946d0c0e25844b1916712361eec1dc83a7086552b61ae940c9053168441446558c1a16a432a50d18b8a241481f88e9129a43422adc6f70ab552aea4385c4a953235c29654a78a2e2392a52c359155d528e3678518a943181483a549f8c1a146c2d48546a93b265c0238546a55b190436792ad234240fc2ec894d22a5505e12d9416a41f18148ea945aa2eb16a428d860d22ea443a3e1c91b11ae1f0c907852c8ad71c042b5549b8bae2442a4cc7ab1005525e2d6870ca92b207c99254938d361b72a48c5530f7d523e82f805510e952361ee86a327bd522e2f583fe81eb03d401454898b2e4332005c00b10f9256e36785a10ebd097e2cb80e3283103d64ad825f00fe03d4290806c90c3165c07181f510c25062a43c8f9120952162eb90cca90719cc3428786a90305542c1814ca48b19ac922547f9f4a0f047734e8f9d1e3b7c7bf83af1d3119d63358674a8fb) (ReplayFast.packedGroup 6 0x572e19494c8a51318342d492892465571640a8078a39b571485c503ba41a18ec8fd459d81ee4fb2282c5170aa6141481d457b8a2e16742bd48fd8e3a4732449c89311f957266808cff07c63352ae3c73b0e96358a257c4af21e9171e0b585c6ab8b23fc4799228a3eb205c3cf91f4ab872034992502d81ee03ac8ea902d029955d68aa84b30fbe17ccaba8200ab83076431e4c198c863062adfc79f23ed56f600b80ccab77183c40e865ca3b316748ec55b98f3e205c8fb51b5903a46d2adbc61722f556563e4953d0d965652adac08f038d56ce241896122ce507aad8c2c71b591f1e34f87c6ab5f19ac35b878d0f8d56b62c18730a21f443c39840af833a02baad5c3cd225d44063cf9100ab5308b411483f8ab4f07643ef84b30885001e00380032b4b049c9bf50bf824e42faab6c6b50dc60c3cab6492390f2220480a86631245568e40887930fdd150623b871d10221e4c2a055a18c1e1972acfc4bb020a202c31b863b0b2217c4102441d874e1072acec77524111f2e3d1861723361f2c34e91eeab37026c8205599833605d48925597a5920ba45db5595a3521e3c0b3806f2215564e3ba8415241155f61c484952afa429aac8c0a90199563ea7b8b7c888f08b41158446ab1b1b3c610558b8b7a0e6aac4c19d03f953e606e94f8ab0f0d645f15585878a1392416c82d09c953de5d08775173d2dfe33e839c88d711aca7b8b7f08d22da2a7bc46708de2daaa6fc11d022e35ca811c7ab0be911c60cf902288d711ac23852d3859a1a4c969547f85763afa9d3c66b274d4aae53d92ab14f13cee79d8c4c8a4714dc0308522a57f1a5ca6f4d7f9afe049c6de5115a9ee2fb223ecbd916da11f45e944ab895644528d1d0eb2a664cbc4014ecb9d963f2680f8fc90e6a3f2a765cfcd1fa61d247ec4ec39d864b3495f8f1a9d873b2c77782af1d853f5607c93589da3026c8d14e779cee1ee43da8fd49cef3f843db8fd6926339dc498947e87870f0c76843ad875a3b9aa1dd43b074e0ef4769543b9dbe0ec47bf5081805242cca1d492b8c2e1e7c0ce8817231218a4316862f0bea488484681fc883b107484095708a0f00b434685290b86141c49586d0ab0706749ee5581a19a17643f4557f8f460ff2931c49724c555f61eb826709d155ee88e91b9007a062a96ac51725a9551eaa38202a2a306843d19151103a4f849b991b9219e463e13883fe8e4f2064404918f100a1f3c393869d227d43a687495798c5a4622480c37d12024412a0fc1d108a6507a8cad1950c764832abbc23b243609f2abac0b31015461e1ab92c0815f184405795248b0318440d487ab097248348d8952521e218d432b85f50b02461a889c7a3222552c6a589104810b067c0429040aae7191c816945aa3c7120c8f153938542125c15150afa15e248a99fc79f10113e463fd83450e61144634f85109db714ec2854e958c2219721e3c6e105210f069c98236875f084451343ab87560ebc1e083c307523a521d5c3c707563bcc1d98ed287570eac1e28eda878f39d473c83ad1cf90f061d78e9107623aaa1d7c3c707820ebc7c85335a66a4cfc16782b91bad55c63b08384a75300c49d48074aadf1a4411b466587c61992ab6c255000e0a3aab5d31f26be151a96cc4a325b145768ae9368aad3122c9ab5567922225843f85565833a07249ec814103aa07f2ab1c61122f5558633b839aaabf04149f653e98b5a4fa2aaec1c1239e1c32a01c5972805556e0ac8170aab3008c00a80ceaaaf0f4480d45578aae1642aaac019003e042a8f3c59723cd50162cb940482c70e5489781630385554ea3882f2aa63125ca985551812e0dd4aa885af02a9554604b9041033e066caa88fef281515e638b8578aaa3025c1ba954f844e08a413d53a9a75208d2aa6c0b10549552e141827d2a93017c132466590f2226c9c28665070902be05781feaa8f185c057c1c9038a016c01e80aeaa8b02c414e55438b7e16e40c555418d0600541cd818b23520ff29c7c60b02fa4e3a9a9c767072d377e029802b022a01d2298d3531bbd06c60d885308ba3182c2e84261892a09827c3c6f505453b9e7738edb1f220ed47c34ee79dce3bcc1d18fa49dcf0e841d48ee68af323cc88b8578aa7f206c99245218b1216342908106aa7b185c3e553c38f1a4f0c3c3553b806607ac062553980ae0c0412a5353aa724d4c15e82bf1c5d4d4ea9c8e0b05924d4aa9cc2cb059a0b047014ddfaa72377c6ec82cf26a5377e1628ddeaa733b346f282c31ddd54de3629252aa6b1e6c1f655338dea0a7aa98c36709d105760ae8182aa5f16e42de878caa5b11dc94851c7833a471ca92552b8db6026c88755298992204403c51e98f56202a2bcc57b0af217648f453e981f24fa4315862f0b1617c40fe457d8fde45742be5527a2ba1fc2a92c19d0405548e3ef8802aa4310dc399551f87de247a73bce991d3e0f0c73b551d82de116c6e7551ba37209e48cd517ba2f654660ea93d8aa2f183c40b86588def1bdc150551592c6181aa89d51107f149fe93f83d8aa23072413684e881230684820809112a1506640d84eca7cf06843d18f608037006c0108106970b165ca0c45038a062e121c9c7a7072542e62fc93e6834707540d1456d8dee15b206ac3ef066610dc06a90b9054946ae28b91aaa46f165c91b4261844e098298bc025262d)) (q (ReplayFast.packedGroup 6 0x451a503ca0704122a0a58ac5170b361c5c9889366955705a43219592947f1f0c47b4a3d896a02ba4d4c477230d03be007824a812326a45d88a3d16ce441c5da80ef155652ac0488b15042a084c5db8a3f26b245047ea859d01ae2f045dd8ba70faa23f628b84830b3623f251ec0ef2bd526a60778aab147a581a457c8af135128f60778aab032628f45df8795175628fc1098b1497574fa45dd8649147a2efc04885ff01de2aaca55861f17824504af849a983260df489149a782fe174a3d8d57b072255fa077c0ef147e1ec4b0e8bb68f632c540488faf1756149492a8bbd0a02585451f85a70c2226a44d380bf01a238e4104925916cd03be51e8bbf012217fc29286111352269ca558b1517722edc7d78bab24aa58548bd8bbd0d9e16845b385b30a024344077865d1f5a16b43d893f5177503be71f8091162a2ee45db8faf175628f45df86111352269ca55881b0ca22f0491b8bbb243a0ddca6b8095033603bc0a94e3f962a2ee45db8a3d177e184404894ab2312195c40d8e3e9f5f2c547d78a3f04122d9c0ce93e5176a11443088ffb147a2efc04886cf147e0e7c29294ab01a202fc90c8e351c5a2ef43289247271e46b42e64ffb947a2efc04894ab0e1a48645de4faf947a2efc3088091295648645de870d2a7e38fe2d68bc1246e2eea5dcd4ab04162d9c51e861101224fa45df8bbb177248dc5e04bb984162d9c9f48bbb147a2efc04894ab127e2e9c5b2c4bb12b703dca92493f8a2e16541ab871b12b624fc8664a3d947a28fc58a8b652bf128f658a8a3d279e2eda51ec0910a4a52ac105821516ce2aac9f4892b17762f0438b906f147a23e49ab896517621fb43ea910717692d9651f87af1352269ca558213042e02445558bb70a4a0674495881d2b7646d4aca910d015e2f043179615094607f45d395ad0a021c647fd4a3d947a11b45da4a3d88ca47d45e08a3d103a2edc23c847316ce441c5d84a3d88ca47d45e0860f16ca28f496d93250cba2e9c58a85ad091a587c87a8b6696cb28fca558091264a14945de80d1162a140405f8e3f1483490c285869f0f9128f623291f5178246cc5b38479176e0dbc40e84f09477026c21f409197723ebc0488b65176e58745b28bb71476082c58a4a3b96ca2d9c8be90f52b06441c23280d7234a52ac5208a3b0f36500c51e85a91d2a54ac40f4b65a7ca2d9c4cb9617147d02465dc8faf01222d9296cc0bf03d9024658a95ff2c02265c06880911769381e3b785d08123024438685930c8e48542e081d1295619145e08bbb2b2a192c3ea85530e2e57dc9b3409183a20824a558e070c8a2f044d389a917762ef45b3864b0faa154c2d98091122a2ec44b391049c0f16a490a8e950c5e02fc2d28b6725b246ec5d384e706b2381a4cbd0d7132d5806b0090d7147d580651f89978c2216bc04b8996abff206c8a092db2c1d57e61048b6696cb2ee47d78b1516ca2edc10b8a3e96cb4154317809725b62edcafc8b15041657fc40b91a516c957fe40f91b916ce06740ff81fd01ee12faafcd4ab00f246945b355f7a7ee526ea4d8960a79f20749e74faf95563ebcaf8513b808644ec0c24faf97722c54afb914117822aacb0092db20aa16bc9f4881d0c5e2eec5df912125ce165c38b8bb10e62103c7d755f7abee2c52541c20d150557deafb8aaaab2b2efc8868bbca95757e4a558bc08a0b14bc0378504a957203ca559595177d57b63cd848922bd5656af6959510262eda8f5c1a90f4647aaacac80d0c1e196431791212b76164c58a95ed134e26a45d8879b2b2a55940ce93e5015e28fc0fe81c9176a57fc25180bf01ae01bc3ea8ba706b21c64b08c1370fe2445c4275595ab762c545559595177616b4b005595955620349928b150ade587c2d79600a9572efc5b3880d2c2e58445db8b150c8a28fc8da96210c8e568496d85ad101a56842c995ed177a2ee45dd85010bf25654837876f2955588658a880d236a191cad092db0b5a587e5558bbd177218945dd5611902657b2afcc7e72bda5844afc8bb6ac3b085c58a561b897250fab0cc80d0cb9585e1048b14ac2b580c8eb81c0ac27065c43055f38b5a3a52503ca19040e281aaf6d5ed162954de03595368acb17e428085950a2e1592af6d6132c2a2f0451f8bb7101a57b496d892b2be55856b098217176d584e5e09611901a45049e7960f962a2d9c1048a3eac1b0c8caa255578ece555ab05c19f03914d069a0827507b952a6053901687971dd420483caa643025c8b780850382066c990546b91ee1ecca54533f86ee51aa93ac79f267e49d440256098c5a545ab03d5f7162958167828e63061a3c6ab01c04b0a1958061098a3eabff2ec423f8bb4abfb084c53c55fb841229e2af5d5eb155557e640a8bbeabef081c5b355f58e3a4732af9caab2be32edc10a8b14abdf20348c455ed84162d9aaf5c207162955c61d39570abd30c3402b90152bcf0394426887c8a43148408655e582920342af1c82f00e55786210839cabbf182c2e655dd91921b4285dc037217519960ac8664abb701548df441d87c61072aecc3df07394ebe0ac93aea1c3029c87047798b821de2ae9c0c32ba5575e33e878ca3331b448cc8076abab03040618a24aba703045015519aa3207f2ae8c095087d573ea6b8028a4b30674a6b959b039207142d8808302ea4962ae6c36505d1) (ReplayFast.packedGroup 6 0x3abc7b489c713b5234625891f48ee3030472046138c261dc44b586e511a2085c4c948d192d6234410b89de92d71b944b788d112d608544b646138ee227e44c286e513a256ec2d8881d2296184a4c2c99512e21b944e488d10426261a3b8c9f9130a1b943b889a713ba56e44e449a7a28228023b8c6e513d619fc33c87e70e561dc48d989d08ee3165c38b89b713a2183c3b889a70b5e56ec4ed49a7938a13e424489e525fa1f4c4d389db0c8e12644f785011fc926164fc86e513d62614307877113a246cc4e289e70c1e1dc4239879b0fce13248e380d71fd2500a4c2c9f90dca27ac5008e231c0e261440b89b125b6264c4e686251395381e4fc91b31c0d3ffe49d92789ff712c43ef84fd0b7652f431e4fef86de49f2703c79f263244d24dac1d925e12346011801d2b0612bc08546e58dca23444fc49a18faa47c2468c8d10dca26d44d0899d101e263c7fd8a009343203430891891c0e26824dac99d1fde26d44f74ff383ce3f7a4dad00b13d623447f786e51fe6263c301842109f216ec0138023003a172c9e98647219e1dbc7ff8a01136a077c38b9161081e271424f81a904060fe427494c50652042a805c8d11fde1b947f9898f1ff745049d24ff3920a27ba7f7cfef0c8626727f7c8d10b6627ac324899d03a23fbc50089b523e225842a989109fdf45044d04e3f894e46ea703c62f22b6448470348d191a23fbc4ed897d042e26724f8c21714f127864098e3e91a31b944ed89eb13c223444f3c99d042a263a4aac19312a923464f889f913ca1b3c2cd84fb0b7618447c28015004e008c00e899d138a1134206820b11a24fec4db84bb042e549407b897c93c3276c37289eb13ce27844fe88131f5f4c3c71f49e793b6205433f86790e561b94a3d89eb09f2207c7d789e70d9e3fcc992936c9f5f205438b900b0d9e2792703c19d28f927c640a89f893bf381c4c049c181ee56224d7c5cb258e4f4a0e9c1d325150d0e1a1810a8fe312949a447bda7964cd21e1cee70f7a0f0ca1d47bd9dce0ee4a1d46e58dca276c3de860f103a3a548c4862f0fe2268600a8027004600747b493fa8fe3008c00e91bb033a485c25181fd0282042a3dec60f0dca27ac00a8027004600747d789db103a26c44c787f113421ef4add91410ee2164c4da89f1236a2704317821314f24b6c97389df25fa26ba3f8cfaf002a009c011801d27f627ac37289db133a183c8a089b50ee2154c32481d10f7e258450089c50e2e11fc3cd87f09f5f1b947b48987040e2652372c6e51d5e271e105899c8dcb271c3728fae936b1f5450046e588da119c4da879f1c461b944c14faf938e263c4f58e231fd23e8c7d789c49fd3204c5004faf833a3ebc4ce821712fa45bc9ab89e49f5f388c5004eaf804e005400e802327f538fe2368c489c4706747f44e07843225b2624c7d50e2e1fb24e3c215133926d64e381a911c1266610a8998936313e400a80270b964f4c3c0818291c31e8c47046e58c1e1b92477c78111dd269e0ec9280920b191c9ea48ef8c16269a470c60f281d1dce2418eae8ee31e8c372c1a9281d1b3637693708c7f312438d8be48c2b475490045859c461ee47244555877a4afa27bd0410c2a467a070c09901c110b6355950e87d71b849654059893e128c25384651f5e23bc31f890517e64b444da89b117ae16145f680591da22ad202cc80f2382258c48d85fb0b6622ac4b289610faa192c0c9840f20421464a9a83eb121e1dcc3b886cd00b2095443b887d122e1bf427b85550e221b9421687be8b0b119431f84a3120a129c5f9880f093e2f5c4708a4d0f5e1c3499285a909ce1cc45f585850e2e501455a840f02463d4a2c2c70d0c1a067490b8dd10a6e14f4a2e8584920b23bc2518be68c7f128c31f8bef221a2fb231fc4a709463ebc4778bf3093e11942d98bd70f362fbc3ea864b103a46d4ad08b1f0c7e2f9c2d481d117d61c5c2a9956691df128c2538bf31c7e3ebc3ea8e0711c2127c2518465101e2f5c3cd8a4d17de169c3078b1f0a02084c05f9123156a23fc482819d224a445c47781c902ce1fc42b4806f0e6a442a71fc49f09462f5c7fd88e1094606bc71f8a4c9ff73ebc8828961207e381c2518ffb1569448e55a819d17de44940b390b89ff7067485c8167249d381e70384a317d9381e25184a717e64c94406910d0c8e3ebc24f84a308ca1f545eb8bef0f3644142ff86cf12c616d448d8409081e1eec5e78e0715693ebe24c84a317b93eb6053930125f114be28b85010aa614bc8c985769c7f2c7c1098ab49ba305fc8bb490b82fe4422282c6490a09238625184a71ba22fca282c5950a2e16cc320850111c2242c2ef88ed11c623e42824dd19c7e20343258dd1093e128c9f4932525b62f5c5f58bed17ce064c3cd85b30bfa190428b850111c240fc2e38b1e9c7f12642518bdd1ba2128c71f93e9221a20745f68b1f25b62fac3128be69c7f1f546e8849f094638fc2518bee9c7f11943c9860712c6246c4558bd70326103c28c953522a61b2c126933f17cd37466d384a31569369e0ce86112439361611086b5124d2f060f28b18977f2efc74c81b91b092efe0da81b31b4d2ef695382a10cfa0e625ddc61103912ee6ab295ba976b09ec94b8282976307a40f38dd097570674ae848af88fe1e6c457910496cf259447c92289507020c0ba8029244a)))) (q (q (q (ReplayFast.packedGroup 6 0x17b41948205192617a4318832b0b2233e42f592af03e62e4438b8b9693ab33bc26585eb0bda33a41fe842307c2304a160c1b9239101466738c7d057e04b426f851126ea21ac44b836305ea21c441b886f116600d40208cd318d206e494b841900e61af41ef805104c90006634802f19ce14441178283000233dc4ea82c110e24c3c41b805100e500060208cd30d7a00bc28885b9277e1a6c6788699046e21bc43888b3106e107c00087af268d4c3e117823110de21ac459889708320d8c1ef82f517694c062928529245633c297ec053023e01d294bc22f0505269e3a58cf69133047403946938086550a020c0410a230ed467640418b724c04438883700821a6434986970d2233c467b8cfb19ea4efc29f8c7d18d200d402a812700ea01cc29281b70862329a020d30110de23042de85bf00820f7c1f18ce9073a108467684d708be0a9c38492b88a1b0c0444c404199da010463e930110de22cc2dc85bf09ae269c20c8ca7035e53d2020d301008233c443788b3045e1434676851119d24a5c1ef85b909ae269c20c8ca7035e00f47075297845e4c040208cf10a1a21bc67682c90a2233a446085bd0b7e0e7421084d72129423e373908e934f135c4d3451183d20f8c12685eb0bda0dec1ff86330c6a11142888ca7007a16e42df8b39030a026c464c501166921ce01e95428a2316fc0b381eb27fa2c8a286d301008233c401c8871106e4c3c634404190e6232443888370b7216fc2888c7d006a01042868c6900aa049c94b807325fa329a286c5bd0b7214fc67a86b3262233cc28685250da21d243d787b719ee50e467d450d8b721432988c5b90a7a1432987c0552b490106020804b18d2329c02a8127252d144643988c910e220dc2dc8047262233cc9878cf50a7e14446348525005e01540dc8076a623011c2dc91ad19ea1aa428686b319f614943db86d0a61f16e49df874919ed4c062dc86290bc24c0411b8233007200d41538cf118fa4efc67b82c119ce579432b53018b721a643498cf119ee4efc63e9375059233b297ec1af03094bc602b831304a14b4e01d85bb0b7e029ca7452b985960ac467b52ad995e06dc63752a7995206dc6355297805e0eec0db93ad046d4a4e332882ea51715c49c0928190fa2134073527d855638ba6ebcdd724fa37bc15c8e02a4fb0b3c15d8f1a9baf382c78e82b71eb90aa615482bf058e0ab476242a99bae37941548dfa9baf0abc1608dd6a4f30afc1638ccea4c308245cf52498cd619b43965243803a008c0834e7d9026319a498c0b1020d0fa64988e7d07d239e41de8eaa9dcf310c2808c4a875b0eb4a1d8ee6a47b06841ff43c38786303291dc019003e041a1e1c81517fd0eb61d683c2a46f302c2808c049cfb24c41f483b5077239f2843c6e3061e4e24843828ea41f10ec9e44e0f82be0612702ce0f1c0947de0ec926081b3534406c94e48f8f142c92187c690db21b411c51f58836117c1ef95e08687029c09e858300ca0d0a23ec46b08f947c601a92d28a6716842994ffb901e3fea7f4c5171fd1472601593969c0f0d1470349a1901e26822b2c6410ac946ae26495c48b8f17f42e351a38c0a55ca8cfc7ab2345464e1d89390a30f204ca964f598b7e3d62711c2af1c4545de1d993aea203205c8804c198bfa306285dc6952175456e19d95209fe34f442fb455b9fe217da05bc0b70ab51bde05b86f692271654489514b832650da89ac371285d187e325861ea2474ffca6c50938c8246aa820c80f246d14ce2fd8532a04317ec924425f895a097a80cc5fb2559021e0068086a017203c9fb4ffb8b2e504a7f4c5f925713f9640794049eb317b47ac4f698c824a4a7b2c5fb24793abe323920e80d711e49d0406984ca01a40354ea1833a4d540754e73807648021c9c7e1072539960db80769cbf12fc02c84c69c470bec052939e9c0f1fecad64dc784564bcc4f593b5053a007408081a69b7b18f42f681fe9b7719b4aeb49eb8456003c01180b1034d279eaa2829d03ae08024efc9df1e2a0c2472f49df86060c0473949dd858e277418183011b8d27766f683091b7527366f48e0d062e36f24e5cf071eee0c5c732489982460d8c44c9069104a406432f953893930cf49bb49a7836a10624ccc1e52125263e394959e93171ca40ce84bb020a567c10285ef2391261630b92169307062c014819f12b1184eaf780788bef17dc4ce86130416276a0c6c67f0d06008c3388495031a0e249ea843d0f0a0e24a0b935d05411b9611d905a8c273da42fbc6e5134a441c4c285f7131e25f4109899c8bef17dc4d289db093253122fbc613130a260c2fb89a709921ebc40f84f9002a1a0c0138671264a06144c587851d41262e4cc898a8bef26942fb85f303b219fc33c8671096648ec100872f0e063fec1988fb7138f271c26884df1ec9271e7a884d31f55269e4088a008bef26948aa85f69307105c20689828bef26942fb914913b517de30987af134a51f4302860d0bee26144f593f920521194324898f13de27144db92d113ca28042d981930e3a145c48789632b4526164d286130f5e067437289a70c2226124d3c9a522fa1b9637289d0932723dc4b18b148b9f17341e985ce930b441ca3e496f8e3a11dc3f745678ace44d24b5d1f70acf17cc8aa41e3a45223d447686450aa6192428091cd0f7e078c2b346138c26) (ReplayFast.packedGroup 6 0x1edc589439b99a633ac2f585ed19d20ffc1f18b0a864f33d46698ceb000233042f585ed0bc20f4c1e68cfb0f9a33a41ff87b707c62eba0e3c189000233042f685e10482071c0e48326838f31a41718ce719d633b463e82c30312000466085ed0bc2329c0e381eb065706dca654189800233042dc85bf0bda17840c4845f0b7216fc01f818a831333b42df85bd0c6618d419584450732110c24a818918fa0b8c6738ceb09aa329c1db81eb164906261718ce70002330495b8cf70aba0004660804505c6339c67584d50b7216fc634837f0312329c0db83b715750dfe2f685e103910cae2de85bf07360cac1bf8ceb18fa33a46768001198217ac2f683a107fe132c1348c6886ff000466085eb0bda0ffc1358510865716f42df839b19d20dfc63e8ceb19da0b8c673863f18d2000466092b719ee0b14288826b19a60f8c099832a8a230b8c673800119824adc2888cf68d1316e42f485e120f6152a31fc2e319ce000466092b719ee157613b85118e9633d2283c5c318150dfe2de85bf073633a4676800119820dfc634826919a633ac1f183a119da21cc65381eb16450dfe2de85bf073633a4676837f099701bc6768001198217b42f08ceb0996329c0e381eb036e2a1a265c5b90b7e17b42f0845f809207240c4437f874233aa195c001198216e42df85ed0bc20e845d48a51047a48740c48ab9036e329a171c001198216f42df832b18d20dfc1708c7d19da099c1b9823b19a633ac171839b1eb233a41d083e3024e2942171c32b18d20004660826719a6015413a8cf506fe08ec1708c7d00560b8c67b86350c6616f42dc85bf088a049c1cc83df237e21f441b856300ea33c4292907c86ff0cac634800119820dfc9638ca7005a099c13a8cd319d633d402a86b308be33c42948e65105e21e412b83df07c6422c674445f80aa000466092c7194e00b42dc907d229e14941cf83cf1cca4a4c674437f8656000466085b90bd6178467d837f04ce09d46698ceb19ea1f3434687b720f633d43598c6900aa000466085e90bc233c42a580310a521b44494892d10f220dc12b8077080e0f8c60183cd19d10dfe675832b18d2329c0168001198216e40db826704ea334c67a80550d661a343db850719e241f42929198865700041398cc0864f16e42df818485cb1acca9c42bd83ce33b2028c3032711010635b83268003000467540078b724c02000c04119a633b40038ce709aa0af4172827118d201440dc8000864f16f42dd869b24c90b96673822905ca324c099812d18d24b4c63e42e5823e09c463442bd800e339c67a89a7000e339c2888ced057a33d4348823310d6225c26a804119a608a41728c69064e0cac9698c9302460d8c3a0875505ea0c1467c8cfd19de1b0c847432b800e339c2888ced057a1a441198871108601046698229045e16ec2df8c7d05d204b40f48a19018a027c97d43278b7200e401a8cf1277e31f2172c007045e01bc14140078a22010466982290b7a16ec1728cf90d8609b4634802f064e132400386e70d0e1a2434d86a3046e33d467d886f0f6e22cc0dc841e800f0104669826f0082334c1368c69005e0c9c67692b90a2208c44388843106e001c4378945118222cc26485bd0b7e33d41958cf106fe33ec3db919323ea33a2003cced18fa001c85f437f8b721aa2195c04119a60b9467c826d18d233b495c8cf70a52158c2ae8c7d19e60d0c6498053023a4ea2193cced09ae010466982e519f209b463486c3045216f42dd85e90bd6178419386e70d0e1a6c35186a519ea33ec3e68cf10a961edc2948c40864f010466982e519f209b4634802f064e33b4288822f257233dc1188bb710de21c417888b3118220dc195826f19ea1d2467983431926014c1bf86cf023a01d21bfc45f084216f42df841b23ea0f7c84b89d4865733dc67e826f0e8e33d2172c37f065607bc1938ced0a220104669826d04de31a467a802f2ade21c439f8735108620dc6798cf705ca324c02981b911310b960a183792b960a9c172809f217e31f21bfc37f065607bc676804119a617b42f084e719de07cc649826d06ee31a40e495cb0372029c63e81e9024e280a1bfc4cb19f90cae0208cd304de33d431f804119a617a4318870f06fe16441378cf50b12050c195832719da18cc2f585ed0bc209b4634873519ee1c4440584e706f2072417284d7037231f40938a0e8e23010466983270bd218c42c8858904da31a40a18ced0e220de41728c7d024e135c536471198d218d431986310bda18a42f084e7039236f40dc8aa686ff0104669826f19ea0dfc31fc73d19f90dfe0208cd304de33d4288826d18d200bcab788690d220cac387832719da087c31a86330c6217ac2f686290bc2072426b81b906fe139c4058dbd154d0dfe358870f0c6616f42df85eb0c7e202c3898bdf135a2db438886690972569c5e9839d06fe2f62389c70f0bd618cc40585bd0b7e1c4c38d89d3172219a425c95a718360e74616837f86fe33a2195c32b064e33b40208cd30bda178426b826d18d207240dc8719155d132e40686290bc21962195c32b19de178431484e70cb10cae38783270c6a18cc2f68465088607fc195848309961c5c5b744cb864e33b40208cd30c6217a42c885890286572c0538c7d06e20b240f48b0886571c645b5432786d633b40208cd3064e33bc26586350c66)) (q (ReplayFast.packedGroup 6 0x46485a91f1107e210469390691182533c15e4327806a08bc11c822d000e0ab40518285069e02ec1cf82ed008232b41938d24838f34c466d951f193504c601a8033194504a611c822d000e04a465a813100821d5c65b4131996a158465c4129869204a40f58d370ea234f2094c349025234dc2b08d3c82530a141a4839f0706071c01982ad014604a409885612a76333c352883e825316e46ac8d5b199647c42b181291a9a14fc6394383873e250c15680bb050a0d3c1a482ef04720e0c3658239000e1c3c1a783dd04fa0a0c02f83850cce15846a1438587de1a221c1c6cb0b722c442f485eb0bc20f3c83d87cd0a8a0a445898b0f0f6e14046aa4349847208b400382ad01460e7c2f585e100820d2469b8d5903d60e0c1e78d230f9a357c3db823b16250e0e0198ccb064f0c9ca674349847208b40038041069207ac1c14349845a01041a483838eae34ea1a4c0a3006604c415680c5108223043ab82bd845a01041cf8d25051b13542314239800e0e0c1568285069e02ec6558d0d03d608e4689828d06920ba411382bc8693264415ec0410eae3452146cd130ac2345a11cc383073e32ac0038d0d1286343c01982ad01460a141a780bb025a54ec41f883b110208e468b82ef1c4652ac64b8e071a3508e6142834f04723454020822705d2518a11cd069073e08e4a678cc284731b9ca80400787060ab405180071a320a346554007800e08ec0038239055a028c1a48cdb1a7e0af48438d3b04ee31ba1a4c2ad000e0f3c11c80a3073e0d2465d8cad05fa1b8c26a812d25310d2615685bd0b7e250c0f583491a5233946a584d505ee253c5db838516110d262dc82ad03d62c44142834f0b7a16fc17e8b09069241ec14884d5129e2edc1c2c421093a0e72148cd2b0b863482003c2ad0146001c6518cd1051b00cc288400784720e7c1c18007055a028c68c83851985001e1568035000e21a41184007855a028c2de85bf10f222040038ce505ee4b2c146866308425764129423984720a446574385a18a001a148c285038e0e0c11c82bd00660ab4051839f0a220a4219fc52521750a4611482ad014616f42dd8cd11ac64dd435e886911020a4436f86e10d0e1a6c6b3429185220a3c21082f907090af63a08d3e8473136c1c1833f0d7a08e415e8cba84730e7c4a1823908420e1435487411a290e162de85bf0e2108e60f58033055a028c1cf845d129e22fc45e88c305fa41a44408843052254ec3308129047231dc1348cd0867f18d41c18285073e18cc1c2833f084211141c4894f05ea0bf417d826500ca328219fc39f128616f42df833f05fa1c4668c8ed71a950cfe0f5839f128600cc15680a3050a0d3c05d86a91a32343c0038887108654ec85a8129192e31b419f8b0904d20ba2354c39f12860ab405185bd0b7e0e741f78d4b000e2214443906910864dd4a9d8741199204a46a3827718e10e1605182ad1976001c4429069073e4dd43a08ca304d632da1c1c2ad01460a141cf86350c660dec1c28427088a1c4465684d5070632ec841800687070e1421382ad01460e7c1c188bd0d511c461568285069e02ec0f5945916191aa626d9094870b0e1465746a5a0d208c21c2c385006a0ab4051839f26ea0c9e19388708d131b0c1a082648ccf08a46a58d490d86117e2de85bb24cd0e161c28cc687b71bec37383da870b117c1c2837b044e16f42dd83d91a7e1aac361868704d61b9c31fcd3b0e9634f21c2cd1d055a028c1cf838505ee32940198999036a079441f88532ab50e1668e837b0bd617b41ff845f19b60e141f182ad050a0d3c05d8caf05de0794585438587c6089c1cf85bd0b761a9c69f86e70d0e1abc31f8877113a227c9658667070a0564657466987c61ad4129463f87c6094a22fc0a3055a001c443884308bd15763a58d268a23001c193888688bf32bc019899887b716f42dd82290d861a1c12183db0d46333a1c3c6c30d0d0e0e440889b05220a34951866705ee0e0c1c383df02b2323c48f8ca4864f210c4cc42e38e8234ea15ec741196d071e000818984760ab4048400785fa4e0a000c0070002330411d8188800f00046608189057a0f4c67d83cd19d21d8467581c7073e0b8c67382270b7214449df8cf10d2a001c969827704d2324c67a8cd305ca1edc43b891d0eed001e2ae845f19da0c9c22980011982062415e8ceb07a633ec0e38c690c7e33d434487b7000e2d4a31fc0011982062415e83d319f6071c2dc8511277e33c434a84f5079a33a43b0822505c6339c113826b0082334c67c86b500a221dc48b86df2a0115760008cc103120af41e98cfb038e16e428893bf19e21a5427a83cd19d21d84112839f044e16f42dd85eb0bc21ebc3e6921b0eee09ac02086df1282334c67c86b50cd10c9e0008cc1057a071c02285b90b7e17b42f0832703920612193c0011982062415e827704d20c9a288cced05c6339c67b82c50121117e0008cc103120af41e68ce919d618cc31a84450bd617b422f826b2162334c265c3e3182d117e67682e319ce00046608189057a33ac26a83d319f60f346748761038e01141cf85b90b7e33d434687b70eee1f4445a90dc873716e483d42bd857a329c67591af036a2a5215ec2bd194d071e0e382e319ce33b463e82c30312000466085eb0bc208ec134827719d633d41938ca703d60e6c1e78cfb0f9a) (ReplayFast.packedGroup 6 0xf8618387df057e0d2410587df0fa618b45c58ba103a2104c10a8aa50c22085c8c48657146e20343fa85930b5e16b46978d3317322e7428b86cf24b6154c3228b9f0f86189a1edc20b17150f1e1a48307078e082c5b943c78fbe0afc1838349078e104c316820b2a2e2e821e3c20b0fbe18b45c584691f321fd410a918915490e1e10a8aa4870b3c1418b8f5e86930c1c3ef863b06920e140ff819d042a2b621c2c7df0c5a1fd410a918915b10d2618387df0fb618ec9068397057e18b41a4837d070e1fd40ff819d07090e1e8c48385842a2b3a1a4c63b241a18b410a8349159e06748c483838fea07fa1a4c7dd0fbe1f4c316840508ce45647c588bb0fea1ffc25d88ab1f1e0f9c195918915690cae18b830f1cce553479143078fbe0afc3ed8b45060e0e5c59d840502610c1e31683072a2e2d72183c7df057e104c40a8fa7099218ec3fa911f160e084403c8a26857f112469c428d8b7e562a11cc5ad257504c61be8f7e8147061c928409f86725512027c3352a89001e11c809f000e000411585bd0b7617a42f5804f0dda028c09883d501aa1b2419541318146027c0988d4b0e82351a098c04f073e08e409882bf051a08c443788c1013e001c000834905ea0c141838cbb1a7e32840f584cd20b2108422e4349873e08e409882bf051a08c44358897069e133c855432b8d0e1a8c1ee40a38146013a171c5bd0b721f12027c39f047204c415f828d046221c4421809f000e00041158349009e1cec3a8832b1ab9013e1a780bb05e604c42dc8d3d1972359c0f590b5193e1d146ad82e30b722c442dd85bf1aa21a642808b0f10da150c1b08357009e28640768b08865716e42b18d5305c71a7c76d428d8472027c66882e30472028c04f828c814708e400380010dda028c87186bd04560d3c2de85bb2aee16e4a4642bf8472001c00082a724f21bb48718239013e0afc66882e38e823332005c057001508e604f823905c608ec31a80bb0472027c0038001069e17a42f585ed0706062436486cd04d250240fe812d029a0cac515438384720d2604f834f2b8e3c92171c2c305c634fa195c14d140d0be61638d3c857b0af46b042ef997235a42e18d50857b35a43db8d2684730bbc1cd809f05f20b0c11c81eb057a09dc63a94090656349a193c3030cd10be669e873b1a7d0bbe003934d00010af639d85631aa50a36668873b199d028e11585bd0b76028a130c5631a69062611585bd0b761bb4353868681471bb48c6409f8146027c65640a3813e34740c481eb0146001c000929b1392027c1538421073e118413088be831306240f582c3014604c404f839f193242d441f8261a0d24dd466241c785e602420c4c09f1a39028e04f8d1d013e028c68f800700020d3c16184cd057a08ac37982f91a4a0b742ae40a3800e000404f8cad1a3a0b0c0f5823b06761bcc11585bd0b764a6c9978b09193210dc18083d919b21aac1c3409f800e0004379822b0bd617b40c4822f038e0a9c16182c725360be4051833b265e0a8421b809f195e34f464d8d3b1a1a0f6c019822502b2336c1ff830100ae0b941f189ab0015028e0e382c705860a9c1938007000208ac3798189038e0a9c94d82c70586028c14682ef04c10be62de85bb0d6e1a8434342ef9a7a0bbc3db8d4085df08ac0208d3a84c30d74130428d87ca34c2130c39f0b7a16ec20d824311621a1c43c86af052254e464e424988360816459887a81470f6466d80a3071224820e3c189000e0004379822b0b7a16ec0e386c30409071e0c4800700021bcc11585bd0b76071c102c2430d0d071e0c4800700020e7c35b81c70842081466d8ca519c20a340f580331186210c85a8c9125360b741244205838e108435b86af0312001c00086f3073e16ec11d929b040a0bbc26a81eb08ba2edc45f8261104a2c2c148953907c6327421b8c9685df540431f4205995e323c26a81192a720c0485041c78312001c00081c7067608ec99741c7800e00044e4866b031208ac31a85bd0b7616fc2f585ed080208141ce823b265e44b40e38cd719b633741f084231759071e2de85bf073a071c1f28b62838f343c6988cb107c607ac5854189800e0004379822b069e02ec0e383dd05e6062422f86c304f90a4617f9386851b336c65284d503d61172124c74b19c508e665c85631965071e00380010de608ac1a783d507ba028c1c4892104fa06262de85bb24e5028e2de85bf0bd617b4997839d066e0cec2004007849208e41168007055a0a141a780bb0bd617840c48caf01460f3c65e812900821f3465b87b7047607a4589412985de0242051ccaf0252001c15680a3050a0d3c05d839f19460f741749375295621a465f888105f232e41e38e23084a323c7038cb0831302ec1248239000e0ab4142834f073e06241ee82e905224dd4434886f1102230414681c7064f34f417cc6e7216d071e15680a307d64e7c71182f9038d0a3615681eb05190af62748bb6852302ec1568285069e331c17481eb235e4ef2124ccad006608e46568129045a001c1568285069e02ec1cf85bd0b760a44174824905de1b9c0208d1d0d0e34944a181eb0d861d5468f8cd91a5a381c64c90b5124620ea148c2ad04720af465685b91a3a33140f583cf162241ec14842bd825208e40038327195a0ab4a55803501460e7c68e8d2d128607ac68f8e071932))) (q (q (ReplayFast.packedGroup 6 0x6c48da839f175217fc3678ba718c22bf43229565174a0ec43b785cd0baa252c4a988a711d222948c892391851173620493ff18510ec62a98517073e1c342c9860520aa52842e6871309fe41fc33788e50a5a519438088e3012223cc1ba90cd0e760ec25d3c6cf0bfe2034a578ba72aca3fec5774ba98ce6520c3894ba79ff62e7242ec39f035e4c5c0e8885d13433164628864b0faa19144c9c9a10aa6526c805485d82d2105422881d10f86217447b899318c2145c86693270e3602445f9820706ea2e9402c902c93271b3c20a86031172264c8f1946d18462fac2ce8b9c836330f461a8c370f2617fc36789932082145c30f88d70f8606c456c4b6f8c0a5114a7d871296d72d845aa8b451ff62d625b1c3751687126427447d18c221f42546c9cf133611344eb476b88c62ffa1cac399072a540c3b595c088c72cb42268bfa82db118c0b68a8c966f38d47ee82bb1e712cd64a19328964718bc2224b138ec61eb222ecb1307421172589cf93076e3a5a588cf3706123982587d0b3088902e6315862f01712c3627d84fd0b1217da585cec316162c3415582c51d892c3676682b91d7d2c2e76192cd05965042584cb09161638041628e1e96170b3c1618f5096133d3470d82c71f410a8e05582a295732cd459b856516712ab63209164950f004c0128185284929b601093b294571924a484a19945628647444a2ba8ae286650c83b7074a3d1a50cce8b07423a1a503cdd7140e2864156927c9433281c79a82c31bf5281e16282c7055e37ca4a1c01f128527661808f029207004c012818a837f05bc8c08903241506f60df95430379275600c800d0315274e05593b493931b3c8b649ada44a069a4d5c16703d915a62d085010ad1269e4d381b3036a364a4d3cd8303723a0a159cbcb162e05ac55642a985520aca4ccc1d1129d264614e9545016a07f24a7c7d5050e120c4ec92868767253c7418f2f07663c824a7c94f1d0a0e94793494f877e0e9c74040ef853e0a7433680ee85670acc4a782cd28fd253e6ec82b51bdd25164a28bc508fe2f0a4a2c48309122fd24a1c01101a52506007932a92530b1c680491f8d5649b2469c5531ed1230e33591da82bb0e0c0ae92d6918307140cd93fc917f14ec21848bda4de0684a8890a6916b20dc8e448ad82fe070244cc731249245d230cc6191ec921ce992818a90db19dc8544443887a474c2214853a376210e317918890831e7c0f188048d470bcc17486a3289920fe1b594208edb205c0f187a8871f0e3c3b6483b8cae196c307881e8fff0674aa391ba8ed30e5c9a987692a790ef623a83bd1cbe1ffc405c3770ff91ffe3088475077a025490b84bc877b0ef42748be3077a133a354c611242d0ef630883bd2376549431786a8877b0dcc5d3837708ea0ef45ee837706e61c243ff87011f7d1ffe2258be28ffb206c27947f5801a0ddc1208bb48fe74cb40e047d1833a070a299d21f0a650ace1548ecd1e3a0acc70547c5aa6e0ffa240c48108ae11245a14481965611345fc447d830e383c1eb43bd88d611f41de847b090e2e1a1dec48117010ec61d883bd1e960e8c76743bd877a0e9c76343b19eaa3b241d88f448eef12642764713a7a64214a504711896647da371c33d00b6160c0a086e18162042a366c0730d8e4e22354c1430cad1a96015948e8d3704ec97c46898bea19a6031909c8ccf1e0c89846618b5a50d2079c7db0fba44b4079463b87d251941d646278c0a4c12288d201001a4be2266d325030d118e0b7816915bd0e0e00791de86934de4109820915390caea13945e8263101c098416d82da2d2a183c41502da1dd474f41e383c60cac1839419169d0cae0f1832b152a1f7c5a28307169e133431687f5094212942538b3b163e2c1cb048b5d115a0834071865b144e16b45ac432b8c5a46240f1830710362d3a0f1c63b0a22118c71f851108c6067431d8383099a0c1c3ef8c3108a21444231819d03c61f6c3ee87d30c66586c1cb8c1d06fa3e3c1a484650ffa12ec0e58be3065622ec78488ab00d20f9c30b840918990d2623183490a21118e288862d23121444183862708c618b440b8c4d0c2618fe1048a6a8c4f18b45ca85bb903646222aec69f0d3a1732288c5bb03c6206ca0d855d0a22133431695172a7e061c3c48627082a101c613462782d2081ca7b8e9e8b77157428883070ac3081c5ca455d8a22133418387df228230c422887df18621f6c31d920d072e3074a8681308a23078c266830715c614448a08aa48a231f7c56c84510fa618b440d941b159e45a4a8b8af883c714443f983070c5a078c8c48ae283c718b43e9870f0fe614448c49141154a082432d9325236e284c2c985ad15ea2b9c0f18aee8a230c1c3ef8511186245042a1c207171514463f993250fe618b40d78187099a11440b487ff060e545c27685108a7f084c1038a368a231e2479d8eaa899b0c1c5ff84cd22822df2266cb2d07860c1c5ff8463903655e2230cb7d084b082452c43c3840e2b02183c3070fbe2fec596844d0c5a1184a8b863b241a2fdc606840d0fbe2fec23384c907861092230c307165a082c5be40698d8a01a222fc79f0c1e490434e87ce88bb0e9475644259f321fd47d343eb80fa070a1f0c60511a50f1e40b9324869318ec8dd4307ac120f1c1a483070fbe0f841058b8b08ce2e0c10a91851549) (ReplayFast.packedGroup 6 0x16943cc86110fce0674a3e89ed18c6309423f80af00b20d64960959b18a51e664f785cc86df1e643f3804b05b20dbc44689f313de27b43078bb8911b27bc4f68c251172558c605479985b217568a08c6481130224a6a436f893e3f54ad485f7015d0b665cf95fb18720b641b78b9f0faa012c4cb85d52b7645442d68c5b17da314caf68c248bab184424287e713e6314c2d08bed18c64b0436785ff06a652bc0488c0b088f08ec891436f973e0b643ea804b090a265c1b795bb22a216b462d8c53184a1c5c837879b2a4d0dbe1b78c6318a63fec62d85ad012a4aea169c0c308a61c04143835305a6222444688b711e248bc3cc42d985b20fb69308a7885b30b64632804b1712206c74a90e90b5a2e7c5f685d5184a584c62d42d9809618445cf8c650b76206c252862d100a17cc104921d14f107ee31b86392071012e0258b5a82ab16b4ad0408d801a56f2025caf52bfa0fb44a889b501ae441c0ec914127d24b9c0fd881d00962bcc57b8acb15d62f0c558404b87da25440fd881d101a45040ec93e90ab6126481485f1031e179c5f5862d0ca2111c0758c6516de02342a3804700964c0c0aa837505b22f7a5b7cb6f18b52fae1f68951093240a42f389b50cae050c2744b6f98a618045b74bdf9b0e2f2e380809083f7126481485e7136a19740a181fa89e3206c2784bc58b5219725b7c61f0f26318a278c49b09e123d648888f512c256023d6c96112ca244447c948487db0fb44a88af5187245043d681ef101a2dbc8da862f2bfa4484612914118ca4fa496d92e718b6314caf68bec97671e7c93b43ed95ea25448a083ed103a46d4317912118723094632910512ca23e4afe914118ca4fa496d92e71342316c9148c5287db25448a08bc51872318c6128c6525a22ecc0c9840f220a11fc36586cf12c6314c45583ed049a4cfcafe4bc592a2450424f9171042629e461c8c6318ca4fa482a8c5b1ff6314a374c79f26b61ba25c4c1cf03a22e225e1c4891fc92ede0218e0e975f08ec12e94f08ad7030c2b54b6f973e45044f949f78f921e743c649f398c6203c63248bd892a22f24abc49f09d125465cf820715e9239602c95248b9b127cad485cc91c756cc8f948a586b253e244bc5a712ad217640e84f288bb3e9c756845d077e41c47f04621a7ce3e8cadb45dba5e64894101457788120df48ac9025085e0f9c31087d90bb642bc2bb47b18f36253a3d6c7d518c91e6623d941e8eb7067487895ce8e7743e483c46fd89521a8a362c5910bed1a8e0d091130f61187624b93648bab30942438bec8b9f04142fb45cd8c2248c44a8803d27c10fde04a921686570cac1fb8eed059e378a1fbc2cb059a38b2195ce451df60b247e841dd85e60ba4a7d944c816f02dc9074179892a13a20aec6472a7e156c38685ad221a181486b85b906ee19ec0ae819103ba0caca50871302f219ac336866f0aba0a0c0a392fb07ee55f493594fb278e1c2414f82a901210fde1bb827d2a9617340d681d725cd0cae0c88783239e51520eed0d70c0a191c0ae8191221a0ddc38693d328aa051c35187090a6202420c8d07f0b9d05760ae90d70c0a0ddc88681d30e1a16b42dc832b04fa0644a9b83f709d106460ae90d7221a191c0e9860506ee0774a2d8191034a060a0aed0d70c0a191c1bb910d03a60774a2d81912a7e1c342d685b9065609f40ae85cd02b6060a2e6d5370d8a1eb20aec6050c8e0774a2d85b90cde19f4389923f02b90cae38690d70c0a191c1bb910d03a60774a2d81910b5a16e483f85cd06550ec66028c092ad22fda0c8d0d7221a064492a8c0d21ae54fc38685ad032249546088c090c0a410460241dd809a480a0e9c6470c0a491c2ae87128363481430e920683230e7c38685ad264a2034a9f910d21ae06c462a8c6718ba077457c86010322309c3cd88e283234434a9f8c670e1a16b462e90d718aa41bc47c8965264a20340c88ba1220e167461d91f317dd0646886870d21ae315432385ad18ba54fc633906f06ee23e44b28b6f264a20340c886cb03a630ec2ea885d0506024445291a283a712146244191aa7e4434633870d0b5a3174992880d21ae315457c86010322187c3cc87970b2641bc47989350aa61c5c28b89f713e61324089875b0ebe1c0437e8091112e21741b181d31875077688681b12a7e319c38685ad18ba435c62a839f1752156c992880d0c0a55945d0956927fe309a0d8c64721ae1814a9f9325101a1c342c985ad076206c4886839f16de16e40ee85d511ca0dd439d4bad96c22e9e5d2820715f92dae4d08c610e362fca4d0c719273523960ee80910e0244341cf85d50c8e435c5b7870d11ca0dbc0a48eff0f7a511c150800f0706516a472c8a51d5e14c2471c1930c3d229689e853090bb0ddc88685d50c8e435c5b7870d0b5a16e439dc2eb016e483c27445d58e1a16b4323860521ae16e483f804d0656172c2e6d3d30cfa1d940ae41dd8c8e435c302953f264a203438685930b5a0ec40d8910d073e2ea42ad922306ee17340be81dd26c24dec83f832b28c2577c33786770ece0a5482445cda43a488c0cd817d13050ec6323953f0ab61c342d68593264a2034886860521ae10841d8885d16d50ec632384210e1a16b4a9f90d716d64154302953f264a203438685930b5a06c40e889a120aa1814386953f264a20342ad85930b5a)) (q (ReplayFast.packedGroup 6 0x1f6410b84ab94fe299c4bc897d0956298451e83f48957204c4be89790c1e22e452c820b146e44240ce843f108e2a0a238c93308e11206240828f00d2085c2554655a9a61952255ca7f09561cec88383f48e77296422b881314c2082c2398405146e12bca6d8a4d0e761392255ca7f10260fd40ed897d12f229fc25584af2b0606748848a61149a035c0bd90790206259453b88f91709140e1b29458898308ec14995cc89030a3c3ec43db842629fa1b9c46d17b90a3e034828f090211d42648bab0982140c3e283db03a211342678f9906da0dcc10584e116e602443d88b828f8b082c5d24621833a185c3d18621223a55ec8d285bf02be1f12240c28f090208541058ad9154a07443ea93e915de13dc4f0476da6d213de5158960890301a41aec21515f90a3e034828f0c2e4ffc147820b06ba12045d58b8316e6204c83c8961207e0254911816721722e642d786db09ed12065d58ba486bb0a3c2ad820b0b8246cc5c18ba5134611cc3cd8813090202541b69223087e067c0cd814d2652502c22c835c8903035c07d940317390d764a88bcb06da2544048870906ba3d721dec6510c790a3e1058215051e441c552428f841608545528acf15fa4fa48d984730f36204c3988b6b15de2ad48c393570b2e0d5c4b28ae7127616bca068f7102030dcc0484069851e085c53d876d04160a3c034842f174101a6147820b17420a3c08088d109021db46068611033a07148978069101a30ec2718e95231218bc0fe81431e8e0df46134069851e23443b68b650202303410b806918760a3c613828f0eda2d9446883bd020218440ce81c5225e12041be83731e8d0406147876d02021d6c30893c503421eac7b084b9015d0406080828f0cc3085c53d4101820220343b6828f23123a54317875b0c2206748a24101842e0a3c53d866102021db4223c611088d0ef61ab83bc8cc30a3c10582170eda2e845b284bb12e625d4057410182020a3c468821704162e84034c76d033a26441478a7b0eda0674147866108b21c2404887010c223efc7ee8d3d1e6a1fec3fc8fd900d20ef41878f0e91a31db4147917d0eb504063b6828f02021d6e1058ba088b31164048410196ca262c25d92f30bee5494080821712e61d6a44fc5170b2a4682330c661182a11bc5ed484782f656d2420c35706c2292a3b6c28f0cc7085457c42b382de0aca330c46908ce2f52296c4bb08be4bcc2fb89ac88bf12ec4c781050be6080a1e8ce63226e3c6a1c2c3851cc50d1600c819b24a50a3e10b852d04161db43cf881707a2078c40188410b822a7c4c9828f08be198451b428f85ea0cec1a28341065e1ca41478a3716fa2e740b792db1fd22e62147cf631e2239bc79c835d00ae0294af480e50cc6211c44f828e8edb085c4684661902e185c3cf92410f9e1db4af986610f1923461e885c111a12ac633b866091a32a84468879f102e078c4018a9f0c2e49043e7878d0eda19f439795f307e92a8640b845e8f531ca42fb912c87a32a7c10b84c907a20fd61058a3687a31e7c40b86170f9e490474a9189220216b4316862f10061ea404a91b9038207241e883d307ea09ec1b684bd209e111254fc8170c2e1e7c0ce892b1d2a462431485f50a6a2fa2502d13f244127ce2268b8a938f497408649a18976176a4c9c4c908ae1daa499c63503f9246628a9488917b18bc0fe452d8a5a1f622b2c2170ac91f6610a821714251f5e2268a668acb082c502452d8c861594adc860f102e4fa496d865d2a2e164c31692210e1e08543eb8aef15ce48a428b85f90a0223dc47588d70e8e14b23ebc21515b211343cf85c1102e183c3e387d70a022b9a3ebc8171f8d1eb661b91cd1869198633e872e8c6f113456c456584161e7c10a860f102e568496d92410f9e16b454f876f0d961594550461b902e1ca43308637244115ee22b8ac08207495c0818028885f184425c9171241a40eca9290550c6a42347c243ed8f36500a1f3c5530b2e191438c864b03a247cc3ea87ac84bb03742bd41998476488c04a825d29ae05d40cc43c987da22944f8820b1b4e2e7a145c36d12a21c244e3424f8b2622f20ccd40b2495065622681d108de0df48139159079224cc1f3842f032a066430d87d70fb21a5c127828b03da00d448c495185260db40ed8bae91e321e482f48bd8faa192c4c948a58096312a1f6c04b07da312a3ccc3570aeb1b3c2ba43ed842a2bd21c8c5171149012e0258b5a86df16b40a942d9a91a0baa025c04b05b24f941c8910306de2e7c9588c25039e065c1f695bb0b2620748818c6500964f945cf89970b5a3fbc62989a118b64b545f6439180960b649f2836f07221e641f6878913e6012c16c93e5132e2e7c6328c6318164ac46128c530f3610242d0956922a6316c4a585ad222e3ea47d89291092e44523ccc79914f20b6402593e524c1223611d89070fff4c6c17547998722012c16c899706ee318c274849708ca18446328bed18a616849608353088e02422eacd4502a50e46a1682d886df012c16c81a1092a22f430893e1246200f40c583912a250b6661c836f14f2169405f804b05b206742ea87e70faa1e644f989ef13da46d48a889850ffe18bc612806f08ca01640fe879b0e320d6406b96108f331f9c53c80bf009606743cc881d2b7646d44c288530c5e016425181fd0e324d7cad68e528f33) (q (ReplayFast.packedGroup 6 0x454c46788bb11ee2dcc38a894b27e6229c048857703322df203dc07b0ba1148e0ca84c900be4c944068783082f20b40cac6470c0a017c3d78417120a06749c7819521ae446c2db817f02ee2ea44c14195882e067410b805f032a37442bd419584be085c3eb8647082e06749c7805f0f5e4c94406870d0b261814264881f0aba29844bc897712f6299c52c87950a5a119ca6d8a4d09ca232c46688cf114e22dc42d88a30f860654a5f8a72882f085438687d90b5a17dc264932500be1ebc40f90d7101a18144c68ae715de24fc4888ab484bf105c3e281a1264a1c3430285b900be1ebc264881f04be52dc7c286c10a46072220bc217264a203402f84c90e26103420b86c514c201e42e8807b15351b163d784c9264a191c2dc86c48e274c94406870d0b26191c02f87af09921c4c3e2882d21ae525c309881f17322e745c185ff0d9e070c49f879522a61c3c5b989532a1623a48c8806f0f1d20b610b83f48f8b1c4c992880d00be13242b2878380f20e1a3adc20714251c8675281e51c591c4e99286470b72017c3d784c90d8b13ec40f46638c8e181417982eb0156531a330d01d298d0e0e1c18903218e042a2e8c40d08262dd22bdc40d082629421f5d14f135d070e2cb86470c0a28fc914405f80be0f241f5870d0416191c3028181174215ec0ce85d102fe070c3c191cf0b9515ee0c086628abb06746e843eb83020fac10a8af9033a24142ae90d722362ea44ac455d8302198206dc0db16e203745cd44fd8e3a2d9c4b744fb83b255d2034c0f700d240b2255c55d0db90fae0c0875a86e712e40d4905520764234101425d8e3a0972026d1d5009a0bb21a3c19d22360faa0c8c4fb09fa1b12079c0f30e4106061058217042a017c0c08191068e28dc23890d7292e4c9440686472a2e0dcc5d244718c1e4ffa1b9c8ef17050d1e1b98215068e4c9440686472a2e23443868217099212ac2bd85370fae12fc8e384712b5a3f0438c8a45148e22e4521457b842e08541a38373095623448838a6114b2293422b844c8957191ca8b8a7e86e712bc10b8215068e191ca8b84aa868f191c0ce95170e1a183c264911b068e0dcc8a191c686e7191ca8b855b21ae191c0ce911b068e46cca4b9325101a545c1b988910f890dce0ce911b13fe25620c8c05f04162e7c02f821714f208541058bab03032bd45528181032247ac50986472a2e4c9440690d727d22bf455a8ad906e62bbc57387d50dd506462bd8a12830306040c8457ba64a2034323951727d2435c3898afc832324cc88386472a2e15ec0c88a0d141228542268a0a832315ec992880d0c8e545c9f490d703221c4e4208ace83232b0c5688ab715e22ba4202835708de1c6c4169228830324cc5098781294206049e991070e1a191c30790d7032247e438987cd0cd617ccaa5814327b924ce8d98a12922303dc25d836d040218bc81648ef973a1ec45cc48d18c2e1e040bf88ef038246a4468490b8e364faa29bc19d0c8e4e3c386890b0b72183c3d188e127ce44748dc905302ee040c29b95370a4655841ff4903aaaa40ba468d34f0f9922465d5884195de1ec457347c5982e308c7d78c208f6311cc9ab437388ee0dca375c71d16ce4da2219c5b929f61baa1a3d3e71f462562034c22904560d1a02fc43300d2017c73e4565842a1592219c05f0f622444448890312a21f1422b816f0416085c32188d1146a292c5328841033a47cc0e887d512c225a48b3903f11aa10cc27283a72b3617242fc8a7091a3082c49987c500be224422b806909924fa4398881f16d63f7a448c95112221f141cf82170f62017c03485c1112223444b9897514ca22e451e8a5e91a3156c468495192221f141058217042a1ec402f8a1115462b5c9f481d10faa11b445c8aed159a16743b68ab292231f143d8805f12a2115c1058bef089a24424a8c951095e224602f875a8f8b082c10b82150f62017c4488a57137626e45bd8abf0f8a4fa4308898b180d263e0e887d50ed9262e5e6871d033a07140b391cd234a300a448c8910416017c5d0805f1316254410b8069131d264e45e86568a5f17e42ca852e931f067430884c9103e462474a862f237607f425f9231028229ea4c5c05f04162e844a8821700be01a4264881f231218bc4e08a7a9123082c10b805f12a2224453d4951842a017c57c493380be2e82488cba1220e309a481c47708da2f6a468c19d0c221f1448181c481e31c5c8e6407d83b6560c0ec80f1277201f2448c1db174227d4ac187f981e201f2076c5f701d901f60ce911b27d217dc03e47b180be01a42648215042e082c57d8a7d17461ec44fd89fd181e05bc3e28bf127d2317c38d91cd29d6315a3e2c611033a03dca8c47b18c2227ec4fe917a80fb01f4014817b0fa11cee10b8a368c4305ec12383d488e311dc2398a448207067492b810308e200a2159c5c10565113623b881306ae1132240c19d0c2e4f6431081d52569113683c840511cd0dee0379216863b0ccc13d428f88e611b452e405f89020a3c03486430b661ceca6d87d90f621f1410b87d508da204c325844d03a2183c264897912fa293438c91f312c22594105885b22ce24444488a37086a10cc2a8819d050a0dec89280af242e059c25f803d03da1e8c05d83ff049a017c18e80d703fa40f48a647c5842e29fa3d8c21714cd1cee240828f00d2) (ReplayFast.packedGroup 6 0x29642bec8972b36301227bc793117212d4204804b264a05745338bdd06b212241b884f71ead15966148541982218442a08c67187a28044ff95bb2212261440e910d06fa1da4ab28941007a29fc06680bf1c3115063ca84b50812012c992815d14fe30f45f9835908f613dc7cc4535832a0ace56782b315f912c656782b3958222e456c41d580be0acc0ea8b81170e2e5c45c8b7683ab184425f805f2a4a46ec31781cd0c72075432b83952b5a12c429a87191f82120c2448c128a6b2f4c5ec8417178d12c625f8be51802307c619847b224d0ace02f8ad315762b1c45c8ae4832b12c415993e50a5e2e840ca815d00962e943c98b83096a2df2297c81d289d06565d2819517062dcc51b848906b20dc47ab4195832a2e0c5be8b73146e10241ac84f789ce3d320cac7af264a06543c48fe0856712c41598aa48147028c02542b3893226d427b8afd15f256ec40e910d2b5a3f7c02581871d5a1c6415944f795fa2b3c55a8ac1091210247cc44b180be2e5402f84f708b243d4ac1846501ae14bc9f484b08a5f560c06b819d00be13f45358c4d17c6307483c83590b4a02fc4b28851233a04da27ec05f189d13de3d7949500be3e546258bff183a12d620485648963313c60e83ed188d11ae8ae8b8488b3017c57144578d9650521fac1750716470a1c3c8b510e10d762e2946b24510a3e29a86dc8517158c7ee42178a022b2210ac57f1f09082e25a95a900f908062cd86cf07e906068eb96030fa102ce2068ac480fb54942e780ae80bf082c02f40679b0a21fa02fc2150166017c5c184750301017e22b80b316fa019c5cf821500fa017c22c81818e7602ce10a807d01661f9c0c084c9040212d48b894c0840313240c080b30fce085403e884300be085c2068200842f085c02f8067016601f410a84af099206043f3884313e217ec408864b051e299c0e887d527c616d44b087bf1456154453b8105206a1b3c5394215870e01f43ec91b3042a4fa403383c900be02cc5778ad903a21f5427b93e28403085c530407d88ae0804308828b00fa2dcc4d98bcf136e45ea03ec201051602cc3f3805f0302132440f91891d2a4b6c03e859313522e6203ec62f0c5a02cc23b861100be204422b8067033a4fa48dd81fd0bee035c03e910706ba48c48d2917b00de278c4f4852f13d90d766058bfb131e302203ec0d727d202cc3f3845700ce017c26484bf00fa11dc3c9881117ee302c604840d0bf61c742a0855309fa1b2c2be8c050a2a025c970428b84021cec05981810fce132440f861108ae3a5410b8a5912fa25e436242018fb20804059805f10220a2c10a8aa527d2441c57783e715b10a2e0c080b30fce132440f805f102208545528acf27d24b6c4204201842a2ad2059c20b0402160402f845703021324059828b06ba2e945be8459230a2e0a22cc9a5134611645cc85af03320db48c54459881a205480c816724450d765b288428517085c10080b308ae296453f897d12f228dc0ce94d7134102ce100828b08ea02cc100858100be17ec145835d13e62dcc2358b8306ae2054206889109c90d766d382008517017c10b80b3040229fc5338a37149a1f5ca6d8469033a10bc40a8a610f2a103427288cf1236454cacd8a728403082c1c387d906ba0a2c2c0805f27d212ec07b820104064fc40e685f30b5e08545778ae70c921b3c2db428b80be20543ec835d00be0a2c10a8aa5156a4fa40d484b9207646c457782030e1e415406b879915cd0a2e3ec80b30b02017c2fd838727d2085456c8637156a2b3c57784670f2a10341ab871b09ca232c46788f312361f048a986cb15ce18342d7809912321532059c20b0166085c22b8459095e28dc5d28b7d13462694258819917960a2a22cc45701661fe402f881508b11fe68838ba521ee2df222cc0b3042e160402f85fb08ae13243fc917d146e2df45b98b8308de10341ab889109ca111c22c48918f2a233c48d87c122a61b2c5cc809529fd1fe653f8ba513fe30443fc91c68167082c10b805f042a2bf45098aa50fbe159c8aa91b3220e4fa425981d912d617b455a8acf15de4bdc059846f081a165c3288fa89087270440f88428ff3076c3fc482d8b3e1b3c1c8445780be060403383c908ae0e7c3c4877508263e923afc8bd2311160603383c88acb190c0b7959c87eb1c5c3af893511e6445c58a407b91f24332033c60500f6019c9ff8181264a132440f80670c8e01ec0d0938f120a085c4bc83f506e7068421784b90bb5019e992880d00f6017c0c084c9103e019c03c83870f56181432385b903520dcc2fa40678aca4c9403d86050c8e16e40c084c90352019c40f83732045019e03d81a9264a1c3430285b90302132440f920d09721eac81d81d7040617d42bf80672986042a29bc0470199105e3ea841688c7441c29b442f885e160215fc2bf08c519961d286648fc320645d947c5805e47121c7c7e1071d1e0e09c8e7285c71a7417145c78c86171a393c04b16951c5602391ac83031ebc0c047138662050c8b946c587ee4962360d341072d174601395408b6f17e4489457b81be41d22bbc79f0e4d148e27c9320882f11fc480425f8bf2424a0e1c0a52bd106563d7958e80f7097c992880d0e1a164c323860500be13240ca841721ae16b403c85f713e6148c03d8b8313462e645ce8b8b0f2a1f0c49f81c308ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc847db85da880f1c2475343a7a92a017c79d8789103e3f821a3ca6d12862cd41a34367854e03440618e328147013405184fd15fa0d9c1048c112b76164c886804b103a05bc53f89972be63164630870111a50d9e60883670096073c0df8c6686cf05741048a7e8147304402682a709fa028c1b3881d221a012c0b78afd22a21da47d38ead1f260e9c1d18fe1258e3bd21b3c0a309fa0d9c0258407174a319c61e8581079630a2203cafb15b607440df4367814613f43238afd120a2e944ff819d0b9a4e3c61483670a81028e27e8ba527ca2bf2026c04d040e028a1fec533217106562dc86608147013420383fd014615940ca40f189ee05bc4cb95f30a6a308c0788c208a6b22e461a9569186d065602681950096184429a93e12462059c037803d0316057c104857f0b6e166452c8997280e30122dbc47514f516668c088ff222e50ac23a8a668aff068430884952a2514d610485348397072c2404535809614d46068a5917ee265c91b8c052ad2168486894870b5a58547e14535809605bc0e58a7b184e265c62a95690a02168462e85ad1d46580c7e141cb82de190c3c984b50eea298481089972b190656026815d012215fc1048a7b14b21e4c29a8a6728561f54242896112c6459c48d928303960654539457f82ba073c1048a7b14b2298427b819709161024a988a4d20f2258c4b383711156218ca9a81f506023d32051c4070afe207488680a3158115fe5608407041215fc0258789030e05bc57c929f1d5515fe0ae8a1287fb3044026840707fa159629780908a4706843d192310f96463c8cd43fd809a101c57e85230c220ff49ff8a7e8a470824026440780be101c22c82090a3b11d4535440780be13f4203805f09fa207c307845913ae30741048a6b07b6147404b85af22de07042f889410a46151a28ec3db1896310cb0a95690b42140462385ad1f850f6ea4b90d707b5101e22c8209183a29ac96d95f307b7310cab48c46872b122c60e438380be18fa03ec1af0705013603e8395009a20740d7910d0707012c0c3824f82d63ab2031c7190e2e2f22026c04d16fa01345d08ba50b6e012c0ae8213146d01360d780630122303460883db093e441c890917117f60734026804b0c860e0c602860d242a195c1278c088707441c5fd87d5093e06a410180d7042629649f4859d181223f45e7404da20e2fec606815d0706013452c8c05179e120c44b43db981a06bca3783db0096061c0b58e9887b7057496e4063835e02442038063093e45c482a83db0706012c2db821314f50e0e24f9171242a41540d490f10406441c026810b070614743d383e080c7101c0d78565042615fc323815d242a298445c8a67093207644da914925de110c03182930dc1159610983fc880f05a40d78213080e127c88385990aca012c0c385b714f630ec9f4859d18ba1cc45f787170ee516de3c98aaa8b33319c62c8a7f082a05744e4804a880f06bc1fe84070aff012c0c38789060e12045b18a7a880f191c302815d0e1a298453d8a730b2622e42038a670f8612640ec92ef12c6110c83c829314990ff66338c2914fe4b4425a83fc8acb127c9799171220e06bc0ae804d0c4e29ec5338a4d0ede180c20a87d50e32458227bca611172299a240cc27117230ea1fec15d00950e561ca807c8363166c0d8439580be2e5402f839517fd06c6300879b03610e5602f81af02d20e540c38c4b042629ac9f48c470b2e189462185af1d450e5627e805f072a084c53593e9220e16746238c3107ce2f8a1cac05f183a064c3cd821314d64fa486b8c471886180430f41b18e2e145c0d843678946176a159c71d0b320374a0041fb81ba11aa0cac5ff22a61b3c1d387ba80fb02440ca807d289207ea026d3ed020a17dc24e92f322e216040d483670c0a4c5c31385db20e20ff4a3987a7066a4c3402641fb80be2e5402f89db13ae28f4571407d83f60e541b382b3090201f42b24481974a01f617a88e5094604149c6807c872b07ec27e805f18622ffc45c8c1c83f707eca9884af03a907ee149845903f6125c981843d072a2a6c553879b236a2a6454d8aa3261212d40254395a5de0e520cac19509ee15fc24085b70b022df22dbc05f17fd16d605f8a52890312042c09151174a2e845b98b8b0f261f5424187eb12c240fc8c0804b02ba28dc44b9283173116060d0849f0b9a238448285d08903017c5ca805f09fa12046188c4d17c61f54241860712c240fc8c09495189512060d0805f0f463e8c9f3846323724474240957b007a25040af83ff04da09a406695532b2d15fe56084f708b22a9489081a9093e18bc10191b515fa2b6455a8af90faa120c3038961207e4604025815d0e1a284cad6871906b20dc47b344f789ee14d624a837109d113de88381d580be2e520cac19503aa14d427b8ba50acb2e0c5be88b9171513de2b284f70afe18446138c1717ae270c4e295bb221207448f9956502ce19144b0858114c115fe27b85650c2215fc5fd8c0d137a26fc0e891052b764424ab2896102ce191452c858190b64b622bfc19d0c2222e44e88bdd1876273cadd8985236a41e4ab2859300de18bc4b28a67017e07f4428835901ae04da27bc56509ee2fdc3c9819d182e2f5c943848312c240fc2bf9181009515fe0ae870d0b2629841ac92c12b36308227bc19d0c2213dc4a28bcf243a) (ReplayFast.packedGroup 6 0x432c36d882b25e9263e5608409159d2636a4f8c44931720341d84985840e2e0a4bccb2d16ba102459d497796ba29ec4bac2091741093e1278ae0825b04b4a6f8d7e825b04cc091812d1ad9251633692fe872b0e545ca406b80d625124b9cb5d12df2cb41838a948a472d7c5a98b570a4647324b5c56115c5256694d92f692a301e45804949a5e626b2471c7d511c525169b58b80927f1e5487e49358c2248c20ccc199088d1dc62d287010ee1176649a8a9488af14542ec84570a9924d610c8a26924324845354933969e08245ca492195c6084c5a7491980be2d52489c8370c0108161028418920b428412a48a7920a04bc45349059c56049c6d54903802e4a52480c0ab22c523f617392008cc3198468148f59b9e38a42e18e3291df0b3471a43d18d860cdc87642fd85fa0f42472c921092a4cca470cfa1036e3a9a468cf33267a38aa466c78f26e5232e9c0887d058320dc16048bd826a3f2a45dc6b70b06413a45cca4900be286a288c1490662160c28842f785ee58123b4c0550ed11fe63fc8dbf023a35da45ac6f70e6243b494d90d4914f04d46bb48058f3e4884197880482db05b455d48a3864213b2448c6a10f9122063cf87e48fb3176c81989250fb121fea3a827e90a34ab468e48439fa21cdc7e947d9a0661f62420c73d0e8e3f6215acf291f420ad476f4397a6860e5a403c0650dc11a6e032869a874b0e8c76983a51cf10e8e1d183bb1d211fe608b81271b011fae7358dbf059a39623f2c8032a4654ca3eccf87100d1f5e7e58eeb059a38aa3dfc6f30d6e1a843df872e8f97204c57147c196ba20445b047bf8e5217dc115833b24e91eee35b90ec8ef71dec87947a78d6e1afc3e747998a7a47f23b9c6772b5d0a7e153829e8ecb0b6c9a242f78eca398417b8e5c8ecb0bec4ec43678a524bf2141c3670505101e3b2843b080d1da601580748ebf12dca1f473b8bc6179436492708cc3001c642463f8c1e1f3a31ccd411a6a170c6574637910255b217ecb1105fa0bec736462786064df230fc6b10d6a3c32027c04f26e2187c0ec90988c3f0cd4a6446158456411c7c34607805e4dbc438883700aa180609a937e8bb70c9437985d08243014c09080e68ba30b5c942453b8a7641fa2e7c2d52535173605082e500ae4a02062c0a1022a03122e2c3e5237d16de518835916d914162fc85048b33160c91640cf854e033a2c0c0f709764b3a239c58127de2d1c2398b308b032cfc5a8847f166511be2c0846f1636119c58c4581967e2c7423d8b3288df11a42378b308aff15fc58e8361143515fe1ac835714410a2e7e3828b1c6915b63068bc48acb06743af4541a9c62a4a29aca330d9e28d2291c71716ad13f627e8b01142e086454044fd929228841078a02896328a438c8a1a841b289c583820d152912062b69098884b2e2c8828b82880f1bd43f243b1989a01e45ca424f80f22a720e5c5530e2e165c32588f482d3172c30286472ab9028e70d807d9dbe0b347d0404d814601340e5816900fa057415380c301a238d20b4c1690396028c0d7805f264a061c1278bfc82d3072c05181af02d2133475641cb809a072c0514367807648420e5c1af06ce20740e5815d030e012c3c4816b1d56081cac793e90762128c9b243b18e622dac75441cb83964b721b3c05f17fe072e1538169035e1c0438481cb227a0d1e0618e2e83970a9c3808406837f081cac740f189ce546a051c0a3009a0d1c0e583670c2206fc40e910d0412148c0788a59132e57cc1d840f1a21a012c40e8209054e1094af9870901e23fbc3988b6b0e024042212c2a701a21c2406183db8e0239420dfc611054e06fc1ed8425132e1c249898c0d180a030c91b85a1208230242d68e4124563faa212c2a726261c2410482a701a21e24955854087b7057421241bf839e0f6c025864502de12040898997037e16dc62a80c3184e168428090b909161e6ca3c44818096073c10481bf14f50f6e153815d0a690d9e56083db103a0a9c1b3815d0096061c384870102de3ae21b3c81d221a012c0c3816f06cd0f6e56084810096061c3c483da89030a9c0ae80d10e121c0427e8a1286cf0a9cae980d11ba9072e1b381cb16fa0a9c384931327ca16045fb879b17f611fc4cc80591f7d072e258804b054e05bc38481cb103a030c3808e51166a3ae20e5c2a70e12012c0b787890396563c06187011d6e2cd472741cb854e4f942c081cb0902044c05e877501a238ca2a0c0c31c9d12c63239325054e0fac0ae80d10e1212c451b870109fb02f471744b1854e06749f2938f0a621ef42738dc686cf0a9c1b384b1103a1c243808fdc8963012c0c3878915820f6e153870902de0f6c3808eb687b74a7c57c4367a21a05741b3835f14250d9e0ae82a70e12574c0688aa5054e0fac1b387bd1c06127c88381a92c1a080a1b3d309096205743028647093247944da86151c050d1e051804d068e0a9c02f83670e121c041ed8bff054e017c625816f01863a9c59a8e2e88b33bbc1d18f8c87b7017c2a0845908e20f6c60e43a782be4ca21b3c05f06ce01e4626436780be525479d878906cd0d1e02683a708b213f402f8b95054e183c2a0855b0e121c0406183471c5d1506153853581a2030c38485338e0238ba27ec05f172a0a9c1f58647033a4e3c5d5819d054e1c2406880c30f7a14c4717822b06f2)) (q (ReplayFast.packedGroup 6 0x2a545ae8415168a2cec4e7837d00964c247a28359163e1fc454d847e83eb0dc442e84e909e62d74232880d10362d848e08963123607d4941944916aa225c58f41f596ba1e4c5968b3b12f24a848a9818f2b362d52042c37110ba0dc40bc808506e22d0c278953109d213cc232880d03ea2a7c204820916e510264ba899909e62034274846504122e0c52e88970e320d64204903117323d4c90a873083eb29ec53f8a3714c2293452c92b320f2073c2048197096a258c4b3804b1236218c323915303ea29cc90a80d8810b0dc442e8371168605e459d837109e22d84583848b041a25e45ae837109e22d8451380852a622c7c44b871906b22d547a9809b221d130623f8b448903120415243f384760dc41ee8ac5267211f4a7a8a0b28e2241a1f8c4ab07df0f741eb847d07e60fc41f7803d0c9906b626081ad04f91306274881d07de0f5c255d4431d264f1a219c60511810c7611d847d141600f418e429785c608ec40e8a4306e22aac27482d91e624ce414b91e120ba51541998a0b08f90a5e1b8881d09d20b6414b9017107e0ccc28142d984760b64372947685c72074a6b829784760dc444690ad1d264d0a141c3ad225e0fa20eec6470c0a07740078a70848f552c36e94931491024e36987a0810f27dc3e7405d84760dc404980870c0a191c123913509561ae435e805d04f5021e11d8371052e3bc4043828323c25234483429784761b948ee8f31158a4784a7a84c11769024e11d83710c1a024c12381dd8c8e198c21981dc812708ec1b8829324c60a5c778954b0126142214bc23b0dca1b6499c9017052d0a4e11d837105c63bc404985092a96125c14992e91c1e0b62284c66b118611f49ef42e384760dc427886e51e620a545da849725d22edc26042958daa183429c809308fa06141718b1302b617d211ecd6b1aae170c65f41c9823e4aaa0d6d44b0ffd067e11d81db29ae2ed404d867b00520a54175944b0cea552a041c0832c1502161b884f127ca54c453684f309d2067ca4192450f12511c92382e30d3a411c3238687242a02142848767016e2c3a0cfc37109e24f94a988611033e08f413b81c10392066c0c5870d0a764f4a0cfc611145e0dc427484650d76067c5da809b035a0fa450e8b2f16562c5c44b8b268d7718441b8924f2b36072401e81bd0d76524c3ff4a2f8be617ac991959b0cde2de2516caa7145a1224517448794c628e42438a4e958b0f740af83d6918305fc46047f190361fc2561c4a128312ade96f8a7a955713a4279881b098d2a9e2458a2e9547178ca6649fda8a60f5a454ca7f14c2284c4548a5889ef084c56c409d94b213dc4fe880d0139091e123800f0c0a191c5384a9f84122df24fec9fd14f52a6e5ae880f16c122be23d8b1909062cf223fcb6116762cb44578a9488f711fc23d8489168d11fe58d847f1641147e2c5858d0a3e43b254cc80f152d2a0e0af8872837f05ac3218793037e4822522c80f20f128be522848d145d29960118017001e007c5324a7d9742203c5d24a71a98e0772536d2431fe110ceac8843294cb037c84042f3ab62367a14bc2e905e60a5c3814a5d97422df425a8b8281a30a9c06846798cf219fc3968b0c8fff1ffc1794a5788a6299a529c00d0032260a2a7c19d0a9d294639a8f70949319b49e3454f83fa3eec2a74a47845a19cc11386850f0a0f5a521c67711864d0a27bc4f714fd28fe2f881fe946711446184a319152309a221cbbd0885286e02f8c4a942f3cc45da49598966256250ac05f08a630c2508ce250f6e3952500ce771f4d25662b389592b4d27261ac8a00937f26fc626435d8b2a0d722e6c1190b9920a62fc882884bf097c44f493f8b2a272247ec40f127d1f6616b87d891770cf445d4807827a23f23e0c05f0f810e8e1da83a2818b00ac0624201901e08023cec335100d1a6e194869a8ef71e743bd49839306060a22ec39f08b9230687d88c0868b16fc1a241bd807a06f22bbc4a50aed0e462d3839087c3191c1f0438f871e486c3e64a0d820a17dc9124a0b848e0f7402182e8929f0744229894e9413535c2964a0181ba53b24ffcf2b0372365a3fac08b0fe927164e28c4e8f031dfc93d475f9d1a3dac2e18f788c131e04304904c896f12dc3af85f68fb302ac3ec44b58f2a12d24feca5914ce0f2c53049fb8a7e2a924fac2090eb5268e02f8a9d13462e4431289a093e7294c1098aba93db017c5ff8c4b02de27b24f8c1ef12d7017c4b549ed80be26e48e68c42939f06bc2e089ce8ebf1ca43af49e9841e2d3a320cc4b1dce310c6238641294d0d7628085f90a2e0d724e4c5010c8227224f1c0c1144d27862d78e9483ab08240ea4383870607522b0c05f0ac10d2602f83488f63204c3d849ad935a29aa4eccb4f10262d824e8c7d5168905b62e0805f02d605b24e7c1870f120c1a4e4c51711d526fe40a89be938b017c5b043af875e26da4e1c605189527063d1923c937f203c62749bb96ba017c62649b996b2017c62349b7972a017c58349b387922d6a3d6c7ad15f126b64098a7e896f12dc07947cb8f962b923d6c80f15f90276992804a80bb017404e4061986e30e438b87ac80bb01740309052935314045a449a5926629aa4d1cb9300be2c124d0cb8f00be2c0a4c7d46f131d238e4718b728ccf4b9457c41698c22191c0bf866702d126661048ba49057) (ReplayFast.packedGroup 6 0x4a3a00bc05d06ee488c04a801701962ed4132866b2a090dc65ff831d80be2cb20c8d22306ee01740ae8b350251005e00a801714a5032e140950704f5009e02e8091009a114c5fd402382920b8a00ec45b009900561b8805d0cfe19c43858e27002a13e44d78190802b0c742fb84f90cfe19c44ed89ef00ba0244385801510363edc2ad897d2ab203043b88e3b0b5214044f24015802a25f41d189db00ba024434180cb0ce21e1433f870b2ab203047db8e4e802b17dc00a8027004600741f843a38bee00540138023003a0e8c1f8d3e92be64f6c9fd43a392fa276c02e8091019627e433f86710e0a3edcaac80c107461ed470f43c38f6e3de21d1c05d012219fc0118e511fba0adc1618f4325523dea1bac37509b6137c7d043759eba135c7a840cb819617dc2d6855b060f205cad040cb81960c1c1ba898700be26021bac0cb06ea25b402f897086eb084c06582191329032e18389b10ce2017400a83c3060e009c0c2804b07460dd433c85930cfe008c15080cb012217dc382812904ea09cc40e856d0f923edc3b78d871312574c92643c38cfe01740118015019619c41e1437580ba005401185f7004e00741ba810509460fc497b93b487e319fc338805d0e0a017400a802301960dac09443758746017400a802301960fc41f9837502510fce02e867f0ce21c1a1f8c05d004619fc9c9945087871c2c0c843a38046017488185f70fc20a7440c879f002a032c33f86710e0a04a40c882750c7d0dd61b58a6c860f0c1c1b8805d0cfe19c440e885d0e160644139827511990dc64ed831d80be26720c8c0910cfe008c171853103220a82094ca0702510c1e00a802301990bc661785011855070e0f981c285c70bc43de809085b3510c99c82a08377452c47e851902ce0934365895d03750a5e5e58f5c852b1294a0c420d869e083412342938c8e184a13ec27d1eda3dcc39c8f7484fb09f43a4873f1eed09f65288f6e848f3ff43a28751200508363a08757200107d60fa8db9059e396a0fac2cb059237120eec3530e320a1c8f9848322f1076e4d38d8705722efa0cfc53127622c2a0ccc53121ca2c2a087c6a1021d06461928323032106362ca915f0e3a177496a4063915e11ec598405d80ba0dd40cc84f3272a128c253849f0932057442e8da7033e07d402e8375033221749ca849f093207740ed8063187628c4606406383b601740ae804b03ea07740b5837503324e5425184a71b4e061c9f4873110ba13cc406849f031a263c0318e9c83b701741ba819910ba13cc4069395094e076a0eec05d06ea06649ca84a71b4e21740ee84f283eb01741ba8199272a12642538da709e6203424f84c100ba0dd40cc9395094e128c24c8da710ba0574279849f033d07764068af9031a2b020edcc67031a30420ccc52f033103b607d80ec835b073ca77419980ba0dd486f8199035a199c0ee41ad835a01741ba815d09d2076c24e849503ea01741ba824683eb017423a81db83ba01740ae804b0c860dd427481ad03b606640fa84c725a208ec16c8167063a1dbc81086cb04fa0ccc74982ea83eb06640d6805d06ea13a424b93cd02ba08ec3fa82930a12552c8ee847d0dc9066602e815d035a291c0ed855b033107765ae81ad00ba0dd40ae84e903ba07d424e820d048f08ec25583f2841b01740ae804b2aa24f8449a816700de501c5aa41f583ba01741ba84e9035a057452381db0ab6131c0cc82d9063a1dbc54a8b4516c24a7459d41dd80ba0dd4274815d035a4f3424b84950476111c3fa82930a12552c815949313f9076e02e881b279906b602e837509e6076c60681db00ba0dd4274846502ba012c40d880d165a01345be8c1107861e4c321805d02ba554460285a1246e079c0d641db80ba0dd4274846502ba012c40d880d031a2d74026864302de2e846338451040e30ec57c84952aa2309c62a879b0b4214040d6d0b903d251e20c6c05d02ba012c3c4837509d2063402684b508a206b40c3830715b2125456741ad809a114425a805d2aa206b424a9219186906b690c8c20831b01740ae804b0f1206340c3896e831b01740ae804b0eea55448688b5482ff3a3c1d183b7074239d20bcca991525027651684868037006c92189c6810b1224159405d86e221741b880850476077402e808528920dc42748179013a08ec1f8417986e205e402e409d86e20174042823b27c2068404e817f02f6566c279944903590176042823b06e2063402e81db228213cc27484a303ba067a0edc37109e60174042823b06e2077414b419f8476290c123954b0dca0a5450b405d831a0174042418d810a08ec1b884e9031a4f942ae819d0946290cacd8246831b0dc404284f30476063421982e2831b0dc404284f310361844041953114da067a04ec1db092a0e24894818d2b52429c3109432810b0dc442e8371010a255c04e81f513f607d4104809d0eb607d2042c09d03ea02141b8820d25ba2b02106c9f5041a13cc406881b009a114427b420d946e299c8a088a8813b07d4042837109d213cc232880d1036013404e8957093a4a0c106845108c1083661e8a67187608345ee409d89e6206c406804d09d2119404e8409182230341048b7d033a15f402c440988ca114461e8c3b04122e2c0ce80592b36083644b8c3483eb0dc442e8a27010a2d140fa83710812255c1064409965a))) (q (q (ReplayFast.packedGroup 6 0x24ba2fbc2a72185177615390e68bab0a9c83145d3854e419a2bec2a720c915ee153908a8aef0a9c8304573854e412a173c2e70121092e153824a85b70b6c04842e185c2024216ec2dd01210b5616a809085af0b5c048423b8476024214ec2a705390de6153837886d30da4048455b854e1c22069c2a701a50a8615382a085db0bb4048423f847e0242174c2e901210d961b28090818f031c04840c9819202422acc90d12ce1fba254c03b008623846d641ad895206b4131c4a904c5150e02e80910ba6150a0e2c19d108e07140418175141a451c01445519c9e39143d98e508a9f3e843db8fd08a87012c282c5050a860b0c1628e3b1c9e170c6e945438ebe0b3c70245418372086a291c8790c6d14167a788f5058e3a9c7e285c31fb510d69d58236884b1bcc0444015802a15da07fc01501fd103e00a854e881300544a443ef802a1cea1ecc0150c290dce00a8372871f00544884069802a01a2081c01502050e2e00a8a3c852f00543f940f3802a03ca0eec0151d41073e00a8982837f005436240af802a02ba0ddc015239506b600a857a834f0054a054191802a1bfa0c7c015243503d600a8f8281db005485940eb802a03aa065c015034d02ee00a9268816f005492e40ad802a44aa054c0152091022600a86868053005401440619b5a01660dc8fa0803b0ddc27484f310ba0574025801700b2061c3c48973101a0174048801d004e2b046068c11093212544c781be80b313a4279880d10ba005c02e809100c20164a118957092a2e9c0448543040e238a044caf9156a02dc56c405990ba13a400b805d012202246338c2915fa103c5d68b4327d201642518c3d16d60d4c14380a88113057402580610c8613a423284f3101a21742d98017015a17ec05d80590196022424b820716e502262fd89850112081c4b18424819701643c9864b08ca005c5678ab5154a125c0e794e115b247043ea896312ce245448788630aa214540d6857315de16b455e40bb82ba012c00b84e910ba13cc4068061015a17ec3c9864b08ca16cc02e809105ea253c94887f512c6259c43180bb159e2b6424c8aa529c206b448780d701c6145457785ad0ab2034c0a840bb88ca1e4c948896300ba02444a785fb040e022460b8499170502b602e809115f2309c3cd80ad129e081c61d8499174102b602c92e480c313a4279880d10ba05740258017015a2d8405d8a9500b211942fe8aff16ba2c7c59d849700c22744a8a40bb85ea21740568b6100ba02441a9871901da2d0c9f480cb0e6202ea076c4e908ca13cc406885d02ba012c00b8a9516ba2cec2fe8aff148a01844b140ad96c2508c58f84e9092a508c02e809106a61c6406580ad29762d12065c05d012250f49d8932f1eee38341678f5e815b1c6402e809106a613a424a80ad01773c7c1438b44815b0054274846509e6203424a89d10e321fb44b188d7284605740258409002e21b492487310f0a16b41f78241015a059c1ec838b01ea156487781b50a2a2a3c2a08828815b13a424a8b4500ba02441a9815d09e6203400b81dd050e035c73f913b02a102a67a9932f1e3102260c980619156215c48d840f0375005e1bb801709d2018423a880b012a15f2030c37709d2488c0b38095093a1294308899702ba217411c921d0096063c0c880150c2248740cd805d0e12488c0ae8997010602541bb82390196024400b84e9094a1194279880d06fe059caa780270c8a0224076924b0052054c4e980ad01521944585863d0ab61f4c1a5826b0176018461e40bb8176059c02e809108a6074414b81ed10b222dc21a82af031b3f643a08fd0816f1e4c4a74017816e187400a8095087e066c30b808323721e3c1bb954f2446017400b87f5176a090c8598029079a4b1c3f1838f0536111205bc01527ca02541bf922302ce0ddcaa7805d0c22265c0ae880b08ea13cc274861d01064874384804b101a119400b87f5176a063c0cd90b3079a00a42ea85930b5a194405b8129088a02ec3e9818d0323148c9718b550a0a2d620c6c643031a4b440c88b9918b22f9c62881cf0ed906462828501217251e4630418d97422fbc62e8c6718aa073c0c640cb88ea02541bb839f2a9e005c04a8377244601741cf80cb09d20ccc38481908afb1aa426343c39ee60f0c7a8455b86ee217427484f30ff6265c087855b0e620d0404a82808ab7017402285ad01a602542ea453b8eae3f2a23fc7d708fe0b2c1678de08a733dcc7ad82cf1c1114be02e8708833f01740cf80908a131f044df4503886e13a227cc05d179513de1538bca803b0e7c00e44df88aa2d3a260c4c10121136e16582cf1bb91306171934b0a6112ae68291a7195107de97b8dbd03ee40a2253c015274e1c1434086e71409121e02e83210e120b8a241c4831dea379c1678f008907120c4778fdc89070b2c1648e5088ff3bdc1648e4088f706cc6e64461836a06e46b744498a521a920e1c6b3038510ce0618a1c882b1e7c3d184be88071eac114822d097206a420143ab9022112420988e727c50e9606682e282ff05fc1d24025875600944eb43ab80be266a175c2eb16160242012c685044e00940098673045a26f420a932510e61e341d54415937a1a141138673045a20743c383ac8813017404886810456089c3398705161502163cd808487e719ac98a43f1896644421d1c0150456) (ReplayFast.packedGroup 6 0x164c380875d126e222c06182d0862b39143db8e4e84833ecc6d48e1f1e163eac7da86cf024e0c5435241d989f20174273836b04ce4d34a5c81d904e6206c32982411b52387c2e68faa8ca73c4c6c88deb0b9b049c04e4241a97201740618e4d1c6e0c541f2809d163208245b441d9844e1c2497989eb03b20904221d02913d606ea120c24108850b261648fd08b4717b42f485bf0b4514d672082b71e79136e068805c87bb38bc39a8e3085930b246fc82cf1e7d0b2615c82b71c890ac602e82c90562206c2ad801d01a2028a158c4db09de0b2402e83dd00ba1f6429782b089e30f7402e44db8592017429780a389b6028a277c05d0ffe017428f80d100ba007427884ef094a156c0cf451f80ba206c1eec01d01a10b2602e82c907ba034423fc7fd00390f7616487ff00b90b261b5807c8187030c4f1407d80fa206c00e805d004e156c06882e309ee03d43988b6b043b39347ec82c91df903d635c85a90a361f5c2c4402780fa009c3d7894500ba206c00e82790ab6034417186b90bee0a8400781f50a3e194c8d680f527a61eec47d85f10bd22a8c5bc847d283a0fa410e40f5a3ba48d407a859083eb16c4423402780ba01f440d801d0ab6139c3d7802701a20b8c19586cf0f6e1c0416c81f50c9a17dc37a804f0c8e1944a21847f0e7e403a027c0b10d7207dc027887e83eb1ebc02e89b503ea3efc7178e6b03e6045c29a41f583ea0f7471b81f317310f760f4811714450b6669e8c8b0592333a013c05d00fa206c00e855b004e19c43d9402780ba01f440d801d0ab6139c3d782d90d721c1414f8707053a1c2433e832b0d9e1b4ca2183dd0b9a009c9a18935034209b420085eb0bde10642c88651108f29bc23f4027901a009c59643dda6720fa41ee8a548da716e4323841885b3017403e881b003a156c3d9407d86ee01742ad807d00ba034445182e280fb1ebc02e880701a201f4241827909f20b6435491890f1e18b4360942d0ce2200a360cab71536082453e42d980ba034403e82790906211c02e87af0da650b4a9f829f053a0b6499c867d1dfe1b041ea8d871581211e3d7883f8f5a2adc1098a9a90331ae49078418900f01743d9c0d105c516162c28e491c3a1ed4725458594221ecc2c2407d900e01f2299c5330db20b3c15b8f4081b304340688a27146e0e3406180d91b8120460688c8510a2574a16cc78905b2416a403c48306561ee426dc4db1c3e0b24771407d89060cac99b87b900f91b6636c8df10572387a36cc6d9057239143dc8e508db337e43dc8dfc8a67280473b8f9f0f663e92219c55b01a2574c29944198d721af484f829c843b156c403837106ee1324137827504f208749238621083210cc6d68fa11dde3c3c7ed802b0372049c02a93ad257d10ce16481e91b1a049c50e4419899235e46f28e1f1bd6393c0dc92bf10de22cc20c841f07ca1ed471b84e70905087629286d90c4210cc10e8d791bca387c6f5802f0372015403b8831106a21ac45985550832393c1f190891c29087616481e91dc6363475e81b9024e1da4432821c886736b471781270865201e36d880706e1202e18e8b24900f20748868a41165a18842ad80c3246e38ea3ffc55b01c51fc637686be8fd707d43f547df8f0e19bc80d467f80ba19fc0cf4569a17247442b4463b902e4882033c06704b10fc63ef83f08b9b0e7c31d4283873e0a0a2cac60d29cd098e9a882ea835706ac13144df8b2a234a236c45b09bd0eae23683aa852705741494403860217321b9c40306e51e8600b8078845308a43f8442584561092278c4f100391dce02288068d8b1e8402e42ed950e0092154c2a905d91afe362805c85d34b241744089845a1d9c044404f8162013a0e7c025039d14c635f8772838f52d483d922b01c714c40e340db81b629d451a80e314951fd63168b22855f0004129c25305560ae468342539a060abc69e42498492094a3f9cb5500be310a2d1c06d00510ad61f483ad030e057c98542b1856a0ac476082cb1e590ac615882b91dc513f62d18c4286930d2427e47f1814e019401447ef990624a469344258d6e10923e0c6670f81104e1c483d48823017c209841115251fb653c850114d10a9ea528a0e82ef05dc014427d8d4209d436a8128848f2854153420d84fa08343a58246854f2d3c2258b4485470a9c15144c1854e13023f2c2a712b1129e15384a685b30a9c16c4199854e0662048ca650121017602e80908fc753cc0484443854e110a3f0c2a722c51f5e15388b48fa70a9c9e047c9854e1f923e0c2a711011ef615389008a230a9c28847a1854e2392027c2a7009d1e1e15395048f070a9c8f643d9854e0f623b8c2a722750fae15383ea888f111c048476d854e44623afc2a7123d1d6e153906a81df0a9c0774751854e264239dc2a70f051ce615389428e1751a40484709854e279a383c2a727611c16153960c813f0a9c04f40e181c2024237fc2a721c11bde15392128ddf0a9caf246e5854e453a36ac2a724d91b4e153919e8d8b0a9c9c946bd854e54ca35dc2a72a891ae615386f68d0f0a9c9624685854e42da341c2a715511a0615392268cff0a9ca1e467b854e43920d3c1a7012119e615393448ce30a9c9984667854e4cba331c2a726951936153929a8c6f0a9c9004621854e4c4a30ec2a7258d185615386ee8c270a9c8de45fd854e)) (q (ReplayFast.packedGroup 6 0x17842f485470a96001c1a78227042e3214428823b055e14bc020877304d60bf41a58683155d03d611e81c901ea426c0008d0b017605cc6a0423d81ea17a42f0827505c2152c0a280d0839303d429281c9095632a468290bb006e237c41c823d01a2044c1568099027a31ac9cc8c94847b01740b5c5b902d5072607a909b000202ec0e481731a69072607a85250c6a16e42f6823d195e18e485d803711be20e412482ad028e04f4a0481fd00960722156c5e90bc2151c13b8544849316e453c909b008a149411f82af0c6e0d6c1a886a70a5e1bdc64d8be125fa0d2c1348c6e847f08ec05d423d81ea426c10bc001017605ce155823a81eb03d42dc89b282d7286c5ad40f5817617842f4816b0a9603d413a84aa81eb0d3c07a416b81761494139816b02e612ac07ac0f5000e32320b9c2730cc216e439381731682112c11d41738b721c9c139866102e6001c26a8c8282e710842dc8727073e31fc6858ca91a0a42ec01988d911ba226c42a917702e633fc1c48d0108162ce20b5c0bb02d609cc29785b9047e286c07ac4ab000e03d20b6cc8b1a7a07ac65c416b817608ec065c0cb02da18e4177816b059e32320b6c5b916b5032e2dc823f02d6012c065416b8c720bbc16780f598f2170c64340cb8b72286a05dc5b90bc202ec06580f502d600fc0b686870d02085c28285430792202a10bc7ef047a085c63c83bf191905b60b686ab2a5d05b605d80f500ba05ac13b85b90bd6178404d80990f9a092445286390482202c0b685b518f1092618e84110482347211fccbd191a07ac6a0416b849201742f085e90a961a84a9780f5017650242dc823f0482202c18e810d17fa05ac0f48c78849317842f4854b0d4203d406580bb0b7a16e42f681d90db60004821878b269a141411f83c9114a11545944241848232f41db8d2a84830ee41e28cac847f16e431c8851038508f63f78cb9077e35a210bc6fb058e1fbc65483bf1a15032e2f485e10195081613a854a839316bc1a440bb8bd2178434980bb019709d4139854a817717a42f080bb00ba1b54350854b0132034205dd2b7008a089c31986310b7a17a42f082170a96151c35080bb04d61b6c36a82db0df2032c09e80c70b45032e98e85b90b7a1e2c1029409019608f42dc8d69193e072463a423d8b721d3c11e89b2819716f440f87fb0f52032c267857f0b6e081c1534217a56e17a42f082770a8a051c068823f2a5e16e42f585e1048208143e682171e760d8495542058b7232a468184ab040909062dc8d3b196e35946a783c50a0d085e3a58d68840b342c1e28c0a83ef17ac2f683ff191a320c63f8c8118f632241f187b706be297a0ecc1d9190a0aac63f41d9856e0ab468141c380962b7c02f8a90830709d43e7410d863a2aea07ac0492a85028e19290ec80fb01f45df81792ba61c8439e8e3080fb01f4051873d1c3a2ec42308178814738846f68e3d1c2e11841f1821680fb0adc4d395d280c7049c2584061900253f2027c52f05d6009e11784db00ba156c030805d00c6060c17180a306d6139c40d881d0ca2070c0138701021a03d4027402780ba1fac03e8027206e036a0e1c6b90e1227ac2b981f6809f060c328881d00c20b8c02e836b09ce0b6420c81c30bee1bd44a2804e838701741b580610306194417182d90832018c273881d01464bdc013c05d004e57543808e371b8a08740f9831916e1018e03082e300ba028c1b584e709921934331881b103a1cc41e887bb01ea09fc1958027120613dcaea81af1bca37ac7178e371b8a0ed402b806283070184171805d03060dac40d87d683070174380805d06d6018417186b909ce060c2c6821d10362daa0c1c6b904561aec0588521088640a400685f10b121b82031c3e5040a1712030ce9b04ce09cc13a837703b2139c02e806303b61874024806103060ae416789ff038603446f841c380ba13240dc8d9d1b3235c46c783b90f6e18dc1f2841b1afa22c443c92f08307060c79482bb01a2386a0c1c1b91b2a0aec0688d7680c30904030805d0386060c0dc8db484833eac0dc8dae8307017426481c30372060c6cd830b1b21070e7858f2d1b523ecc15b8e1f0c6e070c734418383720ee46d88d910f6e0f94359824880c7060c139806303820ddc0ec805d048215ec273805d2ba6034421e8701086610a46e981e7151509061398063038209d41bb881d0481060e13980630382099c13a837709ce0fe40c183cf09ce50c4826824180ba574c06884f91c3e0c5457c418380c6060c02e86e504ce139c1fc81d90d561d9c2be93032785060e139806303820ddc0c141c3823a070a0c1c05d01a2574c21987011c3e2b041dc8e4e80c7099c13984e70092018c1fc9431079a057c918818280c70764273805d00c610f41e687de813b19bc3c340639036139c02e836b04ce012430e827304ea0ddc113806325e6032c07f86370e62139c02e881d015e574c3808af9062a0902031c4e703b201741b595ab06ee0c6c8cb809d00c60824380842917190c6e27381d900ba0ddc0688df485a30f34a32422f903600720ecc37700ba0dac13994b9269a099c142822f09ce0d3c0ec83f9286248c42e684f90ca6361cae982d11c5e374c44481e71036223c5428a0315020c6c54b465380920f3486c45cda20e1c220ecc05d06d60a14117834f101a0764387881b0fae) (ReplayFast.packedGroup 6 0x205c3cf87cf2a2e03cc04692410c8e10b4316862f29721114355863b0e1e05543b78023102e1b2c13586db019a1ca425b85b114de27b45a7880b15720afc2028f9c819b545c32380f3011a01140668941248210b4316862f2972111440b917f02aa06b449581c314320c744f9880a838715fc02f82a7042629aa0d6c4bd13820d22046c18b2a2e18b431d86470c1e205c298917f01e6038c175818901564bb4046833b04c643ac132827a8317205c30786e882ab205c3cf860f00ba05549ad84a682ab205c02e91030046183c00a87c101e6034409440f383920f1c23f860f102e1ba40e492410f3e03ccadc92db125616049f495170cba18b431d8ab107e61e340aa83d30f9e1efc1358277025208ec09e824703b60bdc55a41558312098a079c60f102e1ba40e4815501e60baca8b862d22fe0cec31d40f3902e055492080230d5603cc0d6833b031506b692086ab102e055430786e90392008c09481ad0efa1ea40c541ad808a055430d881724821e7c30795090ebe19dc06381ad13c2488c1a281ce835b0c1c2d781e30c761c3c0aa92410c361dbc0d689f1134506b65838b4f03c2083c0d681c282ab07ac40b815483d7440430788170dd2072492080230f3e07ac23a9189097a18bca918ab107e61f3c3d3842505d610b405441eb92d62a544f48b0683c34edc4d041c9902e183c3748817039256820ecc5a1187d072640b879f0c1e05242d695170c5a18ec4028ab107e61f3c212827505c506b655688ff11e648a44dc418bac1218ea0c4c6f30dce0baa011c22b044e205c30780230dd20baa011c22b044e205c30781890cba1ba401141898c1e205c11582270026008437483a482e7266c02f89d682db181432393070ece433c1f0416b89da009c274415980b600a2065c1a121b60e242098269138101b602f8a2480cf002c3f389ac8017019c0058a1280cf017440680670a5e034451380c30e021ddc52b8e2e80cf14fc513400b901a4c943f38ab7144e0174406885d1d2a13b429780d1018611940788a610e0238bc52b845b03ce07849f2849714b2374c51b8a4d0f024af40cb88610e3238ec53b8e4d071a160c32a40018b720004025816b00033a6c00040078b7216fc1bf8184800316e42df800b00ce002c2dc800720fa05641e786390002032c02e806d190e32cc69081eb20e501b628087f2800316e4003907d001605641e7863900da089c02282e10572000413380ab04e6168c09d94b882b301b400585b9000e41f431985bd0b7e17ac2f6828d0732056402282e1016606b436a86390cda0ae42e8800082b316e4003907d02b210b40054159819618e402e824106e101b600585b9000e41f4036842d05dd02ce3af82e080db16e42df806780920f340c5400b8016345c69385b9000e41f46a8806d0bd617b469e80b30002099c1ff8ce307c6019c0b688c880cf099c67181891a4e0f8c16a82250b72001c83e8d5109ea18740b986950ec2019c21090a31142209c43d892702b21b7c2fb8c9e831316f435a86b31ace3584350842482b3338c02b825680cf1d841f186710e0a359c64f86b5062e015c12c806710ee1b7c44e829f21460c842118d48816734f468b8d270b72001c83e8d510c6a18cc1428159084e111402e84d705e1002e133806d001617ac2f683ff0b72001c83e806d031207240ec83e3016616e4003907d190e1404610400b8b72001c83e86350c660b5400084450015076664182cf1a39072668682cf1901062666d82cf18f501b60c482e1008a089c31a86330b7e17a42f6844504ce02ac01482730dfe01b20c4c2e10312187438085eb0bc209d43e681c90002345c15e8d3d084e30ea0c4c1c9000209d42dc800720fa09cca0481d91aa2349c65c8d171ac231d429481b70312109c56a41d985c20ae40c441c985c20114113826701561c1413985a2831309d42dc800720fa17ac2f68d1d1a6a343469d827304ce5024637885107fe336c29483e3159105660ac8d3d057632120b9cc8d059e35a207ad4db2b0e29aa020c03700821982003c39b000d02ee6468c81191202ec63d400b801617ac2f683ff01ea06242b18c8102e631ea0c4cd1119be05ce21384ca81eb320c2b18d2081770f8c3db8c268017002c69a40b3859e0982020cc8b058a31fa01bc03705f2340a01bc2c3059e341a003c007009216e42df85ed2b360612003c0bb0c6a18cc2f485eb0bda178407a83cf000e00dc2a59043047e01040b9909b04ea000422282af1a0233fc13586db0a5e4a9c21383ff15ae02cc5694173808208fc003817318fe07641678001269a341a0b9c0370bc217a4102415985720adc6454041847e17b401b90430bc217a42a385af102100de05d823b017603d41e78007006e09cc67f8d030d56089c31a85e90bd617b413b826919aa0ffcae486f71a121b240c480a900020764213830f25a60d2c5e84037800e08fc1398d031a0e0abc167909b18fd002e2b18c84800f02ec07a83cf069e0104003800102e6002c129823a8017089c969822305ce0aac13b8269195e34d469d8d0d1936336c01b84f502b2029400582e482e702ec0038001069e076411d4007808202ec003834f01ea1aac2f485eb213619840b98c8b03120b7413b82690dee1b220b9c1730175010605d8007069e010484d8661269a322c0b9c2c50475010605d85ed2086)))) (q (q (q (ReplayFast.packedGroup 6 0x2444dc816d08a230c40c88a6b0b3e3ad40c3894113aa45f44db81091ce106465a78bff02da11446188015137604c43868c4b230223fc4798091137205bc79d87890b2e097c75a87f3030e27848be898a82db00544dd81310e1a312c04889b91e761e242cb8fce826300544dd81e3169e04c404885ad0b52312c5358c4303a6191c30281cf017e1b3c0ca8e2c826300544dd81e317fe26e40988c4b0f123cec0d2801513762d3c0b7816d136e269400a89bb0f4216bc7f48c4282db18448c088ff11e6164c8be8c3108a20f2c6a08c1d1f0a47ec28a870f219904c64dc801513762ffc0b986470c0a073c098816d186206448c4819d101a4e3c1b9852d183a2f8c1be871b035a29ac0ee90ff0ff644bc7c741ad97fe00544dd816d186230741be8131039e181432381e3169e044c41687f322d6065489780bf1c25064600a89bb032204c20b6c1ad0263073c3d78b4f15c604c40e1816d23fe1582098cbff169e2b8c60e93090262072461841cf8f5e2ffc5a78451186206b457181c326120726388856083872d3c8838560835b45f40c8c9b705262692048c7af17fe2d3c2e0864302de46043ba87891212217c0d68091032230c4406845103a20f2c0ea8fcf03da30740e1812f0a3906b65ff8775169e05bc2e087af0f122d3c40f85091d7606b40c395f314d506964e78ae283231ebc2e0878917fe1dd45a7816f03c60244618845107963aac6a08c1d030e3a54a4c8611042902465ff8b4f002a26ec0e78c4b012230744e784b515c620348be95f30705024600a89bb17fe073c625878903c605cc87584ad0f5647a41c9880d0e3e072404892190fe6183428d81910b7e06942fa41d58b52486462141c997fe2d3c23691070391073e32385b9169e1c342d684fb070507260e4805f002a31344db896b070657cc40687a08393057402641c380be2b8c2b0805f27d224820d6c05f17fe01342288c311896313425a8c1d220e24ca0d5c02500524d8c3d181aa833f02ac2ee40218a521acc01086d0833702c405382a8831f21f4426938a8317185c049415d80be20340ae8a6b25b6017c284860f101a05745358c43031616b432e418b80be570c6258643138a14042d089b920de145c38b88f711d6235c3a3882882bb017c0ae82130f950576284805f2b86312c0ae860f101a05cc0ea817f837e3a520aec05f17fe0574621850903aa067451d415d82de14242d3805f017e15a43a38933221606748ce40fd844e08ac17540db9372166c3f940cf8f4618fa05cc19d03fa0cb48dd40b783ae03f40fe408d872a313a030cfb9059e3892010c529125a20dc060876880371a3c346868b1fed004e297942d052a006c00b80130bde450402e8015033e201c2e986bb0fb219c42c887eb0562036a00dd42d052a004c2f2805d002e03443d587a50bde450400a932509e605ac32c865d20f60184315827504e6152c3c785b10b224a34382923b030a0082009c013002f0ddc23f4013a8320174009866d002e14bc3d984f30942129429780130cda005ca14914100ba005426d801b0d421aac299824304e615dc95284cd03b60ecc559828715ad0086046805c8037000425286730cda19ac8a086110b763a5431688030e5e1c4c0f880b9048609140cd8873052d005ea14805d016e4f5c14f40138036008400982270456005c02e852f019e0b8a00bc01702ba0bb2087c46108f635d200dc01b09e503ce99c927e8047008c80987b7200d008e3dc87b52009006e07985e10bc6179c30686110c0a006ca0c852f0562008c05b82e300ba005425284a1021e196c06887710c564cec0a293df03b62ac455f878b0569043e0a485b10fa618543928265051e09fa011c0b705c650a48a080151006506c31687db0cb61e140a4828326864a9200dc0b70046006a05bd42900ba19c440484a50f91008e02e837701a1006e079801b04ea099c1f7401b802a03cc306810f02fe09cca1483770a5e450402e816b158602dc2528023003505fe02e82730a5e005430e8377011903cea14914100ba196432e862d10061c4c3778377016f0174338852f05c609cc0b584a51586450400a8275011a187429980232baa02dc06d8dc31b921d1c6e2408d8382076c21995d30db22be2011c2e3002a14cc89c95ab0382076c57c40158c1e1e7c40b802301e602340bf805d220600543e081831542129c3d9417f902e56843cf88170c1e008c079808d031e18ec0e18aa1016e1dec3e786db0f8e490438f8725015a062c0448183035a160c1b8817f030e25042b291b9202e07243fc83831442287c2028f9a839307240f083a91b16377477481cf1dc107867088da31f023e240e7c12709ba1fb20e4c3a1076a362476e8ddb1daa395c08a84d90fd905fe0bf8e8e8387205c079879f0c1e197492f85b0831f1e7c3ed87dd031e1f3a0d6c2790f9d023607992410046205c3cf860f0316545c316917f0c7602343be877f016e06b43e787bf0252034411d41ad81c60bac055915b202e0f520aaca6b019b017c513408d8c1e1e7c40b808d0392545c323818b0c5a18ec298917f0c52055407980cd02520cec82781c3035a017c0968a6a839309dc3e741ad8316545c316863b0c8e205c066812922fe0cec079808d02aa49042bf81ad2b7e0ebc5a741c38676161c0588688835b202c094842d0e66250450c40cd8c1e) (ReplayFast.packedGroup 6 0x5ac77f803f064236ec4a082a0807f0fa48f78e7a801f0174068852f001d0046006852f0c1e001c992804f00ba1e1c05d827d010d003e003805d01c6120c171809f165a084c1048ac116fa4f940ce80b90ea100360068013003a01746068b2d18222964407804d08a62fec0b58499153d003602e800d08b6003c1588b5c801f0174006845b089e001c992804f002600943c3824b0daa003c008803f01b2012c05d8b45052e05ac1b5849500fa269c15b810e80fb05e45448a851526186454b400d800e4c940278013003a017401280d901de03cc3c386e5049609d41398267001a003c008836b009602ec14b816b177e284c45387f9020e19a4ad6810b2292127c944845d0aee01f2079c007264a1e2429780ef01b20174171836b075a184c0b540ef81de017402786d5000e0eb41f48043150503be00393250f11036600384f2817702ec027805d0496003ca848dbb0f121d8c35f860f030613aa05dc013009e0174125800f0daa1b94025801d017609d41b586630eda402477280d88177017427587f10a09013e003805d009e0fac05d804910e613cc0ad82731776061a05dc0130176013c35586a70d42017437283eb0cd6007402580d101dd036602e80d1009603cc3ba80d881e701740688621181a030c2a840ef81de3034061858481df141406c87750a66028c80440d9abaa54745ae40bb809e1aac448404f8a5e001c027409f80ce296a027c09f009e19b4009801d00ba034407182e30bee1b5c05ac013003a2adc54d86c1042615943d6409f8026007402e80d10905013e335805d009e120c195809d85c6038c009805d01461cf43a3821c809f004c27840418b5e143a01bc8d10a6a0b3c15c8df6804f313c2458b9480330a8c33880e2800f08bc02e809d01b2001c055875a800f009c274809d006e0cec251800701b2017413b852f161203bc29c8019000e09dc2978027103a04b44bb4019804e017400380d904ee14bc274809d006e0cec24b85d3094a128c01f86870c3a010440e8407041a194431e80b503be1afc00c8161013e493c3cc4037800e0364134803f00ba09dc01384e9013a14bc01b86870c3a02ec24d804f0eca01043eb802709d2027421d843900ba1ae41de404f813a009c274805d000e036413b8269006e00fc343861d017610e424c83cf0d7214bc07e804f0162016ca3a8111005205040b285f10b11013e013805d000e036413b852f009e0784077c0ef058e0b143a58e2c809f009c274805d000e036413b8269006e00fc343861d0176125404e83cf0a5e0774584804f01e6380c6ff8de91b960f8c0f38b1881e703cc1678f051e8e3a2c1f18bc081e73d747838f4903d20f8c58c40bb80ba027429780270e0e199c35d804f017603bc7ae8e0b03d22c7a077c0ef0586074a077ce4d0e82391205dc05d01760b1c16283dd1c5902ee02e8027009e14e405d82cf0e6a3d7a05dc0271c06372c0f38b1e809f013c4ee8385059e2732027c9df139500de02e809d000e03641348277004e13a42978037053a199c35d80ef016a02ecac4820d00ba004c3698651098e013c40c81a1291502ee04e805d053e19f414e802709d202ec40e80130da6131c02780f28177027402e829d016a1af433380270a5e1ae43a885ed077a083201bc02709d2126c04e84370a5e001c06c81dd04d2017413b80bb0fae009c02e881d045e194440c803703ed02ee01384e9092a027421b805d0a5e001c06c81dd161209a413b820d103a194440c8037017504b63db83c30e6a3df206cc027013a14bc07180070156017411787e0813f172ca214007804e13bc117802709d202740f581ed013e52e4003409f8de64292003c027000e04b402e852f013e284c0f18aa301fa070402481eb0d421e1c0ba840f115a0dfc04e81ed0d7213a42c8907b0c222064328854701b1027e58481b903b60812003c05d013a07b435c81eb0d42009c274852f0162193404f8499251a148412580070ca220620f6c02709d2027419c81ed025a017424b81f114ae289a0edc1b9042a076c1618d78842b0b141678d7283e3009c274805d03da027419c812d0a5e2c2424b849d0676078c0f88a13037208161798d7683e32c240d781c12b561c047ae8fd91c5e36b47358f0f1f1a0c9c36391c883db52e404e41eb83c6009c14041e384d6078a003c0070081078e01381e1013a13a419986c50a5e01741068651103200dc27c8c8a83c302740eec22f2971076e6d081b91ea1013e117804e83ab3e847538f8d1e1e36b4332802d00aa578a0e9c18d1eb90276013852f0a3e04a2032c06528cd013e027802700ba13a424a81d3079a027416841d38096013c83d881d201a14bc013805d09b61412027c02700ba074c02782e901c61bb4342404f804e075427482df009d075601381d509d1075e3a487571eb9075601382eb015601740e98767086e035404f915b0e0e0d3439c839c83a714bc01382eb0a06009c17580e300ba19fc151867d27460e5a0bbc1770c16020a0e7c1b914250086347802083931f5461841c38fee1e420d6c0550a5200c403a835311e220ba0d2c0310a52065602a88752bb5004e40d801282fb1b3c2ff905682ef05f40bb4191808a1a84125416d805601ca098c05f06ae2c7a084cfbd0cae196c1a4860f101a093a048cbff169e00544dd81310e1a312c3c48f3b02de)) (q (ReplayFast.packedGroup 6 0x249200dc2751fa214ac17080b30dca3f6c00d8fc504ce153c0188fa10c023c3c41c86b32bb9007603c8e6b003205146d6805302923f2c777802f1f421804418886b0aaa3f6c020839f08b20eec00e87671d4e11d480d404180323e840a28dad1dde00bc0a48fcb00f239ac0298601106221ac41788792ade08dc7e8865f04de3c3c9c090151fb2176c79a401d803205146d68fa10372002c0868fa11dde11641dd90bd1d4d0066022801d04f6010400c8fd91eba051c03fc7451f95010602280411e1d011603c8e6b00fe36b402980451eba00647ec830901fa044c3a2874303a63f2c7ee826b1dde0bac0718fa1005e02ac38a80071f8a0dd40dc8699155e01cc911883102ee21ac11b839f074e116203fc01900fb09c40e940418082038a022c01d1dde00640e980e31fb23d743a28fcb0e2a3f1434c81471b5a01e47358053022609ec777802f04b63e840dc8073106221ac11b8eff08b20eecaab8ea6803b0074787804180f239ac02b8f5d00323f649c0887d106e1d140e98fcb022609dc7d08dad00821c547e2803126fd010603c814c803b006413581d280330064787801d04d63f4400e80191e1e3d7403e8129017a007400c8f0f00fa01e47358f35014a3d7417d81131b5a014c02083411f7e134c0f980e51096219c2a08fa080833d7400e80191e1e01f479a8dad00f2054c03f8129008a0fcc04480411f8902267ae801d00323c3c03e8f351b5a01e40a9807f0e6239ac02980a505f6044c018852900ea20bc42280e503e63efc1ba87fb09e62f8a03fc0791cd6014c05282fb022615bc2d580e720fe21247e2883300620d9a03ec33720a21d941349480803b006478786c31eba03f403c8e6b05d6038c0c4833701560f442ea80c9054a017405c801d00fa55242568fbe803b006478782eb20a201e41b740199eba01e4735801d003201fc77782eb0112143401780391b5a4d3c7e2408989c6134c7ee90911f7d01fe00c80791cd63d74180811300fe053416d8f35124622541ba836280ff09dc00e4019803a1adc7ae80fd00f239ac05d8dad04ee0bac0718189003202ac33c8147007646cc19d80d31f7e001c26981f3012a01fc54e80ed1f420224a20870d08f902ee00e80791cd6015c089806f02a6053438a8fc5006202ec02c80728177007403c806f02a6053438a8fc50d6e39ac7ae830100ae044c4178845118a02ec1758189003219e4210833b1f7e134c0f9849101d21f9c2b7872a817701e473580571eba0c04417887904a20f7c41a88b31062236c037824d03220e7c7d0837503720f8c05d841f1f1a3a9c3d7857b20ba0cfc7ed40bb873e1a8403c8e6b0602015c30e83cd1fb63e341f1825110ee21ec43e889d116620dcab8841b000a1ebc9a392fc803b3f4400e81290176051c1268280817714ec7ae401d9eba3f4400e8dad017602f60a3853a81773d7403c8e6b05ca21f4426830100ae044c71780a1080603942b781f31f7e0cec39887fb0eaa3f7200ec06f0de63d7403c8e6b05ca21dc435814d015600742698fbf06760a843b287c51ddd007605580791cd60b9443c88950602044c1b181ad003a3f1203cc113017a3d7403c8141027a36b409480bb02221664703864d0b0641443578fbf1e1e134c02a82ff1209044603c81411b5a04f4717802b017a038c7ae81131fb2074c1358f0f00b203e602a83030d9902ee03c80bd027a04a47ae8fdd01761d0c7ec40bb9fba22ec3aa8fd080f302f47ae80790e1a41ec17580e3008e04e405d860d2966144c335869f245a063205dc70d038d01e67e580bd03ae3f1406980070176017c07c860d022200542af8597025a38bc03c8139131904b605e80d31f963d743a28fd9000e075c05d80f920aa04443fd862f0c1a017c7e2855f0b2e38bc09c949f0a8e28fc5c8411182223f4207ccfcb017a034c00385a10fe502ee05e80d31f963d743a28fd903ae3f4405d870d1f8a001c1ba89a903b102ee35b8007017a3d7482a80bb01f2044636d881e81f3001c40680150ff63efc2698951169902ee00380f901ee02ec8d8922d1f22569c2378fbe81a73f2c7ae87591fb902f60698eef017a04fc6d6813b1c5e00ac0a18fcb020219343828fd91d9609bc7878fa100aa1ad4300882f10f243249c28fbf07c610dc7c640d3817a050c2e782751d9502f609d8e2f02863f2c05e855f1f8902f609d82e302861c3483d401d808e034a005c00700ba3f74009801d017a002c51480d1068d02f6009801d00ba034402e835f1eba38bc05e8127021f09cc6d640bd9c5e02f40938dac817b017471780bd06be3d740098fdd04f22a6c7e8860f0126027203cc20700be01e44068ae3264a197496d95f30792164c2fd864082173cec3c48fdb1c660b347794107830a49fa027c76b057e013a044c69d07b2022422040f3886e2dfc14f40ef8e022cdc7a182b705723942011cdb71ff2401c7288f170046008205dc7310e5a1bc489940b983764f7204fc03b014e0562043c7a320ed01f618281f309a62db2033c15d13b1013e5198b4e80973f341658ef8807f011c33d401180ce29fa007ca6b00be12c2006c05d002600740278007264a003430791b50a5e0344317801101c6120c171800f007e05ac04383210f76184c39b8ed8807f004c00e800d236a18bc008800f00ba034429782e301c6001c992804f00ba) (ReplayFast.packedGroup 6 0x3c3c2548dad026603e2004c02b001e00bc004400f8d6a1ac40124009806638bc00d8eef001e3f441378f0f1f42002443b886b26ea08d477f83bb1f8a22fc75340099f42006401982e3016238bc01580091b5a3bbc002938521920f7c1f18fbf1f1a24f40af812703720704509400f806a00246d6805d006638bc0158005024e003c535801500d900d60048dad1dde1f144388837003200cc17180b10036001401f8f0f2b961e743678034807f38bc09386cf0ed100ce01580091b5a006c00c8eef000a00bc02082d710d23cd42918f0f04de1a6c0328fd1006600d67d0805d1b5a16a435481b915ba017c5474033800a14a498f8fc4805f002c016c00506f100ae77780091b5a00bc00d8019000a0bd419483231e1e0b8c9c480a710ee21ac0208045003b011c31b400980660064387800b000a21047ee800906f20c8c17180a70fc10026777869100323e8400e800b00b6006c002823310d221bc43c889b10aa00ac1368f0f0a46432479a8fbf01620b5c49881f91c5e00b401a80091d4d00b6058805b1a7a00f41d1815702be3e341f1838108421944240400982ce06d40f281711016055c00483d525860f7c49e402b86520c8c78785231e6900960158fd0803700947e8801b1b5a3f2c3a282791eb9009639f8fca803b016c777839f08b20eec0128ea7007a057c1d1809f05c5006e7e58eef005e01fc7ae801b1f9209bc7878fa10c0e1a6434b8fc51fb60074118839f08b20eec8228ea6803b0154777802f122621c200dc07f1eba3f2c00c870f000a3f2400d80b106461ae4290801d1c5e04ac7d0806f000a1aa40e7401d9f9601fc7ae8fc900360064191800504de3c3c02a8eef005e4c7c7e286990a4e3e840dc8077105e20c443c886b219208dc7df839f0c26116200dceef04de3c3c0178f3500b20c3c9c4887d106e015403b85a700e5006600e8f5d00fe39ac00e8f5d005a36b408f8eef005e014c00c82eb0156001400d81af00e620c44358041007e01167e28fa10d3208dc1dd87831d4d006e735801d1eba00b46d6811f000a006a020c7c5046a3f4438a8fc4805b006401d801d05d602ac7ae8e6b1dde00140168f0f00ae189c43b886b008208d429b8fc4808300740028198805b0074387807c803b0064735801d1b5a00b416b8f3521a62214412938104da3c3a019c2791fa100b600c800501a1007600c8e6b1dde001406882d71e6a029418890d3110a221c834884d0f8a3f4411a8fc50e2a3f2c2b881208037073c7d040199cd638bc07182e30032006c00e8dad00160454002802d04de3c3c18b88b8805b014c08a80a105ea0c8418f8fbf00823c3a00ec0e304f2006e00d8fc51fa23bbc3488e2f006a0b8c0718005003a36b408a80530a52377c21a93a9105e0e7c43c800d27023c3c18f8378803b038c136801b1f8a13d47778fd10d2238bc01a80a105c6038c10f870f000a3c3c02b9381078221dc1cf886b104647140ab800d1f423bfc1dd84591d4e4d8c838803d296e00741bc82990356207a00ecfd110823f7200dceef1fa21a4471780350142038c0028fa1003636b408a805312f600b4753803300ea149400e84311fb500ce7778e2f006a087c4178831104221ac0ab956f073e251c77f402d806a0eec0db83872add00767d08555058221c200dcfa11dde14f41368f0f07820eec77f84311d4d00667358fcb1c5e046c050873f1fa23f2c735802d0055001603c8005003236b400e8fd11c5e006c777803505c639ac08980331e1e3e840dc91c9106220d443588672ade116406a8fbf03e6134410d40338032007400d824d04fd007e029831303e6579c82f4019800a006c17180791cd638bc05080190226052c7e5836d04da0ddc080809501163c3c35c8fa1005a3f6426086710fae007c3f280330b162ac40228fbf0ff610dc7ee895f2b421384083810a808b0c4c0f984d116d900ce7d08f0f0bc617c42f796191fba1fec7df840103e60f942688b80805709bc787401d808a36b4019802b0d3a3f6c00d8eef003a21ac2aa8fa0803b01e473580051c5e01146d688310039011600c803302963f2c015869f1f8a00142af8e2e8083063c9c4402b800a006c171801904de3c3c08082791b5a3e840158fd90f761adc260904f21de005436e402b80f239ac00288cb1c5d007602c91c880370064015801b0082001471786ad1f8a157c2d68fca80373f6400d8dad000a38bc03c8e6b02260114787801d062e1ab43508fc508923f42022c2670031010600c803307e600ae00e82671e1d007600c8101000a38bc00d8dad005601e47358053003a3a9c02480190226187412582751fb60e7c1e68fa10a9e3f447c680210d661a341f187611f8a095c0ca88770a4a24743bc907c80670db400c402d80ae0c5c945401d8032099c00c836d00f239ac00c801d1f96052c6d680051c5e07940d991c9106220f4062882f10f2059c7878057044200cc050811304ea488c7d081d51fa22a144bf91bf0b8a0c3441083df1f7e3cd40ab80f2803b001403c8593029e006e1398018800b00640a28dad02923f2c03c8e6b00a6007400d82751fa20b840208005005a3a9c30e83cd1f423f6c7c6826700b21edc20e8f0e8083044c03c8e6b003205146d6805302923f2c00e82751fa214ac03a882f10f2099c7d08f0f032a1acc2e283e3202a3efc7c68f35086e))) (q (q (ReplayFast.packedGroup 6 0xae26f91cd0e6a227a014d0b9155a0efcac24025800207bc1038108804746c482a800680434b6c006401f800e12ec07b85af27e1002e00089ba800f00040078b4f0002003c0068007001629ac406809102e6084c57180138c2205fa005c001101a005462693e90b024c944dc8be307921c6c1ae40078002003c0038ae30c220fdc000800f000e2b8c0108c1d033a184400a8c4d012205cc009800d14d6169c00583c9003e26e422f925717c6060416980bf1dce43443b781bf0e16405c71c401f800205cc4168a0917c5002e000800f0aba0242003c001001e06bc0058c1d12420004007800d27d246544dc80070c4a270a005c001001a003c2d08645002a3134a51894b129a23cc476821314d64fa44dc86252452154c625871b0ad6002c5f14007835212e4003400f801e2054000801f001e017c0068b3b035212e40108a950432289c9f4859d2076080c4dc81310e1e035c2ba4021897206a43088853000f001c81d401f80be007c5ad800f0f2a10340069153129a254c81f88e90042289c10c83fd15290086000800d0f2a4fa44dc80db0a2e53740be401f8002017c4cd800f081a004c233800d08421814323870d0b261f0c467801f009e13941b08131071e289a00fc0010026119c007840d00be003430286470e1a164c3e188cf27e624e4367800b02622c7c48589b927d2289c10c81691529002e99286470c0a005425d800b06d201a2003c203000e07fa009c021003e017c8be80130bb1008600f805f1689007e000801f14d6004c618401f802e12cc87a801b803600760008ae28037084c00cc001169d005e0008c30802712cc06f95a727d246cc3f292f70ace03ac064922d156219d43f183f0802304a417486a70e05003e02f801516b9003648c80011885000e2ad87010005002e000870d103e117c2d840078c6a070a002d39d0003005c003852f0002201c297800100ba0344071800502d6121c0058499033a1d42005c00100ba034429780e3000a05ac2438611090608ac009800d0d82535c0419599031603c40798029098e0f5c14d80ac800b0004297805d01a2120c0718013001a00140b59325107e183c049809d01460cac13c86db03ea002c3808011086e0f547988931001d004602e80d10026000435d800f8fd6030c008811d1af1002e02e84990ea20a7c35d85f10aad0016000805d01a2038c243816a8003136c06c8007264a41ec009826704e609d4007805d0a5e000400c800500163f5c39a8fde8033006400e873d0e8e1ee47da40198036007c72290031b6207a403140018a5e03640098275001e001c02e80010fae0062000c0d902d6004c0039325001e14bc83d827300020174ad68023004219c487684990f4e1b04002828a804305ac06c8007044e003c000800d002656b401186590c5e14bc121827500ba03bc05a8ee503061e9c06783cf0be602a401040238a5e001c02e860f0c9e206405a80ee804307f4263401f8e6e0b3c723401d8e8e1cf46d98ff51c9a008478a401b9082210a00cc0ef006e1d343a982c8801f0dac06c400580ba09d4133852f00c200141ed82cf1b6e3fe48038f17004600c429480550c3a01dc75c80c1105e19940d28f9707be15ea002c05d000a0b3c0dc8d7a800b36dc01181b70c3a3ae2001c003000a002c0aa4009800e207a001c0091eba003c001801926be39aa00cc00902463d72001c01b00123d740018fd91c5e04a408c86e31cd5003e0998dac8013002c004800f1b59002600481271c5d003e0078e6b0012000c7ec80190dc609cc1714019801238bc0978fca801f002408b8e2e8013000c7ec85db1e6a00247878221069e001400780191cd6049408e830d1b5a09e401d827306f23f447d08eef065e1acc3488fbf202a07cc26883e510ee21ec463848f09261084144842908561f9c1168409133e01ac48b8797003a20343ae91830fd100767ee80870a11006600780031fb214447e581350e7636b2007c0091e1e003c6d68019003716947e5401985c2000c7ec85db1e6a001400c8e6b1dde248c4418fa110d23bfc1dd82351d4e3f1429e84308033016c198858325f1003e0018fd9000a04d408e8fcb1cd60cc42c18fac8013000c7ec826d1b5a0024133800f023a39aa007c6c306861664171400984da22f46d6400380063f2c8ab80031f96002413a901e8007003c6d680031eba04cc00c800506ea29aa00cc00301b1003e00480030e1e09dc0e940038012043c0058009001e099c787805504ea3e847e881b900320bd41918321271239ac7df887d023a007c41b800300e5006601682d4801f3cd40078dad0012001413a82671f42187c78781b900aa0c3c12a887d106e006408e81271cd638bc053906c8033002c002816d117238bc3778364801f09cc004c00901c60bac7ae80fd0032001400e800f1e1e019400d809f045236b402184a902661f44509401b80ca4bcc06a94a92385003e007801b004a36b200dc00901c63d7400d8eef00a24304020402580120064071819b000a4bb200ec00f0012038c175801b00323bbc387833506723c3c7df801d10ee21ac11a8fc50e2a074a00ecf5d0d6a0a447d0400f8032002407182eb1eba3bbc002801d1f8a00e400783351e1e1cec6d6813301f206cc0cf8ea6801f3bbc002801901c600747e2803905d63d7435d87d328ce441c2fe86370f7a) (ReplayFast.packedGroup 6 0x17c2e0800f00da00540028701088e00ba00ac00300be00b40b7802a801f17e400186430b36001c00c80090c1e002c030805f0722037412e86cb0af223e447f896520f247cc0208017209a1dbc60c85c9003a059c0b780cb0059002e00380668013000c02f80070012003c036800b05ea006402c8015020a159400d40158006017c007807c8017003c036800300be0194001805f006a003c03680070012000c02f807300c2002c3c9805310a61194159803f00b1003e00380090006017c039800b00c2003c01a8719002a015c9f492db264a0164398800d114a3fccafa401580be1e8403b400f800e000c02f8073001e01649f48050800f000c02f8015004e01b400f800700764c94001805f003e00342d0800700ae005400585ff004e01b44528207003a1e84af9805900b61cdc1ae401f804e01b42d7860d002a002c001805f00664fa496d801f0046469486b8059101a00d4020801d114a19242cb871b0f2a064c30185b3013200a401b84ff0a2a171c970903f0d96253428c40338006017c013806d002a00cc01dc80d00a100ce01392db00d9009e001805f00ca00ec76880068033000c02f80350032000c0398061001e01b402f80410b3e009c00b807503a244144b288f9006500ee001805f003500ce38b8645219a175c0e540278006017c007806d0412015c257801a8033000c02f8035001e01b400c80218066000a00cc00300be00d4007806d00d60e2c00d400f800601cc02f800f0082167402b80770006017c2ce847100a1003e030800300e6017c007801d0c2200640ce80f712b6264c23285af26ae003200cc00300be1844030879b00e6015c01395692806479c00680d70a2a16bc04b8049029d003e0308003001e46cc1038056801f01cc02f801700ea074488281b112c2003486b8a2b1149000e035801900062a54107821900ae01b49f48059001e2c7c2ce801f236603dc59d8061168a013c4e8840b102652c40d88369001a16bc0a9803b02a1003e00c8003152a0864036820f00ae4fa402c82f5001e018440981310042002c30783fb007a2cec88381a9010d00f638e84770f3641e44b2893b26ae500c00680d70b5e52b407040218f5e08040048020801f0bd400c8003152a0864036820f00ae4fa402c800f0046005430690d70b5e2cec005881502621c6c1fd8b5b03261e5430180990b6600dc28a84570a9a3ffc4a940378c9201ec2ef40298a92151c365851512a9000e00c807f00da084402b819d000600dc01e8b45008e00a4030800f002a10bc4bc8069167500a60018b1f003200f45a2846900fe01b44e888130106006401b8063007a2d1403f806d00062c7c1aa83ab0016204c23480470422015c22691f3167625844b487a308c646e488e903f11aa06f45ad851b0052003201ec003163e006403f806d0422015c0ce806b22fa441c87a808100c22cec23280591026495c01f907912c240fc51d9125001a059c0bb90b916b500de0018b1f003201fc036821100ae01ac01b917d21ea560c03084650102016401e803e8103006403f806d0422015c8838b3b22fa01844098003010a2c7a01bc003163e006403f806d0422015c308806b168a11a401b842f07ea43ec918806102f6274440980810f46040c041c1fb00b1020600c80611026000c58f807f00da084402b806b001215940fd80ff00b100de001801900fe01b41088057033a01ac04080372b36003a01bc003003201fc036821100ae00dc00488528103005401b80ae80d30f7c031837d22d644bc7bf4003803201fc036821100ae12bc5a2819d016e1844035820b038a2cec031804706fa020404d916b02c6000c6d28365202e01a2040c01900fe01b41088057095e01ac30881c5008e018c1058b3b168a003400380611026441420b8965039a188c47c958901ae04148ec805880ff006403f80570102018440995290016020c58f8475012a5744911836d167617cc11c882b00b255a40064083803201fc02b808100c211e417a84750062133c08080030e02156c26b8faa810301fc02b8019002a46ac005407f8c2200640ce93e900b2020c0408061010e2c7c2ce80f71676264c3d8807e8103020400c408780322d1423493e900b201844e888130dd6003423585af01ae264a041d3e900b200648be910721ea560c0308b3b08ca035c40983ec81034694007403d833a566421f9125007a03fa01fc00b0012225c2b6800c800b001449f803e8067017c104803280ff16bc00640698266049c70140498e1a527201dc0c7028e00ec0d181bb034e07f4040862f000e0112009c06d00be019402f8053002601a47de86110842011c02481be80d301b402f8069017e18bc328864700aa006c0c0958903ce38e4a548eb080271084023804900be01b4009801a80fb0194036c0cd00d901e602b8077840e0072000c0010119009e000802680eb00040e440678002019a039c00102b901be00080f480db0004535406b800205ca034c00109f90196000893280c7000440540618002271202ec0010829016e000864080b300044dc4057800226da02ac0011dcd014e000892080a300041d8404f800211ca024c0011519011e000804e808b000441d40418002307201fc001188d00e600084c2806f000425f403580022f8a019c001172900c600084c4805f00045718c4b0c4a311a016c00117fd)) (q (ReplayFast.packedGroup 4 0x1c3444c400580021b6c00440018006001402c800f27d2015c02f80770006017c0098017000a016400793e90012001ca4b800d08ca1a8c000400d800a016400785ad1f7a18ac006800300be525c45285f90b66004c00b93e900ae002c004800700c2192c00a80fb286a1bf42c5870f008214543cd81970ab1005602f8055001a168401a8719002a3f347f681e72c063aca00ad2490a163f8c23a80308027001402c800f27d2015c2d6800d0012001c030800300be108424285a1040e0074a4b80551f7a18ac009803500721c647f18fe72492142a009c0fb0b1617c4ae8400f8006017c007803500da001402c80090016001c030806500a6557c25780410c8a005c05f81d1002644144b0910910b626aa007c06d0016001c030800300be003c88b907923e6010400b910700c9003e036835905ea00342d3800500b200243078003109e008405f800f01ae0024307800300be01ac02981a32b0602bc354805d011e040a007c06d0006017c09b837b00a50016006800b0012001c030800300be00642cd82f5000a2294007806d00de0e4406e825d0d9615e447c884f12ca41e40208609009a0054038801d08c6019200ac0dd03d204da007c00700320184005800300be41bc1f388f9002e259483c804108ea441c03c4005800e006417a856f0006) (q (ReplayFast.packedGroup 3 0xf9c00b800100da0824042800c8003001c030800500b21c5c001805f0b2e006417a8731000216bc7e6800900160f9c00b81e703d201143868eb31c861fd402185951c1d00260078007000a016400c82f50e62000c03085970e2e00040048285002201b42d78fcd03d2390c9dd909b2002012c16b86db041900462cb92eb11262722007c00300be001c030800b000a016400c83e7002e1224246800d8082441c02b40058002002430785a9000a003c008800d20690046391851b01f60cf4198956b0021003e00280010b52000c02f858f2466015c3158024800b00042d48005246600363159214800b001c00085a9000a) (ReplayFast.packedGroup 0 0x2c00380610006017c00280590032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30414 : (runProg 6 (evenMask 217) (s30414,get4 s30414 0) p30414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h78 h84 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3255,Z7837,(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4732 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1411 u92 92),Z5616,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6972 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z174,Z3517,Z174,Z174⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4904 u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1586,Z6058,Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z7216,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨Z1154,(R Z5063 u78 78),Z1154,Z1154⟩,⟨(R u38 Z1742 38),(R Z6454 u92 92),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u56 (R u38 Z2750 38) 56),Z7485,(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z505,(R Z4052 u78 78),Z505,Z505⟩,⟨Z1275,Z5248,Z1275,Z1275⟩,⟨Z2029,(R Z6739 u94 94),Z2029,Z2029⟩,⟨Z2988,(R Z7690 u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1466,(R (R Z5678 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R Z6998 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3561,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z4930,Z1091,Z1091⟩,⟨Z1605,Z6158,Z1605,Z1605⟩,⟨(R u113 Z2552 113),(R Z7256 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3765,Z360,Z360⟩,⟨Z1176,(R Z5114 u78 78),Z1176,Z1176⟩,⟨(R u107 Z1828 107),(R Z6542 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2828,(R Z7578 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z548 107),Z4232,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1308,(R (R Z5310 u62 62) u126 126),Z1308,Z1308⟩,⟨(R u56 (R u38 Z2061 38) 56),Z6825,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R u107 Z3033 107),(R (R Z7737 u92 92) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),Z4812,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1515 u94 94),Z5758,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7023,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨(R u38 Z263 38),Z3602,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1108,(R (R Z4989 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1621,Z6298,Z1621,Z1621⟩,⟨(R u113 Z2613 113),(R Z7413 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨Z1192,(R Z5142 u78 78),Z1192,Z1192⟩,⟨Z1880,(R Z6594 u94 94),Z1880,Z1880⟩,⟨(R u56 Z2847 56),Z7628,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4492,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1324,(R (R Z5508 u62 62) u126 126),Z1324,Z1324⟩,⟨Z2155,Z6894,Z2155,Z2155⟩,⟨Z3077,(R Z7773 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z971 84),(R (R Z4847 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1544 u62 62),(R (R Z5852 u62 62) u126 126),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u49 Z2491 49),(R Z7098 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z318,Z3649,Z318,Z318⟩,⟨Z1133,Z5018,Z1133,Z1133⟩,⟨(R u16 Z1644 16),Z6382,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2688 49),(R Z7446 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1221 56),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z1959 38),Z6674,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u49 Z2902 49),(R Z7658 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z674 16),Z4612,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1361,Z5545,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z6940,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),(R Z7796 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u111 111),Z7846,(R u1 Z9 1)⟩,⟨(R u16 Z779 16),Z4737,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1417,(R (R Z5636 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u107 Z2271 107),Z6977,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z178,Z3527,Z178,Z178⟩,⟨Z1051,(R Z4909 u78 78),Z1051,Z1051⟩,⟨Z1590,Z6082,Z1590,Z1590⟩,⟨Z2522,(R Z7228 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z348,Z3715,Z348,Z348⟩,⟨Z1158,(R Z5088 u78 78),Z1158,Z1158⟩,⟨Z1772,Z6482,Z1772,Z1772⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7513 u94 94),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,⟨Z1281,Z5262,Z1281,Z1281⟩,⟨(R Z2043 u111 111),Z6782,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2995 u126 126),(R Z7696 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1477,(R (R Z5707 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z7002 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3574,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z4952,Z1096,Z1096⟩,⟨Z1609,Z6186,Z1609,Z1609⟩,⟨(R u113 Z2556 113),(R Z7262 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨Z1180,(R Z5121 u78 78),Z1180,Z1180⟩,⟨Z1853,(R Z6558 u92 92),Z1853,Z1853⟩,⟨Z2833,(R (R Z7588 u92 92) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4364 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1312,Z5431,Z1312,Z1312⟩,⟨(R u112 Z2080 112),(R Z6844 u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3042 107),(R Z7742 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z4816,Z927,Z927⟩,⟨Z1520,Z5773,Z1520,Z1520⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7029,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z1112,Z4993,Z1112,Z1112⟩,⟨Z1625,Z6318,Z1625,Z1625⟩,⟨Z2626,(R Z7424 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z395,Z3854,Z395,Z395⟩,⟨Z1196,(R Z5148 u78 78),Z1196,Z1196⟩,⟨Z1886,Z6614,Z1886,Z1886⟩,⟨(R u56 Z2852 56),Z7639,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4516,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1328,Z5514,Z1328,Z1328⟩,⟨Z2178,Z6900,Z2178,Z2178⟩,⟨(R Z3100 u92 92),(R Z7782 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),Z4859,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1574,Z5978,Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R Z7133 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z325,Z3656,Z325,Z325⟩,⟨(R Z1142 u94 94),Z5028,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z6406,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2712 113),(R Z7452 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨Z1230,Z5223,Z1230,Z1230⟩,⟨(R u38 Z1966 38),Z6694,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2934 113),Z7668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4666 u62 62) u126 126),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1382,Z5569,Z1382,Z1382⟩,⟨(R u107 Z2232 107),Z6947,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3232,Z7818,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,Z7850,(R u65 Z21 65)⟩,⟨(R u16 Z785 16),Z4748,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1425,(R (R Z5652 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6982 u92 92),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z182,Z3540,Z182,Z182⟩,⟨Z1067,(R Z4915 u78 78),Z1067,Z1067⟩,⟨Z1596,Z6114,Z1596,Z1596⟩,⟨(R u49 Z2526 49),(R Z7239 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z352,Z3721,Z352,Z352⟩,⟨Z1164,(R Z5096 u78 78),Z1164,Z1164⟩,⟨Z1781,Z6506,Z1781,Z1781⟩,⟨(R u56 Z2790 56),(R Z7538 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4130 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1292,Z5270,Z1292,Z1292⟩,⟨(R Z2048 u111 111),Z6802,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2999,(R Z7703 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),Z4774,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1488,(R (R Z5715 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u109 Z2322 109),(R Z7006 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1100,Z4973,Z1100,Z1100⟩,⟨Z1613,Z6202,Z1613,Z1613⟩,⟨(R u49 Z2576 49),Z7272,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3806,Z369,Z369⟩,⟨Z1184,(R Z5127 u78 78),Z1184,Z1184⟩,⟨Z1862,(R Z6570 u94 94),Z1862,Z1862⟩,⟨(R Z2837 u120 120),(R Z7597 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z573,(R (R Z4413 u62 62) u126 126),Z573,Z573⟩,⟨Z1316,(R (R Z5452 u62 62) u126 126),Z1316,Z1316⟩,⟨(R (R Z2098 u102 102) u120 120),Z6874,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3056,(R Z7757 u92 92),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z88,Z88⟩,⟨(R Z957 u20 20),Z4826,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1525,(R (R Z5800 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u112 Z2475 112),Z7033,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3617,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1118,Z5001,Z1118,Z1118⟩,⟨(R u16 Z1631 16),Z6338,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2652 u20 20),(R Z7434 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z403 u80 80),Z3861,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1204,(R Z5156 u78 78),Z1204,Z1204⟩,⟨Z1890,Z6638,Z1890,Z1890⟩,⟨(R u56 Z2856 56),(R Z7648 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4548 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1343,Z5521,Z1343,Z1343⟩,⟨Z2204,Z6912,Z2204,Z2204⟩,⟨(R Z3104 u92 92),(R Z7787 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨(R u84 Z1025 84),Z4873,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1578,Z5998,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z7161,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,Z3677,Z331,Z331⟩,⟨(R Z1146 u94 94),Z5041,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z1676 u80 80) u92 92),Z6422,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2719 113),(R Z7458 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z480,Z4012,Z480,Z480⟩,⟨(R u84 Z1238 84),Z5232,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2006,Z6718,Z2006,Z2006⟩,⟨Z2949,Z7675,Z2949,Z2949⟩⟩,⟨⟨(R u16 Z729 16),Z4692,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1398,Z5585,Z1398,Z1398⟩,⟨(R u107 Z2239 107),(R Z6961 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3237,Z7824,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z794 16),(R Z4753 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1434 u20 20),Z5662,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2299 45),Z6991,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3547,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z4924,Z1082,Z1082⟩,⟨Z1601,(R Z6130 u92 92),Z1601,Z1601⟩,⟨(R u49 Z2532 49),(R (R Z7248 u92 92) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3737,Z356,Z356⟩,⟨Z1168,(R Z5103 u78 78),Z1168,Z1168⟩,⟨Z1807,Z6522,Z1807,Z1807⟩,⟨(R u56 Z2796 56),(R Z7568 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4168 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1304,(R (R Z5283 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u38 Z2053 38),Z6813,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u43 Z3016 43),(R (R Z7733 u92 92) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z4783,Z908,Z908⟩,⟨Z1506,(R (R Z5741 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z7016,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3591,Z244,Z244⟩,⟨Z1104,Z4979,Z1104,Z1104⟩,⟨Z1617,Z6218,Z1617,Z1617⟩,⟨(R u113 Z2603 113),Z7289,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3828,Z380,Z380⟩,⟨Z1188,(R Z5132 u78 78),Z1188,Z1188⟩,⟨Z1873,(R Z6581 u94 94),Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R Z7604 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4458,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1320,(R (R Z5479 u62 62) u126 126),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6886,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3070,(R Z7765 u92 92),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,(R (R Z4836 u62 62) u126 126),Z962,Z962⟩,⟨Z1533,(R (R Z5816 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z7073 u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z308,Z3632,Z308,Z308⟩,⟨Z1125,(R (R Z5010 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1638,(R Z6362 u92 92),Z1638,Z1638⟩,⟨(R u84 Z2670 84),Z7441,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1211 56),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1931 109),Z6654,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2860 56),(R Z7653 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4583 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5532,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z6934,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3125 45),(R Z7791 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3501,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1034 84),(R (R Z4892 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1582,Z6034,Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R Z7193 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z335,Z3684,Z335,Z335⟩,⟨Z1150,(R (R Z5054 u62 62) u126 126),Z1150,Z1150⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6438,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2731,Z7476,Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R Z4042 u62 62) u126 126),Z495,Z495⟩,⟨(R Z1251 u120 120),Z5238,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2020,Z6727,Z2020,Z2020⟩,⟨Z2970,Z7683,Z2970,Z2970⟩⟩,⟨⟨Z764,(R (R Z4724 u62 62) u126 126),Z764,Z764⟩,⟨(R Z1407 u92 92),Z5605,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z6966,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3244,Z7829,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3258 u111 111),Z7843,(R u1 Z4 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4733 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1412,Z5622,Z1412,Z1412⟩,⟨(R u43 Z2252 43),(R Z6973 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3519,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4906 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1587,(R Z6062 u92 92),Z1587,Z1587⟩,⟨(R u113 Z2518 113),(R Z7217 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3710,Z344,Z344⟩,⟨Z1155,(R Z5064 u78 78),Z1155,Z1155⟩,⟨(R u38 Z1743 38),(R Z6458 u94 94),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7492 u94 94),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4076,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R (R Z5256 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2032,Z6751,Z2032,Z2032⟩,⟨Z2992,(R Z7693 u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1467,(R (R Z5691 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2310 45),(R Z6999 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3564,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,Z4934,Z1093,Z1093⟩,⟨Z1606,Z6174,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z7259 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3767,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1177,(R Z5115 u78 78),Z1177,Z1177⟩,⟨Z1833,(R Z6546 u92 92),Z1833,Z1833⟩,⟨Z2829,(R Z7579 u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4246 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1309,Z5311,Z1309,Z1309⟩,⟨(R u38 Z2062 38),(R Z6829 u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u107 Z3035 107),(R (R Z7738 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z4813,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1516 u94 94),(R (R Z5759 u62 62) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2336 45),Z7024,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u38 Z267 38),Z3603,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1109,Z4990,Z1109,Z1109⟩,⟨Z1622,Z6306,Z1622,Z1622⟩,⟨(R u113 Z2614 113),(R Z7414 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z389,Z3843,Z389,Z389⟩,⟨Z1193,(R Z5145 u78 78),Z1193,Z1193⟩,⟨Z1882,Z6606,Z1882,Z1882⟩,⟨(R u56 Z2849 56),Z7629,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4506 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1325,Z5509,Z1325,Z1325⟩,⟨Z2175,Z6896,Z2175,Z2175⟩,⟨Z3078,(R Z7776 u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z4848,Z979,Z979⟩,⟨(R Z1545 u62 62),(R (R Z5860 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u49 Z2495 49),(R Z7109 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z320,Z3652,Z320,Z320⟩,⟨Z1134,(R (R Z5019 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u16 Z1645 16),Z6386,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2694 49),(R Z7449 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1222 u20 20),Z5210,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u38 Z1962 38),Z6678,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2921 113),(R Z7659 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z676,(R (R Z4614 u62 62) u126 126),Z676,Z676⟩,⟨Z1362,(R (R Z5549 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z6941,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),Z7797,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3263 u111 111),Z7847,(R u1 Z18 1)⟩,⟨(R u16 Z780 16),Z4738,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1419,(R (R Z5641 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u107 Z2272 107),Z6978,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3528,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1056,(R Z4910 u78 78),Z1056,Z1056⟩,⟨Z1591,Z6086,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z7229 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z349,Z3716,Z349,Z349⟩,⟨Z1159,(R Z5090 u78 78),Z1159,Z1159⟩,⟨(R Z1778 u102 102),Z6486,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7527 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4100,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1283,(R (R Z5266 u62 62) u126 126),Z1283,Z1283⟩,⟨(R Z2044 u111 111),(R Z6783 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2996,(R Z7697 u94 94),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1481,Z5708,Z1481,Z1481⟩,⟨(R u109 Z2315 109),(R Z7003 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1097,(R (R Z4964 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1610,Z6190,Z1610,Z1610⟩,⟨(R u113 Z2557 113),(R Z7263 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨Z1181,(R Z5124 u78 78),Z1181,Z1181⟩,⟨Z1856,(R Z6562 u92 92),Z1856,Z1856⟩,⟨(R Z2834 u120 120),(R Z7589 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4375,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1313,(R (R Z5441 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2082,(R Z6850 u94 94),Z2082,Z2082⟩,⟨(R u107 Z3044 107),(R Z7744 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z4823,Z934,Z934⟩,⟨Z1521,(R (R Z5777 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7030,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3614,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1113,Z4996,Z1113,Z1113⟩,⟨Z1626,Z6326,Z1626,Z1626⟩,⟨Z2628,(R Z7425 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z398,Z3858,Z398,Z398⟩,⟨Z1197,(R Z5151 u78 78),Z1197,Z1197⟩,⟨Z1887,Z6618,Z1887,Z1887⟩,⟨(R u56 Z2853 56),Z7641,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4520,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1330,Z5515,Z1330,Z1330⟩,⟨Z2201,Z6905,Z2201,Z2201⟩,⟨(R Z3101 u92 92),(R Z7783 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R (R Z4866 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1575,Z5982,Z1575,Z1575⟩,⟨(R u113 Z2506 113),(R Z7141 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z328,Z3671,Z328,Z328⟩,⟨(R Z1143 u94 94),Z5036,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z6410 u92 92),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2713 113),(R Z7455 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,⟨(R u84 Z1232 84),Z5224,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u38 Z1967 38),Z6710,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2937 113),Z7669,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z688,(R (R Z4668 u62 62) u126 126),Z688,Z688⟩,⟨Z1383,(R (R Z5570 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u107 Z2233 107),Z6955,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3234,Z7819,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3273 56),Z7851,(R u65 Z22 65)⟩,⟨(R u16 Z788 16),(R (R Z4749 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1426,Z5653,Z1426,Z1426⟩,⟨(R u107 Z2276 107),(R Z6983 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3543,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1070,(R Z4918 u78 78),Z1070,Z1070⟩,⟨Z1597,Z6118,Z1597,Z1597⟩,⟨(R u49 Z2529 49),Z7244,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3722,Z353,Z353⟩,⟨Z1165,(R Z5099 u78 78),Z1165,Z1165⟩,⟨(R Z1782 u102 102),Z6510,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2791 56),Z7542,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4148 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1293,Z5271,Z1293,Z1293⟩,⟨Z2049,(R Z6808 u92 92),Z2049,Z2049⟩,⟨(R u43 Z3005 43),(R Z7704 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4775,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1489,Z5716,Z1489,Z1489⟩,⟨(R u109 Z2323 109),(R Z7007 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z4976,Z1101,Z1101⟩,⟨Z1614,Z6206,Z1614,Z1614⟩,⟨(R u49 Z2579 49),Z7280,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3823,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1185,(R Z5128 u78 78),Z1185,Z1185⟩,⟨Z1863,(R Z6571 u94 94),Z1863,Z1863⟩,⟨(R Z2838 u120 120),(R Z7599 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4414 u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1317,Z5453,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6878,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3063,(R Z7759 u92 92),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z4828,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1527,(R (R Z5805 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u112 Z2478 112),Z7035,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3618,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1119,Z5002,Z1119,Z1119⟩,⟨(R u16 Z1633 16),Z6350,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u84 Z2663 84),(R Z7435 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z404 u80 80),Z3862,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1205 56),(R Z5162 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6642,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u56 Z2857 56),(R Z7649 u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4563,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1353,Z5522,Z1353,Z1353⟩,⟨Z2205,Z6913,Z2205,Z2205⟩,⟨Z3105,(R Z7788 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3496,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z4874 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1579,Z6006,Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z7167,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z332,Z3680,Z332,Z332⟩,⟨(R Z1147 u94 94),Z5044,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6426,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2720 113),(R Z7459 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z485,Z4038,Z485,Z485⟩,⟨(R u84 Z1239 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,⟨Z2960,Z7678,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4721 u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1399,(R (R Z5586 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R Z6962 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3239,Z7826,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3300 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u16 Z802 16) u48 48),(R Z4754 u78 78),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R Z1435 u20 20),Z5665,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2300 45),(R (R Z6992 u92 92) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3553,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,Z4925,Z1088,Z1088⟩,⟨Z1602,(R Z6134 u94 94),Z1602,Z1602⟩,⟨(R u113 Z2549 113),(R Z7253 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3739,Z357,Z357⟩,⟨Z1172,(R Z5104 u78 78),Z1172,Z1172⟩,⟨(R u107 Z1815 107),Z6530,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2797 56),(R Z7569 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1305,Z5295,Z1305,Z1305⟩,⟨(R u56 Z2055 56),Z6814,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 Z3018 43),(R (R Z7734 u92 92) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),Z4801,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1507,(R (R Z5750 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z7018,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z247,Z3593,Z247,Z247⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨Z1618,Z6222,Z1618,Z1618⟩,⟨(R u113 Z2604 113),Z7292,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,⟨Z1189,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1189,Z1189⟩,⟨Z1875,(R Z6582 u94 94),Z1875,Z1875⟩,⟨(R u56 Z2844 56),Z7608,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z589,Z4460,Z589,Z589⟩,⟨Z1321,(R (R Z5492 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6887,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3073,(R Z7768 u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z967 84),Z4837,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1536,(R (R Z5841 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7078,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z309,Z3633,Z309,Z309⟩,⟨Z1127,Z5011,Z1127,Z1127⟩,⟨(R u16 Z1639 16),(R Z6366 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u84 Z2674 84),Z7442,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨(R Z1939 u102 102),Z6658,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2861 56),(R Z7655 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4584 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1357 u92 92),Z5539,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2223 43),Z6935,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),(R Z7792 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3503,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z4901 u62 62) u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1583,Z6046,Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z7198,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z336,Z3686,Z336,Z336⟩,⟨Z1151,Z5055,Z1151,Z1151⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6442,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,Z7479,Z2734,Z2734⟩⟩,⟨⟨Z499,(R (R Z4043 u62 62) u126 126),Z499,Z499⟩,⟨Z1254,Z5244,Z1254,Z1254⟩,⟨Z2021,Z6730,Z2021,Z2021⟩,⟨Z2975,Z7684,Z2975,Z2975⟩⟩,⟨⟨Z767,Z4726,Z767,Z767⟩,⟨(R Z1408 u92 92),(R (R Z5606 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z6967,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3246,Z7831,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3260 u111 111),Z7844,(R u1 Z5 1)⟩,⟨(R Z776 u111 111),Z4734,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1414,(R (R Z5623 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6975,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z176,Z3521,Z176,Z176⟩,⟨Z1042,(R Z4907 u78 78),Z1042,Z1042⟩,⟨Z1588,(R Z6066 u94 94),Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z7225,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z346,Z3712,Z346,Z346⟩,⟨Z1156,(R Z5067 u78 78),Z1156,Z1156⟩,⟨(R u38 Z1744 38),Z6466,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7503 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4080,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,Z5257,Z1278,Z1278⟩,⟨Z2038,(R Z6755 u94 94),Z2038,Z2038⟩,⟨(R Z2993 u126 126),(R Z7694 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1468,(R (R Z5696 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2311 45),(R Z7000 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3569,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,(R (R Z4935 u62 62) u126 126),Z1094,Z1094⟩,⟨Z1607,Z6178,Z1607,Z1607⟩,⟨(R u113 Z2554 113),(R Z7260 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3773,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1178,(R Z5117 u78 78),Z1178,Z1178⟩,⟨Z1837,(R Z6550 u92 92),Z1837,Z1837⟩,⟨Z2830,Z7584,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4248 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1310,(R (R Z5312 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6830 u94 94),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R u107 Z3037 107),(R (R Z7739 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z925 84),Z4814,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1517 u94 94),Z5771,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7027,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨Z268,Z3606,Z268,Z268⟩,⟨Z1110,Z4991,Z1110,Z1110⟩,⟨Z1623,(R Z6310 u92 92),Z1623,Z1623⟩,⟨(R u113 Z2616 113),Z7419,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,Z3847,Z391,Z391⟩,⟨Z1194,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1194,Z1194⟩,⟨Z1884,Z6609,Z1884,Z1884⟩,⟨(R u56 Z2850 56),(R Z7633 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4508 u62 62) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1326,Z5510,Z1326,Z1326⟩,⟨Z2176,Z6897,Z2176,Z2176⟩,⟨Z3089,(R Z7778 u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z4856,Z988,Z988⟩,⟨Z1572,(R (R Z5862 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z7114,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z321,Z3653,Z321,Z321⟩,⟨Z1137,Z5020,Z1137,Z1137⟩,⟨Z1647,Z6390,Z1647,Z1647⟩,⟨Z2705,(R Z7450 u92 92),Z2705,Z2705⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨(R u84 Z1228 84),Z5219,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u38 Z1964 38),Z6682,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2924 113),Z7663,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4616 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1365,Z5550,Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6942,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3153 u126 126),Z7800,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,Z7848,(R u65 Z19 65)⟩,⟨(R u16 Z782 16),Z4739,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1420,(R (R Z5650 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6979,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z180,Z3533,Z180,Z180⟩,⟨Z1063,(R Z4911 u78 78),Z1063,Z1063⟩,⟨Z1592,Z6094,Z1592,Z1592⟩,⟨(R u49 Z2524 49),Z7234,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z350,Z3718,Z350,Z350⟩,⟨Z1160,(R Z5091 u78 78),Z1160,Z1160⟩,⟨(R Z1779 u102 102),(R Z6498 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7534 u94 94),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4114 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1286,Z5267,Z1286,Z1286⟩,⟨(R Z2046 u111 111),Z6789,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2997 u126 126),(R Z7701 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1483,Z5710,Z1483,Z1483⟩,⟨(R u109 Z2316 109),(R Z7004 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,Z4966,Z1098,Z1098⟩,⟨Z1611,(R Z6194 u92 92),Z1611,Z1611⟩,⟨(R u113 Z2558 113),(R Z7264 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3799,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1182,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z1858,(R Z6566 u92 92),Z1858,Z1858⟩,⟨(R Z2835 u120 120),(R Z7593 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,Z4383,Z559,Z559⟩,⟨Z1314,Z5443,Z1314,Z1314⟩,⟨(R u112 Z2084 112),(R Z6852 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3047,(R Z7753 u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4824 u62 62) u126 126),Z936,Z936⟩,⟨Z1522,(R (R Z5786 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7031,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3615,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨Z1627,Z6330,Z1627,Z1627⟩,⟨(R u56 Z2633 56),Z7430,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z400 u80 80),Z3859,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1199,(R Z5154 u78 78),Z1199,Z1199⟩,⟨Z1888,Z6630,Z1888,Z1888⟩,⟨(R u56 Z2854 56),(R (R Z7643 u92 92) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨Z1341,Z5518,Z1341,Z1341⟩,⟨Z2202,(R Z6907 u92 92),Z2202,Z2202⟩,⟨(R Z3102 u92 92),(R Z7784 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z139,Z139⟩,⟨(R u84 Z1021 84),Z4867,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1576,Z5986,Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R Z7142 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3672,Z329,Z329⟩,⟨Z1144,Z5039,Z1144,Z1144⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z6414 u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2714 113),(R Z7456 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,(R Z3980 u78 78),Z475,Z475⟩,⟨(R u84 Z1233 84),Z5225,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u38 Z1969 38),Z6713,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2942,Z7673,Z2942,Z2942⟩⟩,⟨⟨Z696,(R (R Z4686 u62 62) u126 126),Z696,Z696⟩,⟨Z1385,(R (R Z5575 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z6956,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3235,Z7820,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3282 56),Z7852,(R u65 Z23 65)⟩,⟨(R u16 Z789 16),Z4750,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1429,Z5660,Z1429,Z1429⟩,⟨(R u107 Z2277 107),Z6988,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3545,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1076,Z1076⟩,⟨Z1599,Z6122,Z1599,Z1599⟩,⟨(R u49 Z2530 49),Z7246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨Z1166,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1166,Z1166⟩,⟨Z1784,Z6514,Z1784,Z1784⟩,⟨(R u56 Z2793 56),Z7561,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4152 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1301,(R (R Z5275 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u38 Z2050 38),(R Z6809 u94 94),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u43 Z3009 43),Z7708,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4781,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1490,(R (R Z5723 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2324 109),(R Z7008 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3587,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R (R Z4977 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1615,Z6210,Z1615,Z1615⟩,⟨(R u49 Z2588 49),Z7281,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3826,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1186,(R Z5129 u78 78),Z1186,Z1186⟩,⟨Z1869,(R Z6574 u94 94),Z1869,Z1869⟩,⟨(R u56 Z2841 56),(R Z7601 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4415 u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1318,(R (R Z5462 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6879,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3065,(R Z7763 u92 92),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),Z4829,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1530,(R (R Z5814 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7036,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3619,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1122,Z5003,Z1122,Z1122⟩,⟨Z1636,Z6354,Z1636,Z1636⟩,⟨(R u84 Z2664 84),Z7437,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z405 u80 80),Z3863,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1209,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1209,Z1209⟩,⟨(R u45 Z1904 45),Z6646,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2858 56),(R Z7650 u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4581 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5529,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2213 43),Z6916,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7789 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3498,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1028 84),Z4886,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1580,Z6014,Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z7191,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z333,Z3682,Z333,Z333⟩,⟨Z1148,(R (R Z5045 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6430,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2725 113),(R Z7460 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,⟨Z1241,Z5235,Z1241,Z1241⟩,⟨Z2017,(R Z6721 u92 92),Z2017,Z2017⟩,⟨Z2962,Z7679,Z2962,Z2962⟩⟩,⟨⟨Z750,(R (R Z4722 u62 62) u126 126),Z750,Z750⟩,⟨Z1403,Z5587,Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),Z6963,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3241,Z7827,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3309 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u16 Z803 16) u48 48),(R Z4755 u78 78),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨(R Z1437 u20 20),(R (R Z5670 u62 62) u126 126),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u45 Z2306 45),(R Z6996 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z189,Z3555,Z189,Z189⟩,⟨Z1089,Z4927,Z1089,Z1089⟩,⟨Z1603,Z6138,Z1603,Z1603⟩,⟨(R u113 Z2550 113),(R Z7254 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3756,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1173,(R Z5105 u78 78),Z1173,Z1173⟩,⟨(R u107 Z1819 107),(R (R Z6534 u92 92) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2807,Z7574,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1306,(R (R Z5296 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2056,Z6816,Z2056,Z2056⟩,⟨(R u107 Z3028 107),(R (R Z7735 u92 92) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z921 84),Z4806,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1513 u94 94),(R (R Z5752 u62 62) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7019,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z261,Z3598,Z261,Z261⟩,⟨Z1106,Z4982,Z1106,Z1106⟩,⟨Z1619,Z6226,Z1619,Z1619⟩,⟨(R u113 Z2605 113),Z7407,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,Z3830,Z383,Z383⟩,⟨Z1190,(R Z5137 u78 78),Z1190,Z1190⟩,⟨Z1876,(R Z6586 u94 94),Z1876,Z1876⟩,⟨(R u56 Z2845 56),Z7619,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,(R (R Z4462 u62 62) u126 126),Z593,Z593⟩,⟨Z1322,(R (R Z5497 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6889,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3074,(R Z7771 u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z4838,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1540,(R (R Z5850 u62 62) u126 126),Z1540,Z1540⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7086 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z310,Z3637,Z310,Z310⟩,⟨Z1128,Z5012,Z1128,Z1128⟩,⟨(R u16 Z1641 16),Z6370,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2675 u120 120),Z7443,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1216 56),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u38 Z1955 38),Z6662,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2864 56),(R Z7656 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4588,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5540 u62 62) u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2224 43),(R Z6936 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),(R Z7793 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z172,Z3505,Z172,Z172⟩,⟨(R (R u84 Z1037 84) u92 92),Z4902,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1584,Z6050,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z7200,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3688,Z340,Z340⟩,⟨Z1152,(R (R Z5056 u62 62) u126 126),Z1152,Z1152⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6446,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 (R u38 Z2737 38) 56),Z7483,(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨Z500,(R (R Z4044 u62 62) u126 126),Z500,Z500⟩,⟨Z1255,(R (R Z5245 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2022,Z6735,Z2022,Z2022⟩,⟨Z2976,Z7685,Z2976,Z2976⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4728,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1409 u92 92),Z5611,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z6970,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3250,Z7833,Z3250,Z3250⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u111 111),Z7845,(R u1 Z8 1)⟩,⟨(R u16 Z778 16),Z4736,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1416,Z5635,Z1416,Z1416⟩,⟨(R u107 Z2270 107),Z6976,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z177 84),Z3524,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1044,(R Z4908 u78 78),Z1044,Z1044⟩,⟨Z1589,Z6074,Z1589,Z1589⟩,⟨(R u113 Z2521 113),Z7227,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3713,Z347,Z347⟩,⟨Z1157,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1157,Z1157⟩,⟨Z1755,Z6478,Z1755,Z1755⟩,⟨(R (R Z2783 u102 102) u120 120),Z7508,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4084,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,Z5258,Z1279,Z1279⟩,⟨Z2041,Z6760,Z2041,Z2041⟩,⟨(R Z2994 u126 126),(R Z7695 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,(R (R Z5705 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R Z7001 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z4936,Z1095,Z1095⟩,⟨Z1608,Z6182,Z1608,Z1608⟩,⟨(R u113 Z2555 113),(R Z7261 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3774,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1179,(R Z5118 u78 78),Z1179,Z1179⟩,⟨Z1850,(R Z6554 u92 92),Z1850,Z1850⟩,⟨Z2831,Z7586,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4362 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1311,(R (R Z5429 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u56 Z2068 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3041 107),(R (R Z7740 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z4815,Z926,Z926⟩,⟨Z1518,(R (R Z5772 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7028,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z276,Z3610,Z276,Z276⟩,⟨Z1111,Z4992,Z1111,Z1111⟩,⟨Z1624,(R Z6314 u94 94),Z1624,Z1624⟩,⟨(R u113 Z2617 113),Z7423,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z3849,Z392,Z392⟩,⟨Z1195,(R Z5147 u78 78),Z1195,Z1195⟩,⟨Z1885,Z6610,Z1885,Z1885⟩,⟨(R u56 Z2851 56),(R Z7634 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),Z4512,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨Z2177,Z6898,Z2177,Z2177⟩,⟨Z3099,(R Z7781 u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),(R (R Z4857 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1573,(R (R Z5872 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u49 Z2499 49),(R Z7119 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z323,Z3654,Z323,Z323⟩,⟨Z1140,(R (R Z5027 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1660,Z6402,Z1660,Z1660⟩,⟨(R u113 Z2708 113),(R Z7451 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1229,(R (R Z5220 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u38 Z1965 38),Z6690,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2928 113),Z7664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z683 16),Z4620,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1381,(R (R Z5557 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z6945,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,Z7805,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3269 56),Z7849,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z4741,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,Z5651,Z1423,Z1423⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6980,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R u84 Z181 84),Z3536,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1065,(R Z4912 u78 78),Z1065,Z1065⟩,⟨Z1593,Z6102,Z1593,Z1593⟩,⟨(R u49 Z2525 49),(R Z7238 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z351,Z3719,Z351,Z351⟩,⟨Z1161,(R Z5093 u78 78),Z1161,Z1161⟩,⟨(R Z1780 u102 102),Z6502,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2787,(R Z7535 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4116 u62 62) u126 126),Z512,Z512⟩,⟨Z1287,Z5268,Z1287,Z1287⟩,⟨(R Z2047 u111 111),Z6793,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2998 u126 126),(R Z7702 u94 94),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4772,Z883,Z883⟩,⟨Z1487,Z5711,Z1487,Z1487⟩,⟨(R u109 Z2317 109),(R Z7005 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3579,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,Z4969,Z1099,Z1099⟩,⟨Z1612,(R Z6198 u94 94),Z1612,Z1612⟩,⟨Z2575,Z7269,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),Z3800,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1183,(R Z5126 u78 78),Z1183,Z1183⟩,⟨Z1859,(R Z6569 u94 94),Z1859,Z1859⟩,⟨(R Z2836 u120 120),(R Z7595 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,Z4400,Z565,Z565⟩,⟨Z1315,Z5451,Z1315,Z1315⟩,⟨(R u112 Z2093 112),Z6859,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3052,(R Z7756 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z87,Z3392,Z87,Z87⟩,⟨Z954,Z4825,Z954,Z954⟩,⟨Z1524,(R (R Z5788 u62 62) u126 126),Z1524,Z1524⟩,⟨(R u112 Z2472 112),Z7032,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u102 102),Z3616,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1115,(R (R Z5000 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u16 Z1628 16),Z6334,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u56 Z2645 56),Z7432,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1201,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z1889,Z6634,Z1889,Z1889⟩,⟨(R u56 Z2855 56),(R Z7644 u92 92),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4546 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1342,(R (R Z5519 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2203,(R Z6908 u94 94),Z2203,Z2203⟩,⟨(R Z3103 u92 92),(R Z7785 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z141,Z141⟩,⟨(R u84 Z1022 84),Z4869,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1577,(R Z5994 u94 94),Z1577,Z1577⟩,⟨(R u113 Z2508 113),(R Z7144 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z330,Z3675,Z330,Z330⟩,⟨(R Z1145 u94 94),(R (R Z5040 u62 62) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6418,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2718 113),(R Z7457 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨Z1996,Z6714,Z1996,Z1996⟩,⟨Z2946,Z7674,Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4688 u62 62) u126 126),Z724,Z724⟩,⟨Z1397,(R (R Z5584 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2238 107),Z6959,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3236,Z7823,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z3296 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z791 16),(R Z4751 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1432,(R (R Z5661 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2278 107),Z6989,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,⟨Z1077,(R Z4920 u78 78),Z1077,Z1077⟩,⟨Z1600,Z6126,Z1600,Z1600⟩,⟨(R u49 Z2531 49),Z7247,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3735,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1167,(R Z5102 u78 78),Z1167,Z1167⟩,⟨(R u43 Z1789 43),Z6518,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2795 56),Z7563,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4166 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1302,Z5276,Z1302,Z1302⟩,⟨(R u56 (R u38 Z2052 38) 56),Z6810,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R u43 Z3011 43),Z7729,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R (R Z4782 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1503,(R (R Z5736 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z7012,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1103,Z4978,Z1103,Z1103⟩,⟨Z1616,Z6214,Z1616,Z1616⟩,⟨(R u113 Z2602 113),Z7288,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z376,Z3827,Z376,Z376⟩,⟨Z1187,(R Z5131 u78 78),Z1187,Z1187⟩,⟨Z1870,(R Z6578 u94 94),Z1870,Z1870⟩,⟨(R u56 Z2842 56),(R Z7602 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z579,(R (R Z4416 u62 62) u126 126),Z579,Z579⟩,⟨Z1319,(R (R Z5471 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6880,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3067,(R Z7764 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z4835,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1531,Z5815,Z1531,Z1531⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7071,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1124,Z5009,Z1124,Z1124⟩,⟨(R u16 Z1637 16),Z6358,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u84 Z2669 84),Z7440,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u56 Z1210 56),(R Z5175 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1930 109),Z6650,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2859 56),(R Z7652 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4582 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5530 u62 62) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),Z6933,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3124 45),(R Z7790 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3500,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z4887 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1581,Z6018,Z1581,Z1581⟩,⟨(R u113 Z2512 113),(R Z7192 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3683,Z334,Z334⟩,⟨Z1149,Z5046,Z1149,Z1149⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6434,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2726 113),Z7475,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,(R (R Z4041 u62 62) u126 126),Z489,Z489⟩,⟨(R u84 Z1244 84),Z5237,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2018,(R Z6722 u94 94),Z2018,Z2018⟩,⟨(R Z2968 u62 62),Z7682,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z761,(R (R Z4723 u62 62) u126 126),Z761,Z761⟩,⟨Z1404,(R (R Z5596 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2242,Z6965,Z2242,Z2242⟩,⟨Z3242,Z7828,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3312 u120 120) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1439 u20 20),Z5671,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u45 Z2307 45),(R Z6997 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z194,Z3559,Z194,Z194⟩,⟨Z1090,Z4928,Z1090,Z1090⟩,⟨Z1604,Z6154,Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R Z7255 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨Z1175,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1175,Z1175⟩,⟨(R u107 Z1827 107),(R Z6538 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2827,Z7575,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z547 107),Z4215,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1307,(R (R Z5301 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(R Z6820 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3031 107),(R (R Z7736 u92 92) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),(R (R Z4811 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1514 u94 94),Z5755,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,Z7021,Z2329,Z2329⟩⟩,⟨⟨(R u38 Z262 38),Z3601,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1107,Z4988,Z1107,Z1107⟩,⟨Z1620,Z6230,Z1620,Z1620⟩,⟨(R u113 Z2612 113),Z7411,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3831,Z385,Z385⟩,⟨Z1191,(R Z5138 u78 78),Z1191,Z1191⟩,⟨Z1879,(R Z6590 u94 94),Z1879,Z1879⟩,⟨(R u56 Z2846 56),Z7623,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z606,(R (R Z4464 u62 62) u126 126),Z606,Z606⟩,⟨Z1323,(R (R Z5506 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6892 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3075,(R Z7772 u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z970 84),Z4846,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1541 u62 62),Z5851,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u49 Z2490 49),Z7091,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z315,Z3641,Z315,Z315⟩,⟨Z1131,Z5015,Z1131,Z1131⟩,⟨(R u16 Z1642 16),Z6374,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2681,(R (R Z7444 u92 92) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1217 56),(R Z5191 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z1956 38),Z6666,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2865 56),(R Z7657 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z665 u78 78),Z4600,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1360,Z5544,Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z6937 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),(R Z7795 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3506,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4903 u62 62) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1585,Z6054,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z7215,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3707,Z341,Z341⟩,⟨Z1153,(R Z5061 u78 78),Z1153,Z1153⟩,⟨Z1731,Z6450,Z1731,Z1731⟩,⟨(R u56 (R u38 Z2746 38) 56),Z7484,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z501,(R Z4051 u78 78),Z501,Z501⟩,⟨Z1267,Z5247,Z1267,Z1267⟩,⟨Z2028,Z6736,Z2028,Z2028⟩,⟨Z2987,(R (R Z7688 u92 92) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4730 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1410 u92 92),(R (R Z5615 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),Z6971,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3252,Z7834,Z3252,Z3252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30414 ok30414)
