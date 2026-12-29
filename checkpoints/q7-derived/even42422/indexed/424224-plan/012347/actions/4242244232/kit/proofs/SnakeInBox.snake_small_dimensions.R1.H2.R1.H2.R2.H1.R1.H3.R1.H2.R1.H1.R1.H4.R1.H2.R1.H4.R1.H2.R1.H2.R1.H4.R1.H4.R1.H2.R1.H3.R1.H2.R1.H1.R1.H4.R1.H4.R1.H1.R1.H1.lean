import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s31439 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199997) (lf 31703726128) (lf 3589)) (node (lf 15414813339792) (lf 8741136799678480) (lf 15414813339792) (lf 15414813339792)) (node (lf 66944671) (lf 30115151936) (lf 66944671) (lf 66944671)) (node (lf 62771943) (lf 11291505739788) (lf 62771943) (lf 62771943))) (node (node (lf 4757210232804084740) (lf 205173) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 22726396040) (lf 17063668104220) (lf 22726396040) (lf 22726396040)) (node (lf 8177645701662856) (lf 14522128550932) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 130799) (lf 11291506264078) (lf 130799) (lf 130799))) (node (node (lf 41754251) (lf 17480961031198) (lf 41754251) (lf 41754251)) (node (lf 6588486161) (lf 8738252460682270) (lf 6588486161) (lf 6588486161)) (node (lf 108231) (lf 28364533802) (lf 108231) (lf 108231)) (node (lf 128635) (lf 27959271472) (lf 128635) (lf 128635))) (node (node (lf 41758355) (lf 17484863044704) (lf 41758355) (lf 41758355)) (node (lf 16257413657) (lf 7050091661656108) (lf 16257413657) (lf 16257413657)) (node (lf 115423) (lf 9776431897608) (lf 115423) (lf 115423)) (node (lf 216337) (lf 16789594470436) (lf 216337) (lf 216337)))) (node (node (node (lf 99979) (lf 213321) (lf 31165806648) (lf 99979)) (node (lf 5263725831013024772) (lf 8947708622027800) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50691232) (lf 34150087776) (lf 50691232) (lf 50691232)) (node (lf 61197993) (lf 8174063136557068) (lf 61197993) (lf 61197993))) (node (node (lf 7047339141565572) (lf 205185) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 61699755) (lf 17477865592860) (lf 61699755) (lf 61699755)) (node (lf 8389164252632262) (lf 29975199786) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64875251) (lf 14312731074574) (lf 64875251) (lf 64875251))) (node (node (lf 9575649051678728) (lf 51206188) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 63794867) (lf 8741138678726686) (lf 63794867) (lf 63794867)) (node (lf 25473561) (lf 29985120304) (lf 25473561) (lf 25473561)) (node (lf 65661164) (lf 31180509240) (lf 65661164) (lf 65661164))) (node (node (lf 29167530633) (lf 37763088) (lf 29167530633) (lf 29167530633)) (node (lf 25684698779) (lf 34136456236) (lf 25684698779) (lf 25684698779)) (node (lf 58981) (lf 11288260397064) (lf 58981) (lf 58981)) (node (lf 215325) (lf 15965226037286) (lf 215325) (lf 215325)))) (node (node (node (lf 39129733) (lf 217431) (lf 16798721298492) (lf 39129733)) (node (lf 60641959) (lf 8948670694709272) (lf 60641959) (lf 60641959)) (node (lf 15696546595972) (lf 28355620872) (lf 15696546595972) (lf 15696546595972)) (node (lf 28087851) (lf 12250870472716) (lf 28087851) (lf 28087851))) (node (node (lf 44906123) (lf 13424765463576) (lf 44906123) (lf 44906123)) (node (lf 8200149517) (lf 52465692) (lf 8200149517) (lf 8200149517)) (node (lf 30253879953) (lf 28362960932) (lf 30253879953) (lf 30253879953)) (node (lf 65399509) (lf 11702191019028) (lf 65399509) (lf 65399509))) (node (node (lf 14315164081288) (lf 17068650459190) (lf 14315164081288) (lf 14315164081288)) (node (lf 32795871380) (lf 25813876776) (lf 32795871380) (lf 32795871380)) (node (lf 47691) (lf 31193878584) (lf 47691) (lf 47691)) (node (lf 31769153) (lf 11429457447972) (lf 31769153) (lf 31769153))) (node (node (lf 12803069781130) (lf 8948394743058448) (lf 12803069781130) (lf 12803069781130)) (node (lf 21723960603692) (lf 25817546806) (lf 21723960603692) (lf 21723960603692)) (node (lf 124651) (lf 8174474916549640) (lf 124651) (lf 124651)) (node (lf 200999) (lf 16790399770666) (lf 200999) (lf 200999)))) (node (node (node (lf 18632199) (lf 204137) (lf 18632199) (lf 18632199)) (node (lf 14103629321) (lf 7472851201331224) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877872648) (lf 18815416332) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248621) (lf 16786373242892) (lf 62248621) (lf 62248621))) (node (node (lf 11839114384516) (lf 28496930844) (lf 11839114384516) (lf 11839114384516)) (node (lf 50157223) (lf 7048440515153950) (lf 50157223) (lf 50157223)) (node (lf 32939281045) (lf 28363481126) (lf 32939281045) (lf 32939281045)) (node (lf 66973367) (lf 22322116646) (lf 66973367) (lf 66973367))) (node (node (lf 9716662896962052) (lf 17481641819208) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 25683644055) (lf 8952246255009832) (lf 25683644055) (lf 25683644055)) (node (lf 108187) (lf 16247776925758) (lf 108187) (lf 108187)) (node (lf 200969) (lf 13491046998052) (lf 200969) (lf 200969))) (node (node (lf 7821947101064334) (lf 7894100523119632) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 34276212411) (lf 8950049647657018) (lf 34276212411) (lf 34276212411)) (node (lf 62247653) (lf 16236078462984) (lf 62247653) (lf 62247653)) (node (lf 197939) (lf 8176266186360874) (lf 197939) (lf 197939))))) (node (node (node (node (lf 9739) (lf 211265) (lf 15969252575280) (lf 9739)) (node (lf 15418974875792) (lf 11840162641944) (lf 15418974875792) (lf 15418974875792)) (node (lf 8740698673) (lf 30117249096) (lf 8740698673) (lf 8740698673)) (node (lf 62770855) (lf 12253578421260) (lf 62770855) (lf 62770855))) (node (node (lf 22722974343) (lf 213369) (lf 22722974343) (lf 22722974343)) (node (lf 31182900360) (lf 13216704909340) (lf 31182900360) (lf 31182900360)) (node (lf 54367883) (lf 28358766612) (lf 54367883) (lf 54367883)) (node (lf 66969295) (lf 21512089614) (lf 66969295) (lf 66969295))) (node (node (lf 7258857692533894) (lf 13770111881256) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20899323729960) (lf 7894102402167838) (lf 20899323729960) (lf 20899323729960)) (node (lf 126687) (lf 15349989276714) (lf 126687) (lf 126687)) (node (lf 130811) (lf 32791128112) (lf 130811) (lf 130811))) (node (node (lf 48049799) (lf 6765864145661968) (lf 48049799) (lf 48049799)) (node (lf 10985778093510680) (lf 7894516598079532) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 115297) (lf 11291504691208) (lf 115297) (lf 115297)) (node (lf 202005) (lf 8177090014781476) (lf 202005) (lf 202005)))) (node (node (node (lf 68101) (lf 210255) (lf 13494536666172) (lf 68101)) (node (lf 44386949) (lf 22588444696) (lf 44386949) (lf 44386949)) (node (lf 35395) (lf 14518635730952) (lf 35395) (lf 35395)) (node (lf 61197001) (lf 11426236222476) (lf 61197001) (lf 61197001))) (node (node (lf 7048439728771716) (lf 26210220048) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8200149547) (lf 17066889341980) (lf 8200149547) (lf 8200149547)) (node (lf 8389164117101710) (lf 58540088) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125557) (lf 13488094214158) (lf 125557) (lf 125557))) (node (node (lf 21647138445) (lf 15419380383788) (lf 21647138445) (lf 21647138445)) (node (lf 25146779283) (lf 23129511976) (lf 25146779283) (lf 25146779283)) (node (lf 59093717) (lf 31733897264) (lf 59093717) (lf 59093717)) (node (lf 64084188) (lf 25543343164) (lf 64084188) (lf 64084188))) (node (node (lf 14863981684872) (lf 5921851526102032) (lf 14863981684872) (lf 14863981684872)) (node (lf 33737762475) (lf 7895890987624492) (lf 33737762475) (lf 33737762475)) (node (lf 58987) (lf 7329637663262728) (lf 58987) (lf 58987)) (node (lf 213279) (lf 15965226039334) (lf 213279) (lf 213279)))) (node (node (node (lf 43326085) (lf 215387) (lf 43326085) (lf 43326085)) (node (lf 60640903) (lf 8738251655375896) (lf 60640903) (lf 60640903)) (node (lf 52792967) (lf 15971274248200) (lf 52792967) (lf 52792967)) (node (lf 62248619) (lf 14312462639116) (lf 62248619) (lf 62248619))) (node (node (lf 6047406603) (lf 14594741413912) (lf 6047406603) (lf 6047406603)) (node (lf 14645746213) (lf 54041628) (lf 14645746213) (lf 14645746213)) (node (lf 43603) (lf 14525353983012) (lf 43603) (lf 43603)) (node (lf 126583) (lf 19879981076) (lf 126583) (lf 126583))) (node (node (lf 13383187) (lf 13426116558906) (lf 13383187) (lf 13383187)) (node (lf 7664854567) (lf 8950047231737896) (lf 7664854567) (lf 7664854567)) (node (lf 63051) (lf 32804497464) (lf 63051) (lf 63051)) (node (lf 199555) (lf 11704335356964) (lf 199555) (lf 199555))) (node (node (lf 9998691925767188) (lf 23123220496) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740697655) (lf 8950598866604086) (lf 8740697655) (lf 8740697655)) (node (lf 100003) (lf 14311925768200) (lf 100003) (lf 100003)) (node (lf 214313) (lf 15965762908202) (lf 214313) (lf 214313)))) (node (node (node (lf 52236935) (lf 200045) (lf 52236935) (lf 52236935)) (node (lf 7661177353) (lf 34131213336) (lf 7661177353) (lf 7661177353)) (node (lf 31327621829) (lf 16246153205772) (lf 31327621829) (lf 31327621829)) (node (lf 122479) (lf 15961736378380) (lf 122479) (lf 122479))) (node (node (lf 73231) (lf 34142485532) (lf 73231) (lf 73231)) (node (lf 62750379) (lf 8948396622106654) (lf 62750379) (lf 62750379)) (node (lf 8599858840176788) (lf 29974097958) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 31779433) (lf 22858985514) (lf 31779433) (lf 31779433))) (node (node (lf 55915157) (lf 58820192) (lf 55915157) (lf 55915157)) (node (lf 16930540709014) (lf 7049404466883628) (lf 16930540709014) (lf 16930540709014)) (node (lf 8811378329097370) (lf 16383609986128) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 198925) (lf 16377276031012) (lf 198925) (lf 198925))) (node (node (lf 7824008685366414) (lf 25807585296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50691743) (lf 34140126266) (lf 50691743) (lf 50691743)) (node (lf 64346853) (lf 8177086256685064) (lf 64346853) (lf 64346853)) (node (lf 207155) (lf 23906509872) (lf 207155) (lf 207155))))) (node (node (node (node (lf 75397) (lf 222127) (lf 16248963387440) (lf 75397)) (node (lf 26147) (lf 13764315330584) (lf 26147) (lf 26147)) (node (lf 17071665) (lf 8952250549977160) (lf 17071665) (lf 17071665)) (node (lf 119401) (lf 15964430192652) (lf 119401) (lf 119401))) (node (node (lf 22720877189) (lf 199555) (lf 22720877189) (lf 22720877189)) (node (lf 10492234943190562) (lf 15415736553500) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14919441935) (lf 14527765717012) (lf 14919441935) (lf 14919441935)) (node (lf 62247633) (lf 5992632319232014) (lf 62247633) (lf 62247633))) (node (node (lf 10876100109) (lf 17477338463272) (lf 10876100109) (lf 10876100109)) (node (lf 10700453749739536) (lf 8950045889560606) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 126615) (lf 16383600024618) (lf 126615) (lf 126615)) (node (lf 66975475) (lf 14317583900722) (lf 66975475) (lf 66975475))) (node (node (lf 9855475836790792) (lf 8947295231422480) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8471737899) (lf 7261747651579948) (lf 8471737899) (lf 8471737899)) (node (lf 30255981217) (lf 12253577372680) (lf 30255981217) (lf 30255981217)) (node (lf 211225) (lf 11704603792422) (lf 211225) (lf 211225)))) (node (node (node (lf 18092549) (lf 221519) (lf 14319978842172) (lf 18092549)) (node (lf 8033879178167428) (lf 6415395885439000) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 100933) (lf 28361953288) (lf 100933) (lf 100933)) (node (lf 65393321) (lf 11701116228620) (lf 65393321) (lf 65393321))) (node (node (lf 11279883) (lf 13424763366416) (lf 11279883) (lf 11279883)) (node (lf 6051088909) (lf 15418152481820) (lf 6051088909) (lf 6051088909)) (node (lf 13040393745) (lf 31197053032) (lf 13040393745) (lf 13040393745)) (node (lf 65399539) (lf 16374323247118) (lf 65399539) (lf 65399539))) (node (node (lf 28093784719) (lf 17480964701228) (lf 28093784719) (lf 28093784719)) (node (lf 47008405) (lf 24471694376) (lf 47008405) (lf 47008405)) (node (lf 59093705) (lf 14527773581362) (lf 59093705) (lf 59093705)) (node (lf 17557085609182) (lf 31717382204) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 8141339) (lf 8736601314180112) (lf 8141339) (lf 8141339)) (node (lf 17205419660442) (lf 8952246791880748) (lf 17205419660442) (lf 17205419660442)) (node (lf 118501) (lf 11425701448712) (lf 118501) (lf 118501)) (node (lf 220447) (lf 12254897004586) (lf 220447) (lf 220447)))) (node (node (node (lf 51726981) (lf 215393) (lf 51726981) (lf 51726981)) (node (lf 7661178405) (lf 25004373016) (lf 7661178405) (lf 7661178405)) (node (lf 8106588688450694) (lf 15346491738124) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8812479994762410) (lf 16786373238796) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9431338016052228) (lf 26213891100) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 31855040165) (lf 66649116) (lf 31855040165) (lf 31855040165)) (node (lf 124627) (lf 15352403632164) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 22053675044) (lf 33353271) (lf 33353271))) (node (node (lf 47000211) (lf 17479754382394) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091158) (lf 8950596987555880) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113363) (lf 28374507580) (lf 113363) (lf 113363)) (node (lf 203659) (lf 6907841270010916) (lf 203659) (lf 203659))) (node (node (lf 10069194215795726) (lf 8948669620967440) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062723127) (lf 33333768246) (lf 17062723127) (lf 17062723127)) (node (lf 27576901) (lf 7330599735944200) (lf 27576901) (lf 27576901)) (node (lf 204075) (lf 13491852310570) (lf 204075) (lf 204075)))) (node (node (node (lf 52252295) (lf 209261) (lf 52252295) (lf 52252295)) (node (lf 14107828777) (lf 8952244107526168) (lf 14107828777) (lf 14107828777)) (node (lf 29180138121) (lf 14522126978062) (lf 29180138121) (lf 29180138121)) (node (lf 25168269069390) (lf 7331837223405580) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 9505144613903882) (lf 13424767036446) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 62738063) (lf 23126890526) (lf 62738063) (lf 62738063)) (node (lf 42567) (lf 14526159816742) (lf 42567) (lf 42567)) (node (lf 6777679273082794040) (lf 15965777612842) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6565395) (lf 15421659725908) (lf 6565395) (lf 6565395)) (node (lf 8739122729) (lf 7893829403307052) (lf 8739122729) (lf 8739122729)) (node (lf 24422941) (lf 5779876012365832) (lf 24422941) (lf 24422941)) (node (lf 208141) (lf 16239836557348) (lf 208141) (lf 208141))) (node (node (lf 25946308241) (lf 26881331216) (lf 25946308241) (lf 25946308241)) (node (lf 25684700831) (lf 8741142436823098) (lf 25684700831) (lf 25684700831)) (node (lf 64342693) (lf 11014211902476) (lf 64342693) (lf 64342693)) (node (lf 198969) (lf 27938287664) (lf 198969) (lf 198969))))) (node (node (node (node (lf 75399) (lf 204101) (lf 8316592432643122) (lf 75399)) (node (lf 91811) (lf 17475181230104) (lf 91811) (lf 91811)) (node (lf 17068593) (lf 30120394836) (lf 17068593) (lf 17068593)) (node (lf 12674634408824872) (lf 11288799365132) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 27017945737) (lf 211867) (lf 27017945737) (lf 27017945737)) (node (lf 49109675) (lf 12804923349020) (lf 49109675) (lf 49109675)) (node (lf 6020685853485732878) (lf 16795911120916) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62509264) (lf 6696457205206030) (lf 62509264) (lf 62509264))) (node (node (lf 6581131785) (lf 13426112888876) (lf 6581131785) (lf 6581131785)) (node (lf 10774259140674578) (lf 34132786206) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 31765077) (lf 58486832) (lf 31765077) (lf 31765077)) (node (lf 65918651) (lf 41973816) (lf 65918651) (lf 65918651))) (node (node (lf 9857679021582344) (lf 12526286288912) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5660817894048293914) (lf 27693980716) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 15491736379552) (lf 14315161690120) (lf 15491736379552) (lf 15491736379552)) (node (lf 218393) (lf 14315952300070) (lf 218393) (lf 218393)))) (node (node (node (lf 9710085) (lf 214357) (lf 15970863194172) (lf 9710085)) (node (lf 10351220159693830) (lf 7259820821862424) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 15696547384002) (lf 14522662278152) (lf 15696547384002) (lf 15696547384002)) (node (lf 29153899) (lf 8174475453420556) (lf 29153899) (lf 29153899))) (node (node (lf 53287563) (lf 15415078076432) (lf 53287563) (lf 53287563)) (node (lf 14641550861) (lf 14182002491420) (lf 14641550861) (lf 14641550861)) (node (lf 54894281) (lf 14522669618212) (lf 54894281) (lf 54894281)) (node (lf 65399525) (lf 5992633124538388) (lf 65399525) (lf 65399525))) (node (node (lf 28093784713) (lf 14594749278262) (lf 28093784713) (lf 28093784713)) (node (lf 46745748) (lf 6768203829113896) (lf 46745748) (lf 46745748)) (node (lf 56988313) (lf 58488888) (lf 56988313) (lf 56988313)) (node (lf 8989227831901374) (lf 16248977021032) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 41760395) (lf 6766963657297936) (lf 41760395) (lf 41760395)) (node (lf 8740173341) (lf 25012237366) (lf 8740173341) (lf 8740173341)) (node (lf 117411) (lf 11700577260552) (lf 117411) (lf 117411)) (node (lf 204069) (lf 14316489170986) (lf 204069) (lf 204069)))) (node (node (node (lf 10228231) (lf 209251) (lf 10228231) (lf 10228231)) (node (lf 6587436553) (lf 25809682456) (lf 6587436553) (lf 6587436553)) (node (lf 10890807817) (lf 29967278092) (lf 10890807817) (lf 10890807817)) (node (lf 48883881004) (lf 13487825776652) (lf 48883881004) (lf 48883881004))) (node (node (lf 23257750155) (lf 26221245468) (lf 23257750155) (lf 23257750155)) (node (lf 31720821924) (lf 17484844941340) (lf 31720821924) (lf 31720821924)) (node (lf 6128138514200037396) (lf 16247770109988) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400503) (lf 15964972306468) (lf 65400503) (lf 65400503))) (node (node (lf 11416121877) (lf 17068653080640) (lf 11416121877) (lf 11416121877)) (node (lf 25683650215) (lf 34135407656) (lf 25683650215) (lf 25683650215)) (node (lf 128735) (lf 31733897276) (lf 128735) (lf 128735)) (node (lf 207763) (lf 8385584908751908) (lf 207763) (lf 207763))) (node (node (lf 5155429569463331854) (lf 8738250581634064) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 8952248134058038) (lf 17062196767) (lf 17062196767)) (node (lf 28625445) (lf 13074970474504) (lf 28625445) (lf 28625445)) (node (lf 201009) (lf 16378081343530) (lf 201009) (lf 201009)))) (node (node (node (lf 5509489161) (lf 218023) (lf 5509489161) (lf 5509489161)) (node (lf 22726658697) (lf 13215362726940) (lf 22726658697) (lf 22726658697)) (node (lf 7614145052117128) (lf 28357195790) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66969319) (lf 8317824282959884) (lf 66969319) (lf 66969319))) (node (node (lf 38084231) (lf 14594742986782) (lf 38084231) (lf 38084231)) (node (lf 31988468878) (lf 6556821374921758) (lf 31988468878) (lf 31988468878)) (node (lf 114393) (lf 16795915839526) (lf 114393) (lf 114393)) (node (lf 33484826840) (lf 41971760) (lf 33484826840) (lf 33484826840))) (node (node (lf 40185491) (lf 17072546181216) (lf 40185491) (lf 40185491)) (node (lf 16255315497) (lf 25009615916) (lf 16255315497) (lf 16255315497)) (node (lf 49759) (lf 9638996088840) (lf 49759) (lf 49759)) (node (lf 208143) (lf 14315683870756) (lf 208143) (lf 208143))) (node (node (lf 30241272465) (lf 28491950096) (lf 30241272465) (lf 30241272465)) (node (lf 34275686047) (lf 7895069038252096) (lf 34275686047) (lf 34275686047)) (node (lf 27577895) (lf 5991532539160588) (lf 27577895) (lf 27577895)) (node (lf 208185) (lf 25517652016) (lf 208185) (lf 208185)))))) (node (node (node (node (node (lf 5637) (lf 203069) (lf 31972685872) (lf 5637)) (node (lf 15418974878872) (lf 8952243033784336) (lf 15418974878872) (lf 15418974878872)) (node (lf 8950050334534814) (lf 33336389696) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 64869095) (lf 11428944694284) (lf 64869095) (lf 64869095))) (node (node (lf 4758337232222555140) (lf 209269) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31182900388) (lf 17475986537500) (lf 31182900388) (lf 31182900388)) (node (lf 104011) (lf 14522665423892) (lf 104011) (lf 104011)) (node (lf 122575) (lf 11703823127566) (lf 122575) (lf 122575))) (node (node (lf 54337163) (lf 13424769657896) (lf 54337163) (lf 54337163)) (node (lf 8737020433) (lf 8949358694788126) (lf 8737020433) (lf 8737020433)) (node (lf 126675) (lf 28364535850) (lf 126675) (lf 126675)) (node (lf 33355371) (lf 31180509232) (lf 33355371) (lf 33355371))) (node (node (lf 48049811) (lf 17488084270200) (lf 48049811) (lf 48049811)) (node (lf 16255308313) (lf 25814925356) (lf 16255308313) (lf 16255308313)) (node (lf 114383) (lf 9776435043336) (lf 114383) (lf 114383)) (node (lf 212243) (lf 7331840444631076) (lf 212243) (lf 212243)))) (node (node (node (lf 83603) (lf 214345) (lf 31703726136) (lf 83603)) (node (lf 10280713976038404) (lf 6415121007530008) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50691232) (lf 34156379256) (lf 50691232) (lf 50691232)) (node (lf 33481412297) (lf 8314800625960972) (lf 33481412297) (lf 33481412297))) (node (node (lf 7048438653193348) (lf 209281) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8245948021818506) (lf 47737884) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 7825252091006094) (lf 55394352) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349875) (lf 19074674702) (lf 64349875) (lf 64349875))) (node (node (lf 9575653213215756) (lf 14591657289772) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 49112723) (lf 8952244912832542) (lf 49112723) (lf 49112723)) (node (lf 31765065) (lf 31193878576) (lf 31765065) (lf 31765065)) (node (lf 65661148) (lf 31717382200) (lf 65661148) (lf 65661148))) (node (node (lf 11015690987656) (lf 15412515321872) (lf 11015690987656) (lf 11015690987656)) (node (lf 25684694683) (lf 7895478670761004) (lf 25684694683) (lf 25684694683)) (node (lf 51747) (lf 11288262494216) (lf 51747) (lf 51747)) (node (lf 217373) (lf 13078997006374) (lf 217373) (lf 217373)))) (node (node (node (lf 43324037) (lf 221527) (lf 16386939738172) (lf 43324037)) (node (lf 31052354215) (lf 6767926803721240) (lf 31052354215) (lf 31052354215)) (node (lf 20746823) (lf 29966233608) (lf 20746823) (lf 20746823)) (node (lf 62773995) (lf 18805186572) (lf 62773995) (lf 62773995))) (node (node (lf 53302923) (lf 13216056901656) (lf 53302923) (lf 53302923)) (node (lf 14645748269) (lf 15420031537180) (lf 14645748269) (lf 14645748269)) (node (lf 54891153) (lf 29973573668) (lf 54891153) (lf 54891153)) (node (lf 64342741) (lf 19878928404) (lf 64342741) (lf 64342741))) (node (node (lf 14315164080264) (lf 17479217511478) (lf 14315164080264) (lf 14315164080264)) (node (lf 64047252) (lf 7261197358891048) (lf 64047252) (lf 64047252)) (node (lf 47643) (lf 31197024312) (lf 47643) (lf 47643)) (node (lf 51572699200) (lf 11429459545124) (lf 51572699200) (lf 51572699200))) (node (node (lf 8194894349) (lf 6415394811697168) (lf 8194894349) (lf 8194894349)) (node (lf 21723557156892) (lf 8738942876680246) (lf 21723557156892) (lf 21723557156892)) (node (lf 120515) (lf 18268315656) (lf 120515) (lf 120515)) (node (lf 202023) (lf 8315766725174314) (lf 202023) (lf 202023)))) (node (node (node (lf 37556871) (lf 207209) (lf 37556871) (lf 37556871)) (node (lf 7663276581) (lf 28494047256) (lf 7663276581) (lf 7663276581)) (node (lf 31327621831) (lf 29967284236) (lf 31327621831) (lf 31327621831)) (node (lf 121573) (lf 13075507345420) (lf 121573) (lf 121573))) (node (node (lf 23123270282) (lf 28505319452) (lf 23123270282) (lf 23123270282)) (node (lf 44912271) (lf 22590017566) (lf 44912271) (lf 44912271)) (node (lf 8600134121530564) (lf 29974093862) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64868023) (lf 15965240741926) (lf 64868023) (lf 64868023))) (node (node (lf 40184467) (lf 54101582) (lf 40184467) (lf 40184467)) (node (lf 33201942183) (lf 8953895522463784) (lf 33201942183) (lf 33201942183)) (node (lf 128715) (lf 16383605267518) (lf 128715) (lf 128715)) (node (lf 201993) (lf 14315683864612) (lf 201993) (lf 201993))) (node (node (lf 7824008820896918) (lf 8738525459543056) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50691767) (lf 28502960186) (lf 50691767) (lf 50691767)) (node (lf 64344805) (lf 16373517940744) (lf 64344805) (lf 64344805)) (node (lf 199987) (lf 8177090820087850) (lf 199987) (lf 199987))))) (node (node (node (node (lf 4650039322884967428) (lf 213313) (lf 16244131530800) (lf 4650039322884967428)) (node (lf 18979) (lf 12527360030744) (lf 18979) (lf 18979)) (node (lf 17071677) (lf 33338486856) (lf 17071677) (lf 17071677)) (node (lf 64868007) (lf 21511565324) (lf 64868007) (lf 64868007))) (node (node (lf 27017941639) (lf 214393) (lf 27017941639) (lf 27017941639)) (node (lf 31182899336) (lf 13766462820380) (lf 31182899336) (lf 31182899336)) (node (lf 16108059722890) (lf 28358768660) (lf 16108059722890) (lf 16108059722890)) (node (lf 62773993) (lf 21512091662) (lf 62773993) (lf 62773993))) (node (node (lf 74257) (lf 15415754145832) (lf 74257) (lf 74257)) (node (lf 20897309151248) (lf 8738527338591262) (lf 20897309151248) (lf 20897309151248)) (node (lf 114327) (lf 14526160865322) (lf 114327) (lf 114327)) (node (lf 128755) (lf 23932727346) (lf 128755) (lf 128755))) (node (node (lf 6414433838244998) (lf 20438855696) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10985779033821208) (lf 8738941534502956) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 12391577405141072) (lf 11428943645704) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 205077) (lf 8317827504185380) (lf 205077) (lf 205077)))) (node (node (node (lf 3412485) (lf 213327) (lf 14319173532732) (lf 3412485)) (node (lf 60117669) (lf 7470652178059288) (lf 60117669) (lf 60117669)) (node (lf 101059) (lf 15343269451784) (lf 101059) (lf 101059)) (node (lf 61196969) (lf 11426239368204) (lf 61196969) (lf 61196969))) (node (node (lf 71179) (lf 13421542128656) (lf 71179) (lf 71179)) (node (lf 6588487181) (lf 17479207775260) (lf 6588487181) (lf 6588487181)) (node (lf 107089) (lf 58540092) (lf 107089) (lf 107089)) (node (lf 25579782202468) (lf 14312731080718) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 28089589389) (lf 17065558470700) (lf 28089589389) (lf 28089589389)) (node (lf 32664022707) (lf 6556822717099048) (lf 32664022707) (lf 32664022707)) (node (lf 56994505) (lf 28366630962) (lf 56994505) (lf 56994505)) (node (lf 130687) (lf 26348652604) (lf 130687) (lf 130687))) (node (node (lf 14864921996424) (lf 6062589015505936) (lf 14864921996424) (lf 14864921996424)) (node (lf 13081846043802) (lf 8740315924047916) (lf 13081846043802) (lf 13081846043802)) (node (lf 58947) (lf 8174062599686152) (lf 58947) (lf 58947)) (node (lf 215327) (lf 16240104994854) (lf 215327) (lf 215327)))) (node (node (node (lf 51714693) (lf 207763) (lf 51714693) (lf 51714693)) (node (lf 8104935117636742) (lf 8949357889481752) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 60661447) (lf 16383591111688) (lf 60661447) (lf 60661447)) (node (lf 62772907) (lf 15961736372236) (lf 62772907) (lf 62772907))) (node (node (lf 6044260869) (lf 15415080173592) (lf 6044260869) (lf 6044260869)) (node (lf 14641547789) (lf 55617564) (lf 14641547789) (lf 14641547789)) (node (lf 42515) (lf 15349987703844) (lf 42515) (lf 42515)) (node (lf 33354359) (lf 16237689075732) (lf 33354359) (lf 33354359))) (node (node (lf 4938833749578622995) (lf 51213370) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8470687271) (lf 26887622696) (lf 8470687271) (lf 8470687271)) (node (lf 38427) (lf 28369779772) (lf 38427) (lf 38427)) (node (lf 199939) (lf 11704337454116) (lf 199939) (lf 199939))) (node (node (lf 9998691925767180) (lf 7259819748120592) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8740697631) (lf 27696602166) (lf 8740697631) (lf 8740697631)) (node (lf 8530729332999330) (lf 15961199501320) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197931) (lf 16240641863722) (lf 197931) (lf 197931)))) (node (node (node (lf 39657095) (lf 203117) (lf 39657095) (lf 39657095)) (node (lf 14107824677) (lf 7895888303269912) (lf 14107824677) (lf 14107824677)) (node (lf 28104297097) (lf 14519711049742) (lf 28104297097) (lf 28104297097)) (node (lf 25168269071462) (lf 16236615333900) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 10611335695) (lf 11841668929566) (lf 10611335695) (lf 10611335695)) (node (lf 62740111) (lf 6415396690745374) (lf 62740111) (lf 62740111)) (node (lf 8600133718083732) (lf 28363487270) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31779385) (lf 22858987562) (lf 31779385) (lf 31779385))) (node (node (lf 55913093) (lf 65095288) (lf 55913093) (lf 55913093)) (node (lf 16929599868054) (lf 24472742956) (lf 16929599868054) (lf 16929599868054)) (node (lf 113245) (lf 16795926849616) (lf 113245) (lf 113245)) (node (lf 199949) (lf 16789594464292) (lf 199949) (lf 199949))) (node (node (lf 21650813585) (lf 7894512839983120) (lf 21650813585) (lf 21650813585)) (node (lf 66945727) (lf 7895892866672698) (lf 66945727) (lf 66945727)) (node (lf 62245573) (lf 8317823746088968) (lf 62245573) (lf 62245573)) (node (lf 210231) (lf 15757360) (lf 210231) (lf 210231))))) (node (node (node (node (lf 83589) (lf 198981) (lf 16798721298480) (lf 83589)) (node (lf 84643) (lf 39860248) (lf 84643) (lf 84643)) (node (lf 8740172337) (lf 28508203086) (lf 8740172337) (lf 8740172337)) (node (lf 16267907625) (lf 16239308101644) (lf 16267907625) (lf 16267907625))) (node (node (lf 22722974341) (lf 201607) (lf 22722974341) (lf 22722974341)) (node (lf 10492233063875594) (lf 17065010286620) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14918915655) (lf 15971277393940) (lf 14918915655) (lf 14918915655)) (node (lf 62511336) (lf 11289065703438) (lf 62511336) (lf 62511336))) (node (node (lf 6581132809) (lf 12530072972332) (lf 6581132809) (lf 6581132809)) (node (lf 91699) (lf 28495620126) (lf 91699) (lf 91699)) (node (lf 8670640303869078) (lf 16795916888106) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975467) (lf 15966851354674) (lf 66975467) (lf 66975467))) (node (node (lf 9857674860046344) (lf 10877012555792) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8202774059) (lf 7895066353897516) (lf 8202774059) (lf 8202774059)) (node (lf 15491736383696) (lf 21510516744) (lf 15491736383696) (lf 15491736383696)) (node (lf 213273) (lf 11704606938150) (lf 213273) (lf 213273)))) (node (node (node (lf 5511685) (lf 209233) (lf 15969252575292) (lf 5511685)) (node (lf 85543) (lf 6767239608948760) (lf 85543) (lf 85543)) (node (lf 11406618186253316) (lf 14521856968712) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 61182633) (lf 11701117277196) (lf 61182633) (lf 61182633))) (node (node (lf 37558923) (lf 13216054804496) (lf 37558923) (lf 37558923)) (node (lf 14641550885) (lf 17067426214940) (lf 14641550885) (lf 14641550885)) (node (lf 13040390673) (lf 31999213678) (lf 13040390673) (lf 13040390673)) (node (lf 65399539) (lf 21513658388) (lf 65399539) (lf 65399539))) (node (node (lf 21647137417) (lf 13426115510326) (lf 21647137417) (lf 21647137417)) (node (lf 64317093) (lf 7471616398224424) (lf 64317093) (lf 64317093)) (node (lf 65389273) (lf 15971285258290) (lf 65389273) (lf 65389273)) (node (lf 17557085600958) (lf 31985818684) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 15481371) (lf 8947707548285968) (lf 15481371) (lf 15481371)) (node (lf 17205014647962) (lf 8953896059334700) (lf 17205014647962) (lf 17205014647962)) (node (lf 120549) (lf 11425702497288) (lf 120549) (lf 120549)) (node (lf 198949) (lf 22831718442) (lf 198949) (lf 198949)))) (node (node (node (lf 6907426824589445) (lf 220075) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5513169417) (lf 8738526533284888) (lf 5513169417) (lf 5513169417)) (node (lf 102985) (lf 14522663326732) (lf 102985) (lf 102985)) (node (lf 48883881060) (lf 12250873095180) (lf 48883881060) (lf 48883881060))) (node (node (lf 9432437527680004) (lf 26217568284) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 31855040141) (lf 17482429013020) (lf 31855040141) (lf 31855040141)) (node (lf 108179) (lf 15971281588260) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 12254120535076) (lf 65400563) (lf 65400563))) (node (node (lf 7400970914441363) (lf 50415168) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619149531696150) (lf 28498241576) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 113355) (lf 29985120316) (lf 113355) (lf 113355)) (node (lf 204035) (lf 7330053738222628) (lf 204035) (lf 204035))) (node (node (lf 10069198377858070) (lf 6767925729979408) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062723103) (lf 34139077686) (lf 17062723103) (lf 17062723103)) (node (lf 27576869) (lf 18269368328) (lf 27576869) (lf 27576869)) (node (lf 207147) (lf 14316489177130) (lf 207147) (lf 207147)))) (node (node (node (lf 6977933276680327) (lf 197999) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14105727497) (lf 11566088993820) (lf 14105727497) (lf 14105727497)) (node (lf 31327621769) (lf 14522663851022) (lf 31327621769) (lf 31327621769)) (node (lf 66969323) (lf 8176262159829004) (lf 66969323) (lf 66969323))) (node (node (lf 9505144613903878) (lf 13425303909406) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 62750351) (lf 7893140329486366) (lf 62750351) (lf 62750351)) (node (lf 36375) (lf 15971282112550) (lf 36375) (lf 36375)) (node (lf 33485089513) (lf 16240655521834) (lf 33485089513) (lf 33485089513))) (node (node (lf 8139287) (lf 15421668114516) (lf 8139287) (lf 8139287)) (node (lf 8739122713) (lf 8738254339730476) (lf 8739122713) (lf 8739122713)) (node (lf 59095765) (lf 5990982246471688) (lf 59095765) (lf 59095765)) (node (lf 197903) (lf 16789594468388) (lf 197903) (lf 197903))) (node (node (lf 30241275537) (lf 7895062595801104) (lf 30241275537) (lf 30241275537)) (node (lf 34275686071) (lf 8952248670928954) (lf 34275686071) (lf 34275686071)) (node (lf 60132005) (lf 9776968768524) (lf 60132005) (lf 60132005)) (node (lf 201017) (lf 31165804592) (lf 201017) (lf 201017))))) (node (node (node (node (lf 99975) (lf 206149) (lf 25517652024) (lf 99975)) (node (lf 84517) (lf 6766277536267288) (lf 84517) (lf 84517)) (node (lf 11263474171670576) (lf 33341632596) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 12674634408300584) (lf 11288800413708) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 27022140041) (lf 219519) (lf 27022140041) (lf 27022140041)) (node (lf 45438603) (lf 45111324) (lf 45438603) (lf 45438603)) (node (lf 6020685853485730830) (lf 29973626916) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 61984976) (lf 11701382566926) (lf 61984976) (lf 61984976))) (node (node (lf 10876099081) (lf 13767023562796) (lf 10876099081) (lf 10876099081)) (node (lf 10774259677545490) (lf 7895889108576286) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 23374361) (lf 55343152) (lf 23374361) (lf 23374361)) (node (lf 65923821) (lf 25543343160) (lf 65923821) (lf 65923821))) (node (node (lf 21649239689) (lf 12801165244432) (lf 21649239689) (lf 21649239689)) (node (lf 5660817894048289818) (lf 28499290156) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 15491735330976) (lf 15964429144072) (lf 15491735330976) (lf 15491735330976)) (node (lf 220441) (lf 15965226033190) (lf 220441) (lf 220441)))) (node (node (node (lf 18098693) (lf 221525) (lf 16245742149692) (lf 18098693)) (node (lf 5299825683971458054) (lf 7470927055968280) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14595424355460) (lf 28355616776) (lf 14595424355460) (lf 14595424355460)) (node (lf 28628523) (lf 8315212942824460) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 15419373043728) (lf 40705675) (lf 40705675)) (node (lf 8200149541) (lf 15418957791260) (lf 8200149541) (lf 8200149541)) (node (lf 59089615) (lf 15347303339044) (lf 59089615) (lf 59089615)) (node (lf 65399509) (lf 11289874155540) (lf 65399509) (lf 65399509))) (node (node (lf 11014615144584) (lf 15417633194038) (lf 11014615144584) (lf 11014615144584)) (node (lf 64054436) (lf 7894103744345128) (lf 64054436) (lf 64054436)) (node (lf 65385113) (lf 28369779768) (lf 65385113) (lf 65385113)) (node (lf 33354337) (lf 16386415975528) (lf 33354337) (lf 33354337))) (node (node (lf 49102491) (lf 22586347536) (lf 49102491) (lf 49102491)) (node (lf 8202770973) (lf 7894105623393334) (lf 8202770973) (lf 8202770973)) (node (lf 120551) (lf 11700580406280) (lf 120551) (lf 120551)) (node (lf 207141) (lf 15965762904106) (lf 207141) (lf 207141)))) (node (node (node (lf 10231303) (lf 199017) (lf 10231303) (lf 10231303)) (node (lf 14105727527) (lf 7472301445513240) (lf 14105727527) (lf 14105727527)) (node (lf 14112033289) (lf 28356669452) (lf 14112033289) (lf 14112033289)) (node (lf 48883877932) (lf 14312462643212) (lf 48883877932) (lf 48883877932))) (node (node (lf 23257750149) (lf 26222821404) (lf 23257750149) (lf 23257750149)) (node (lf 16241060825228) (lf 17488066179100) (lf 16241060825228) (lf 16241060825228)) (node (lf 6128983214411523092) (lf 16383598451748) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973427) (lf 16239850215460) (lf 66973427) (lf 66973427))) (node (node (lf 11416119813) (lf 17480969944128) (lf 11416119813) (lf 11416119813)) (node (lf 33201942195) (lf 7895478133890088) (lf 33201942195) (lf 33201942195)) (node (lf 114331) (lf 31999188028) (lf 114331) (lf 114331)) (node (lf 209815) (lf 12254091698212) (lf 209815) (lf 209815))) (node (node (lf 21650812559) (lf 8949356815739920) (lf 21650812559) (lf 21650812559)) (node (lf 17062194719) (lf 25818595386) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 13487288907784) (lf 30722629) (lf 30722629)) (node (lf 203057) (lf 16790399776810) (lf 203057) (lf 203057)))) (node (node (node (lf 9804456457) (lf 199029) (lf 9804456457) (lf 9804456457)) (node (lf 31317118629) (lf 13765120637980) (lf 31317118629) (lf 31317118629)) (node (lf 8177095005538440) (lf 14525348215822) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62770895) (lf 8319473550413836) (lf 62770895) (lf 62770895))) (node (node (lf 41755279) (lf 15415081746462) (lf 41755279) (lf 41755279)) (node (lf 31993713806) (lf 6767927609027614) (lf 31993713806) (lf 31993713806)) (node (lf 111303) (lf 28364529706) (lf 111303) (lf 111303)) (node (lf 17144231350488) (lf 41973808) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41759383) (lf 17484844941347) (lf 41759383) (lf 41759383)) (node (lf 16255315481) (lf 7894104281216044) (lf 16255315481) (lf 16255315481)) (node (lf 48719) (lf 7327988395808776) (lf 48719) (lf 48719)) (node (lf 211217) (lf 15964957603876) (lf 211217) (lf 211217))) (node (node (lf 30249665177) (lf 30102568976) (lf 30249665177) (lf 30249665177)) (node (lf 50163359) (lf 8739493974675520) (lf 50163359) (lf 50163359)) (node (lf 29150791) (lf 10189285632012) (lf 29150791) (lf 29150791)) (node (lf 210235) (lf 26324531248) (lf 210235) (lf 210235)))))) (node (node (node (node (node (lf 5639) (lf 205117) (lf 32779565104) (lf 5639)) (node (lf 15418974878864) (lf 8953892301238288) (lf 15418974878864) (lf 15418974878864)) (node (lf 98881) (lf 34141699136) (lf 98881) (lf 98881)) (node (lf 61198023) (lf 11703822603276) (lf 61198023) (lf 61198023))) (node (node (lf 20573393543) (lf 203659) (lf 20573393543) (lf 20573393543)) (node (lf 15965644998792) (lf 12529507520540) (lf 15965644998792) (lf 15965644998792)) (node (lf 20747787) (lf 28358762516) (lf 20747787) (lf 20747787)) (node (lf 66969323) (lf 21512085518) (lf 66969323) (lf 66969323))) (node (node (lf 41754247) (lf 13216730873896) (lf 41754247) (lf 41754247)) (node (lf 8737018385) (lf 6768202486936606) (lf 8737018385) (lf 8737018385)) (node (lf 108183) (lf 29975148586) (lf 108183) (lf 108183)) (node (lf 33355323) (lf 31717382192) (lf 33355323) (lf 33355323))) (node (node (lf 41758343) (lf 10464695169040) (lf 41758343) (lf 41758343)) (node (lf 10981929802813464) (lf 7261197895761964) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 130783) (lf 7328125834763272) (lf 130783) (lf 130783)) (node (lf 198933) (lf 8176265381054500) (lf 198933) (lf 198933)))) (node (node (node (lf 99987) (lf 216393) (lf 31972685880) (lf 99987)) (node (lf 10280714512909316) (lf 6555858496933912) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 50691232) (lf 8741145926484052) (lf 50691232) (lf 50691232)) (node (lf 33481412265) (lf 8596275604768780) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048439726935172) (lf 13420736819216) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 88621) (lf 14592978742300) (lf 88621) (lf 88621)) (node (lf 8389164252632206) (lf 58540080) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64874163) (lf 13075775778830) (lf 64874163) (lf 64874163))) (node (node (lf 9575653213215752) (lf 14594746656812) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 63796915) (lf 6556135522326568) (lf 63796915) (lf 63796915)) (node (lf 23368217) (lf 31197024304) (lf 23368217) (lf 23368217)) (node (lf 65657052) (lf 31985818680) (lf 65657052) (lf 65657052))) (node (node (lf 7610840062175368) (lf 17061789054992) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 33738815147) (lf 8739903607184428) (lf 33738815147) (lf 33738815147)) (node (lf 54887) (lf 11288263542792) (lf 54887) (lf 54887)) (node (lf 220445) (lf 13491315439654) (lf 220445) (lf 220445)))) (node (node (node (lf 51712645) (lf 210267) (lf 16799258171452) (lf 51712645)) (node (lf 48057991) (lf 24467500056) (lf 48057991) (lf 48057991)) (node (lf 54366919) (lf 28355622920) (lf 54366919) (lf 54366919)) (node (lf 65919723) (lf 18806235148) (lf 65919723) (lf 65919723))) (node (node (lf 7118946179815563) (lf 42807320) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600461) (lf 17069305270300) (lf 14642600461) (lf 14642600461)) (node (lf 59089553) (lf 28362962980) (lf 59089553) (lf 59089553)) (node (lf 125669) (lf 19879976980) (lf 125669) (lf 125669))) (node (node (lf 75283) (lf 17480967322678) (lf 75283) (lf 75283)) (node (lf 93751) (lf 7894516061208616) (lf 93751) (lf 93751)) (node (lf 42571) (lf 31730751544) (lf 42571) (lf 42571)) (node (lf 51571114048) (lf 11429460593700) (lf 51571114048) (lf 51571114048))) (node (node (lf 9996488740972556) (lf 6556132301101072) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 21723960596508) (lf 8950049110786102) (lf 21723960596508) (lf 21723960596508)) (node (lf 120483) (lf 18269364232) (lf 120483) (lf 120483)) (node (lf 204071) (lf 22832771114) (lf 204071) (lf 204071)))) (node (node (node (lf 39654023) (lf 209257) (lf 39654023) (lf 39654023)) (node (lf 6587435529) (lf 30104666136) (lf 6587435529) (lf 6587435529)) (node (lf 28104298121) (lf 15349981412364) (lf 28104298121) (lf 28104298121)) (node (lf 121517) (lf 13487825778700) (lf 121517) (lf 121517))) (node (node (lf 23122482308) (lf 30115938332) (lf 23122482308) (lf 23122482308)) (node (lf 62740135) (lf 7892865451577374) (lf 62740135) (lf 62740135)) (node (lf 7755433910044820) (lf 14523743888422) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8953906156129462) (lf 22858981418) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 55913107) (lf 55658068) (lf 55913107) (lf 55913107)) (node (lf 13081309170838) (lf 6556823253969964) (lf 13081309170838) (lf 13081309170838)) (node (lf 104091) (lf 16795922131006) (lf 104091) (lf 104091)) (node (lf 206089) (lf 15964957597732) (lf 206089) (lf 206089))) (node (node (lf 7824008820896910) (lf 8949631693648912) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954184863) (lf 30113579066) (lf 25954184863) (lf 25954184863)) (node (lf 61196997) (lf 7331424369671176) (lf 61196997) (lf 61196997)) (node (lf 202035) (lf 8319477576945706) (lf 202035) (lf 202035))))) (node (node (node (node (lf 69253) (lf 215361) (lf 15970863194160) (lf 69253)) (node (lf 20003) (lf 12802238986264) (lf 20003) (lf 20003)) (node (lf 8740696625) (lf 34143796296) (lf 8740696625) (lf 8740696625)) (node (lf 60657319) (lf 21511567372) (lf 60657319) (lf 60657319))) (node (node (lf 27022135943) (lf 215971) (lf 27022135943) (lf 27022135943)) (node (lf 87595) (lf 44060700) (lf 87595) (lf 87595)) (node (lf 106063) (lf 14525349788692) (lf 106063) (lf 106063)) (node (lf 62773969) (lf 14315163262990) (lf 62773969) (lf 62773969))) (node (node (lf 2285640201) (lf 15419379335208) (lf 2285640201) (lf 2285640201)) (node (lf 20899323729936) (lf 8949633572697118) (lf 20899323729936) (lf 20899323729936)) (node (lf 126663) (lf 15971283161130) (lf 126663) (lf 126663)) (node (lf 128747) (lf 23932729394) (lf 128747) (lf 128747))) (node (node (lf 78361) (lf 7891764060893200) (lf 78361) (lf 78361)) (node (lf 95803) (lf 8950047768608812) (lf 95803) (lf 95803)) (node (lf 30257033889) (lf 11703821554696) (lf 30257033889) (lf 30257033889)) (node (lf 206101) (lf 8319476771639332) (lf 206101) (lf 206101)))) (node (node (node (lf 5509637) (lf 215375) (lf 16243326221372) (lf 5509637)) (node (lf 45435525) (lf 7892864646271000) (lf 45435525) (lf 45435525)) (node (lf 102083) (lf 14518904167432) (lf 102083) (lf 102083)) (node (lf 33481411241) (lf 11701114131468) (lf 33481411241) (lf 33481411241))) (node (node (lf 3938827) (lf 11841665259536) (lf 3938827) (lf 3938827)) (node (lf 14642600491) (lf 13768878748700) (lf 14642600491) (lf 14642600491)) (node (lf 13040393801) (lf 25543353918) (lf 13040393801) (lf 13040393801)) (node (lf 25579378755668) (lf 15962004813838) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 21647138441) (lf 17068647837740) (lf 21647138441) (lf 21647138441)) (node (lf 32662972051) (lf 6767928951204904) (lf 32662972051) (lf 32662972051)) (node (lf 65385173) (lf 28366633010) (lf 65385173) (lf 65385173)) (node (lf 33349183) (lf 27959271484) (lf 33349183) (lf 33349183))) (node (node (lf 14864921995400) (lf 6766276462525456) (lf 14864921995400) (lf 14864921995400)) (node (lf 17205419664554) (lf 8951422158153772) (lf 17205419664554) (lf 17205419664554)) (node (lf 58915) (lf 8314800089090056) (lf 58915) (lf 58915)) (node (lf 217375) (lf 16377544472614) (lf 217375) (lf 217375)))) (node (node (node (lf 43330181) (lf 211297) (lf 43330181) (lf 43330181)) (node (lf 86569) (lf 6768201681630232) (lf 86569) (lf 86569)) (node (lf 54365831) (lf 29972568076) (lf 54365831) (lf 54365831)) (node (lf 65918635) (lf 16236615327756) (lf 65918635) (lf 65918635))) (node (node (lf 6047408653) (lf 15419375140888) (lf 6047408653) (lf 6047408653)) (node (lf 14645746189) (lf 58769436) (lf 14645746189) (lf 14645746189)) (node (lf 109267) (lf 14526159292452) (lf 109267) (lf 109267)) (node (lf 31780407) (lf 11429486808100) (lf 31780407) (lf 31780407))) (node (node (lf 39660179) (lf 15418170064954) (lf 39660179) (lf 39660179)) (node (lf 15986880039) (lf 7472853348814888) (lf 15986880039) (lf 15986880039)) (node (lf 6237280849675981850) (lf 29980392508) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 201607) (lf 11704338502692) (lf 201607) (lf 201607))) (node (node (lf 9998691925764108) (lf 7893138450438160) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17062723131) (lf 28501911606) (lf 17062723131) (lf 17062723131)) (node (lf 28627557) (lf 16236078456840) (lf 28627557) (lf 28627557)) (node (lf 199979) (lf 16790399774762) (lf 199979) (lf 199979)))) (node (node (node (lf 43851399) (lf 204141) (lf 43851399) (lf 43851399)) (node (lf 14103628297) (lf 8740313239693336) (lf 14103628297) (lf 14103628297)) (node (lf 31325522569) (lf 29972569102) (lf 31325522569) (lf 31325522569)) (node (lf 25166254492750) (lf 16374054811660) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 9501844199707654) (lf 13423424854046) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 50155151) (lf 6767240414255134) (lf 50155151) (lf 50155151)) (node (lf 45639) (lf 29974100006) (lf 45639) (lf 45639)) (node (lf 16271069753) (lf 13079559568426) (lf 16271069753) (lf 16271069753))) (node (node (lf 14588969297028) (lf 65111672) (lf 14588969297028) (lf 14588969297028)) (node (lf 16930540702870) (lf 7260510700989484) (lf 16930540702870) (lf 16930540702870)) (node (lf 25475669) (lf 5005819820644360) (lf 25475669) (lf 25475669)) (node (lf 203021) (lf 22027464740) (lf 203021) (lf 203021))) (node (node (lf 25946308249) (lf 8738937776406544) (lf 25946308249) (lf 25946308249)) (node (lf 34276212383) (lf 8740317803096122) (lf 34276212383) (lf 34276212383)) (node (lf 62245541) (lf 8388192490790920) (lf 62245541) (lf 62245541)) (node (lf 214327) (lf 25517649968) (lf 214327) (lf 214327))))) (node (node (node (node (lf 99973) (lf 200005) (lf 16799258171440) (lf 99973)) (node (lf 85667) (lf 14588952197144) (lf 85667) (lf 85667)) (node (lf 17070649) (lf 33340059726) (lf 17070649) (lf 17070649)) (node (lf 12674634408839208) (lf 5992632050796556) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27017941637) (lf 213919) (lf 27017941637) (lf 27017941637)) (node (lf 5372024290913567754) (lf 17477328719900) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 6020685853485732934) (lf 16246155302932) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32005804240) (lf 11289068849166) (lf 32005804240) (lf 32005804240))) (node (node (lf 10876100105) (lf 13424770706476) (lf 10876100105) (lf 10876100105)) (node (lf 10770410849977362) (lf 30106239006) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 25473621) (lf 28366627888) (lf 25473621) (lf 25473621)) (node (lf 66975419) (lf 16241729263666) (lf 66975419) (lf 66975419))) (node (node (lf 9857679021583380) (lf 11564209944592) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8471209515) (lf 8739491290320940) (lf 8471209515) (lf 8471209515)) (node (lf 7931769028452512) (lf 21510518792) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 214297) (lf 22294847526) (lf 214297) (lf 214297)))) (node (node (node (lf 9705989) (lf 211285) (lf 16244131530812) (lf 9705989)) (node (lf 10347921624810502) (lf 7048714587756568) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 5840189336398889988) (lf 15346490689544) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8741766846058664) (lf 6907838048785420) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 40704651) (lf 13426105548816) (lf 40704651) (lf 40704651)) (node (lf 8199099917) (lf 17479744648220) (lf 8199099917) (lf 8199099917)) (node (lf 23102650355728) (lf 14522132745252) (lf 23102650355728) (lf 23102650355728)) (node (lf 64349909) (lf 21513662484) (lf 64349909) (lf 64349909))) (node (node (lf 28089588361) (lf 13770115551286) (lf 28089588361) (lf 28089588361)) (node (lf 64317077) (lf 7893828866436136) (lf 64317077) (lf 64317077)) (node (lf 59093657) (lf 16383602121778) (lf 59093657) (lf 59093657)) (node (lf 17557083503806) (lf 15968461967422) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 15482395) (lf 6415119933788176) (lf 15482395) (lf 15482395)) (node (lf 8809174868251802) (lf 6768205708162102) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124645) (lf 7329775102217224) (lf 124645) (lf 124645)) (node (lf 199973) (lf 22832767018) (lf 199973) (lf 199973)))) (node (node (node (lf 69127) (lf 197987) (lf 69127) (lf 69127)) (node (lf 14103629349) (lf 8949632767390744) (lf 14103629349) (lf 14103629349)) (node (lf 10890808901) (lf 15347297047564) (lf 10890808901) (lf 10890808901)) (node (lf 25028547102764) (lf 18806239244) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 9432439139080714) (lf 24470383644) (lf 9432439139080714) (lf 9432439139080714)) (node (lf 31855037069) (lf 15421642156060) (lf 31855037069) (lf 31855037069)) (node (lf 109141) (lf 15972892200996) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 22053679140) (lf 66974455) (lf 66974455))) (node (node (lf 76309) (lf 51216448) (lf 76309) (lf 76309)) (node (lf 5588619561984085014) (lf 30108860456) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128733) (lf 31193878588) (lf 128733) (lf 128733)) (node (lf 205711) (lf 8174478674646052) (lf 205711) (lf 205711))) (node (node (lf 10069198377858062) (lf 24465402896) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471211551) (lf 7895892329801782) (lf 8471211551) (lf 8471211551)) (node (lf 30726757) (lf 14311925772296) (lf 30726757) (lf 30726757)) (node (lf 208171) (lf 15965762910250) (lf 208171) (lf 208171)))) (node (node (node (lf 70153) (lf 205711) (lf 70153) (lf 70153)) (node (lf 14107824649) (lf 12528165338140) (lf 14107824649) (lf 14107824649)) (node (lf 31329718921) (lf 14523737596942) (lf 31329718921) (lf 31329718921)) (node (lf 62772943) (lf 8316999649232908) (lf 62772943) (lf 62772943))) (node (node (lf 21378702987) (lf 13426109218846) (lf 21378702987) (lf 21378702987)) (node (lf 25546017934) (lf 8737565265909790) (lf 25546017934) (lf 25546017934)) (node (lf 6165082517612825622) (lf 16246160021542) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17144231350488) (lf 16378094476330) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14430743) (lf 17483252431956) (lf 14430743) (lf 14430743)) (node (lf 16257413687) (lf 8949360573836332) (lf 16257413687) (lf 16257413687)) (node (lf 115421) (lf 9638992943112) (lf 115421) (lf 115421)) (node (lf 203023) (lf 13078728570916) (lf 203023) (lf 203023))) (node (node (lf 30249665183) (lf 8950593766330384) (lf 30249665183) (lf 30249665183)) (node (lf 50165407) (lf 8953897938382906) (lf 50165407) (lf 50165407)) (node (lf 118375) (lf 9776971914252) (lf 118375) (lf 118375)) (node (lf 205113) (lf 31703724080) (lf 205113) (lf 205113))))) (node (node (node (node (lf 75403) (lf 209221) (lf 26324531256) (lf 75403)) (node (lf 10276865685341188) (lf 21246262296) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50691232) (lf 34146942036) (lf 50691232) (lf 50691232)) (node (lf 65393383) (lf 6907425731921932) (lf 65393383) (lf 65393383))) (node (node (lf 27022144137) (lf 221567) (lf 27022144137) (lf 27022144137)) (node (lf 61692587) (lf 15416273426460) (lf 61692587) (lf 61692587)) (node (lf 28105873039) (lf 28363538470) (lf 28105873039) (lf 28105873039)) (node (lf 124531) (lf 11701385712654) (lf 124531) (lf 124531))) (node (node (lf 10884489741) (lf 13770112929836) (lf 10884489741) (lf 10884489741)) (node (lf 49114803) (lf 8740314044999710) (lf 49114803) (lf 49114803)) (node (lf 25473609) (lf 58488880) (lf 25473609) (lf 25473609)) (node (lf 64346845) (lf 26348652600) (lf 64346845) (lf 64346845))) (node (node (lf 21649238665) (lf 13213483677712) (lf 21649238665) (lf 21649238665)) (node (lf 5660817893911712794) (lf 30109909036) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 52837) (lf 5851894024521736) (lf 52837) (lf 52837)) (node (lf 211229) (lf 12254362756134) (lf 211229) (lf 211229)))) (node (node (node (lf 18106885) (lf 210263) (lf 16383181627452) (lf 18106885)) (node (lf 48059047) (lf 7893139524179992) (lf 48059047) (lf 48059047)) (node (lf 15694935983236) (lf 29966229512) (lf 15694935983236) (lf 15694935983236)) (node (lf 29152843) (lf 8385581687526412) (lf 29152843) (lf 29152843))) (node (node (lf 44899979) (lf 17480957361168) (lf 44899979) (lf 44899979)) (node (lf 6588484109) (lf 17068231524380) (lf 6588484109) (lf 6588484109)) (node (lf 54894225) (lf 28362956836) (lf 54894225) (lf 54894225)) (node (lf 127733) (lf 11427313110036) (lf 127733) (lf 127733))) (node (node (lf 14313150027912) (lf 15419383005238) (lf 14313150027912) (lf 14313150027912)) (node (lf 64054420) (lf 8949634914874408) (lf 64054420) (lf 64054420)) (node (lf 8741146621743256) (lf 28371355704) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 33354305) (lf 16798732839016) (lf 33354305) (lf 33354305))) (node (node (lf 49100435) (lf 7892863572529168) (lf 49100435) (lf 49100435)) (node (lf 8740166173) (lf 8738530559816758) (lf 8740166173) (lf 8740166173)) (node (lf 124647) (lf 6907837511914504) (lf 124647) (lf 124647)) (node (lf 208165) (lf 16240641859626) (lf 208165) (lf 208165)))) (node (node (node (lf 18619911) (lf 201065) (lf 18619911) (lf 18619911)) (node (lf 7661178377) (lf 7894513913724952) (lf 7661178377) (lf 7661178377)) (node (lf 14114132489) (lf 18812270604) (lf 14114132489) (lf 14114132489)) (node (lf 121579) (lf 15961736376332) (lf 121579) (lf 121579))) (node (node (lf 11839114384516) (lf 26886311964) (lf 11839114384516) (lf 11839114384516)) (node (lf 31720821900) (lf 6415121812836382) (lf 31720821900) (lf 31720821900)) (node (lf 32940337861) (lf 16795915315236) (lf 32940337861) (lf 32940337861)) (node (lf 64874167) (lf 22322110502) (lf 64874167) (lf 64874167))) (node (node (lf 9712814068605956) (lf 52528712) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 24608853655) (lf 7895890450753576) (lf 24608853655) (lf 24608853655)) (node (lf 108235) (lf 32804497468) (lf 108235) (lf 108235)) (node (lf 222127) (lf 22026412068) (lf 222127) (lf 222127))) (node (node (lf 25677872783) (lf 6768200607888400) (lf 25677872783) (lf 25677872783)) (node (lf 25954186935) (lf 7894518477127738) (lf 25954186935) (lf 25954186935)) (node (lf 30722597) (lf 14311925774344) (lf 30722597) (lf 30722597)) (node (lf 207153) (lf 8316591358901290) (lf 207153) (lf 207153)))) (node (node (node (lf 9808650761) (lf 200053) (lf 9808650761) (lf 9808650761)) (node (lf 31317118601) (lf 41434140) (lf 31317118601) (lf 31317118601)) (node (lf 8177644761352328) (lf 16383592684558) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 122599) (lf 8600948529221644) (lf 122599) (lf 122599))) (node (node (lf 27824824975) (lf 15419376713758) (lf 27824824975) (lf 27824824975)) (node (lf 31993711758) (lf 24469072926) (lf 31993711758) (lf 31993711758)) (node (lf 126681) (lf 29975142442) (lf 126681) (lf 126681)) (node (lf 33484820696) (lf 25543343152) (lf 33484820696) (lf 33484820696))) (node (node (lf 40185479) (lf 17484854656096) (lf 40185479) (lf 40185479)) (node (lf 8739115545) (lf 8738529217639468) (lf 8739115545) (lf 8739115545)) (node (lf 65119) (lf 8313150821636104) (lf 65119) (lf 65119)) (node (lf 213265) (lf 16239836559396) (lf 213265) (lf 213265))) (node (node (lf 30249665169) (lf 33323806736) (lf 30249665169) (lf 30249665169)) (node (lf 66944695) (lf 27699223616) (lf 66944695) (lf 66944695)) (node (lf 29150759) (lf 10189288777740) (lf 29150759) (lf 29150759)) (node (lf 212283) (lf 27938289712) (lf 212283) (lf 212283)))))) (node (node (node (node (node (lf 9735) (lf 209815) (lf 14319978842160) (lf 9735)) (node (lf 7894515137982608) (lf 11565283686424) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740698681) (lf 28506630216) (lf 8740698681) (lf 8740698681)) (node (lf 61197991) (lf 21511561228) (lf 61197991) (lf 61197991))) (node (node (lf 22720877191) (lf 211321) (lf 22720877191) (lf 22720877191)) (node (lf 15965644998792) (lf 12804386476060) (lf 15965644998792) (lf 15965644998792)) (node (lf 61710027) (lf 14523739169812) (lf 61710027) (lf 61710027)) (node (lf 66969319) (lf 12253578945550) (lf 66969319) (lf 66969319))) (node (node (lf 54345359) (lf 13426111840296) (lf 54345359) (lf 54345359)) (node (lf 10700453749739536) (lf 25005945886) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 114375) (lf 14525355555882) (lf 114375) (lf 114375)) (node (lf 32302651) (lf 31985818672) (lf 32302651) (lf 32302651))) (node (node (lf 48053911) (lf 5921439209238544) (lf 48053911) (lf 48053911)) (node (lf 10985779033828392) (lf 7472304129867820) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 114335) (lf 7328538151626760) (lf 114335) (lf 114335)) (node (lf 199957) (lf 8317002870458404) (lf 199957) (lf 199957)))) (node (node (node (lf 6836920372497540) (lf 221513) (lf 32779565112) (lf 6836920372497540)) (node (lf 45437605) (lf 6766964731039768) (lf 45437605) (lf 45437605)) (node (lf 98976) (lf 8952252160589908) (lf 98976) (lf 98976)) (node (lf 65393381) (lf 5992769489751052) (lf 65393381) (lf 65393381))) (node (node (lf 7048439728771718) (lf 21915252752) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588487205) (lf 15417615608860) (lf 6588487205) (lf 6588487205)) (node (lf 8389164252630158) (lf 55394360) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8813030826419378) (lf 13075775780878) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 19499129481) (lf 15416291016748) (lf 19499129481) (lf 19499129481)) (node (lf 63792787) (lf 6767241756432424) (lf 63792787) (lf 63792787)) (node (lf 31765017) (lf 31730751536) (lf 31765017) (lf 31765017)) (node (lf 33618516188) (lf 32791128120) (lf 33618516188) (lf 33618516188))) (node (node (lf 14864921996436) (lf 17474107488272) (lf 14864921996436) (lf 14864921996436)) (node (lf 25145726619) (lf 8951009841290284) (lf 25145726619) (lf 25145726619)) (node (lf 58983) (lf 6907425195051016) (lf 58983) (lf 58983)) (node (lf 210207) (lf 14315952306214) (lf 210207) (lf 210207)))) (node (node (node (lf 39131781) (lf 212315) (lf 39131781) (lf 39131781)) (node (lf 60649127) (lf 7893826718952472) (lf 60649127) (lf 60649127)) (node (lf 60658375) (lf 14525346642952) (lf 60658375) (lf 60658375)) (node (lf 62248651) (lf 13487825772556) (lf 62248651) (lf 62248651))) (node (node (lf 72205) (lf 51195928) (lf 72205) (lf 72205)) (node (lf 8199096845) (lf 17481623703580) (lf 8199096845) (lf 8199096845)) (node (lf 15421268398224) (lf 29973575716) (lf 15421268398224) (lf 15421268398224)) (node (lf 125653) (lf 16237689069588) (lf 125653) (lf 125653))) (node (node (lf 13380115) (lf 13219146793018) (lf 13380115) (lf 13380115)) (node (lf 8470687283) (lf 8738940997632040) (lf 8470687283) (lf 8470687283)) (node (lf 42523) (lf 31999188024) (lf 42523) (lf 42523)) (node (lf 197891) (lf 8174203796737060) (lf 197891) (lf 197891))) (node (node (lf 9998687764228108) (lf 7048713514014736) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 97855) (lf 26891292726) (lf 97855) (lf 97855)) (node (lf 124611) (lf 13487288901640) (lf 124611) (lf 124611)) (node (lf 208167) (lf 14316489175082) (lf 208167) (lf 208167)))) (node (node (node (lf 43848327) (lf 199021) (lf 43848327) (lf 43848327)) (node (lf 14105727525) (lf 33325903896) (lf 14105727525) (lf 14105727525)) (node (lf 31325523593) (lf 15971275296780) (lf 31325523593) (lf 31325523593)) (node (lf 62245549) (lf 14312462645260) (lf 62245549) (lf 62245549))) (node (node (lf 23123270276) (lf 33337176092) (lf 23123270276) (lf 23123270276)) (node (lf 50157199) (lf 8737290388000798) (lf 50157199) (lf 50157199)) (node (lf 8600134121530516) (lf 28363485222) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 127609) (lf 12254925841450) (lf 127609) (lf 127609))) (node (node (lf 40184453) (lf 55674452) (lf 40184453) (lf 40184453)) (node (lf 16930540709030) (lf 6767929488075820) (lf 16930540709030) (lf 16930540709030)) (node (lf 128667) (lf 15971293122640) (lf 128667) (lf 128667)) (node (lf 208137) (lf 16239836553252) (lf 208137) (lf 208137))) (node (node (lf 7824008820894862) (lf 7050087903559696) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34276212407) (lf 33334816826) (lf 34276212407) (lf 34276212407)) (node (lf 61196965) (lf 7331836686534664) (lf 61196965) (lf 61196965)) (node (lf 205107) (lf 8601227433662506) (lf 205107) (lf 205107))))) (node (node (node (node (lf 71301) (lf 219457) (lf 16245742149680) (lf 71301)) (node (lf 22051) (lf 13214557419544) (lf 22051) (lf 22051)) (node (lf 17071673) (lf 7895894745720904) (lf 17071673) (lf 17071673)) (node (lf 8671741968485542) (lf 14315162738700) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 20573393541) (lf 219513) (lf 20573393541) (lf 20573393541)) (node (lf 10488934528992266) (lf 14591099686940) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 10892381711) (lf 14526155098132) (lf 10892381711) (lf 10892381711)) (node (lf 62771921) (lf 15964430716942) (lf 62771921) (lf 62771921))) (node (node (lf 6581132813) (lf 17065021599784) (lf 6581132813) (lf 6581132813)) (node (lf 20899323727888) (lf 25811255326) (lf 20899323727888) (lf 20899323727888)) (node (lf 102039) (lf 16246161070122) (lf 102039) (lf 102039)) (node (lf 128699) (lf 13080633310258) (lf 128699) (lf 128699))) (node (node (lf 7656974857) (lf 8736188997316624) (lf 7656974857) (lf 7656974857)) (node (lf 8471737907) (lf 26888671276) (lf 8471737907) (lf 8471737907)) (node (lf 30257029793) (lf 21510512648) (lf 30257029793) (lf 30257029793)) (node (lf 208149) (lf 8600951750447140) (lf 208149) (lf 208149)))) (node (node (node (lf 9703941) (lf 216399) (lf 16380765699132) (lf 9703941)) (node (lf 60119717) (lf 8737289582694424) (lf 60119717) (lf 60119717)) (node (lf 104131) (lf 14519709476872) (lf 104131) (lf 104131)) (node (lf 65393353) (lf 6274519346467852) (lf 65393353) (lf 65393353))) (node (node (lf 11278859) (lf 13423421184016) (lf 11278859) (lf 11278859)) (node (lf 8199099941) (lf 48788508) (lf 8199099941) (lf 8199099941)) (node (lf 10892382737) (lf 31193907304) (lf 10892382737) (lf 10892382737)) (node (lf 25579782195284) (lf 16236883769358) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 28089589385) (lf 17477875334188) (lf 28089589385) (lf 28089589385)) (node (lf 8527424342803602) (lf 7049403930012712) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 56994457) (lf 14525357653042) (lf 56994457) (lf 56994457)) (node (lf 6885977045520137278) (lf 31180509244) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 79387) (lf 21244165136) (lf 79387) (lf 79387)) (node (lf 17205419664538) (lf 8741140557774892) (lf 17205419664538) (lf 17205419664538)) (node (lf 6381115388755739682) (lf 11425699351560) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218399) (lf 16789862905894) (lf 218399) (lf 218399)))) (node (node (node (lf 51718789) (lf 213345) (lf 51718789) (lf 51718789)) (node (lf 6587436581) (lf 7049676660438040) (lf 6587436581) (lf 6587436581)) (node (lf 60657287) (lf 14521858017292) (lf 60657287) (lf 60657287)) (node (lf 61707947) (lf 16374054805516) (lf 61707947) (lf 61707947))) (node (node (lf 4829408839209325572) (lf 17480959458328) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 23264578189) (lf 65073180) (lf 23264578189) (lf 23264578189)) (node (lf 108227) (lf 14527769911332) (lf 108227) (lf 108227)) (node (lf 33353319) (lf 11704364717092) (lf 33353319) (lf 33353319))) (node (node (lf 40708755) (lf 15419384053818) (lf 40708755) (lf 40708755)) (node (lf 8470160935) (lf 7895065817026600) (lf 8470160935) (lf 8470160935)) (node (lf 114397) (lf 28371355708) (lf 114397) (lf 114397)) (node (lf 201987) (lf 6696735035905060) (lf 201987) (lf 201987))) (node (node (lf 81439) (lf 8737563386861584) (lf 81439) (lf 81439)) (node (lf 8740695583) (lf 30112530486) (lf 8740695583) (lf 8740695583)) (node (lf 30724709) (lf 12250336224264) (lf 30724709) (lf 30724709)) (node (lf 203051) (lf 13079533877290) (lf 203051) (lf 203051)))) (node (node (node (lf 43855495) (lf 207213) (lf 43855495) (lf 43855495)) (node (lf 7663276553) (lf 8741137873420312) (lf 7663276553) (lf 7663276553)) (node (lf 31329723081) (lf 14521858541582) (lf 31329723081) (lf 31329723081)) (node (lf 25168269071438) (lf 16786373244940) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 9505142734590982) (lf 12528863702046) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750375) (lf 7048715393062942) (lf 62750375) (lf 62750375)) (node (lf 45591) (lf 14525354507302) (lf 45591) (lf 45591)) (node (lf 31773241) (lf 14316510158890) (lf 31773241) (lf 31773241))) (node (node (lf 77335) (lf 66684542) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 7471616935095340) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25475613) (lf 11013942417416) (lf 25475613) (lf 25475613)) (node (lf 206093) (lf 15964957601828) (lf 206093) (lf 206093))) (node (node (lf 30241275545) (lf 8950044010512400) (lf 30241275545) (lf 30241275545)) (node (lf 50165431) (lf 8951424037201978) (lf 50165431) (lf 50165431)) (node (lf 64342725) (lf 8599298724896776) (lf 64342725) (lf 64342725)) (node (lf 219447) (lf 26324529200) (lf 219447) (lf 219447))))) (node (node (node (node (lf 71303) (lf 202053) (lf 16241715607602) (lf 71303)) (node (lf 87715) (lf 15413589063704) (lf 87715) (lf 87715)) (node (lf 17070641) (lf 34145369166) (lf 17070641) (lf 17070641)) (node (lf 12673603213496360) (lf 11288797267980) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 22722978441) (lf 210303) (lf 22722978441) (lf 22722978441)) (node (lf 10492234942923786) (lf 12530044393500) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 6020121941324106766) (lf 16383594257428) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62511312) (lf 11426507803662) (lf 62511312) (lf 62511312))) (node (node (lf 10884489743) (lf 13217267744812) (lf 10884489743) (lf 10884489743)) (node (lf 10774259678340642) (lf 33327476766) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 23374409) (lf 55341104) (lf 23374409) (lf 23374409)) (node (lf 65922747) (lf 16379168218162) (lf 65922747) (lf 65922747))) (node (node (lf 9857679021583368) (lf 11839088900112) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7932237339) (lf 8950597524426796) (lf 7932237339) (lf 7932237339)) (node (lf 15491736383648) (lf 13078211099656) (lf 15491736383648) (lf 15491736383648)) (node (lf 217369) (lf 22295896102) (lf 217369) (lf 217369)))) (node (node (node (lf 18094597) (lf 212309) (lf 16381571008572) (lf 18094597)) (node (lf 10351222039006754) (lf 23125317656) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 11406619796866052) (lf 14522125405192) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 120427) (lf 7330050516997132) (lf 120427) (lf 120427))) (node (node (lf 44898955) (lf 51191824) (lf 44898955) (lf 44898955)) (node (lf 14645746219) (lf 50364444) (lf 14645746219) (lf 14645746219)) (node (lf 30253883081) (lf 15346766466084) (lf 30253883081) (lf 30253883081)) (node (lf 125683) (lf 15964432289812) (lf 125683) (lf 125683))) (node (node (lf 28093784717) (lf 51211318) (lf 28093784717) (lf 28093784717)) (node (lf 64309909) (lf 8738253802859560) (lf 64309909) (lf 64309909)) (node (lf 65385161) (lf 55343160) (lf 65385161) (lf 65385161)) (node (lf 17556546632894) (lf 15969267273796) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41760403) (lf 6555857423192080) (lf 41760403) (lf 41760403)) (node (lf 8740173357) (lf 7049680686969910) (lf 8740173357) (lf 8740173357)) (node (lf 117443) (lf 8174200038640648) (lf 117443) (lf 117443)) (node (lf 202021) (lf 13491852304426) (lf 202021) (lf 202021)))) (node (node (node (lf 3936775) (lf 202083) (lf 3936775) (lf 3936775)) (node (lf 7663276583) (lf 7050088977301528) (lf 7663276583) (lf 7663276583)) (node (lf 14114132549) (lf 28356665356) (lf 14114132549) (lf 14114132549)) (node (lf 25028547102764) (lf 13075507343372) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 9432439139080708) (lf 26220194844) (lf 9432439139080708) (lf 9432439139080708)) (node (lf 23264315532) (lf 17072526508060) (lf 23264315532) (lf 23264315532)) (node (lf 15725791765) (lf 16246159497252) (lf 15725791765) (lf 15725791765)) (node (lf 65400551) (lf 22053681188) (lf 65400551) (lf 65400551))) (node (node (lf 11416119827) (lf 15419385626688) (lf 11416119827) (lf 11416119827)) (node (lf 5588619561848556566) (lf 33330098216) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 113307) (lf 31730751548) (lf 113307) (lf 113307)) (node (lf 206083) (lf 8315216164049956) (lf 206083) (lf 206083))) (node (node (lf 10069198377856014) (lf 7893825645210640) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062196791) (lf 8741141899952182) (lf 17062196791) (lf 17062196791)) (node (lf 28625477) (lf 15961199505416) (lf 28625477) (lf 28625477)) (node (lf 198961) (lf 16240641865770) (lf 198961) (lf 198961)))) (node (node (node (lf 3359904263) (lf 209263) (lf 3359904263) (lf 3359904263)) (node (lf 5335924988247820296) (lf 12803044293660) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 8177645701663940) (lf 28357193742) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122603) (lf 8177086793555980) (lf 122603) (lf 122603))) (node (node (lf 38084235) (lf 51199006) (lf 38084235) (lf 38084235)) (node (lf 31993713830) (lf 8948671500015646) (lf 31993713830) (lf 31993713830)) (node (lf 111315) (lf 16383598976038) (lf 111315) (lf 111315)) (node (lf 33484826856) (lf 23932724272) (lf 33484826856) (lf 33484826856))) (node (node (lf 14433815) (lf 17072537792608) (lf 14433815) (lf 14433815)) (node (lf 7664849433) (lf 7049679344792620) (lf 7664849433) (lf 7664849433)) (node (lf 113365) (lf 9638995040264) (lf 113365) (lf 113365)) (node (lf 206095) (lf 13491047004196) (lf 206095) (lf 206095))) (node (node (lf 25946305169) (lf 27686640656) (lf 25946305169) (lf 25946305169)) (node (lf 66944699) (lf 26893914176) (lf 66944699) (lf 66944699)) (node (lf 29151847) (lf 7328126371634188) (lf 29151847) (lf 29151847)) (node (lf 207161) (lf 32779563056) (lf 207161) (lf 207161))))) (node (node (node (node (lf 83595) (lf 211273) (lf 27938289720) (lf 83595)) (node (lf 10280714513697314) (lf 8736602387921944) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 99006) (lf 33344778336) (lf 99006) (lf 99006)) (node (lf 61198025) (lf 7329638200133644) (lf 61198025) (lf 61198025))) (node (node (lf 5921439234722948) (lf 201089) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 49108619) (lf 17065547159580) (lf 49108619) (lf 49108619)) (node (lf 32132931215) (lf 28364587050) (lf 32132931215) (lf 32132931215)) (node (lf 30729779) (lf 19074670606) (lf 30729779) (lf 30729779))) (node (node (lf 10884489737) (lf 45172268) (lf 10884489737) (lf 10884489737)) (node (lf 48064147) (lf 8951420279105566) (lf 48064147) (lf 48064147)) (node (lf 31769177) (lf 29980392496) (lf 31769177) (lf 31769177)) (node (lf 33618516188) (lf 27959271480) (lf 33618516188) (lf 33618516188))) (node (node (lf 29167530645) (lf 13763241588752) (lf 29167530645) (lf 29167530645)) (node (lf 25684698795) (lf 33331146796) (lf 25684698795) (lf 25684698795)) (node (lf 54885) (lf 5992631513925640) (lf 54885) (lf 54885)) (node (lf 212253) (lf 22295900198) (lf 212253) (lf 212253)))) (node (node (node (lf 37032581) (lf 214359) (lf 16248963387452) (lf 37032581)) (node (lf 44387975) (lf 8737564460603416) (lf 44387975) (lf 44387975)) (node (lf 8036632260609156) (lf 14523736024072) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29152811) (lf 8596687921632268) (lf 29152811) (lf 29152811))) (node (node (lf 53288587) (lf 13421544225816) (lf 53288587) (lf 53288587)) (node (lf 14642600485) (lf 17480549957660) (lf 14642600485) (lf 14642600485)) (node (lf 59089609) (lf 29973569572) (lf 59089609) (lf 59089609)) (node (lf 65399525) (lf 11702187873300) (lf 65399525) (lf 65399525))) (node (node (lf 14315164081292) (lf 17066900647990) (lf 14315164081292) (lf 14315164081292)) (node (lf 32795871380) (lf 7050091124785192) (lf 32795871380) (lf 32795871380)) (node (lf 47699) (lf 28374507576) (lf 47699) (lf 47699)) (node (lf 33342017) (lf 5992772710976548) (lf 33342017) (lf 33342017))) (node (node (lf 49100427) (lf 8737288508952592) (lf 49100427) (lf 49100427)) (node (lf 11122667829090332) (lf 8949636793922614) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 118467) (lf 7330049980126216) (lf 118467) (lf 118467)) (node (lf 197927) (lf 16378081337386) (lf 197927) (lf 197927)))) (node (node (node (lf 10235399) (lf 202089) (lf 10235399) (lf 10235399)) (node (lf 14107824679) (lf 8738938850148376) (lf 14107824679) (lf 14107824679)) (node (lf 5911824443228325896) (lf 28356671500) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248621) (lf 16236615331852) (lf 62248621) (lf 62248621))) (node (node (lf 19364385924) (lf 99868) (lf 19364385924) (lf 19364385924)) (node (lf 31720818828) (lf 6766965536346142) (lf 31720818828) (lf 31720818828)) (node (lf 32941386437) (lf 14522670142502) (lf 32941386437) (lf 32941386437)) (node (lf 66973415) (lf 22322114598) (lf 66973415) (lf 66973415))) (node (node (lf 9716662359303172) (lf 15420057501768) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 33199842983) (lf 8741140020903976) (lf 33199842983) (lf 33199842983)) (node (lf 128723) (lf 15971288404030) (lf 128723) (lf 128723)) (node (lf 198921) (lf 22027460644) (lf 198921) (lf 198921))) (node (node (lf 25677346447) (lf 25002275856) (lf 25677346447) (lf 25677346447)) (node (lf 50691771) (lf 8738943413551162) (lf 50691771) (lf 50691771)) (node (lf 26511909) (lf 15961199507464) (lf 26511909) (lf 26511909)) (node (lf 208177) (lf 7331841249937450) (lf 208177) (lf 208177)))) (node (node (node (lf 9808654857) (lf 202101) (lf 9808654857) (lf 9808654857)) (node (lf 31317117577) (lf 15414394371100) (lf 31317117577) (lf 31317117577)) (node (lf 8177645701663880) (lf 14521860114452) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 66969295) (lf 8601223407130636) (lf 66969295) (lf 66969295))) (node (node (lf 54338191) (lf 17476666063902) (lf 54338191) (lf 54338191)) (node (lf 8737020457) (lf 7893827524258846) (lf 8737020457) (lf 8737020457)) (node (lf 111255) (lf 14523744937002) (lf 111255) (lf 111255)) (node (lf 33484296408) (lf 26348652592) (lf 33484296408) (lf 33484296408))) (node (node (lf 48050839) (lf 17484844941379) (lf 48050839) (lf 48050839)) (node (lf 16257413673) (lf 8949635451745324) (lf 16257413673) (lf 16257413673)) (node (lf 48671) (lf 11014210853896) (lf 48671) (lf 48671)) (node (lf 215313) (lf 16377276037156) (lf 215313) (lf 215313))) (node (node (lf 13215790084240) (lf 34129116176) (lf 13215790084240) (lf 13215790084240)) (node (lf 34275683999) (lf 28504533056) (lf 34275683999) (lf 34275683999)) (node (lf 27037223) (lf 8313701114325004) (lf 27037223) (lf 27037223)) (node (lf 198973) (lf 31165806640) (lf 198973) (lf 198973)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85b61e335681568659b6a6df841e4368b46126851e149a15e2d28c7e6f2a102877dbda876c5e66c24d5b8479ba2055801e8659b7e10790da3df8f823a48e9a43d8f9a1498b3e2d48c766f58bda19886666c38d5a6f7611f055a1966df841e436a11e3e08e9a3e6851e1c99bb9847c15684da19684761378659b6a6df841e4368b461268b4a2d385263e68f9e3a68ea26ea8f823f2869284d8469847db6a6df841e2d1849a847846d875cf9e3e1a101874c6628479ba13a3ce8e00561976e49baa865a1cf2099bb9865e1ce6f2a196106a1ce6f29baa4368b461269b921739b0a85da1b1872ce9287261cf8738e923df9baa2d1849a86b9b6a13d85ca34c61cf4368b461269b92872cfae18461c7087860d870c37a1d761bf106869218b61bb1138b4586ce1ae02d9bca86c847186dcf7e4488fae1834e973a580151a7c41a11b84721a780b66f285ce6c261b32fe85d26f650db1529bba6e485526df85824369af586bc41a1a5846e11a8bfa02d9bda1759b0986ac09207261971709b69864d10a435618b85c861d21bc8522ed89ae21b564b29589cd2d1db921098b46152964a11880926bd85826ee564b2d1854a6e48bda6f5858a1569af66df90db024816e0724fc34488fc1400c8121c8877d3aeceba3cd4b472d19ba93aae1963f04e433908aaa3944b476ee90026f79b92209a18a6bd8eaa5928b3e2d18bb66f3a1221689b7e05785263e58e923ffa16e6c38662436616f6bd9bba0e18789592ceaa2f6a18a6bd9b926ee88264009bde436a16e59285a21989b7e6c3841e05783861e28ffe4018e923a88f9643f85262d48d5b8648d5985be18a6bd9b926ee88264009bde028809a6f39b0e0e189ae1e290063a890fe3758d5d436d0026e890da592809a19e50db1088eaa6e49bba20985a285b9b7d3aadb926ee88264009bde6f58baa8629af64369ba21989b0e0e1878a3aa9009436d0026f79bd62ea8d3e43690d63a890fe86950db4009bde6f58baa32d4eab3aa90da32d61a73758d55868d02e3a890d632d619f40c910343a9101862db926ee8826024964a1679b7e107a18a6c386626e8a16f1c9a16e866e14e1e061974488ffd862c09259290026f7845e862a19326a89ae6f3a18f2158881862db926ee8826024964a16a90026f79bd62ea859e6df8c76107a18a32a90ce4358e923a88f963c490fe1498d5e00180121c182bd862d0026f79bd62ea8c766e4a18732a8612855d64e434564b10984622f38bda34d50036eea156592859e6bda1866e4866e1999b0e6ea9ba20e1806620984220a3877e3ff90024018e923a68ea23f08fb23c4a15a18486ee0ae6187855964a1679af66e486666ea9ba2209871e6f285ce1709b0a09e9b6a08784ae1a4936a1f19371841ced6593d1263ec564b8558be26e48426118866e19980520249b0e6ea9ba26bd8386209964a6e4871e6f285ce841564b108828e1df8ffe4018e923a88fc23c4a15a0ae868e1bb9bca59287be59361572f89b921099b7e107a156118866e19980926c39baa6e89bba6bd88261c9a151855db7e1079b92109a1866ee85ba855809285b8f963e7866e1998e923a89b0e6ea9ba23eb8fca209861a8568612085868a1a484e26da9bd230381be00b8495855e1566df61876df9bba861a1571c9a155861c5aa6bd9bba6df841e6e4866e6c3882e85461834338e923e58525438ceb6438617f4488f7d3e1cea23e150b32d78eb642c617b31d8521322cc8a3238ad185bc54a85b9b9185dc61285ccf7e4488fad85be16a1489af631d85aa6f5616b057855614761673e0a1634498f99857c7226ee615b0a38629855c6666e84fcf3aa8fcd854c386057856a1df851e853e1423ff614b8508ed1851c8560288be621e4f1b21580a22f988813acceb23c661434488f9584fd1263f1613b108800e02a86321a28495240c42212f8692240a137003863184cd0de3b7d0963b7612f2bb89cd84aceda849d10a40b612310980a22f98461847c6926ea611b435a1174428f6d844cbb201c8449843cc9e061854542bcea242b8b5d842cbee30a61076bd9b0a09e821e4e44b2b2b98a522ca610310780b611c60ff44c8f4d83ecbd638f60f727a8f56446907d511c6fe1ba870251154871bc870652160f302c8bf211c60ef27c89ee05d817e2b460eb2c08b223988ac6250504b43c9049830c4b61279b551d0cb0683046b735284321ad865e1cf874206260e738c8e2e2e560e30dc804d837c8261c249032fc847523dc90227d88f5836ca720d44c3744a906d30ccc362ce8c31835d0724468f41834cf3e44a909d833c912254450f109842a14360cb387a0c714c8761830c88a25360bf38a8e6982edb5e6e184be6e560b70cb875b3d391323c8435b29d83550d1c35a27f83451d5c75a2b3875582ccc7632a60af2fb8c7e33660ab82a95621db953982ac7721de96f5829cafe0d8a099333ccc23338b95828c3760f1609f04e88f9826c79e825c2ee0e9609305a81722b4608f1058441) (ReplayFast.packedGroup 6 0x3698b958a1caea8a0ce1e39150ff44290fd89fccfe250623388c8f4d388ce263888b9589ec9a23888d4d89dc99a27362730bba20d407d01e87a83a989bde362099df9271c99a271626b0d987720e462670e4a2638778f25865c3620b9a1960e9625f1d68329891c2e688348932c2880289141532248a25053c14e0068151896ce12895caea391623f36a8b0a3588d72384a23d87ec2b2264a1f9894c63a1d5624f36aa24b2c2a2473848e65890c63a1d7623f398a23b3398cf22e5623729d834d88cd13242661f729da1f588bc37207a83c1882ca36264a20988ad0a6407622736ca22329b8c5e37e512f44c912d887c21a0e3621b1508b95885c7e20c3a0a1884c48e1b747e71f99b69880cb02880620f2bf87960da83a541cd11a41c620b26d832a41bd06e44a8f25881d06e44a8f51880ca6686c61fb26d90724468f420e461f70bf834d87ccd6235c8b9587ad0a63d761df44a8f3d86ccaea2cb61af3d39132404619b0d8a0a6865c3923d391323ce5bdb0bda0a12cacb022ca5bd72bb8a5a2735bcb36a8d826eaca5a37c444301e84416e8c1063dfcf7e4488ebd306cc1a3058a256dace2a6d4cdc23995b0b2e78dd230a40e310a8c1a038469f6e4878a6d49bd61a74fc702381c93e5c53a2e54f6f44790a63cc469f6e4869e6f2878a6d49baa131881a87d4ea305b81b937fcf6a4498fb218548833db910a4358ca91a7c69e1e28dfe6d4469f1e29b52105869e6da85c217785da6e49b7e6f69b0a1539bde3e7910a3db88811a7dbba1a79b7e1e29b52157869e6df878a6d488823f18f666c29122179a1966f6469f3a89ba21e29b521749b926f68bfa1a78f7e4488f666f588813a8c78a6d484166ea9b92131a1f287a8f664488f7e3a89b6a3e59bca8669b7e173a1b26c2619b3e59bca3a89b6a87ca1ea3d991226ea878a6d49b92131a1963f1a1dd3e5cea26daa1f287a8f664488f963df9baa1e29b526e484c6105869686b846e11a9b7e2d2a199873ca6e37c4ea33a89bca87ca1ea3d991223e5878a6d4841617085de176a1ce6df61f36e4878a6d49bd715d9bb93a8dbaa6e4881a3a8878a6d484c610c841687e9b7e1719b0a87c9af687f9bd62ec857e184a1e210f61f36ea878a6d49b92131a1f187fcc9205b85a615161fb6ea9b92206878a6d484c6153a1f7400a1e987cc57a087a1ea87bc60e878d64e3da4ea36ea878a6d49b921c6a1e26f2881a6ee85763a8a1e9857c6962fea15d3ffcffe3e661eb6ea878a6d49b921318881878c71a1cf9baa1e29b526ee9b926df854e20984c687861e73778c29073c1822b441c7071801e07361e33a88881876ca760d461d33528a25865cc7e86561cf6f69b0a6f7cc7e86e48831e29b5210588813f1c0b61058fc611c8b3a2d2843e6c3a1b93f1c4163df8f8244891263d98f9a10f8b3e86e488310f8fc610e8bb26f788826f560eb27d89fa83a500b43a9009872ce1239161bb0588525865cbfa874616f2b989cd857c416128846d6f4caee3915bcf82481c96c3e1423d950374259035441d10a43f8d55436e17e3d950bf22388fd401cc062e5486b21489ae21a50033da8fff5938611270c3863ad48832f4878a6d4805201e80726f39b0e21589c22204fc71058bba10f4eb7056821e0674ea33db910a401878137fdb921319ba9038c0e2125478b1e29bb92d1ceb6441478b6e49baa209878a37f8b4a2cf8b4613d9bd26ea90da1269b921848fb63a88dde42f8c2937fcb461e284f66f48ffe2fb9bda6ee8fc64009bc937bcdee27e8dfd3ffdbba2d1878a13d9bd26ea90da1269b922098ffe1999bde2e78dda1848c2a84dcfb6847d10a42f500317787893f1e1966dfa15e3f14fff8659b7e6e887263f1db924009ba93a6c37e0de804d3a4c41e1c888128544d5b02a804d1e2e1966da9b7e10790da2d1849a6eaa1361e29ba21a4846e3e08e9a3e68fc66ee872686f8b52148478b6ea9b92873a1ba84d8d5a8659b6a6df90da2d1849a6e49bba11486626c3a16e6f58c768748e923eb8ffe183a11e1e2616f2d185123459bda6e4a1966ea8b4685b90da1269b7e6daa13631fa1ca874c41e3df8f9611ca19b002852585bc8326e44ed74498ed584dcb461138b461149bba6da8bfa6f68b4a8659b7e10790da84d8522149a15e058a1da6f261376e49baa209a16e2d19b6a8659b7e107849a3e58f9a3a48e9a3f88f821c3846a002a1366e886663759bdd85be1966ea8b4a6da8bfa6f686966f29b7e10790da85b8e923e58526058a1d985bdb926ea8b466da9bba209a1d26c38d5a436849a3eb8ffe183a16e847c2160e181ba6bd5003209a1966df841e436a19a1484d5b8479ba286e801e6da90da2d1849a6e49baa1989b0e6ee88268788f963a48fae3ff860e0858d5a2fe9bda4009b0a08781ce6bd616f6e488264368789400e1966df90da6e481661799af66f283864004d5b6e49baa8479ba22d19bba209a196436849a8788f963a48ffe1989b0e3569b6a6dfa1026c28166)) (q (ReplayFast.packedGroup 6 0x2c9a2ea255898a25d95e25cf8e7a4e8974e1828eff0758efd8e1d6fa39e96fd8dfe31a5d7637b8b6a097384a0963a09729825ce828de83668e08dc22b78af25b987928d395ea8258f4e44c909a8a7a37e8d9939d8d3cb0a340a34d8e0cb0a51a637f28e8ade2bc8e822c5895a5d24fcb4428fc98dece825be637736aa37329da3398dbcc5e8dacd7a37b434b0f582f62c381f60f0836e0dc810a0d28fc609d62c32c083e68b04eff03e8efd8c4cdc28c463672c28cfe3988a1a07fa2b18d8cc22378635f29789cd6d4cb0e1ff9b518d3c80239a63033628e3d1b3c99226c43331b38aea3cc83311f9c7ee399433359497061f983321b38aea0e7a35a294a34e8d48e1e3918d525c594828c097598d3c6ce0cc839e2ba87e68d696525c1a3528d3635b2c08b2e2c9a35726283fd8d4c6fe1be947d8d3c6ce2948aea1f983325c18e1e3918d5239e947e8c097558d2cae28b2c2b288247e71b38aea3cc87e56f4e1de40547e71b38a6a2ba8b022c98b2e0fc9bd225586ce25d973e1b38aea8b583325c18b02594a2ca8d2860a03ea32644c8f4e82987e60758eff8cb824a411911a3bf634b5c5972d1f9d74e1f996d98c9d03e8cb97318b2d7164e85bd35c18e7a5cf501f18281d640788351fcc88623046cf0cc8e1e59486ce5c1a3261fc947a1be82e68d28f4e44c8f228b28a365d48d766f4634b0d88afe82983a65b887a65b397618b2e2ca0ca97520aa9bd51fce3261b387f228a8a428d394751fcc6ce5c187f25b38e7e4978d7a18e867619e809a1188bda39047f31b397063878e7e8d287f25d6a34f2bb8f318d2c3325c1a32639f86ce5948e1e1fc83622bf94825ba86fa0b982b2897a0998c9c6ce29da32649392528d1cd7a8c8634329d8df18c9c6ce8c997058cfcdb28cecd7a37c633710986758c9ca7635e8e7e37c8daa498925e8c8630736a8df148bc67648b86791b3d7061b3975e39e97165d862bb3d5a2921aa4eaf00590963ab46cf8ae86ce5d9971738797151b3ce7e5c1437f18e87de418837a0df86cd273cd8e27362bb3a0970589fcbc22e560a30b983296dac49e77c571b26182815c5c7ee8cc570f3458e415c2c0f20cb57032bf87b682556cf2c287e551acd02398546726482aa26d52331e3a33148bc09a1185053222a27d1fcc7ee8c143331fc95e22ba8f320cc4f3744c90513ccce1e35e8e450ccc3320dd96523cc86fe1b896e61f890613ccc332387a2ea1fa8f360f98f31418ce1e8904f3341896521828aea3cc511f3548de1418d39e2c0a2ba39e93a13cce2d63cc4f372ba8b0282889fe2cb4f33594814e6e1890703c80fa51a43332c089065c58aea299922e48c83763878d7a3cc8e3d0c8c33227783213cccdf237b8a0636b8da62f08ad23238b95241c3762ba8b0238796528ba946629387061fa8f325c68e6639a9b6a27e8a222818cd25b38b260f48ad20ba895624f81d2241970e5c28f362bd893240890613ccc7ea8ba94661c18a4e0dd8e1e1d7970244790a63cc970e0baa3255c0cd962ba8e46354a2d63788c265c062eb2ba8b020f7a2e98cccb0a8ae612f266a12d8cbcc2629180fa221895e230631b39e97618b6ce826f6ce7e5d9571327f8a2237c55db36b8c3a37a47f35c487f257995da38787ee8c18e8257a47f338787f22c29bda8b6a32d8c1cb0a36a8e655c3c32a0cb82aa0ac80fe5c39702592c99a2bb8d8e5925bdb1fc8b0a38783761d882f60f485d682f57135d097125c19bda39f95e584bcd7684b5bdb1fa9bda8c18e7e5d7630738783768c187616f6ce1e0dd87ea1d8875e5948e7e5b8975e1e89bda150a32e8c684124e6860a77e631b0c281f628889fe49484328c65bdb5b887a259486e22c39bda0f5939a1829fd98cbc3762c3a0a20f4a32b07d84118c5ca368b249cf2668aee27341eb0bd8b0e0f583c20d5834e07aa3158c9c63a5b360bb7cd84ea82e63233908df23318cba8a2630736ca3060c385c61b6631b8c685fa125a31f30e8d7a37a631b28889fe33ea1f23908d1637a5bd735e9bd58c5c2c604257135c4971a3a097615c4ce7a39d97118c4c7fa399630f3548e458c2c2d60b2804d8c1cb0e0c383760f446cf0bf86ca1b489fa042848a0d482ce01346cb1b28a221b363032b882b2593c2e68824f9b3e6964e18362ff2aa8aae1d762172c3a2158becb028ba51132c0a2c1047cc36444410b047810a01362f72c28e1237087ce39962f344a8ff98bbc07e0704fd744c8fd58baca6a2cb4d0b342a2dd8b9c16601362e3221907b44c907a27a62df36d8dbe2e562db2888e658b5cb0225f8a622c9505f43c905d8b4c0f60cb62cf3639bd18b2c2b20ca62c72c0a1b18b0c98a2cc62bf1f68b0e384a2bb3408e69273c2d227362b783987de1d78762195a2198acc97a25362af36c8df18aacc4e8a88b958a9e2a22e58e1639162a332e8e1a38f629f28e89662c55bd72669bd585bc99a85b4f634088f618a6cace39162973d586a28a4d11a3f6628f4468f298a2cdae) (ReplayFast.packedGroup 6 0x11c446f106846d149c41e149451f107851d14ac41e14a4523107852114bc41e14b4867214886510fc41610f444b105844924bcaf624b49b726489b50eccafe0ec43a32bf83a10ebcafe0eb4e5f2be8e5d24dcaf624d492b2bd892924ccaf624c4447105844510ec41610e4e9f4428e9d3c4d10a3c44ec74428ec53a5d1263a550cb44990f940ad12640a4f0f4498f0d3dad1263da50ab44990d13c0d0f23c04ea74468ea5425d11a445507f44a907d0a5d12a0a5508344c90813fdd1323fd500f4039145424d00e43b508f40390c9419d00e419503b40390393bbd0963bb4ecb4258ec9422d0ea4504feb43a8fe93c5d0ea3c54b5f4488b5d3a3d1223a3508744890e53b9d1223b94b5f42a8b5d2a6d0922a650834228a9941fd08e2a649eb42089e93c1d08627a4ea741f89e90a5cf060a540173a980153a7ce9e005627315b8c76860c41e860a0b111dc41a11d622f0bb83a72bf83a588aca422c5caf22c5609b2bfa099883ce128cc61ff0fe911186ccb0a86c486f01d886d6f7c41e6f760bf2c2a0bd833cb068334873215887121fc85621f4d4f2688d4d0a9c9a60a944631098461125c42a1254b332c08b312cbcb022cb4b272c08b25275c99a27549cb26689c9274c99a2744917217891521dc85621d487b2158879251cb062514b372c08b35228c85a228454710b8545252cb0625249432c18941253cb0625349532c1895139ccb0a39c4e632c28e6139acb0a39a465f10c865d0d6c2fe0d643cf2c383cd0f0cb0e0f043c72c383c50f2cb0e0f24e672c28e6539bcb0a39b619336da27984bc42e87f610f10ba10d835cc2237b5bdb37c8dee5768da68aa43d32c383d16d4c78e3cf572b0e88a9624b570f09c814d5bdce126d456ef0c38a2551accba8b751373018c69394ccc63628e51429daf271584c273450478bc8f51224cdaa224502f2c3a22d408e19240b4ffb0bf83511f9cb0a38a87e5047c11e3784f5f89983213cfcafe0b983a53bfcae20aca2690d2ce1a3858b950ccd7060cc96523bf834a27c89fa29d8a5a2998a6e3d7946a3cf4fdb446904526cc9920aca26a83589b13e4d70e37b4f5f5c996f65d4947a3d3c0fe1bea0953cfcf3e1be8e7e5204f3f4088e7e89c434b3bf834a3cace1236aa381273cc5e2618d3634c8cc632e8cfa241cb9687c8da637a44ef3319bd90d2c34a8db8efd0d2cefe5c18332594834a27384ee3cf97425c1879a5cea3125c196523bf89ce8b0a33e1dc9392182890620d901a4468f2a5b5946e5c782ea292832d3cfc3325bc44ef13b9021273c6e21bea33e51844ef2b78e7e5cb948289c80fe84b82aa5bb434b3bf9706594834a1b8a33e5b5434b5d096520cc97063bf972a5bc87720d98afa1e6834a13b8b022ba8b26262a33e4e4860a20d901244c8f4e5b5a09a57844ef1dc83668cf84ed19fcf5e88a883513bd5e61e68e0a2be88065b88da282682ee3d48f563d7912a44690a63fe8fda44d87361aa8e5e146846633485ed0d2d70659483323bf972a5bc879a38287720d9a2ea5c9924e494834a4e6860a03e88364049016406913244a911a3fd8f3e3e487321898d7a273a36a5d48c222b884ee89a84360aa867d5cace7e5d0502339f96fd3bfd7060cc96523bf89f227e902251ace1251a538b6f48835408d38a298901d3d2d0223d2538b4e2a2da8e1a37e294a35289c8e7a51f972a883975589cd4825cb975a883c0fe825cae20ac96ef0c8a26289a538b29a901d3bfd7060cc96523bfa35282592324e2a20e5bda0aa0d9a34e5bb620f4e2a3522bc8e825be83661dca34e57a87968c6609759497063bfa3520cca2728c9a0968c497265bd95e651e8a4a03f82e60cb875a88363278b6a37e8c4caea8d662738d3a2718b0caea8b062735c1973e5b6ce7a5d04eff5c183325948efe4e296da8c492325bda0aa0d996ee1bf975d5bbd2325bd95e61e58afe494924e3848b0a3408e623708db636f96e289ca09a4e696ee3d363133848b0a2bc8e825be95ea0d987721e5a31a1b8a3125b9631b57a92564968e122c2a33234087fa39896e636d8dbe826a2723d3939e5bbd13218296ed89cc98634c8d2e3149bdb32e8b955bbd01220d56db5c18efe8d3938b40792332baa2d5407d01e6f6975d407ce828c64eff5c18332594a37a8e28b0a3bf97265ca96ee2baa1b22c9a2ea1bf83661dc83f225d95de4e397222bf87964074eff8e28b0a5c18332594a3662baa1b22c9a2ea0fc8976578973e0d88afe25586fe3098a468e48d92370923289c8efe8268f4e44c90128c988361dc93893bfd6da3bf938589cc60a4e293964e1888689c82ee3d38f5644c911a40f8fda23084b21aa523338492318e4ce128e063678e28e122c296520cc97068de96f682a975e1bf8a468d395e62bf87963408e623648dc25b8a2720bb8f4e3d59132446901241f8836182939a273a3665d49746264888627a634f384a34d8e3cd6e362a2398e2c3325c1a37a8e2972a39e972d8e2d6525c1a37e2c08aea))) (q (q (ReplayFast.packedGroup 6 0x83fa3d690c96c9273c3ea5788aea8e1891e0fe88aa3548dee3488e41247caea0fa83fa24795e20b9a30e8878d5227396fe87296e9273e1ca5d9491f2ba83ea3738a668e1a4da456a21e35495da37ba3063138d22497926290648ab0ac8ae228d89b641aa0fe887a4324e140bb02e946d1f6cc3a37b47bb88ca46902ed47a54d970602e87da5ce947a1ee47cb39d95e91eee4921ee82e61f295e11eec7ca0ac87ba354a4ce57847bb37b8c625948c4e30e8db28888e4220f8cba1ee891e03f83263c8a0fe22a491f48e92360d2a3aa2e548ab578a3d65bc47db5ce970692482b22b887da0f8891e5d4a0d635e88a9247c2b22b8939283588aa35489b68ac8c3603a80f242796522c58c62255850e34c8d361448c12321924287c48ab37b8c5e5c747db10082165d48d7a37b8c6259487da1bb96d51f6c2b22b889928c58f223c9a28e30d90a21b38b165b5a0fe2be8da290c907a47591da22a89ce57740bb54d947a5c18e8602ea2f65d987ca57b83620b9891e93340bb0ac8ae202e925249396e25d797620ba86f6366a3da384a20a3c88d523f58e42331946a8928e621e3a23a1a8862686440bb02e883e1f6a49502ec4020859752578836293380ba5b9891f375a31644f8f2102ecae25b48b168db83622bc82b22b8899292f97663c88f269378d9a83f907a8778ed20e880ba247838e3b9815a077636f0d8a20e1e383a63d5a28e8f6973d5b4c362426913f83fa47d3a1d70654d947a0ac8ae2373a36e5b4a2f636ca2225cba0d64e883e293682e69338e86354913e37b8ed6318a4de935636f494924e92897615b4d70654d947a0ac8ae25b483e292d93a2835a36e5cb56d35c1953651e8dce0ac84020859752936a4ce3a18d5244f8dee3b58c62317965293783268c580fe1bb96d1937c3622b88f223c9a0fe8778c360e8838e1b3815a01b81a5936d5ee47591da92864d79359651835c0f6446896683564d703f8325934ca6e31788ed933c3620ac8ae226d906a83f9b536d4883d932c01e05064c3299a33d887c2e60d88a360ac8ae28ac89b641a907683f8f4a88783a1420d0823ce64631f5a2495bfc2e60ac8ae21bda3da8828f22354a0fe8a0a22e87296fd8c3c2b22b8a4c24e8a20a384a30d457caea918515b2ba83fa456915e4e793a2918ca66918475b1d6a431931c17a01364c34e186f64e764bf5d9a3da5ba64bb2f08e4192dc7da89364b3083895192bc7ba20f64ab2a98b251f2c7ca20f64a73628e41928ce1288f8daa3e48e61926e49a520649f1f1883d835d09e83590a1926ce7651f570b1c19709925d742924ce765cf648f51aa48b88e8e61921c08a86364832178ad191fc3a691ec78e20f647703e824991cc7be20f646f351875d91acada2c5646733f8941918ce1236a8e628c18dfa3928d723588c02911645f122804d916cc022f18b95418c376418645711e8505914c47e140644f83fa3d5912cbd2911cc862e5644384a886590fc5421d8643b07583a18f5c36a8f557530ba82e64e183e2575547b51e9476290975151eca3628a947990dd03a3de64330d8970190bcf3624b642b0d883a58fae3ea0e864273318879908ce2a39c641f28688fd906c34a38f546b3319469905cda635364130258875903ca220d3640b318a369901ca763188df9080c3d2080820a01364033878e4d8ffe2322c5434704b83458fece1236a8e618fdc12e0d546571958d4d8fcc9f62878351316cc5a2e563ef26d8c364278b158fac9e624b622f1ea836a88b63e7298897e2cd63e33878e498f7ce1237087fa39963db0ba86f68c563d71ec8f3d8f4c09621e63cf0b981d60c9a3cb8a390598f1c16607063c33188ded8efc886075a3be41662b38ac89b58efcfda23044871218dc630763bb022814189ee27a0c863b70318141451c2e60759145054c0d6054546735494658ecc08e06e63af1fda2a98eacdba1908d4d8e9c53e1d84ceb2438cea25063a31d48ad18e7c3760f4505b3d5905a451639b8b78e618e5c07e070802e050638b576a2a55cac2ea1bd832d0c4c3125ca63872998b258e0c2e60d883a18dfca528b1637b0c0804d835cc363f6a28e26d832635489e68354b472d18ff18d9caea2cc63532998b3587be1ee8234a972a5892d8ccc9d685186858c9ce1239a631b2988b258b6cbca21e62b341b83258aac47a1b6629f2b98a522c9627b37589b587ecc9615161bb3848e61865c66213d86d585ecade88a616b271a2760b58879856c09e21e60d783588c1854cbca21c613b115845286361133a78ed983ccdb237d488b22288ed830c0d2289572b0c1804d521cc3a8aa51472bd9729273ca6e27351432bfa19544ccae287e512b10aa139449c41e85446b700e86b5414c97241451232c1a2b1446caf28a744432ef8441445c41a86e510b1bf948543ec4b283050f3108a15943bc4c283c50eb107a169439c41e85e50d3105a1110eacafe0ea446b106846918cc42218c462f108862d18dc42218d462b108862911cc41a) (ReplayFast.packedGroup 6 0x9a4c0921185ac36b0a12e68458a39a398b26318576628668f9a3997e160998d9a3c57a1639a395afce7e5af668b0da8f3d9a1cb022c3840a04b84059a0cbce9a065e72c08a162c389f2979668313fa66f0218461990c4fa99b65b70419a333b28f75661c55696d588714e8536124a642125587b3048495270c0662704f6f3db8de161ad88661a997e134987961ac4de1319869621da3266184ca621667f239814599ec5c220f667735b8b9599cce76568664b4d2934e55fce764d1557b55d957a39d957d98ee64a98e44932df8492013664f303849598ac0ce03185f1917c53691758db07598d9674cb0a2c3a64e674960a588e62a58859d39938b0a2c395f65e2976b1ec9769671cb4218c596f65b9a3265f84a2671596f99c996e13199d199cc4ae127998599bcc0e99ac0ce12566674388ca982bc92282b62432ad8ab2890663f019838698f6663456861997ac66e97a665f2ac8a9e933665b09c8d31548ce7654866571998e45994c692542664f2c3a64e57cc7a61e8879a57c664f2c28b0e993977e1e59605993cb0a2c387921e79619992c82a20b9a31991cb022c38409990c0362e5663f3b7819d98eda7220c9a3998dd52239f9529582c7b61eb960998cd3724de8e7e4e0662f02ca5f998ac7aa5f066271ca868e18b66231a5846d987c162149661b02c8475985cc7e14966132fb8c2d983c21606f660b02da5f9981c0ce013660302d847197fe17611b65fb2fe847197dcc7e96c65f302d8bf211c65ef2ce8b4a86165eb2ac8a9e39165e70d48405978d09a97565df37e8df2976cc3a87c65d728aa469974ce7e57265cf3b18fb5972d08e3e365b396c860d6a1c06a10e59ab66a9a8668c84ce66165c729d8df966ad9aa69284d665f59ab13184e266a65c329b8a7605241a301b886684a81a196fc05e82365b7057a5b596ec8d685165b731f861696cd15a14965ab02da5a996be10606965ab2fca5a7185a17211c65a32ce8b4a32b659f01688b221ba59b041903a3b36597057852592dc7d292d65934b392ca01364b70f8a4b5963c07e093a51d962ca5a2bb8d76271658733d889625065832368bca022887d05dc29e05d804d95fc9da2798b1688c83a595edc8a7af859680061ab0228bca23688796d7c59e86a438f2938ae20ac89b641d8eba3d2a3da0e3819a4585b3b2f58bde390439b0e684ce12d84e66ce439b0e684da12a9b5d0e6c39a6d065777b5858e7285eab7aa9faa7bd854e7ff5eab95d855215d9ea995ddeca1579f7595cdc427bd9cd215e9ffd710e5727258576710657316385827b2656f95b9ef21589ccd95bc56a1579c3d95adfa671b858e7a965671a1a5630a8865d342e24a3848d09957c4aa10f655b007803a0b6655700680320b6655312a84b67af654f010802a072654b0ce813d951c086950cbda11863ef28aa3ed94fcdde72a653b3779f891eeca2a1ee65370fda2c583ed55e06693bd834def2733857a7fe4d872bb8d8683e89c55d7e0d20e5439b1309e810e2c38a2a18399372cc06372525f395925e5d765332bb8cc63618e3d24cc93294bca822c5652b7378dd2734652739a8e6e36f8e21948c096947c16606f651b05b81bd24fc98e34d893e34946a710684221a965173108cfa34c4a8b3d6905e3d58afe07588863a98a8a24b432b2938329944ccce392650f0dd8401942caaa2ab8761941c53216c4913244804d287c94e2528a1e2b283d1323cc8e245650329588fd93fc08e02589c9938c34a39260e333e85f10c2e4e20f383ca0c2a0e107bc1ee07c804d93ec122043804d399ce66342cd0a39a64f725c8cfe34c6363354a36193ccc6634c64ef77b9df61c99dc993ac3760f264e72aba0c98f3c1368f364e30db83020f1643790d8865937cc2e04190c73b290c5936ce765f564d701f81bd933ccca39264bf14c875592ece1e1d7637b0c2a37992dc1f60f254c328c8a4653054eb0ba82e653a55573668d9655564a31f481f60f362e32bda2e1924cd02349411f28c811e26d62cb2b882ea8b264870d88f3d91fccca390641b221a0f55d4c8865d463cf319898623d636f33285bd8c3df823749f75882e20a8dba30e7da858e716636f153857a15d9c658c3c55e1589c89882e20a7af9c2e15a9e91882e20a70a85827a662b3153857e15d9fad897c55e159a001882c5561549c35872e00a728856a7e0564f2b6964d237ca3e23760d733285b1525ce7652560c70b9a25e3cf575f36894915d4c0f68f348df28c8a4e53548c723788c628956ff3028c0628956d35b48945536d4da29098495b4c5e625055df0d2947b2f1a4b951cccca07052630ba8329497cd963669495494cd9636697b1493c16214751db25d8b31475c7be831515b8588fb144fdbe26bf823274240bb02e97353a1cc5e8888dee2868d7e23fa48623b40bb02e946d22ac97651c40bb5c180ba54da49e22a49cf3348d25247c2e68f58f56375a28e8c548ab0fa83fa24789ce5788aea0b988aa354a2825cf8dd68c58f22)) (q (ReplayFast.packedGroup 6 0x586c42619c56071e787965df55f357c9606586646b78d9e321c89dd1919dece5ca9f7980ccd9a36597897eec44e1405f877e19fba80c87268165f879199fae1c79f85919c72a1c8a02d7e5df963769fcd915c85a2678a25914c1b206d804d84ee13a145640f191a40d728dca226b9bf5913cb662dd8c69903c2f20a963f77fd9ec2164a0158fbc9fa90362ab1248495039c2fa039626f10c842a1b5625f7fda00a26b9d89581c79658151c723f88f22f2a18d470d1c2471804d46ad1ae46a804d890c7fa37082fe8aa51e31a18672351865d081c20683351df47791e201362331faa4e91d0cd061d043cf0c387f60f361eb07f8d1225356071e4879a581609f12da5a96b0e0fa5bc570b293970940bca4e40b449310a8491582c7a25825a9b155a595694c0829525a432b6a3ed68fcba6957572b153a25d536c8de536499729397290a5c9960a559ab2c299a9530ca4e53050630f8a4a1414ca668c147e31f89061110cb0a41444171058441272ca522725a1329aa535674caea8e159b3387a2cd244c64a864489b253894a226891140bcd9a1bd8de10d5c3760f0410b0f582f60d5902e04259ab267885a29d8daa289599789b880e2049df1663cd7a390597f2948ae6271539f2b38e4943ece76467439b0e6939e43e9e8e1329b6d65de56e95a596f3188511655c2b26fe586b91390695d9c7462b4574b5d19f9615f9f655d1c54e1599fe95c9ca72215885a319a09d5c8ce1e2b45703255939a4b1895a4ae530725e95e54acd2b23a08e7e4c152b34ac8e764ad55e7217885a919539f0e69b967b284a67cd539b215885a93453972b6975e975538f4a2938729da33d4d5c36623047bb29d899e2168db20bf8a250e9c7ba0e95133215a5893f6c7c61974c5b1ef8841312c7d6883432b1c08329222c9722224a173348c2234949cb2b989c9284cc4a31648c328d91311f2ca6a86c440f048883e103a65e2848b0a2c08b0e27c88c257b95e68ce87c9230c78e230a65e1038a122c28b0227c953a5508e768ce953d230cb0e2308216048884e2c084020d8a65e1038a1227ca33a8d7973a2c18fda39d974a5d589620758a2a2854fdb2c18b0a5d397665d689620758a3e285d96e91a48c398ea65e10388c2655884e04848c3997986a10396520488b02230939a0fba3f5230e65e10381222848b0a28589f223083560fb93a239da33a4e748c3997986a10396522c18b0a2c380ea04e812e5c8938e4e893964d5888628e932e2b783622c5909a428a0fe3f697022309386308a4555c8cb062c099765c8974625797255c8c962259972165dcb062c0939a4e5895a4e3596f88c83a9655cab28b380b9575d6ea57587b25b2440f04898a210398ca64dd89a20f58cb6329936682857665d5937154a6a5632da3a65f855e67e589b1efa12d61ad96e61a812266a8fdf927a641150e12e17d440f9a7840e15d8592694440f65f858666c412398ea65e5c1989a628812268f99360999869048e65e98e97066268b022c381221029935048e65e98e970662698a210381222c0968a2c196862c2969228389f23f79956256967e150813223f8e76317968d3f7e65e98e970662698a209b99352adc0961abcbd6863440f997a63a5c1989a62886ae68e997e157859267e840e69446af997a63a5c1989a62886ae6638552161997610399b11abe65e98e970662698a215d854e9a79a0a103e12e1f7a241048e65e98e97066269936997a63a5c1989a1ab8122103a68628589f29918355103cb022c3840e64d46af2c28b0e20199d26654123048878e626a65e98e9706150812e98ea65e5c1989a15098ca1898a122c08a1627c8502119835219a9a12690978236882ee1ab8fde37ca1ea668a43255d45432c08b0e1019935048d8ca19286466a68432626a65e98e97062ad8ab2665876205b8542914804e6b081221208501914cb0a2c392b647a87b64995ac30138b9602381221a18bc61455a9b626810f043a451632d89a997a63a5c198ca6b085c21409a3e099993568fd89a997a63a5c1a64664d59976659a9a15d9a3d690cb0e5875a132c29809668ce76601595769099a1650ccfa33b8b95626e6b6626a5ea9a1a5e5632e65e98e97062ad8ab22848a161d9994265586d26749a9a6329a11655ca122c28a162c3880611e86d5650cab22ad8766997a63a5c18a122c28a162c39ac29ae86d6201589b652a65e98e9706655989a15499426d7c16e6d75ac32ad8ab21d79ac19aee65e98e97062ad8ab22c28b0e1d99ac211e88056b0ca1228586d26749a3e6b09a999ade65e98e97069ad8462024809a021a5e6626d94a655858262666b72ac8a9e2f68be239358cb15a98c95efd7c25ee8e765ef63f728589f28fd66b317785119abc43210b87659aacca22e55937652995615d9935969c0b696950ef10690ed6a9c0ce04f5a4369085766a966a7153998d9a8c026072669f6ac9a3a15f998d950c0929505ac316185526b05a3368c84459a6c2da00e8fc59a5cbce) (ReplayFast.packedGroup 6 0xa17c16a06f685b1e787965de476b10c842e1da685736682ee1ea8a46075836a0ecca8a0ec64a7703821a6c742fb0bea0c1923c5727a4493b10a842e17c43bf0ef89393d2caea2c94f072648efe3d28f058becaea8be572b923a2b25ca9f69923debe7be855a7a664172968aee8e260833778dd6820625b331a4a5359cd66192a415394ce122baa25a3928e5235ba48da14cdb21b447c31f0a20da13c3ea212684b299a8472baa329a10c9fa8e4683f29da345832c376832683b332998d832c7ea83268372ba8f319cee2de86e632b35e9bd935fcd7e2f08ded0f1c3c68ca83d1203e73a665880e78c68331848fb63e1a609a0bc7be15167571dca755875e1d644566ab26789a22ae8abe9aa619f2eda19d987cc76987682b22c886521cc8d221c682729a8b35867c9ae21aa19e35768237769e521c7872a7755ddb1c78726776681f03884960378a259f9c8da9f9681b00b801e0516817168a681a04ddf61279dc1510c222703543f5108e7650f680f00b801e04f4d4b7fd9eee1279f491a0cd423528681a02cd3e18c68072ee807211168030778eee3e967ff007853611867fb2e98445986c69298667f73e38faa9fcc47200285259fbe52296388f19fac7a645052631b992619f9cbca31a631b260a3198b4c3f28be43c3292a2d10dbc36e0f067e30fda2f99f7c28e0ae67db22388f9243c90e25467d72b68ade56567b3109842a14051af46c91ae1ea91a176ce7b276c661b85f8fc2986a7d32d386319f3c51e859846d212c7d221267cb8fb86d19e5cba291d90ed95ec2326ca639b95ea79561ae39a151491f28d8ae2247986a9d4662312ba621326cc9a151678f36b8da62e5a1f29e367c733fa3f99f0c0660e1819d9efc15a06967bb03384f205267b77ae9ede12d9e8576cdda276a84e276c657b9eda57a15d857a735657b9ed9c9a163a5799edc592165857e72267979eda79670b859a95e6797161a7959eddece71185827be67b39ec84ce1319e419ecde061359df19ebcda21aa67ab6508d258facf3683fa3e99e9caee3848e3d278c9e2249907d9e8cbc231a4933258a79a24c83af42683ad91dcf8240a8865439c56e43941eb262a351042c1ea0db8109918cdaa90156070aca0c52a1c2b245049df0da87960ea49db0bf8db289b43af0eb83aa2778a8524dc60a91d49333d6893241789da24d55f358195f1195cdba195588710a98853a1ca6e3a14a8b2578a8939bcdaa9184c473118de928eca3a25981d639b679f2968d768ab65e3258a79a9784e6f2218e6d9e6c9622a564231fba4219e5c58a70d5d4312085116fbdbee08c9d419c4e712355679307b82799e3cc4e37b4a973cda0fe07589e70eb83aa2798a958adc7de9d9a2b59dfcc529df678b024a6f19e1cfbe18567835d0844e5ac677f30f8b95920c99e920677b0ce85119dde08a7ed855a802561b10c96190cac2e60ca40e711f80e59dcc60618296519dbcc6623b676b7d9856a721676712385f994bc2267514e671fb8e6539bcf5a83f905e426a52e24b4a872a18b151f3cdc21f38e6d8fac1d68fa49333d6a0fe417909a24c676309b8d355eec7765ee675f384a6d9864e19288e675b1c99de18e9ce9a8e9804d9d5c7765c162131f7a2119d4c2b226d674f17885115a4cea6428568b5a28e765a46173185a17211a674b4248f8d9d1c2fe201640f0b1a40d581c7a658151132ba91119d0cd8e85b64bf18ea4bd9cfc4b298b480f203881a77d673b6659e519cdc43210b875597acaee97a512307f8d06448673303684959cbce62244a2399cacbd62f489c59c9c08e0b66507113a50582de45216b43a30b9a0b60e8613b04d8c6684ea3cd411d0461cd6723031804d9c7dbd20e5671b14c85ad903c37a90367172a083959c4cb5e43d64e71fba4e59c3cba61124f474128f45504d412113940d9c2c19a0e564bf1f7a4bd286e0ea33f89762a98aaa2508a1a39867071c0a0c59c0c1660a166ff2618d355dac7b65da66fb8d7984d9bdc6fe1ba96699bcc59e3a866ef2f5887199dcd8a99d66eb341897625266e725da29d9b8cd062524c9f327891585bca5285b574f25d974d092cef609266df11e850183accfe25d91da83a8b259b6cdc239866d71e9879e5ec66d343b80b26e866cf11e9fb99b2c47e14264a3384a4a28e466c7384a4cd9b0cc1214466bf30684959aec42a10b839a7aa96519adc8d6234a1399a9c87621ca1460228bca145669f3468e616cedb3a21c473b10784221ce656795986759a1cc921516647109842e16b663b98e87b21ea97b198ed7e61ed977597acd8e89d65e727e89fe1b565ab11385bd8b6c8d28b6493b24e8ad1965c0c604f4eab3aa877d95bc6b2197656b12286d9957c2e690e654b27c8ad194dc62619c444333f844193dcf568a3970993ace1239264d3341894d8e6c17a17e4443110a4f62b1890e314a39982fc7c282f474325c87417f2cff61cd5f977e59fc9917c5fa91785f5928d46a3926333033814589de276295a331)))) (q (q (q (ReplayFast.packedGroup 6 0x29190421fc8dde374832241ba751410d0424138c363aea27907ac3e607a52430c38db28eb523f5cf901e299924248fa8452a2ca8a3a98a8e90e5d8726299d16eac97667456d7a19970520acae20ac87a69fa882a581523b075895e22182e68f283c148dc95e8ef43ab0eaa8a11f2d01e8a780ba2cc467f29280f68ef43ab54da34e4078e566ea973e0ea923a83a92361f2867e57847cb48c880a3848aea20a8e4a6ce81c61f283fe8d68b3227ea69d1f2ce122ba8e4a29a87ca2c98d227f99c867f788b60e19b860ce9d8519fd73e0eaa0ea07197168e48dc27f29c866b0867e5b55fcb1ba96d55cccaea7f2523b407880a5cc5237407923248d923a39460eb407880a2baa0e90ead01e2ba880a0eaa0eb8b49fcba10a3595ccca527f243ab4e48e124078aea2c0971634083aa5ba81d224ea4a10ead01e8f788222ba923283aa392364973257883620ea971e5b58a460bb8a897f2caea2c9a1b2363a7828d7a7420b589c60ff89829094a87581882a2a15bab5d09052407573b1b9a2c9491c362230501f491901e9259739407d01e35e998e8d08d7e36b8da632e92422e59b4710ca3355d5c3da21256fb9018c629e38cba33b8d2528ecaaa32843af0758a3a9e683ad5b8c51a7f2553b36ba31d4cbe6821e2522b6e19b621279b45489e21a17d501f49192265c1901e48aa86254e522b48997064918e7e407a862550522791c880a21380ba8b38e16363973a489868a491a25a97aa5620b58676118a3c2925522792792465b8922648a95ea4cb96dd57acaee2968d766f6532f20289aaa19525b0fb884d495c3ee4cb5247a288d025ce8e828fe925a86e925651a8e1239a878e9b696e649197168d396fa57a836a492c2ee0e9895634b52475ce92465d58d8e4925757491973a5d58c4a5c18e82495925a9e9946a8e45757491973a492d7563a0a8a1491cdaa4919baa5cd524735d924a491a23da2cc6e60baa8af3bfa2628c568a33129705a00cce63286783363a7a51f9cdaa1f967177d084ce7ca670720da1ae829487702788759b9e3e68b58ae602e56070d88a36581642f25ea6e15bac042012838292056e35ba96e18facb7a31a63570fa95e10e8c0f20da83a12a1cae22a156eb5b98e765ba60c70d8a0c58cbe37e8d5a29d867ca462a260cb25d9731825ca668c45fbf02b88b604190c630c5e7b0259bcd793cbca8f4452f0588922a00852d3becbf212f8ef9432d0ca8695caf1a4846d702cdda5af4f5f3d7855a15b9df55afc076867486b01d8869417c28e986505785f90f5412c66e3904f5f77285867754f471a2865d3cbcbf23bec0b67ef4ef74c5819a5094a934fe819a5674a832a09e4e3779e792a0cdd63749e4124bc92a24b89de1608a171559dd5277dc1a1549c0924bc92a7729c0e15a9df524ac54a07145b78478f9d0f3d5a20f396320d8892a5348e826108aea29aa2d22c9923228593fe2558976606982e07588860919742332a3e25f487962778a962798f5a40f8f3a8bc905e8cb892e2a48a821cd8396146818e9e085b5091c1d60d8819a18182463bd8efa8faa1de9c54a171de87725d0a87a5f4492b0f396320d88a4e24a832a9c18f261e7879687797a65f4a4be5d0877a0e48ae266c983924ad6bea2b43cfa2b83ce8b093fd0f3c3ce5d0a8b253495a25af9cae1c0819a0e28f428a390550f3e8b253495a25af8f4672b8a4e1c0a0ca5f483661e497a60f393fe48c8cca60680f60c8a0963d78f223cb983a2a08f36412a6e68a7982e255888624a8a161fc43cf0f983cd72bc77a1dc974283297d13d1cf464ff8e828b098413d1e8aea2c94d256896be293870248c981a03d83223c9a1de72b8f4620b823a0e256bf0ac96bd3d1d4d248c981a03d95a272b882e181974283297d23bf983a9b9982e2218f46087a89a0c8a26a3c88a8290b4f473638f4572bd4d260680f608595a2a2897d283287ea5d081c60669cada28c7723bf883660e901a8a3a8a1415d0560c868b38baa8af3a09841a2acede06956c7606895a60b56bfa269839415c0f648c9819279d0563d489e540cd6be5b14e8f76e9da21299b1d0f3c1f60f34b5b2b882b21e58772450467f1e586ea19fa22d0ecc2ee36887b60ec42972148bb6219902640c91023558b5a34f82963a35a2b0599471670da2e68a869267063ab385a3a93d1e16e65f82aa218838a3d188bd1b3c2b21b3505335e90518e8c74e8e868a72b8a751a28e89a0c8689f363997da26c2aa9d0689700b81bda24c3ea8b1639f1faa39d420cafa2b889920d98efe3829081a23caee2b4688b8b68deda21c3f288043570bd83d60d5410b29d8109a20c3f2a09687f1629bc19fcc12e0d4623307da2316d4c3626d446cb10c842a1b265cb2fe8c7e9fc610385fa1428408b4a4455fbf11ca5ca30a5b7f7ef88b66df687b332a3e1a1de20a16b9705a1ce2de8e441cf8438c920738545a1bcd8e2bba74265f8e420b58bd68b58879a1ac516144845211fa3a5a19c0ba21368639028331) (ReplayFast.packedGroup 6 0x2e180422dba58a6638d7aa0e94728f08dee21385461188d2265d80b903bc0ee4b449277949dda78747af09280ee4b187ae2428926467917a4c091d2278a17a426a0fe6b79b5248049e3256a0264b04927312890b0ec92a91ebc3b24aa87ae249802a012804200d883e1f487c647747af2428b5a24987ae45587ff1f4883d1ebc7ae6b791a11ebc0ee4b18e0a2908da21eb87fe0ba8af60d9970288a909a427912e39789e241e899228b83e21f499592d6c92603b91766b791f9249c90a03b92c69278e6e2d687fe36882e61ec836a3828af67fb899228da3d63d48f563d8907e3a9913a2498e5d2d6c7b20da80ee2d64e6f1ec836a03b927a2d6ca423cfa0fe1ff909a5c08b15242c24a452824a92791822429ade45f490b1eb824a03b919a0da82ee215970296283a6464424b092871a0128b8e1a2865e2dba83a9028d7a41043af08c9985092c90a29d80ee0ec92c60108036092916a49987ba5d691ea084840a636424b092890a03b92c600a804a01080364e1927a458896291897265d5928a49a91de1ec83ad092c90a29d802a00d8b5a5d5824a0bf8db2889a2ae1b4814619a8351092cb7e00d9206125916203b927a4b1802a012804200d8212477824a1ec8e6e4a2424b07589627529d329e684ba12b82492d6c7c649b4adb8ffa42928bc85647c490b0ec925a4aa47ff1ff91ca2b89fed1ffcade2b691c103bc3b24aa9a1203b83b24aa8a66a2491ed03bc3b288080ee1e5d2aa0fe916d03bd9d22558aea215a58a0da839e2c08dce1c692c62bd802a012804200d918e96482e62648a3690e96ea46f8f523d58e022b8a21e0ac8c368a3907e1b397520c9890a01880ed0ecc7fe1e58a660ec8a2e8cf918128bc3b21e58b021ee926d0ecd2c61ff921247b87964638b020da871a215802a012804200da58a2ba96ea38492720758b5a96492de4ae8a2e0ec538f2ba96e91e5c7964b452131e587fe46392124b45273a21916d484c3de88051f396291f11e5d2121e58e7e3ca92011e5d2721e5836a39f97024e38f2a4ba538f0e982de0bb99aa4e352731ff921245f836a1e588565c0a58a39f919246783a689382ee1fe9181484ce7e22492dd44ce83a0c8482b0bd99a91ffc82a4e692d220a939a44c82ea1ff82de39f92123bfa1de427970297552132c392ea36aa45629696f649c5133484802a012804200d9132964521320a939a28d9ede1a2975a29b87fe1dc83662308efe0ac8ae2a2b8d523d0a1de26c86fa8a3909e37b8326318921a48488b297547ff4728e7e1ff91d17b7d1be1dc8366230a8ae35486e61bea3c2481539b7c78a665d691be49b82ea1b9802a012804200da8ae9644b5b25f939920ac82a1c691ee7b78b022ba96ea38492ea2d691d17b7dede7fb8b5a4725edf891a0fe4269ede470970285e5edf0da87967b7482b0c6880a39f882a82591f920ac31a202a09639f91ca20a9fed809c9864e652eb215a58a4ba5fef215a58a4b951c3215802a012804200da58a47047ff00a804a010803646a87fe8935f1f2158d8265f4a5f3878a5d212cd822124a5f2c38376920484b29788497b9c856a275edf0b997020e95adf0f8884d5d6cdb22c3830e915574f2a78aa25bf572f31c8bb232aa11a96f571f1dda7094e7caae4e74ce3387971d337ccde2d28ce1577d5de392571f8bf8e495b6caee8a889c62158b9519fc2e619f55ef7f98dd6809554306693fd520dcc23779cf951fc26e07153a34e88dd23759fe67b7857a72e53a34e8947e3779ee615e9cc151fdf1e15e9cf94e8e0264e4cdde7fb523f4248fa948bc5ce20f429731d9a9903bc0ee0a551470879add42cdb1a6c887266ca506344c95e9413dc5272184a270b50438cd922d40fc41a2fe90b1407db4a12c9e890dcc3e22c381f688ca4b6418901e2b0837227f8a22a078b76304854617d501f0f881f688ca4b617a85fa0dca1f93cdcc6234d49d31b986ea51f48bf1289fe522acd6e8ea4863a2986ce2eda711212c2d227447cb436a5bd0eac08e9a64323407923e0ea8e7a5c19a120c8a6e65c743ab40783220ea92325cb432348f83aa5b6901e0c8831a218a86e02e43230c8923e0ea901e2ba88aa520884a39e87c922ad23e0ea901e29aa7e22c9970639e974d218d01e2ba901e0c8a0ca2cc484b22a901d0cac0f629182e68ef8dde48e4323221923e2918862410832a25780f622f903e83f8f3645183225c1939221295e10c8c32a2578862221923e291904203d88be4138eba0ea901e39e870255087f20c8a89a5d653938d5901d0cac3aa83a93a25509042218923e291901e262a29e5d68ae20ac86ce41d8eba4e4832a8b095ed83ad23e39e9393410831a4078aea1f2898a4e4573f2baa1fd51bcaea8b450435cf946d218d01e218a89e5cf904254d573f407923e0ea973e0fd9fca5c1573f8be901d410d46e5cd904203d973e02e901e44493915cfd23e0ea9fc9410d23e0ea9042255973e02e9fcb39e83cd5cfe366407504348f87f30ac8ae2)) (q (ReplayFast.packedGroup 6 0x28289ee19b86626898df667f86d637686925b943ef67d9a06629858264299720fb941311383210fbd8a661c99f608c9b622029a06160990a65c899a2698a0627b9c2a16e845a68084de504866e6899a226868df6376993e4df83ee0b65a2367d84de688541361c99f668084de68198a6160990a65c8a0a27b99060d483860c794116dbe17e9cf5a2367d990a65c84263459b6e68899be86da73d6dbc9a22679b6d70ad9f659484de6805baf096a5956d8da066299b62641838667d8582642997210989a22679a02209970616e844e54484e212b9a1a6ead9be6dbcc0e3335b6364299726d4cabe19b8aa239148fb2668a0227b8f1a23e5adf2af8aa23935a1f2e984aa2fc8c2d66ac8a6053595b30099595dac99a5da597726b973549bc8b649b590b68098db68199f615d84c66368f6a3ec9909656c9a22678bc2911590b67d9a062098611636d9f61319a0615d843a10f98da2ec9a1d636c99a01e806a6858ab6629587716b83215dac8a622da412685576702b8226041575f37788321c5575b0b6833a64f57275c9993d5d5c07e26789a65d4c1669c8572726689a60ce82d95c8d91a0c7988d5c0d9160c798895bdd86e0c799015b3d90a0c79875579c9ee952539b9d28cd94e3c8b24dd8c664f853071549cd515cd30615c9c5a15b9c8915cc59a15c9f694c1dc9a7de856a80052d34b4857a16285567ab52d34b49c461539c754b4c55a15f9c294b1c57a16299ad4a5d29660252c325d84094afccce8f852970f398454a2d1821024963105896281a527b31fa62e85985251d2c74a5d9500736e900549cdca27234e676ea80ed38ace2a399526f018a795143c4261434b5b01e8b591ebc39e1eb4e27389a801039c11203946cf28d86cd49acbaea0a4933075893148ac55a9875213095a521481ca36a29486b2ed8869480c0869ee51db2ba91d947ec5aa9504c9f0618c9d47cd5e603b51ef4c180ed24ec93a8ad51e738aa72d477c93a917450f143a6b9475e6b69a951c3371a211464caea933518f1e9976945fc7c69904adb2b78ad945bc48e1b6516b1dea709458c07e8f1465738b8655452e39a3e6c5be0c841bb01f816e09a81b93a3c8221844b5b2efa4361054af70258ab6940a425148cc7e3e68521258cbb2823491f3a389622479d99258c4b212b9229247c4c676f48bf22f891e82e84e21379b6d247c8be6d89f2a1399f4122fc8be24784b212d9bad247c8be6e184c27f948bf12b84be12e9b951f0c8be1f0a7b612b84be7b248bf22fa71613184d67cd48bf7a19e821389e8d1f0c49e12a88bd1e5cbb296f47473ee86190e3c4e230a435f3878cca4e791d503bc0ee1d1917e25892d24aa87c224740ef1d18aea03ba1fe4aa40ef03b839e45f874625892c6010803608491be455a54e0c89232464835e0759be24aa92ba1e59a120ca918d0d7d1560c891620d78aea45a9a128a09ee64528d524fca4ae0e3474745f80ee0e789624b1880a2bd8b5a1d1918225591560c8824645b5193066916d460caea2cccb323d28a6a0ff47472589fca2bd898a3d289fa2baa2d2258917e2d68e1e45896ce89291821d1a4ce0c8a54e1de9fd672a90fb1559f892d6ce7a5c591d12bdc9622d68e822bd4b5b5c5917d03bc0ee4a58b5a4b490fa46451831c086ea4604b5b2d69191467caee2974b5b2588dce2d6896239da2be4b7519303b91e646491ea2588e7a5c59201464c0ee91c91e51e5c79625792b945fc0ee4a5517b761880a0ffa201458cb02217899e2ba9721258c0ee2589295455caeaa1e42471de8245258c962a0d92d9258c9624b4513b3d79e0943ecaea297496325892d941fc4e21359b41258c0ee4a580ee2588e7e91c92a9258d2961f992dd1fcc78e90a43b30ac9261092c98a8a740ef03b83b24b487f2092871a258907e2478b0a8afa20e8bd8e121e396ea2bb90fa9a28f568a3926e8f692cd43ee2be47b507f31290f93d8cd8e91f49630928e7631291d11fcc7f249682491fcc3b24b492c645b87f2258878e883891d258c96228f91be2b78b164268a9647b491f39d92dd1fcd75609243b30929a12092973e46383b2247824a4b191be47b92ba45b83ea03d895e8df87f24b3491f2c0871a0e79ee64e38e1246391be4b7891e4b34e6f7ec9f7e15d9eb123cdfa67dc85767a9424b03b824a4aa8e8248c92d10ecc85600a885a00d8a620ec897e23c4af739e930103bc0ee4b649e32e38b922df8b6e39b424b4aa80ee2788af62c0871a0924af72bd92d93cfccca0c84af739e92dd278d2aa03b89e203b92da4b192aa2bd8b8e2e48b7e2db8e8239e92be47e930229188860daa3de8e4927a27e8d920bba09a3d58ea626492e639bcd8e5b649e327892f22d6e34e4ac49e33a08e7a8d3930123cc13e23c43a329387060e849cb26283e62ca490b272866e65f47af2c484050ecc8562168a6225fa76d092ce122baa34e5ba40ef1eb821609283b21c692c603b8962278890928bc3662b7a17a06687765d749e3215802a) (ReplayFast.packedGroup 6 0x3e0a1620a5472f3e28fa23ab8b4a6a640e740e869212b842621a872a1cb8556146818e2b08aba267899a2698a026ad9a9616e952e59496de2308452179946206280e6013503b1a48426268899e2f69ab63218b962fa8eae3e0a13e8589a9a2d486320a399150ebda6e155815e9858f9e3e183ae3f899d53fbcf1a6784fe312b86923accbfa11b4eaf12b9cad0ebc15e155a6163e98cd221a872a0eb845e1168eae3038fe13abc426057851a107818e2b08aba267899a269a6aa1ab99166a59a9e019828e2148eae02a8eb201343af0eb855659484e21379aaa9a098890ebc49a13c83ae6224fe73c69a7921ac86a69b4b57116832121ac556057851a107818e2b08aba26789a621a8fee3d988fa64580660a38fe618d90f22d58b521a286921a3852a3e78e9e02a99d610a8c12178849606285de01384526644fef850851d21ac86a6ad4fe73f38fa2147486b155815e9858f9e8508fae20c8fe221a991523ec06a131843921acfca8458556057841e019828e43c86361a286921a38b422d5844a3a780aa23e849a21a48fb87188fa637996a17699913f8c556057a6168508fae20c9aaa3c3c4e218448fb21a84f6675486b99399d5148c82628289ee0d48522449985d148c55608c84de51285220c7992d0fbc4762f382ba26685560fb886a23e8f0e118973602689ae6174f0f06385b923ec18e0ae855616e899a118965202684de65d991121ac2ba113870f15583210fbc2ba15584762ed885205784262668a0a27b995a1c3849a13d844e21a83ee0aa89ae0d494760c796f662598622fea61602e8f9e1b98f8611b43ef13d849a0ae855605783ee31fa6163ea88fa617986e198903e34f987d23ec556057823223e43ef11384f60ae8ac22af8a06282992e6ad99ee86586621d99a6a1c983ed23ed27a97d8826675486b6209a8e49e99cd1c3c42665682ba15584762ed88520578bce10789a2267886a23e99126a3809a1988c7e98584621c39a5523ec4760ae8556109995a21a815e3c38f1e08c88fa198991664b882697d48fb11d842665682ba21a85563c38f1e08c96520578ac22af87663f8882623e4fe32f38426268899e2818a0a97d9ab669a872696c8c6e2e58c0e1b599ee1a496553c7c2ba155815e625985e6228c7e9858662209a5b23e7987e0878fca1c98d3e616a62686f988e176986d3c3c4262f389a226784de12b985e61b809a3038cce118486b35489ae27b8a0a0aa8352155815e266867a21a83863a4951e50a8f0e6209a8e08ca616852a7c13c3c99a137972212b86ee61b86b2552486b27b8a0a0d4899a69b988a5c084de51542c326b806e0ae815e0e18f0e40e886a2298f1e9f08eda3b48f1285082c2985831a6b4970e6594f1f085a62a0514f0f0578ee23c78faa3ad82c2985996663e8f0b0c69bad3acc5da062447711d8cca9a048fb109995a1528bb6214841e268899e6459ab61988c7e69685261c3cd3e3e790ae2fa8ccd11dcd526b742bb64299726d482b90fbc6925b242bb2af8aa239283ee642997247e85aa0009a0667d8a062829a02209847619999fe0aea68213c9a1a66f86d61a48d7a37797850aed906642997211d866667f828e2af8ac21d980020fb85aa68199f668088265c1899a2ad9a1601d91fa1268a0a27b98720d4831e526877635e82ba52f8f0a377905e68684f666f447768199f668088260fb899a2ad9a16642997247e85aa000990628289ee689847626b8bb652d870e0d4400364299722af8aa299580011c3c49a0fb990a65c84265d5a68213c98e668699be376a5f24158d5d11dda020fb8abe2668aa211d9a162ad8e4d11dda262af8aa2393990a65c83ee0c7987264f82660c685aa9a0a39668688a6702400364199fe45f80021269a0220283ee6429972109831e61c975613c84fe63999be686869297c8f8a3fa8dde1c3400345f849a23e990667f828e680880a3ac99be1a4870a3f88fe685f8fc23c386329f78b4e00084753acd17e12688fa67f990668099f6642997213c84f661c9a1a016a7de3ac8fee5d74eab1a3871e3aa90f123ed17e642997211399066818abe2b0876667f9a020fb8a0a27b83221dd96e61a499be13c84f661c835268688fa0c7976a52756e76429972113849a680880a68199f643c8fc23f8870e8378dde0c79a1a9a0987145fd90a65c83ee2af8aa247e8e490fbd6e664299720fb99f668198a61608426268899e6809a2216e975a45f84ae6ea517f0fb899a5d6a5826859a025b99b626299a0664299722b08abe2818a0a5c999060e1951e26b9a2619999fe1d9950e1c7917e683572764299720fb80865c9517f45f99be1b5a6515d6d90a65c83ee021899a269975a67d9a0268684e25b998a66818a0627b99060e18dfa3779525688d9f664299729a096521389a195b9c3ee67d9a066298582642997228189ee11384f213f9a0268696e6641838668886666898df6376953d688d9be6808a0628299fe1b5869254b56e768699be680990a65c8a06))) (q (q (ReplayFast.packedGroup 6 0x39800e0ae85ca67344330a584310fbcede3f442970399a6e039829669d991200382ba26685820e188120fb85d65c198ee20e821e49580b90fbc42e268899e11799410a5c00e17482b9039c00e0ae85d200382ba10b80e6268899e0a58be265042972818a0a00382ba0398296160858a0fb84661b689ee20c8df26ae9a9620f8dd61a597850fbc42e268899e17299ea2f699410a5c00e0ae85ca039800e0ae8c9610b89a226782962e584561178bce0fb96510a5c2960c8800e14c82b90a5c00e0ae85d200382ba1758c022fa8b62039842e2b089a226789a62818a0a1b683d21978296113a23a11d99ca67599de1a3871e5b2447726889a619784761a595d511dda5e6a5991a1a4838654b429726889a62818a0a1b6865e19e8d520fb800e0ae96521168476594842e26789a60a58536356447726889a62818a0a1b6865e67299d6677868e1c796550fbc4ae13899e50a5ca0a2b083d226684723e08f8a85f8ed63fa8fae0a5881a1a5860e54296661c2a21e56e42976a5991a27098f5039c00e0ae8c9610b818e2698432152868616f83ee0398bea30485061f084760a591e111dc67200382ba1c6863a1cf847623e998a63f996a66483861a5950911dcf663dca17e402851e9889a9611d9919147d9d6640847720983861df42972818a0a0a5443300382ba325842e1a185ca0fb843211bc57a16099890fbc9a2267a4590a5c5ca17486d9003c18e003829614683ee1c3443314187c259443ef34685b90ebc06a01998fd0e3c99a28089ee0fb419f1389981003c00e0a5819e0e38556146818e0eb43ef1aba6ee02288fd0ebd92210c995a649899a28089ee0c885ae1138f1a644991e23b84e222b96950e3c18e155851a0eb419f155851a06383ae00384320a585561468a0627b995a0679aa26b38386147866669f8df66b584e2376953e1139525067c00e0a5818e155851a08e819e0e1987610c995a6aa8c86268899e2f685222e59a6e2e78dda2fa84e230a908e9e1419f08e84326568c86019855605789a2267819e3b6a11684783ee6aaa70e6628bda1488b9669b8b9e3768bea0e343ef057806608e85560678ede3ee818e0c884326568c8614689a226785ae1178b9630483ee6a099e620984ae18343ef0fb84b613899cd0fbc82e188400f0a5800e155815e146818e268899e6439a5a0e183ee698823a9f08ede3ee846e321832216b845e1098b966568c1269999ca12d861511bc18e16e95350fbc296155851a0638d1a0eb42c32668f190a5c296003855605782c269a9a5a672a6168508fae695882612b86110b0c5b60a58556057851a26686661c3844e11684760fb99126a399ce6a4a6163e78fa63e18ede9cfa7c2620823a0b08fe50fbc29616d84761c3844e26889a620983ee64b99ee3a4838612b9ac6449872a54443ef0a585b611d88261998556057851a266a6168508fae3c3846e67c99e60fb8fed11bc5560a585b611d8826057a6168508fae3c38f9e3e1870e116844e199851a26889a62fe84ae9cf846e97da5fa1a2821608e80aa197871a44999326498f1e99f992111dc666155815e146899a6759ab66ae9a6e12b847649e9aaa62283ee9609a9d1cac71a3f645b7155851a147c18e61d42970038296696851e14885560579ab669b998a9859b0e23e45231999ab9147c296146899a14785226aa83ee3c69a9d148cd521a1451f155815e11dcb9e6ad9a6e98585b611d44372fb8b9e10d44772fb84371388dda30a42970038296209991269588266a3838601988122098556057851a266a6163e78fa68458ede9f08eb608e82321829a8610d86663c698826a49a7a13c80860b0443766485da637429700385560578296303843664b9926985a1423eb8f0e6444437155815e3a491261c6847698584368509a663eb8f0e695447726889a61474297003829611d871a449451f69aa56e6b144770e18e920198556057843669a9a5e9858fa63b78eb617698e910dce92155815e26889a619786b269d9ac69858f9e3e9a1428458ede3eb88fa9f08f0e66482326af866662384766b24297003855605789a2269990e64ba6168508fae10d865e0a586b21c8991910dc51a2b08abe1d887be003990e18e851a2b08abe1d885560639706a1d844e125991217680ce635985e137a1c50a5c15e155992e985a1423eb8f9e845800e643851a266991223e8f0e63f992619984f664c85220fba582647400f155815e1468ac22af89a2267862600387261d98296644867219e961a2098be210d992e9858f9e8508f863eb8fe23c399026498c0e13da6aa1488cce9a0443700387262b0818e2af851a18987660a59912586867a155815e10d8bea3008c12649990213886929f3443703983af16e83210a5c556146818e0e1953216b844e5438556057851e4498fa6182a63d003c00e10da535039c9a2267a449003d98a21a872a0eb800e6a585de6ad400f69b86262818a0a1b583ae67584ae1a4903a039872e3f3a80a003828e11a992a) (ReplayFast.packedGroup 6 0x50ad206881a4854c1c7764d552d31c1a3491f6cd7a1f649d33758dd27f989d2154a0414b1e1ca4b19cde1559fb54b1c5821549c7d495cc420d2517f12e9c51456c27a449c5d634b511b7189c6e71f9ae66fc856671a50f3155855272a9bfa7379cce6bc9cca159cdd615950d32b1a5860d250af4159a3a62c856a67e50574159a0a16098a9415c55615498c515cc57241590ae155930542bd0567eb858271d5057161858a1569c65411c03a00881c940fc9863f3503b5748e76573500b266a88d3f6c97a2514f773f68f75400ca7654ea1f29e3a3413ddcf767ae4fef01f81c93f9cf5e77949d71809b1d158d2d215845972bb89d5159c8b25af45631588566165a48d159dc2e1599c593f6d74a7a5855a7b84fd35f7a4da5f64fcf5bf8c693e8c4de7b84f9b0bfa8513e2c36a411a22d3dfce765584f775d19f653c7ce765404f134f08f0b39d93c93b6c23e0899bed3adc5320c84d0f3438dbe9084eaf1c19605249c2e62908ad91c3c926a08870e1c89dcd3aace1e8e94e731928d4d158d2d27b39f7a1589c99356e71e20d4ac34e29169284e85a58087925854a0b54286fe5544a038248fc5274df9a3749f91080c30e1fd8201270ca1237b48ff65fa15a85b48fb2eb88ef01b8865237c8de08b823e6bf48df6c7822a742487321c944e511945d21cc87259686f65a348731b9944659b486f3779fbd21ac1023dfa62d20ecba6136a08d1eccd62353477f015a6d11cbc55a089922a45686151cad4da2378a2a28d94dd1c3e822786460f2b79119130c5ae11be20a0c8444b16c972a0c843af6e284c27ff42c30c381f60f4419f29da2ad039c7ea080406706780660eb82c2039843a3da8fb200382ba112882e2089a9617385b663c444b06782c201983ae039900210e44333108475039c2c201980e610c98fe0eb819e00382ba662838611b98de183844a1719969183c5c6141446f087872d10cc0660b0843211b452320c951111bc18e3e6443301982c2067800e10c82b9112d9b62af8a06398952a20b8e5aa0c999217398dd10cc4760c8998a303996a2fa89a620ba5fe14c868a47842c311b8067039800e0ae8a0228182c201984321c3872910cd412019c0e606782c210c800e0ae806659485a234940672808a0615285821caa1226459aaa2f6860e6a780661188c1e02185c662298f208c9fbd10cc2c206780e600382ba2b08abe2668a0228189ee10c844a15285821caa1226459aaa2f6860e6a78462307801e021a686622a7da17088b61d7969a26b8521112c00e0ae819e10c96521688aa2112443311384321ca83211cbceb684186151cac5821b6c58a6ab443311382c2039800e0ae8a022818a0a27b860e307848613c83521b6843269b46db26686da1608dde6aa46db37386da5b5470f183848230746db1c089d251842c32a882c2112cabe39242c3067800e0ae842e268899e324860e168a816310a77e348965284885826229a9e6a888b25a5419f00382ba11282c2147819e12784ae66042c3067849e12b9982112819e12d84b212b80e600382ba10b899e26986da6449a8e6a298826a080660e180869a082c269e8bae10890de14d8ede0138eb603198ed1b6c19e12b9a6d112c19e12b858a6a2854a06784b212784ae12699829519881067c19e1128582675444b112899a3c6819e1b699ea112990201980e667b849a6788bae10890d6437a1263c48ede21b99d667c83861998eb606b953667298e208c845a9f7986e3c299391b6c44a00382ba147c5a20c8444b067996a13199cd108cc7232b419f039800e0ae844a019842206785c630384764b1851e1319a8a43486da3dd98fa3b7815a08781a51b6cbb2434868f31c8881147cc0e11d92c6171899a66d98de1a390de66b8c721ab999a960851d1abcbae32b447710b89a226784751a3c21e056806610b89a22678ede40d868e666886e06999ba4b18bd23248b951a3ceee087815a266a5822f2986602b81de2488872667419f108868e06799a51a3c4c61339a81147d8661379981108c44a126800e0ae842e266851e18384221ab868e14da7fe8488be26ab9aba6a7858a65d46af108988a10884de69b442300382ba147844a126842e160838610886ae1998be29ff868e61f98822098eaa170988d1abc60e6b7468f26789a6021a605108c60e1379ade0e18582019866669584220a385c60b098ee69e815a02b8eb6214a111183c42e268899e3248bda2e5451f303851e13784e66a0451f303851e62484e2620451f126800e0ae8b62021846226789a610b80ce14d804d112c00e0ae844a039849a147985e1379911147c42e2b08abe26789a62818a0a02180ce01385c6170853e14da7fe39c83d26468bda64a858a5bc95e21ec9741112c99a0eb98fe15e84ce132992661785c696098d6647815a0878bbe112a8aa3dd4477324a27d039c0e600385d60ae443316083210a5c4b697c40e70a583ae0398432147847516dc21e185451f152998263b849e0878dfe10e4477)) (q (ReplayFast.packedGroup 6 0x1bd8e893baceea7af9efe7a69ef26d29d2a13780ae058892218781de3bb8fb93bad49654c854e8019b8a74f80ae01784d205889223ba81dd54cdf6a6dd9d3a13180ae017861e3ed8ec604188a622ca3d27e8550b37298ca542855e636857639b88f274d9b7224880ae01784d2547815654b8bba2ef9f827db8e3638e9e7954bc4463d98ee6077551f134805e3f181ca75f80960c79f6e0408bbe68c4eeb3ba8ef28459092111950f2ce8b3e336550b51794aa5409e927b49d266d08c7e058892202b852e07787263ba8ef27ad90fe4248cde3368e762fa8b3a2d38b963558d467b555031549eb26cf9d2213780ae248861e3ed8fae3b18ee607781560018fc6040831e75c54ab23c85527b154977e9854e7fe544b1dd9675469d09e469855e15d9dc9469dda21549d9d427ddae775854e77d502f216885e25080ed338cce23fbc26e2134fd30c88dcb5ca8dca3f485521619ead3f4dece15b9e91372d72a8ac85929194ce3348843227cc5720c844332028fd2427884e39084328f88aee02e89f28e686661ef8ce110cc43227cd09e2138fd251f8dca34b44332138fd220289f202e909e3908d520f883fa10ca49e43494ca40b998e3fb50d343491a6721858672f51a716685827fa50d37f59caa162a045427c84e3f48cba331895a10ba49e20f989aa0b801e00ea47227c82da17485c247884621ca8d2213fa79140bd54e5ea87f257f4fef1bd984a56b87f25904647191a1c1256c85a21780ee25e89592a8cc9a39249f32bb8fd235a842e843a49e20f884e17385d21708fda8968d8e8b3a276959834a0b58462310872b34c8272144443391c8b1240b8aee27c998e1ca8e4235ba25a3fb8432927943e34b89562138ade0f88b16426a0fe528943a88b948927cd02e2bb8aa62a88a9e2c48fd29278cc62138e3a0f8a47284ba68600b801e00e817a0c582da427846220fa13a27c867a29e865e1ad8a262dea42e228509f9a1803a478502f40b8e4a64da47240b884e0f88c4a3918fee10ca49e46989562b78b1235e8d8e1ca8b16426a0fe52490d242751a73f4a10e392a686060884e00b803a010801e391842e202a792469a51632ea675469ce4a331846205291a613b89a235a94962b451a733e8c3e34c502f3f4842e3878e163868c9a00b801e00e804205b902e13b91a6348a77e310814a9e451a740b884e3f48e1e3268e16331943e38da49e00e865e34c827220f85c21449041434e22e90c94a940bcfd23878c9a05b80423868e16384843240b906a349502f390842e512a5da8e6a4993fbc4325094e8731685452bcc16e3fb4ad705b8545256cd06250443310ca49e5518c4a10ca67210c842e469895a56790623a1495b4698ad632e8c4a331884e0f8843210ba49e25691be5679592434a28a35e87da27c8e7213b495b53a8a422bc959e56095a2418895a40b51a7312a49e21384320f894ea2908af210b8956261897a564959e56095a2418902f2218da29f595962c589925a44ad721384322908fd29278e4235491a6255897a09b832203ba39a41a8d263088d6e5128e1a3928ad62c590a2425954640b998e567544b3908be210b8b96310846220f801ea0b51a73f4842e2028d2e34d94da32585d651e8dca09ea6828e680ba469903b35a8b95372cc9605b892791c854510cd44a3f4a4729a1818292d8c4a20f884e1e385c227c84322558d2209c892622f851240e4433512a47227c8fd220f85d2213a68600e802e927818292d831605e8042007a12e8438c4a2c4880a09ea6e234ca68210c8dca35a8d420b6868510ce68232e842e540814a10c8c4213b88a235a80ba29e98a228955039a0a77e23a88ce2688d6a289949762880b927ccfd29a1817a010801e00ba12e32e8cc610ba28a88889f23488c62052827927ccdfa37b89ee27c8e3638e81cd524d62e39d963151dce1e1928d6e1a08d4d515d83639d9839512ce42512a25a35b943e34b895691e8925512d44a3638e41512ce42512939e92d9625512cd520ac9a422558d2e41ac5d220f4fd314c8fd11fcc2e6481906a20fa0fe1fc543f10b9461427d4965244fd33328e42927883e21383fa0f885d234b826e09c898625e8d8e10b8cca390853a20f85d234980ee976a36e3088d2e2558c4a1e38d52146844e1ca950a3f494569f58b16690909a42790a283f8c36425943e512902e528543f88b943e40b82b2540545753294565664fd31ca8fd251d981e1ca947661394d658d95aa5ae8e0a1bba0c603f8f8a0e19aed51de7d62c5909a83fa22e51d550b55195fa5e7892652254df5379eda7e2854e7f554df5379f6615d9e95537c55e1549eb9536cd2e3008d3552dc26e9d88c0234b4d6b2bb8e1635a8e45529de7e7a085527a2549f5279f261539f2d527c5761579f213f6c85a3f680ed526e18a3ac547758f8e7658e546334180ee650404700980460b69619517c03e9a85457481906a83fa48658a542b5339836567942a58b544b5f6956648194a5511d4ce2309835) (ReplayFast.packedGroup 6 0x98800200581720c883826d084323728cc67aa8d3211fa54e517994235a8ab623d96950e0c2667684373098800210c80160c89eaa20282160e08372099826a093884634c9d2217794a6193c4b61ed43730e0843200083227aa826220282166cf886e0008432927801605c83227aa83820989b3e1398dca331864e52980e23fb8d322bd85de23da20e0dc872a7a7438310c8002005a49e05c83227aa8dca3318262193880a08585520e09b4a139886e52989d23bcc26e76b49d30388d321778af688383727ba88f61cad6a21ca965d21bc4e686290ed1ede18a97c464f229a3d219385527bb88ae22d9ef209a9b49193dea222b88b623c826a6cf426310c800200583223728cc67aa826215d854e19388a68f49fa222b88b623c826a6dd464f927800200581720c88262153857610c9eaa372864e2618d321ed949e03885de21182662bd88f51edc4ce2e9821668790b685fa5f274e824e6dd805e114464f0008432927801605c83227aa8262133854e15d8ba63728cc6085a3d27e8807a1938d321ed949e1149a1e6dd90b6093a17e97c9d391edd65e177a20e0dc9f9e5a8872b1ed95c1193c26e77542630058fee10ca49e000801605c83220e0818a0179eaa0988ba63728cc60858d3211f84525278573304849612ac01a00b81c911fc8a622e88b68f4a00d114c0b22fca4dd0e0c266213426312a84da527818a099826a21185de34c418b6e2855e6dc4173000884e05c883d005c432005846d05cc50614585de99640bb27d89fa30740b76fd9aea0c79c85005c0162f88382109800210c880a20f8d8e35b884e02e857232e80b6518872902dcef21208b95005c3820008e4200580a2909898604da4f29d38279005ce4233183821268426000843220282160628662026884e09885121ca825a0058d6a51840173908cc60b680ba0a292c65188d3a05c8a7a2ed80162748d55005c85243d9102114841e11f815e01b856a0059f2e02d9d3d11fcfc285f9c527259c822409c85114cfc285f9f227dd9f622409f6505cc172114847e18744532ed8b9e81985827394263390884e000838220f8cc6126842610c880a08584f23bc85de34c8262120834a13ba2ce34e80ba4b18452403861e05c8b3a11fd1063ed44534b18a7a114847e6ba9c966f989d2159c0627ef447f01b856a7dd886e7d944534b19c8a6e29ffe74f806e2749fbd062c38220f85663bc84323908cc61098482176847e0d284ee391818a109845219e864e0134ef3216885e03b897a5b4456721383821098002144872a096867a1598ce32178fd9159c84e0968e423318432927856693e818a391a2822face16197418b2a98aae062456719394610e0e122896846200a80860268382338842610c821615c8cba346827a1788cfa99d85663bc92c529edff6723856a7db438389684620268086008801e006a1220008432927880a0858d2634c8cba261897a2458a7a1258bea338900e4159bf67239aea72598b262b8381415c432415942e15a9b8a7629ff668d9ffe0e0c8b643c92c638d8e3a213a4722b483e20e050f337496bd415df6a6dc9f6e75f9f7622d8386508831e7d9500f41585561609faa6dd900e7e85057415855271c9ae64039c69415daf27329cd2403c8b62e884e630b8eeb84d861d338c80a213a5ea02e4a7b0008d3210c884e09885f121bdb727db886e74d41733748172155852f1609fa905ce52a1549c71000c322338852e9a0842651e8432927880a085800219b86620268e424108d161268c423188c6613da14640b834a3ba8e460b68aae00e828a1d98fc64b1817229e900e7249c827149c867229c8e6ba86921c988b25db500f15a9fd66e29ffa7fd8dd622c981529edf726dc9f227db9c5a7df88b20158bb691da62d05cc61e3ed8fae3e1817229e858239bdb767eca73e7c94a7b7179ae6713a61a71841731558552003daf2736a73e715400314b884e51e8432000a69602482529538c4213d81ca05c800e3908d1617c400f109834a99d8d6e32e94623284003338852e21383fa0c883e29a0842651e8432927821609e857232e8d1697a902e3c68e6e4039056159a5da99d8c4230f846229e801a00883165bf8002003855262f45674b190f244685827e29b767e89d821599fa539bc4f639b500f15ca5ea3c68d1640b8cba9a0842651e8ef24b1a5da199a67630f8a7a5378c42118801a0088316403942e5bf54df6709a2e5b3948950bda3a15a98b1403c2ba67e96fd3bccef2403856a7dc9b727c89f6e7d99d7e12e80b2967500f7249bf67219c8e1599ae93bcdfd66e29d8a7fe85667fd4eeb109947a8b3a5ea0b5834a310846114bc43214b846d39bcc0e9cc4bbb51885ed14bcce210ca49e202821621383fa09482660c8a54e51e94de3728cba345945e3ba950a14b855e15d8e6e23c9d366dc892202b805e134951e007803a055952e2268bba5ad9f82310a67514bd4aa5409e927b49d266d08c7e058892202b852e07787763bc954e50b900e))))) (q (q (ReplayFast.packedGroup 6 0x462a3291b3c75a07aa83693086ce48ca83a90288165dc978e3d396611b3d3aaa2c93bd1a9c36635643b331788890a4cafa28d89925ce82ea0ec86e636887a21b38f223c9a28e41e88522ed8fd644b8c369eb86a60a486a11d6ca121d6881e39f87e2532481f53487e31f88e7e2078db235ea3c287397d25ac8f4e606481f5f4a8b25e947e31f8881e36c8d7a8f0a1ce5f298123d396a9207c80a35ea83a8f0a0aa0cc881e5dd966a1e68efe1be85fe4e2481f0eca8b21e8a28e31e96751f8d7e60d98772a2c88c25ec8d5236c881d1d6ca121d687e239f9196466880a35e8a9a39084ee57689fe0f147e3284875a2028d7aa0e87e28f0833239f877a5e796aa0ec87a28a38c7b40692092c5d7120f1475b0dd8e1e1f8a6ae5348ae228d984231e8b162558d7a3908cba8968f324b7a28a1d6a1ce5b14c7b428a28e0ec97a52a1e8aa437481f873a3c24a043575d885fe5b041fb0d581fa04242932ff8291205c2b20eca2620f843932a188160d88ae20e48f428a38a36450881e8284a9b3878d65043c12e9ec810d082d10608380ee0828e1e1fa83761da82f69038d7a3aa82ce1a18086876477f22d877d19cd46619c4637113a7190a4cd3e28d8afa2b889922188d5638190f63978fc231e86360a48a990f8d0f20f883214a0d7e653898223d396c149fcda22bea4320bba0f50ecca360ec43c70dd87ea0f1516b319a6fd2a3ce123988aea9228d1a8c04a138f78a123ca92d64b68e51284ca123ca8a8e49f92829288cca8968aa6a1c853a3894a8f8d38f2a2848a8e28a8ae23328d0234b89562c5909a83fa0a658b4a8f2848f2a8d38ae25eb96428298f52877916a5f8910206392f24bb8cca8e4a25a2a385b945acf2a4bc92ee2848912343a4e64af4a133ca97a23ca942e8d383221de971658b83622848ae2829a19a3d4a0fe0aaa1de404916a482949529fd48e29f54974fe96ae523a391482c5fe482548f27e8a229fc491335b891148ed23a8c9545b42a8ca9457c80a457542f3ca94ce8d38f2a50b8dc2892878e2a1962d50be34e3ca97162848a8658086e650b545791f832150bcf2a0baa8ae5f3506f333a5051b3cae28c5906e1b352cf2a98ca14b2c07ea0681bd496cba23cb456310b84260cc945e1584fd34969e3116cc5b23f4525b20c9df5488d222523523b33f80ed488c6e2516520b1b88835457e34e5cc511b332a47e8d88d25441c2f68e751030d987720e5438b6f4838943cc77a0c850570f9a23140cca7635e998e8da961a3e4a322348902d403e51a16c4fdb9c082813d6c53a99d4ceb006a895250caca2504b6b3d68f020904acb2b18aca1d7410f113810e82d4aab2a98ac639149371ff893507ec1fa03b49db2c389da1ee81092a3c53a8b74a7f102a3ed28bc3665c7493325480ed1d6e28a2a98aaa961a1f239c8b95121e28a28943e306683890f0c4860f0983229f962621383da53183e24fc959624c97c61d6945635e8dee317a83a60397362598a2d29fca7e1d683c260c92ce4b2a83e5154a7f0f0839e265c00224dc402213448712197fd24cc48691c97fd1d6c75a5898fda403475b121a2be5ff44870f0893660c43c34b392ca29f83c258989325ff80024fc923260390325318486609832b2578329121d05660e903253183c258989325ff80024fc923260380f6565875a5e682e64b392ca25d8f4a27d8cea2658f568a3970a5a988aa8968b963108cf612149978e081d2934475b1d6899529fe84a60d43c3415983a43c9836299a8925ff8b6a5e68da240c94c60ba86e607a93f256599d22be923225d980e6098a4a0f088863c88f2641ea1dea0e8a8e29f916a5cd50f3415983aa138e7a5ff50338ba9a1258990325ff50578d3962624c900f31297fd24dcb1224d900d40cc93260c8fda403ce7e60e4fdb24c893760c8e823ca983524cc93624c9836299839e202a31124dc93260d92ce4b2a88656593f23f6983a2da979a8298f5a3c099d248c895625d980e60981d624d96fa5a94fdb24c98364b392ca457493339e983a24ca3de5e6493324c93f23a098323f6946e531493340394c624c8fda60d493340394c61b9879e202903224c983140cd4c6085839e286982648e980e0ffa3e5403d00e60c8e8260d879e24ce3fa9f18cd224c9825403c79e0bb959690aa37660d8d9a2869232609a19e6034fdb0e7831a2028e7a60e8e825cc98312dace7a9309835274cc9e1d248f31279f3d16be20a16b965121be1f2390484787c9bd915cc57240c47b7482922239f92151cad68a5a345733a08e7a5b0447f527849e129818910cc43211f857615e9cdd11fe57680244337c09ed61609c490e0e1929ce437323c837215794950dcd4aa7bc41738358321000d25a00040172daa3e9000c4320008cca16ea0d63908426213826e52d825234b8ce233ba675000c0020058172024a25a118884e09b826634c82639ac883d05cc2620dca49e000801605c847e1ca8d320e085720e6472b09b9da111fc0163fb8372) (ReplayFast.packedGroup 6 0x17883926cce2e39c47b336987b1266c24e45842c31fd82c1251c06249a48c3025a2d9218ce82092409f373809d20dccf23398cfe03b8b95201e3fa3398cf29f180ee87c479b9eca8691cdcd7690543bf2c183bd1b9c4ba417467f257867d158d13e9298226451420b518a76608243e339e82490a4c9d217e424b1cd8562092809e66c92321e688068d78d8e9d0997e91f82aa0b5a4260c883e29e0860687790165e8829220d86e6533484b0bba2968294807158a29e262809e4fe480336da3911e8c80234247938de80e50a4c79235697e9092c2920f085622b9a2d609287f61e880ee1edcae62948d8e9d0a16a0b582ca2dc8d862b382011e8c20e3418976287424b0928562202a37e8d783fd092c24a158479b3d890f11daccd234b456302785621da8e7e611476b027983d1d6cb6e2e38759158ce120a4a2ce0f041fb216885e24c409f027856207e473b0d29191158d17a202856107ec09e1cd8a5a8cf873a07e8ade96288566f582aa202a83a9028f2a0cc877a8668e7e218473b07e9bca4188e7e47f41fb8d7873a202840690299b23ca81fa98e880678d473b962885647d95e91cdc2920f046a71e7a7050e2c0ee25e902d082d46248941eb36081e907ec6a648841eb5c481e9042e1f28f0409f0a4810a67483c235d9bd6962809ea22410b04282921ed81fa39f820a8d783c1082dfee082838a9e7927657a438b5f594d65e687721cd420b0829fee1e883c21e686e61ce87726f582aa902a83a0c8a772066838a20d473b2bb8a5a35e929a6f6420b7fb93f245c95e907ec7b6042829208281fa1ce880a104a21639f97a91cec1fa202841239f94d61b987a21ce40e70dd87ea1da80e51cec7ea78d41eb36082d2212a1da86a8ded042c1ea2308292042873a39f879b8d7a58a215919657a473b0a488c239f810a29689e29e7a40a1a99bd6962809e35d8aee91f83228488dee6f68c5e10ba4263dd41fb4678739042c10a5e681fa39f89da53541fb39f81fa5f58772042979a1cdc79a1fd92425ae86fa80d410b39f87364b992e204294d51cdce7e0ba86e61e88da207e97d60d987723828d7a91fa40a0c896ba48290123f58ff644ba7ae1cd8e5e119851a33481f617c41fb38783769ab81fa35e880a2c548c307a87b70a488924ba98420f0873a8d79bd60aa8a5a2b7a33e1eda26a3d0a28e21894d22909261218cd762bb8a5a4a19bd91edcd762bb8a5a4a89bd91cece1e0dda6ae2c38aee0dd899a6f5a58a0278d762968a9a900a426322a72a8a28c462e5473325180ed1a9c6e61be96690f5cc3a34c42e310a842e17a42931a9873238287721ce87b620282e20a4946e460897625583d62978c7a28b8ae258b982a09181d62a583222798f3a332a2f24408736063851a16e473b1ed829251b83d64fe42e31eda2ea0a4c6a60f594ce2b88a360a487320d98e0a1e68efe26c8f3a2148ff61ce82e11ccca5e0f597cd0b8d0821e68e0a0d987723bf8f3a3fd873632088c21cc8d3e3d0907244b8ae228d89b22ed8afa355886243d8d9e3f08e5ea028bf60b88f05297c7b60f58a5e51b915643c83220718a92722883272a4a5f35987b6455832243c8aea1a983d6202a2860718a928968d6e29783fe7064a5f38783761fa8a5e9ab9cc66508e5a7364d671ed915643c83d626aa2863548d660d89445359c7b641583d658b4d5b1e8879a5de410f14ca40e04341ef03b81ed328caae8a6467319c867531ec79a1e9961528bc3620d99615284c40a3f447b71a98e7e0f5983d0a4e8b20a446a728498460f5c6a620285620f546cf0669c89158ca7654e8d7aa0ea36a90285610f5c6a64e18a2e1ed83d6284880a57c86ce902a83a0cc8c7a39f979d31ec77a829a0fe404920a39f96a91b3c3d62848a2e57c880a20187b61b3880a902a83a0cca5d21b885fe7f64a2f22286a5211c1f207ba452116a7191edca120f586a62228a768cf95f21ed45636748aea25d8d228a880ee15888451edc80a902a83a0cca33e58c877a5e987b65ac488b3878d7a8dca36a3cc8c4e3e48e422ab8cba348a6ae40ba289207cd2245248178a2a5dd1ede0a686b92091b3ce7e57f46a70f5880a8258406202a83a90283321de8fd10e4c2b20e443d728486ce0f5820a8ba8ae21a98e7e8daa372369880a902a83a0cc8a768cf8d7a20788165e7877a3138a7654e880a1b8921a1ed9676400948613b834a51883663828a2e2a98ca25b88f39207c7a21e69775205c80a902a83a0cc819a1dea77235683665f246a70f5880a902a83a0cc819a1dea36a317a7720828a768cfa2ea2b886a622288161b8967a20796a1205c3d6202a40aa0e8332066a7720858815222d77e5e4881f0d989664e54817a0e81c672146a75b097b25f987921b886a51d6d462217a4b203b43d72b8875a202a40aa0e83321dea2ea0f587e339f93f51d6c20a202a40aa0e83321de8a768cf83d64e093b64f286e217f87920d9954235643d70f58fd11b3c75a1b399d225d80ee2998aea)) (q (ReplayFast.packedGroup 3 0xf889c5278e67613b8e3d271c9c62628f4a272c9fa8e483cd271c3ce457a2ea4d789c60f389ca1dc83663848aea2c0915e8ba96ea29a8f4a2788dc20bf88aa89b8a8d278caea0b5915e8baa6c60c88606092a20e1e383c22b88ac21ba95f9272c3ce271915e8ba960d271ce1e0f387ee39a8d1203ba73639443cf0f382490b5e35e0b547b707f82790b5dee62b9880a8b5a32e1ed824a0b586ea1c094890b5c80a8cba34e202a32e27282d60f893fd0b5ca522b98b268b1824a363a742271a47e0b5a2da51f83220669cc23749cb9276cbfa336489b40b88991d6c85a1d6483b) (ReplayFast.packedGroup 2 0x24709189e68f783e20b593f248c8a1a8e48d924fb824a28c89922bf93aa4f8a0a60bba419279d3fe091c246271e3de0f342470f8839e202918225589c60c890f218182461a989765e546a709286ea1a949c70f38aea9b143e3))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,98961),(3,2715964655925323653644),(5,17075106320552),(17,55658136),(25,28358763021),(39,65307165),(45,5216926062096908),(46,16386434642598),(56,26757124263),(57,4510438267477894276),(59,105667),(66,8777019928695458),(67,6838641991430801),(71,1118157804029904973844),(72,114368),(83,13766483845257),(84,4439367835581750919),(92,44648492),(93,3500503850672786564),(98,5990695558203912),(103,33484271257),(104,1803977871144786442),(110,14385500985993),(113,45162637),(115,2310120247737564354731),(122,65383065),(123,7259132839403140),(126,62490254),(128,3501243204868056196),(129,31998184587),(130,2236170154629050221710),(145,15481242681885),(146,31490589),(152,16455144133256),(164,1125974782085728901614734),(165,20217631886863),(169,12252775786643),(174,55399466),(176,24603604113),(184,49890958),(190,4439367835569164935),(194,3501489495608204420),(196,6838365632402564),(200,88108),(202,4262747667444241),(204,13217269045277),(209,11635106588817),(210,17279518606498),(213,2346777785901045023281),(214,17135753573000),(215,50689709),(219,11016496293518),(220,14316511207469),(223,6838643331773073),(224,4602272717717726370),(226,62490257),(227,16317709918405),(228,5849887816217),(230,15965241806889),(232,2181820919266419214),(233,1750392832935080982),(234,14591654439565),(235,8172128239112743),(236,17140195103428),(239,2309813579994122501775),(240,108628),(241,7894518627905686),(242,13078217176206),(243,34124366365),(244,13078081645710),(245,33482723024),(248,30216043549),(251,157453),(259,114340),(261,20075359784997),(264,25028816324652),(268,16789600790573),(269,12674429056479793),(270,20072003291652),(271,20079520534565),(272,17551302427810),(273,20079519484420),(274,31720032316),(276,970258039749507813892),(280,15691170269828),(282,20210784423430),(283,23130097804),(284,20217226874374),(285,16317849118379),(287,5992768953668133),(289,603152198860711980064916630),(292,15896651830404),(293,15829951401606),(298,45161095),(304,44648588),(315,16661983364258),(323,15966046851176),(327,31854512684),(328,6766951976423452),(329,20492642702858),(330,10492234943190538),(331,4185328950868988941),(336,8390192623328397),(337,16105367230090),(344,11014211964945),(345,2165426927223971337),(348,8953903049638440),(357,32805062804),(363,11704902686760),(364,61953188),(365,10699422285438477),(387,24202294082065),(394,21035958691346),(395,21043475934259),(396,21043474884114),(397,25144152716),(401,33604335251),(403,3698763702738959),(405,32812922551),(407,16655125669522),(412,11974940612931669),(415,3664613341934097),(416,33215563924),(419,20149733476396),(423,27952979976),(425,2291114748952093),(427,25028547086892),(429,4456676824486320267),(434,49901219),(435,4929941715302929),(438,8318019688487437),(441,13690644608068105),(451,13080635981883),(458,4584398364663119912),(459,3838469593898505),(460,14320815146638),(461,17141807285410),(462,8108103871060642),(464,54366862),(465,27771271403536),(466,4006951489216804523),(469,25550480554),(470,51201183),(474,61972591),(479,1893942319187499529),(482,14315832778760),(484,2309344393156048262276),(485,10281332988987913),(486,2310029188517922677896),(488,17554119148703),(491,13215788483103),(492,33619830450),(493,14321472313480),(494,17140997254809),(496,31182112809),(498,10386267629963785),(499,34288009911),(502,127719),(504,15412523467280),(505,66974395),(508,6798566689094169),(511,98975),(512,130803),(513,34290920098),(515,49889345),(517,8777019666039970),(519,31327602828),(522,17556937981593),(525,17556010027170),(526,20080191621641),(529,3501384698671211151),(530,1089531021538735177245),(536,25461277),(537,22278551144964),(538,1024516245873188146180),(539,8777157913969826),(540,4474338759325807144),(541,28506688149),(542,30654171780),(543,15696547383940),(544,20149464254508),(546,65369753),(548,66974367),(550,4294759441364491396),(552,15833181032070),(554,124599),(559,31182098473),(560,31327619725),(561,4439755275993715350),(567,11014210888209),(571,22278551144973),(572,5844736464409125),(573,15970888681608),(574,22279759104525),(575,16798213057224),(576,5522757997423781415),(577,2300843185038520583330),(578,30254925989),(579,16386830994574),(580,66971323),(581,31461054090),(583,11429486858281),(585,16106306754186),(586,37820973),(587,22859030573),(588,16382399448718),(589,30115442832),(590,4295462238818219150),(591,4259576243829153935),(592,4294759446207887026),(593,22279761463817),(594,16383207117966),(595,16383207115918),(596,16383071587470),(598,99985),(600,2697482933075846384132),(613,30115445912),(614,23123008137),(620,33081648827),(621,11970670340647444),(624,4494186877221950114),(625,24594907677),(626,29158310429),(627,61984879),(628,4006951489753675435),(629,5638851433603592),(630,25166254480423),(631,5992357174729228),(632,4512130356701398178),(634,7642263195390348310),(636,31720559756),(640,4511425704489986701),(642,4473985939682913308),(644,7894514731614780),(645,5992346437310989),(654,8390129952855210),(670,6907838048788525),(671,4457450948053774996),(672,32810025081),(673,12845321620296708),(674,1018473647945519507741355025),(676,17061789063693),(678,65398459),(680,8318655107520138),(682,125131),(685,31865277069),(690,27296102066),(693,16105367230093),(694,1750498386051349014),(700,23130348169),(701,4277589541349825160),(713,30256771280),(714,30254932128),(715,30256771232),(716,7931629972569232),(717,30255718560),(721,191289),(725,43321900),(726,4957074903077),(727,7011619336587609122),(730,10103414633011208),(750,8530311632211106),(762,17273600960146),(774,8142874722520726),(780,24755145314344),(781,213845),(786,130753),(790,50689696),(802,8354875116201114),(803,31863707274),(806,17273598334602),(807,54105771),(808,125083),(819,8530935482505890),(823,49156775502),(824,51192462),(826,37821063),(834,17554119163042),(835,66965179),(850,6907566392113193),(851,17212950832818),(858,124629),(863,65395429),(882,31720032301),(891,65399016),(895,20141394907152),(904,8989294401258658),(905,17555203658922),(906,17554119161506),(912,125164),(916,34284602530),(920,34291182830),(921,65389251),(923,2715964798449518404138),(929,8246429058154634),(931,20899189512232),(932,2220813917628941),(933,7081983121665035268),(934,6838640511356036),(935,7154040715702963204),(936,11842739051140),(937,7588219999861902358),(939,2182737157393496601),(940,20218438504487),(941,49108524),(942,221977),(945,203529),(946,207625),(949,201485),(950,7328126363509257),(951,207629),(953,199439),(954,24816333901840),(955,207631),(956,7364823259314212),(957,10464699625485),(958,4229353632452111),(960,217873),(962,4582211426487399440),(963,10703273264964140),(964,4583551321938097168),(965,204565),(966,55675557),(967,8736599026449436),(971,4229353627995663),(973,33482186921),(975,121388),(977,16655124866103),(978,59093200),(982,8636002725090978),(983,22859012653),(986,201509),(987,5066311414682005560),(991,7894098247971868),(993,203559),(994,2199942180328199199),(996,65399023),(997,4367592538999445154),(998,17136699139225),(1000,4257175713551239177),(1008,199475),(1009,23124581002),(1010,203571),(1011,1173300048544921586585750),(1012,41976380),(1014,14315164079752),(1015,31323410057),(1016,10351840919839271),(1017,16240655489578),(1018,204601),(1019,28102173325),(1022,14868009003144),(1023,20555726346280),(1024,17142607594649),(1025,4457805617201508002),(1026,17209721459866),(1027,8315422331968132),(1031,2996169743511343652),(1032,187205),(1034,201541),(1035,62496963),(1036,65352340),(1037,207685),(1038,8248979206014114),(1039,600729624854999853539863697),(1040,16798200715432),(1041,45164173),(1042,61950613),(1043,5851894564016652),(1044,66974433),(1046,7568867561991580686),(1048,65383074),(1049,208721),(1050,62751403),(1051,4367590201597711010),(1055,5779596979229192),(1057,199535),(1058,204673),(1059,208745),(1060,208751),(1061,215929),(1063,11704364726317),(1065,4185190698962670092),(1066,201581),(1067,29975189549),(1068,6274522053375496),(1071,8178677569393288),(1073,185097),(1074,27022487767097),(1076,31712112685),(1078,151333),(1080,208749),(1081,20493049820203),(1082,20486201562637),(1083,39487557129),(1086,5985473952766477),(1087,203637),(1090,6767926818665001),(1092,59064465),(1093,10492233063878159),(1094,6781799624863166520),(1095,6782042341648674872),(1096,54365329),(1097,31729997455),(1098,5520509916798281223),(1100,127532),(1101,8742729321386152),(1102,16240655491117),(1106,61950092),(1110,8317828453439624),(1114,31728161425),(1115,16936045473430),(1119,2995319888129824777),(1120,15489849965712),(1123,6768205724679711),(1124,65651373),(1129,22860087341),(1130,3283766948358286364),(1131,6873758849072668),(1136,15899345904790),(1137,3898583485611839620),(1141,28509047465),(1142,59088544),(1143,2198664035711895280772),(1144,12806293366930),(1145,4602343773656676002),(1147,66946705),(1148,66953411),(1150,31853726349),(1152,13766353039497),(1153,23380213643801),(1156,28103220877),(1162,20493046666767),(1163,50681487),(1164,115401),(1165,960818743487814443528),(1166,66946750),(1167,188203),(1169,4087236379032089),(1170,2199417361553258462746),(1171,20486200251919),(1172,8952248132759136),(1173,8847319684960930),(1174,4229349467246095),(1175,8738251657244184),(1176,9857680237408788),(1179,14110969353),(1180,4402419562538360844),(1182,2001149307240846345),(1183,2290930479854796317),(1186,14319463251088),(1189,34156413054),(1196,17488084303969),(1200,7367784510340240),(1201,16790406096941),(1202,13766481746569),(1203,8812479994772138),(1204,2183829453475688982),(1217,4087236248484377),(1227,8212275476602888),(1237,4087236386372121),(1249,65367705),(1251,4202426977839226889),(1252,16783823131184),(1254,20287171644494),(1255,120987),(1256,8600951756747309),(1284,44386860),(1290,4475040795344300094),(1295,32543459499),(1296,5639131145183759),(1298,2069391931958013218845),(1301,124972),(1302,27021411928108),(1303,45172365),(1304,32543459490),(1306,17556680574114),(1307,59060881),(1308,16305880372356),(1309,32664012948),(1310,119525),(1311,28096676493),(1312,8600948530538508),(1316,17488074555934),(1318,2001853751805103632),(1319,11704603003941),(1321,5992772711762980),(1328,14595412521561),(1334,61984464),(1338,12528158519831),(1347,49152838222),(1352,7892861297381404),(1358,65392344),(1360,8946743038458381),(1365,17479206497820),(1374,8953903055929372),(1375,7891212029933584),(1398,33484295896),(1399,8319554378892450),(1401,17209454072986),(1403,16798722609200),(1404,8949636802314815),(1410,6768202503454263),(1414,83604),(1416,2346201817042747686455),(1426,55939732),(1427,2093088959872381460),(1460,14321487285439),(1462,4404043690497125026),(1466,8811378325157022),(1467,4439367835580984991),(1470,17137232331929),(1471,8213862748890262),(1474,9859944751049745),(1476,65398935),(1477,130747),(1478,13834127744136),(1483,3912961640909321),(1487,59081361),(1491,16042700419222),(1492,3500503231391666820),(1495,10984747300048920),(1497,4758337853920645636),(1518,2069500651668174559773),(1519,4584398364667838522),(1562,4295673070035752614),(1566,16448426692230),(1569,1144918902398055750640772),(1574,16312470165133),(1576,29973616685),(1586,29975201837),(1621,2671062640711971340),(1627,33464601736),(1633,3908838338076685),(1635,127724),(1637,25543344701),(1640,17068233376320),(1642,11565311005257),(1649,21041730053650),(1652,65389264),(1668,59081369),(1674,16305880898180),(1679,20080191622693),(1680,7984500744212),(1684,5922058382938758),(1705,5922471102452356),(1712,12804945900557),(1730,24754742676520),(1742,55677125),(1745,125091),(1751,44911245),(1754,11002643238437),(1755,26746787483145),(1759,1921998196476869644842),(1768,5316783586016496644),(1779,4511425704489982596),(1783,20493313791503),(1787,3752000702277491721),(1808,8174063136569901),(1872,31199154824),(1889,65389201),(1900,31181586473),(1939,31325260429),(1962,15965778661421),(2017,8316592448919611),(2021,4403832713893959722),(2030,23264054408),(2034,66646593),(2060,8950049109503552),(2080,16798722586681),(2083,10280714513697284),(2084,8811378329066123),(2087,3697732239499279),(2089,19662508932637),(2090,7894104281219645),(2091,12885122160547343),(2092,25028545501227),(2095,34288009915),(2096,4439367835568378503),(2099,16383070510219),(2100,7329638200145965),(2101,45438116),(2102,13833189533832),(2104,31048944782),(2105,8847113526539938),(2107,17209454042763),(2108,17143959761079),(2110,12801165253133),(2111,211743),(2112,13689750181400079),(2114,12674635214932008),(2115,27295045803),(2117,203557),(2119,203625),(2120,26486067365),(2121,203589),(2122,166669),(2123,31858448013),(2124,187149),(2127,201523),(2128,199467),(2129,52529829),(2131,162603),(2132,31328407749),(2133,187185),(2135,10351841726713381),(2140,974504582780297222),(2141,20280848439336),(2143,199463),(2144,3842394255545866),(2145,1967305861525428264),(2146,20280848437264),(2147,30657317508),(2150,1659615777616837140),(2152,43649386540),(2153,25579378755641),(2154,61180553),(2158,66972910),(2161,5478632319866641933),(2163,33484826825),(2164,4385324640052536982),(2165,1913118077396995599),(2166,17131724417160),(2167,213789),(2168,156453),(2169,12673603213488680),(2170,17551438220433),(2171,923491852253352173572),(2172,8777776389260450),(2173,17135753573012),(2176,65389216),(2178,22860077101),(2179,130750),(2183,4087232486191633),(2184,65400009),(2187,38401764895),(2189,17132664728724),(2192,34273579673),(2196,25550483114),(2197,65661153),(2198,229),(2199,8598475693652016),(2201,9893138809500692),(2203,33065617046),(2204,7503860749834),(2208,64075963),(2209,64078523),(2210,8777913827689634),(2211,215833),(2212,215863),(2215,59091664),(2216,64083676),(2217,8600822928737442),(2218,3284542999021292676),(2222,5174288396265999382),(2223,66945695),(2225,59093152),(2227,128213),(2228,30256738961),(2229,59095241),(2230,31327619716),(2231,8989020060222626),(2232,7444104398663094806),(2233,3500503231391665284),(2234,59063961),(2235,11839114384521),(2237,66945719),(2241,34290919640),(2242,7507624615810182),(2243,8600952557035562),(2245,9857472864203286),(2246,30256763537),(2248,17143955555490),(2249,66968766),(2251,15490521054360),(2252,7048441742037636),(2254,65400024),(2257,33476936866),(2259,130719),(2260,33479303328),(2262,7931631046311064),(2263,109209),(2265,59089056),(2266,127720),(2268,65399961),(2271,59091616),(2273,33479309520),(2274,4494185913276007586),(2275,17556412662946),(2276,130806),(2278,31718447149),(2280,4006951489215751851),(2284,11839786261130),(2285,7047339143139972),(2286,7050432593597062),(2288,65398953),(2289,11839114910340),(2291,27029230225),(2292,30654171789),(2293,19670831480345),(2294,9859950664497689),(2295,130743),(2296,61978811),(2300,26749511816),(2301,8317002859962413),(2302,66974446),(2306,127657),(2307,49099411),(2311,8706511870202504),(2316,19670830431773),(2318,10068163423644689),(2319,17211460253338),(2320,18498979924484),(2323,17074032578728),(2324,3500891359399975558),(2330,13079559566904),(2331,8812961958819482),(2332,99003),(2335,125101),(2340,66967784),(2343,98999),(2344,34283291810),(2346,30255718603),(2347,50689719),(2350,25550480538),(2351,49114797),(2353,3500820990655270020),(2354,7047339142091398),(2355,65648813),(2357,19364385929),(2360,8319347952026786),(2362,66967772),(2363,12254925846064),(2364,31998448297),(2365,10106235355671569),(2366,3500750621911618697),(2367,15147331820165),(2370,29712021162),(2371,7894171539812496),(2372,4512130080474487458),(2373,60661929),(2374,22989052548),(2375,19364911748),(2377,8988400770710690),(2379,5000311534264841),(2380,65653461),(2382,11698578946090),(2383,9636994643980),(2388,11284102795815),(2389,28494080647),(2390,28494080651),(2391,10068163423646225),(2393,16800081865892),(2394,16930540694663),(2396,15964967063597),(2398,5638853448966669),(2399,1750639124755791386),(2400,31328406153),(2401,31058927306),(2402,65383108),(2403,37558921),(2405,5921439236297348),(2406,5857215541300956164),(2408,48883879468),(2409,1839195711235432463),(2410,31720821388),(2411,10734259294966788),(2413,5280754788997532676),(2414,28103232137),(2415,10280714513697289),(2416,8775843361131652),(2417,33484820633),(2418,5378642594998538279),(2419,156425),(2422,8777776390046882),(2424,3418735867608593),(2425,29173310630),(2426,109204),(2427,3842183266588712),(2430,20218434833926),(2431,1839724165220814887),(2432,20217226874383),(2433,3500680253165605508),(2434,20218434833935),(2435,18960943121),(2436,12674015933009960),(2437,20493313791498),(2440,10351223251427879),(2442,31988454023),(2443,20218434833929),(2444,4583551737482203152),(2445,8952246238990364),(2448,31320526473),(2449,45434508),(2450,8953903043328016),(2451,16036109831814),(2455,114349),(2456,20555726346256),(2457,27983484602412),(2458,15829951401609),(2459,15691170269833),(2460,34123072028),(2461,16867739141282),(2462,50681511),(2463,4204719950711295108),(2464,31317904009),(2465,16311525660298),(2467,29973568013),(2468,15691170269837),(2469,16034767653517),(2479,2051487103507484191878),(2480,16455154094728),(2482,15965644460167),(2483,24607281800),(2485,4583551040603061791),(2486,34291178679),(2487,24606230664),(2490,30253356174),(2491,31865278661),(2492,11773214268036),(2493,4041640382981767737),(2494,8952244241743956),(2505,14588969297037),(2508,15829951401615),(2509,49903267),(2511,20218437193225),(2513,4582425771275530903),(2514,188199),(2517,13217241003549),(2518,4185332806545864243),(2519,66968759),(2522,5990972183830573),(2525,8601227433637933),(2526,8174410238603925),(2527,8530729728574626),(2530,22994559117),(2536,8742042127143080),(2538,8530867040388258),(2543,9432437528205828),(2544,4830008073718340106),(2545,66974415),(2546,3429186710475713684),(2548,21041998489106),(2550,8178677567555720),(2553,8741766837915785),(2555,3898442266670341773),(2557,7317582353594601511),(2558,20080190573060),(2561,20081801185813),(2563,11565311006345),(2564,11428923724325),(2565,16317833628297),(2566,13766481745545),(2569,30253596825),(2571,8246431608559242),(2572,2001853407536631311),(2573,65389243),(2574,127661),(2575,33471153305),(2578,33479296162),(2579,59081375),(2581,2182526809497419281),(2583,20841568900),(2587,115413),(2588,17554933384354),(2591,4256187252598905352),(2592,30253593233),(2597,19364384388)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31439,get4 s31439 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31439 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e248f37ea9bbe81f872e756488322088f245289624528a8e220c8f27af88826e284d27f54d1315fa07d335c26a34b48f3220914a3358d1223c9e8a356c4ae7b648f313188f1344cd26343c84634b4cff33f9b4a1399ef533fc4ce1329bbd335c8823358cf36d284de7b64cd722084ca1319ba5276d01e132849e6d949630999df5220cd2e45289da2209b8a01f844a05b8961220c88234b4a8f01f8a8d320c5ce8164883276844a452816e2209bc601f896309a81bd220c9da452888209b826a6ca4883276844a452816e320854a06f805201f80966d29bc22588c722ec8881320c3223a8807e31edb4a15f9bc1311cbee2fe9f512ffdf4a1058f6a3ec861220c9f3d24cc85a24c4bf71719f551fbc8b61fb49db349914a2768d2d2c2e0767be823e017810622988b2793a0692bec23e0899d552b9c2527704a97094884d29fc8c22978a95276c9da29f8a962c54acf2fe939a98b4ac310ba0e63264a972fd832215f8c4529fc0b2230854a2979ebe801805e2588f6685fa5f9297c54a29f8a5e2a59d627bf86a6017a1e22584a979cf8f8285f8f6a3eb87961a99d2929fe0867bea73e01790da2584a5f1528a5e7bb9efe2eb8c729cf945a3e04a5f152844a01789623d98f6a85f8fb29cf8e8e173a05d276c9da2308ae62c58a2f112816e28b9eee74a9eda0188bfd28bc3222c28af9281cace7a249db15289da2b088c2112816e29788c201789623de90e22819ff6800a0062ef8421281ca0628b85c22a549db11289da1719e89276c54a230844a01789623da8fb22768a7e7cb4c473bc81c52ffc0ae08988321878fb63b181020c78fc675d4bf70718b7309b9e612c5d47e77d4b0b0178322089857e811a06a20c8bbe1878fb684584452bedd3e15f9d5d2b9c2560714acf7cb857e7d54ac37cb9e8a7d59d2e28487952a5dd5274f9d4e105a1e23a34a8f946844929fce8e1739f45297debe7bb9eda74a822601886a602b8fb63b181020c79d7676b808e09b81bd281c05e81aa03a7fd9d522ec88322814a2f1058a133da8fb21a94a07089a1ed276c5c611249c7408886524fc076219493b2f0842e033a642171807e84b8e9a24e4913087a09d218cbe251846370318635212c22e9698616855a5a1211c0ce13e879d1fecbda10990391fbc0622e89766431a6111e7c07e09aa67d1dec06296689451dccbf230b908e9fd4703095893d1aae73e9d289d91a9c22618546a385f8fe1068c15a068467301b823a91081ad068c22206846370978145068c8ae2e881a1189cbd68f4460b4ca940e03d951517ad34254680fa56040c32ff80c211c41c315281c114ccaea93a43cf4c494ae03e944d0e7d33a07595710e4cf5e7984383706837f15e9dad0d5c09e06693d10abc53617d987a17a424b95e9c19091c2464dc80fe4f3424703d80f259f409f218809e8f78249027c246027837e09283920f08d8e0ab92760d542af0df824a829879e3d5a28e8a482ad0dfc8621824357384a39294c89fa36f8db65b64333371916d092dfca09242eb7f5857a7b642af384809e0928a4e1c08d9a0baa3da49886a20f082aa1898aee94c8d8e59285968a8885621e80260e041938968e1220da6d9027c8620928e7a027410f6e29ffa22c9ff5027c39e0f381920ab810e8f7877a1dc8246092809e0cc977682a8d9a1baa0a61e7a35e113884a3d489e65f5862630d8a3219c4333091832224487ee9cd8d0e41b8636203885a03b917609ba1e9027c77a1dc8246027880a0cc97164f08b0a340a392332a25a34b89fa2888a0640fa491043c2ae064877a1dc83ce0e7824609292fa4c094065f99762387a40e04388460df85325ec92529b5a6f60d5884a119862617c876632885ff362839735b94610d5c24609297b249486ea0bba2ba82942af064877228b82465919716584419327183ce091860a06482ae5e7839e8d78a2e091880a8e489e686682aa29f42af091824a9bd979e0bb824a366879e8298f568a486aa4258f5287786a60e7a35e0d8a39236f89e60e5818e0ab91ee0d5832291f8cca16ea6463d6435709185fe5aa42af091824a4fc937a0f88a3212d87fa0c8419318283622bf83ce0e7824609292f64bf94065ec92529b586ea0bba0a61a98f523d5a1de425a2921aa84669be899228c8ae23a9a19a0e58bfe03082ae0ad8356126812e7ee84720c88f820648e950d5d6c20d584b61fed11e91f460b0918a2e58a43cf28b839e091824a202821610283ce1828a121dca0aa5f9a35e5f58a3229797761fe9995297c24a36686ea8298f564258d024464a1328b82462028216284460b0f38a2e091880a085840a0e7824a584964629795fe89095ca1bf860a77c4a5f1dc8a2e091880a085840a09286ea78c43cf5c583cd28bc24a39e8a2d294db8a0869d3d28be34e0f34a1f2fe84729d28cd5286cdda7ff49cb94f9cd10f8c19a4fd439f0928e8253282470928e7a2ba824620283e28b4839e272a359091c24a39e8245279cae20f042d725d9181) (ReplayFast.packedGroup 6 0x31da7e631a9f4a2298075034cbce02199da67590c6239814e051913677080d20cd493f0d08d9e7cb4343356893e0d08da227184b612b80862139a6e69ca042317814e37081ea0ce8de60f0a5822d7dd9281389ae80e49c768d9a3a36880862139fd612f9ffe317814e37081ea0ce8de60f0a582897434324f8d5a36889c62d784b612ba04227c80860808bce9a0854a9978066027883e2139caa8119a6e48b9d4608787d218684023ed83428498fce22988da23ea0392d7dc8a3f4a0022f3a682440854a536a7e631a9ff62298bae86888f9271c93e3688d5a2d784b612ba04202182029a58bce152859e997883e213a04669b9f8a31d87d210083420ce96fe3f39d929f988a680e80772eb80762718cad2d7cfd2800a6961679f6a31d854a2f380862139fd62d794da9f98c6a7fd88a62eb8cae43390d6850a126445886674f8076965833a762493f6638d5a368893e431910612d84ae81080862f3a682239a65e053814644d80d269b833678c510736890c63f4910368d9a3a0218bce239814e051913603490f30cd9df5431c9f23ca806602794da34b8c964aa8f0524fcd5a368893e43184b612ba042437e696347879e167a629431c93e3689fd62d7c08612f9ffe40781bd24fcda25368d2e34da7e62d7a696229854a16790c612b9f8a811a03a31d8bae78c8cae104833a4359d92849893d431cd369a5859e15288a68009ff67da8bae31d8cae435a12621980764129d89428c0660279b8a7fe9c8a08d93d1368d0a212c8da1428db8a12e9fd5356cd5a7cb9e8a1319f3d356d0963569ebd425c4a21279fd5129c9da1299ebd015c0b201550832f88e4141ec4ba81150737159caa12e9af141bc8d6a06505f35e8571415df267e284ba6dd503f60299a26004cf733d886d40ed3da4f78e764f5502386e947a44d501f239a819313ca6e05344873138a76121501b4dd969603d9451405d01681988ba6ed501722b88b26ef50138889002053472b51e925515cc5721ca4ff700a8f393f5ccfa3418cee3f54fe31019df53f5c0ee21b44a71299b89294ca527224fd37ff84be7f54f771a49fd13d8c22a74f4f5f98d95113d3d14a09a85093d0d1d239f91b5019ce423ca85fe0194f3b01081bd0cdc3420cd8a253ccd57a3cc8e8239f95b53ccd5ae39e95b13cac42610b84493c9cd0603b8cee3008f0799d8e413bfd52654895293b8cee206f4ef300b801e0524e5f2fa8e5d3b8c07e1404e2f38b849e12d9ef538bde8a1339f51218c4262184e0f7979dc28279d15381e066754a09e7d24d93732821e7544ca737798052fac23e08c9ccd2d7cc022f38c692becafa6ee822e6c14abb3649d151d4c7522fa48830219aa51b5c3121b540676638065106e3f210042fb010838a06f40670be80661069fd6213951a56787061bc942655183f68bda67256647cf9998fa9106c8823498bce34b8066800a00631c84261268c4231984fe13da1466e29f2e7fd841a2fe88522eb82fa213883e1e38aba27c851a56791be1f3959a2baa4e11f3ce765688ca61f3a0be8af90ce551955e53e8b5e3838f892aec26e06b42fb0199fd6567956e1ba8e7a551a3de56841af0249b5e07181be7da854a055927906ad2b24c092ae39e92f1001c1aa00181ad019c06634940570158105080c0ca04f833621340672208e069a0a65e13f80862f3842634b806608082722134203239863607e8146053884e03480ca0d083f6263890e2548aba0bea28a3f34067220820238184fe34b80869a08bce0198272262998e22084fe34b88e62f3913686e8fd255e40672398636997814603480ca66388e60538c6a38b8a6a3f3974e62f8b2e0ce806538bc98e2548aa62b18e49381ce060008e2d3aac06662f4e2f2208e0634b898685182160808e2e72a90d26e9a04a811a03a01581ae2eb8ee243884213a9d37e4e08e764de4e977d79f4a26b9d79234cf1a234a29d3a3ce3e17180ee08c9c5672a84b220c85ce342872939cc8324dc4e6b12b88325a04e5f6bc823a1e24e0708089f2381883e4d085ce38fcdc66bc821e6c14e070808e0638bc83255b4e0b08c9cc9381dcaa6e982324d049f316e89f137ee87e6bc4dc708982326fa42030808d25335e1f28a28dfa27d8c1d080c202335820222084fe4b288e634b4dc3051814e29d82f9080cd2608088826d7888234b8256370a69617c8d2e26188822f38c0ea0e8c69370c4f617c420322080929bc820236dc1be05985f136cc4e612c9f51368c4ae6e94d9f1379f3d361c9f637a473b25c80ee9df45236dd9bc66d986123ed8fae3e1a142972439f6f19ba66d98fe26e74203220809214881c606fa85e00b803a0108166360849a22084263038bce993820247787c60e78fd21ce84090e7d33a53c8d8634b9b066ca92c20e74d930899b29361c4de94b4d833609bbe137a041360c4e61389ba5148c882024a6f207181be00b81663608d2617da64e1f185223594d83113888135ddb766f0922a6c14d676e99d46811872e)) (q (ReplayFast.packedGroup 6 0x148e222148470b34989f234d85d61c247977349cd66faa53e2e68f2d1c2d14a019809e96e86ae4f48d921c0821e7568ca675147037349bea94f92591abdfd63299ffd1a3c442288452327c8d263258d36019809e3ca898e4aa8cf5110c1b6014914a113805206d914a13f8c66019849a0c8844234783562639cd66bc9cda11ac91a31c8acd110d14a13f806602790a239793d106dc06602780521268962085916a256854a06d859e851846a34d870209a845223c84428279b0511ac052258916a25681b6851859e1528216019809e12684fe11a825277d86223ed8fb23e190aa1489e6202c847397b8471148dbc26dd9bb631d86ad11ac96225681b616780521488d1e13f916a851854a0858066027849a39086661a38d661888fb63eb8f868508d7602c847211a8b3a2d28692861a02d1a3e0026e29d3e7da9ffa7fda1024098945148cd2e09585f106dc9620148a5e258895a152805245a8216019809e1269e4e06d824e095870a1888fb6845a1263b1852202c8b0a1e59ef22519eed06dc962256805211281b606c854a3ca8ce21a3826a34b8c963108f051a3d16a7938216019809e126868e347870a1888fb68458ec614880b22c2879674a884a7bc45231489b491c2debe6e29ffa7fd88b22d6468f34b870a1f29bc21a39b491c2debe1c29b89256c9622568d3609a8a21256c95a6d7895a02481ca0148c423ca804205985f233b8f05256c962014895a297cf4e34d495b258844a256816e3ca80523108c564118a7e93e832212685fe1f28a5d29fc16e2b08c961518b961748e424e7a46d297cb1634b444311088f1288c5120144a1f1418051258c962014844e071496301d8961271cf627fe496314080511a3cbb234788c26f19bb61a384151b9caba77d45ff31e9b89148c4166ed40cb032a0c10d0e1760a5405366380523498e423ca85fd01dca8e45240533ca8f260148d2e23990220148d2e239807615c8002390947a407814e31a9136302834214880869a0866e18da65e21385f20cd859e3aa4523000a4d6452434368e9a3643c405301483423ca8fd5114e0026e29ffe7fd83af2e688b601884510d0c3420148e4235b88610d0c0663ca80760148e420eb8341110e17643b43af41a84490d0c09e483a38e15c4053349998e01d80526d99f2e0d08d1e7d3823e3ca947a1b993750d0d98e0d080020149f5a34b9f567cb9b6601d80660278e420eb866e7cf9d7a0c784423a9930e86e9022288a0d9110cc72089823274b9c56484a6967d2854a2eba1850ebdf56281972e7a2434301d8341014d98e0eb805106be1ba15c405306b80522f38f2a0e5c39639041af14881ae0148bce01d8f2a019809e25889f2110883e1738dc61f58ea5110d20e15c937240884423a34963014a696167809236d452306b805201d80660279bc26e98522347878a25889f237e8e5e4dc884a20f85ce6c14963019809e024a696152859e1848fae850a51e35d45236f18bfa14889f237ea83297f9b061a585ce6ec45239a5854a167852106bc3ae06b493f45689f11b9c00215c8e4235b88350ebc0760eb41af6e2805201d81ae1b9883e3479ffa6e285e674f822a3408ea51b9cc023ca8066027920e15c8e42339a67506bc0b2800a00631c86e67fc81ae27c9c8a1739d3e0868ea63958a1d1f2d14a29f8d2d1c2e0022eca00634b82560729d3e15287ca98246e731c8e5a287405301d80520ebc0020d0405301d83ae0149bc21b9883e452844a071893e94646e7452844a05b8066027937208f81be071a0763478709014c0760eb834220f80760d0844a452800294680521b981c624fc5d21c2d14a0258a5d1b9db4a31e8bb28238f7a4388cb50ebc44a4529b8a7f5834220f884e390a0027af8bb2019809e0eba51a09b81e90ebc05e008808e762831e1118f663dc86e63fa9fd21c28d461cf8f450d0c066069c09e5a0415b0999e61034c3ae12d84b26ef407701d80d20d0815a34d8272770415b0d08076034893e9a0854a0219f2e0858066027896271589c66639c567d594da27ca6821528bce431a7e631a922e7d288a674b806e23e815a06949c7085825e8b69d2e7d2815a186806e96b49630999dc124fd14a7a28266a04434303482a77cb8d9e6d940d33688076019809e42580d212d84ae8109eda811a6820d080020a943431528216167824e7e29d460ade66248a42a7431827278c40d3034883e213826609c89f207ac5d234b41a784a81a5034c962431827277d4077356834224f9b6602199da6759f2e7d58f2a7cf84e27d48bce9a0854a01d8dce317814e0518dc207a8036379a28a9609f5e31b8baa32a90d643fa1a63578d3e3a586627ce40773908d5a0d0893e6d99f3e7cb84e27d48076021820219b9d7a199a6821529f2e7d58f2a019939e36382a60f0a5820ad9f4a2eb80d227c9c5648b9d2e32d815a0878a85034c54a021859e3ce9f2682c90ce850922a5d49d2d01dc0764129d7901de6821528bce7d580d216790de7c994da) (ReplayFast.packedGroup 6 0xc886aa1878fb63e1a64a00386cf5508a9239d83e11aadb8a7fe938e7fd45ef1b3805216b85f2256838a2f68cca0c88462006801e02189123a98efe17b87d20668212722891a1aa491303490a62449f251aadcda7159c666bc8c7e1aa493f3979b8a72282367fe46cf0148d2216b895a33283229a0893e3a98efe39786cd24fc93e0c8495b01485ae251c5aa071438b01485ae10988f2251838a1f2494701485ae23c85f21098cca86e832251a80ee083840a24b45237228522715493f368905641c89131559f2d23ccf32027903d231d03a0278f31212c26a34c45af21284c216b85f2093850121bc7d617b484b16b84c217c81663b8472f3618c1d16bc72e13085ae2a585f11f2d46a86e479733280511cbc0521ca84c1188e81276b45ff1e5968116bc05217c862216b872e0e2825634c8bc232e96821e5a3fa17fa8711e5c09e3d7472f18885ae014872b33281c51c2cc3a976a2a51b9ce2e7cba5527ff44a712989da7cb462301485f233283228828166188824e8bb4623129847e7a245ff4858e8248744232eb858a087842285586190d1c3ca2398345136c412092c24a77d444b3609ffe7f584ea6e2406733f9ebe6e284da7ff4053014844a01985de20f444b01980021124567176883d112c052019a67a019844a349805213d89f2024a49e1cb444b014844a99e806511adb8a74f9fd67fd9ffe37785650e5e28a97140670148066172844a4208052019842a0e542fb2be89c66e240670148d2634b82fa27c914a2f386220198986014914a13d8c0e2f386e50d1c4f63038bce31aa64209c920287d866e067406701489f245285c6019809e0f2839e0d143cb13d88e6021a3310d1d98e40e42fb0be8d2e11a825609b838a0148d2621188c2303870a390939e6d7816e10a85c20f28f5a12683223f185fe0d18a2e3f8470b0148d2634b947a303846a26186e76638c6911ac46a0be8052349947a188c5c607e842a1708d0911ac2fa05b80523498d2e2118956303806610a846a3188c6606a8e4257781be3548aa62bb898e02385c6254a3f210486e61c2446b349947a0be8052019809e3498d2e17181fa05b8846303842a0718cea06f853a993808e4018b96268846a1b9841210282fe2c388c68768c6911ad3d64f78e4235886210bec0523498d2e303842a11284f62f382fa0e2898611a8c690becd26014844a13d80922f3872a0be8c0e10a8e229b68cea993472b11280929478d26014844a13d8bce0248d2e2118c0e019809e10a81fa17d872a1b9840a1fd872fa25a64d1cad3d64f7846a188ce764f644731019e6111ad5de0d292ce21b43af135a04506dd23e82b4077229a3b5014d98e06d9f567cb80660278052126807611a89f2715858a0eb9f522e69f3e48b8dde74ba1c63ed8fb284790aa9688c290ebdf567cb9c56162914a019809e12684fe6d982320eb446b01d81b67d580660278052126846a11c8d36349826a141a78a20f85e67cb9f261569d2e3ff922911cc1b67cb805212684fe7a28a0620f84722308bfd11ac1b66d980767d59f2e014849a140884e20f846a09b825234b9d2e1cb85d27c9446b014809206d9f567cb849a9e29f261cba51e74b407706d8066027805211a807645284fe7d48ca67cf407706d9f567cb8066027805212680767d48b9a2879b5e7c9855a31da18501dc46a01f81b67d59f2e019809e014849a13f8c563199e8a2818bb201d821687b887a01e9f4901dc05211a84fe01d446b06d9b667d59f2e019809e014849a11a9c5608c858a0ebc6223ec90aa0eb446b01481b66d98502024846a0598ae606f446b06d9f567cb80521269d2e1cb9b5e7c943af32c8b3e32d41b70eb800206d44431f4840107ac5d234941b707a8d2606d89f241a83ad0e7ce3e29441eb06d89f207a922e0eb41eb0148c660eb81b6452883e13f89f2019809e126a1461108e3e11a86223ed8f8606d805245283ae20f89f2019809e07a8d1e13f839d11ace3e1878fb63e185d21ca44438009b8a7229d3e02c821a1108d1e263846a801477b099a4d51abe18a9cf447307a8449114c31e76544438009ffa7fd810e1de43af019805212681b627c914a110821645a84723738c623cd8d2685183ae09c825e77d8796114a07e757925a81a44531628e0d0ebc21611485d60eb468f2e88c2911cc44208581b645280660278052126847213f8d3609c825e1ab8796383809e434858a329a07d11cc05211c85110ebc3ae027868e381862201b8fb63ec8ec63b587ca01588b69ef9d591f2dbbe2449b051a3cdfa162a07e49ba0690ebdcd27359af20eb9cc9148e18a1a3447301481b6110914a24f8d1e0e285220858066027849a1878fb63e1872a0e7c49a39086660e780b29cf8472821472b1a38dfa162a73e821468f6bca73e736452345280660278f2a7f5903e390872a9b686663dd9781110c1b60148442148868d1c2c09e4f593124fc82b26904523452849a1c2a3c22f88d2627c8c96019809e3ca85224aaa289))) (q (q (ReplayFast.packedGroup 6 0x1d8d02003436f2f68086332846102fc0be239839d0cdcaaa5b4424329ba7d9034e0726ee88b681840770148cca01d40bf02f82420cd407701d800e20f85e601d800e20f85d2014800e346843214180d2021819601d80020db8bda11883223458c8633e883e1f4884e126805210987fa99d8f1a10083c2136a77a89785562a485af8209f89141c05200383220dba20a34586e6034807614180020148cc634685d610c842e0c88d1632185ae8a2a5c60538cfa87ca1cd16bcea63bf819a02f45a31559ccd0a9dfaa1559cd1034c5a2014800e3468d1601d82a624f80d214480028da8ea5168c00e0148d1614280d201d8d1a00088660dbc07600081c5042d67e5a88e7e5a740770148cca0038d0603b8cfa01d85d60148c860db85a21098bda021846204288f1168c99a130436f0038d0603b8cfa0148c860db80520038d16034850a17f407701d80520038c86346843233e836f10988f287c8f9101dc0520038d1614180750c0c3020db45231539fa110cc85a217873102fc0be6fa4077014800e3458431003c052003824a01d43b710b85ce949433774f82227fe424b10b87ca8c9885e173893102fdc8a08b9ccd01dc0be8da807600088f101dc0be01d83b6092800e01485a22f68c9210b883ea0b80420cd800e01485a2144849a9e28d3296e883e17384da0c889360148c9220fa82e010851221385ce10b813a9dea35e26383c22a4a0ce225a6768208b5d092c3b6126800e014807602f842e9e288f2065802a02180a25be84120929c1a6ca9e5e770877e79544db715870273243b7003805201d85a22f68462007a68691c80be01d800e01485a22f6846202180d200a83b50e5c02e932407702f850601d43830e08fe101dc0be1b980523328cc60038c9210b84da000807614889260108396a034523014800233285ae4dd4077136800202f86e634c8052332832217b98a21a8852291c80520038c92151906e3a9832202f80520038c9261a854684385ce007a80ea0682022328a7228986b63bf819a01d452302f86e63a9805216b800d136c0be10cc6e617f43b7014800e02f857210b872a98c8cc6324a28a4178dea29d84d90cdccd637b41171688bc2324842e3188c3a8a284622e5a1f200789b29a140bf0038052045a816348902e02f80026d7827a0a181f610b8406a0f88f102fc052045800e168a8160cd80be21b4337014800e04585a2348902e9e28336202a8161a383220ed849a14886ce99243b702f8ea50cde816348868e0cd8c6223143371688bc2324842e118801e9a188f230e8a9a2e541170148cca045424308e821e75541170148d2240b86aa090800e324842e0458c42319922e20fa82e00b801e00e889a22880020148c9220fa82e007802e0c8989a628842e2f08b9611d884e050833a1a08335045c3220148d2240b86aa090800e324842e000891262886a20ed900201483223248bc200089121a898a286a842e1d788ce23aa77e04a811635a82022898d4210c86220f08efe3a9819a0309a527064623352891a2a483c237589ae188833a764475f0008c6a44da81a30283363a143b70008d2240b8c9210ba80e0538e86a0ba68623388ea9df840217e8e1e94383b6874875d1ecc74a17e46ab23c824200386aa0148c9210b8bc2348902e8a28c3a2e58c5e318870a87c834a1ec8aae25680523328c9210b90025c4862209684060f4873e3bc8545256c052324842e404491b7229c561279c35244c16e8bb46a36629a3615e98bd090c052332800e09084a60148d221aa8c9221b86a209e817a249486f21b805116bc5ae20f486f3488c6207188671a393751aacc6217f424314082411a3c68e1aa9ffa2fa9bb91aac23608e9b891a8e12e6268c5a09485f9090c0521298d2209080023328ea60c885ee3bf819a1a3dc8a2fa9af117bc0021ca45af324989aa0b817a0e74243129850215c40777229cda7159caa1a39ca61a890b5003c0768da805216b807600385ee2f6842613fa682330884e090825a17c4243348902e8a2a33a8dc8c4d003c5ee00080768da805216b85ee01d996e47e8d2224f902e202842632e906233281969768f1a4fc8322026a25e030800e15582411a6cc623178145065cbda332a40a11840d303481967cb45ef01da36a01da3fa01485ae3188cca9a080be17f438b3aa9a350a9c51247e41970348195090df2612b9f89065cdb26d940770e2886e0e2800201d40c36fe9cca26b9cdd003c61e3ed8f86003855639b40bf36882a501dc38a17b85ae244808603a86aa34c8956126895a2028052332a5ba0c8891a17c81d225890b642e90c2423a17e40a8fea4228fbe18780be15581967e89faa7e28ba25d788660c6807502fd8c27369c5662e82427349caa97e80c23ac8f0294f975e02f869a3a28a4227a49631a385567ec9fa27ea9f8a3118ba2879468f7369cca7348c4694f868d246dc8a7ff9fd63778a91244c6aa14485ed1aac5ee126895a0e2880a01485ae13f8c66348893e332a146) (ReplayFast.packedGroup 6 0xefc0ee47c83be07e470329d88068c146fb9d5800d1bae34e1b38b121ba8dce23c46eb1b38b12003a75602786cea0e98051b9d00e16f46e33c293c51b4d3b239d93b51b3c7d21a683da21046ab9598bda410469b1ff869a8d38b12a0e88f11a6e34e1ff8b1223c8b121a687fe0b887ea0f1a73627fa3451a6c09e1ff97062c4800e1dd97b51a0c09e5e0a3da6014657384a2cd0d0c4b60d0410b1be8109188c4e61fb460f234a14517fc4f222042e32e48759082c2e2082423708d938d179c1fa477456752794a50bec09e0be454338ca43d148e20a9a1a39913ec776003412b29c8129136d3d218397ed121e34e5ef446b472809e4ab40df36e80dd10cc2fe0b1863e9f243d33048d310e0dd8e80589ae80a436f1ea8f890d6c4e212b9dc50d4d2060f0432784385ce25442fb28286e21ba952504ac2fe0b3812a0d442af8a783c103cc0f218280fa50840f30c680f218242a72218a462bf82ee3668a8a41640e70399245038d5f203840e737580e5098e26e98186d5092ca360ac8325090c2e20ab804d080d3ba027933506bd35a0279325067d3ce027933d065c2de48d41337848dda781410b0c6910a1bb9785038c0e25889789038d18e03840e70b983622b882b2899a315038d60a57d40df19086d102fc22e08e9ad901dc2366f940674428871014c8ba96d883900cc8a631a400f019800e00c80521718076130807e059824e51c407702f80520db8067003803217880669d7848e01480e210a807606a80e501dc00e019805202f807647e803217180e23328322071825207d835a136406701480be01d91fa003803217685c603885e2036842a9cca64e2d88b7e305806634281ae4188cca2ad832203782420424077003803217185e21308076123a75e01480e204c802a06581a904cc00e10a8052039c8aa13b4077014803200385c61308bda10a85da02fa7322df8d0a036a64e03880be0148cca01d40d340580d102fc032003805217180be03984f2130807e68a40e700c800e17885da03880e68c988f1039c0e63188515039c43200340e3003856600c40bf0038032159a40a07f80ee178852100cc052003842a02f803206788f100cc132014872a0038032039813201480e20338bda220808699ba3320808a72213a65e9279a520e2a6bd00cc05200c81321ca403303980be00c81320e78c4a1128ea5039c00e02f813210a805203984f2067824a20f88f1092ccca17081c613040e700380be00c813210a805233280e606788c6071839d067cd0207e87c9039c0e62518515039ccba332839e0c884821268516098883e07e8d3217087fa47582a5037c24a7aa88b611a40bf8da803304c800e10a80523038bc213e8d1634881fa00c80de31a85fe02f82fa47e893a99088ea23385f61b086c633284ee0c889a26328a25037c05234581fa13e8bc20038c0e04c842a31780de033814e990869a067808601f84c232485c22e58d463e640df0148d220be805234581fa0038c0e10a84ee22a800e10a805234581fa2f08cba1c28aae332832213e854200c8132993801a0378682400819617084120f48381038e67a13040330038fde01484fa003813233281c634581fa9278bc23038cba10a84ee268848631a8d6a0d28cca34880e2993801a00b8032037846247184c229ca6863a180e6100448710aa49e1c280e29938a9e037848624d44fb04c800e10a805213e85e63458d2231881fa0be85ff1f288c5179c00e13e84f604c805220f85c21f584c23488c6231982fa33286260c8846a0dc93fa09288b24fa8e764f9424b1419b8904cc5e63388052092813247e800e10a85fe1888d3209a80661f28571188c052092800e3038ce204c842a33284ee22a862117fc5e63388052003842a1f285e6014824a04c91fa1958d3209a806617f81321798fee34c46571798ce2014824a04c800e150cbc2303842a3328cba87c84ee0d2a28a35384aa99386561ac854115cc00215c462312aa64d04cc62207e800e10a80521f2800204ca36a23c4077003842a0148bda118808611285721f68cba01d41331e58322000862207e824a003842a0148c0e348827a09fa68299084c21a898a22f08c924018b961aa8c6a04c88ea23396ee10146ab2f08c924019002888a5da3bc86569a142cb0b296491a0c4c20c88462848801a021a64e11282a5188c24a0038052346827a172836e130424b179800e092862213e8849188c05233885e609286221458d32024826e213819614846231798ce23188002148c00e10a80521f288f1141db761539b4911adeee1489ff5092c7961798ce2003800211a84f213e80520c8824a882446b01485e61e580020c88ce2126821609e8d22261851685182a6092c24a0148c92003842a12085050a9c46a0a986221a08dde20c8eea2e88c3230a88b62fb9bc5188c62273246838129caa6619f89188e06e6619fa1179cd02014800e10a8c1233885de20f8c86345850701d88f1136c406427443313da36901de1f237b400f)) (q (ReplayFast.packedGroup 6 0x5cf857100dc0368c3856e9dd8a1a7f5491315c8ea5241e25e030858a765a06a26ba089234e0767bc857e7fe48c796d844516ec5ba7989dae15f9df51dfcc9611b402b00a877d1bac02a1ba445f00a845d122c02a122426300a8261090c02a090411700a81150edc02a0ed48a300a89051f2c02a1f246d700a86d5205c02a205489b00a89e11e8c02a1e8420b00a8209224c02a400488700aa289220c02a270486f00a900513bc02a13b486700aa4f91e6c02a1e6485f00aa675216c02a38a485700aa849212c02aa0f484300a8e511cdc02a1cd483700aa7a920ac02a9df47fb00a91e51fbc02a92847db00aa4510c4c02a0c4417700a81751f5c02a3a6430b00a83090d2c02a0d247bb00aa3211eac02a87c479700aa3091bbc02a8b745bf00a8e2114bc02a83944db00a8ccd11bc02a2e5404f00a804d11ac5527e5403780880367fa43df0f79ef63449ffd0f7c3de15d859280843df7c685867b243db1549b3d0efe0227ff859a72543b31bc954d0e4c23a66142e3171827507edf7614b9c71075c42e109a64611b41ab0758b6a95740ef00a842e931404300a8e4235f8aea299a38900ac1aa00a80ee2c18b8e2678b922db8aee07e8042384883648e83be5c596e907ec0ee34181fa000802a8d7884e20f83ba1004037376a02900ac1aa00d8c4a11a802a02792a900ac02a4738e8246d403706a802a01086ee00d91ce39d91c900dc1aa01082aa91c804600d832106ac0ee25d8795010c1aa00ac85a03b912200a80423998469010c04200a80ee9f192b602791d1010c02a39f92a900ac046010832200a80ee2e18d060b8902e25d84023a1892d012c5be0e4402b012802a213404b00aa2022158a7603b8b061ee846a01283da02791ea49983de4ada43283f909a0ec84d90f7e7c603b43db00aa20211a80ee46d8e7e9f191d1012c02a880846a20a804900ac02a20a83de0f6846a012c4863d0402b22287aa0fd80460c8802a472803713e929d00ac85696283c229d80ee2c187ba00a804a01080360aa915246a91a246c91ae0bb836a0e989660ec92b91eace661024797341902d1e4e35e0aa477f14f879116bc58615685ad1d7c09e564473b56f809e53946e39798ff9071c1c68e646cf1549bf226b9c6919fc58215a9d7e26b9f6d16fd13a1548fe516ec5ba15d859278245bb768858676d445b7039c1a15d9c01113ddf21399b250d7e39a3a88dc9011c002011420700ea55a47841ef07f81ed011e83a0118206684884e20fa47e0fa878e3548d8e50a420791f85be35b873a896883e33294621138d2634b86e211641d34d282aa500404792782064648abe91f8d8e0f08cca2baa4ea684804621383ea48c873a35b8d52896883e0d7a65e518844e3498d2e31a8c222c889765bf82de07483a254695c688794510e8d3524ca87f24c341d30f0878e1d781d20e892d250e43a35308eae53483a21bc9489074c1d255595461bc94261b3867e16e94f51d7c32e4b49315081cc4a1cea47e35b8d8e896883e332835e16fa49e1ff94623498d2e1b8875e1138c6a3a98efe30282aa08195ca59d966a5a7a8565ad444f33285be91f8d6e8969462349844e96a8c428358ff63e5475f896a47e35b85be33294623498d2e1b8873a20f849a116cc6a302898e081c5be91f8d6e8969462081895217384591cecaa62b1a4cd116ccca83589f211681bd1b8d4623328c3e25c873a03b8e1a14e92ce1b8475b57b8dd24e447337f58dde7ff472b5418f1e53f46ef47482aa4c046eb2af8ab25bf83491b8c34a94443533548d8e0d4432f4c293264d393324cf94ea1bb80fe292832e3c887be83fa3d64cd46d312f9db919fca322648de2443a2e256443a3497948a0e88de253343a3443a0fe90c9439074d34e55a95b650c950656383a2309867e074a6ea56946cf506956a4cd94ee5568a4e36582e63098f6e5c2469b55a8f7e55945bf00f802606fa64516ee3d60b9a4f50a9c1d60a943ef9ef83ee18c43671629ff90aacc4a1a682aa0f084862c4a49e91c883e1e385be0d984fa0c88cca524a5e216e8e7660b97a6341924916ee5e228a89926118ade60a97a2341927e16e8d2d16fd7ce39d97d116ec95695f445f16f85ba1178f951a6e4721a6448b333845e11694622e585e614e8bba16e848a8b942ab91c8c4a0aa869a00086e10aac3c228a8ade2c486ce000a25a1b4a2f6883878e13e832291f8cca3548d6e4eaa22e0bb8f522b68c3625589b634b82aa58688351b4e25a00086ce1a683c228a8ade2c484fa0c8a47e332883e3548d6e1e3a49e1b4a22e0bb8f522b68c3625589b634b82aa58694611b3c69a12180024d88e7631293651aacd52515469b1a6865f40c8d7a4e1998e8dca83a90282c6369865e1aa469b1218b12265448712197161ca44871ba86ce027869a2c484851cac09e1b3872a602469b1a6888a1ba86ce1ca809e22497c11cac72a1b3809e39d980622286991cace561ba86ce1a68b12027928e4a4a83e5ef470b35e9b45) (ReplayFast.packedGroup 6 0x6d0410b0ae810a154856e693410b68d855a6ab40f3085824602780f1019c8720be806604294bd194c602413445b1169b8d0f4d7f602795890ecc7de1b283b219487550f3cc0e0f4424709183cd264c0c603b48a322889926f8823a742499308b9441237c8de7809d1a0899b311e2c9f63d2422301d878a27082226c040bf01d869e08880be6c041ff25d8d0607f852908ac992807407708a8075253c9e227a894e6d049eb15f85866d249e36e69b5a15d9bc1264c5927b1494f1649b89250c5767c2445b15d9b4d0b5c5767c141ff25381fe250820e17382d6116883e0ff445b24a837f264845a160837d0b5d1da0fd82d5264c45a77d858e768494f34189763cf8d2d250c17a34189762508d2e252c912147494325d8d061738f4a3878aea39189f6199894118bdcf21619c9118acbda264452b253894a27da4a9004e1423f0862a18b80122d48529276c0b26e8a73d1d9c7d61d949c73109d41270c0be3b6878926dd8526158ad126cda466928ad102fceda02f477f300877d26bd3d61219339267c5d609f414b2298149266e5c283c422308b82226ba422b08a899901ddbee08f8075228de02707821e746478732e88a11e0c7860278781266ceda6fb821a7244653194804d14dc5365ee9575265c3761faa4b9264cbce34a454b310a6c10cbc54a0cb46fb1528ad5071c54a071452315285210d7c54a0d746e715286f90c8c6e60c8448b1228321011c0460c843271528325261c54a8bb4243090832125cc54a2bc4967152a66d258c54a9a4495b152a3b10eac54a0ea49471529bcd24ec54a4114937152945d12ac54a12a492f1528a01246c54a26641cf15281cd244c54a9a141bb15281b9243c54a51f48ff152932d221c54aa0b48631528c991f6e4be0c847c346483211cde6ce0c8450f152850d1cac54a3a845e717983211bcc7da0c846e3152a6811a6c54a9a545eb621832116ac54a8f145a71528fc5167c54a8484597152a10d136c4da0c8457316a8321157c59e0c84547169832114ec53a0c84537152a0a9146c5360c844631528461135ccbe0c841cb15281c9117c54a15141b306c8321112cd8e23f43e311783210ecc7de95a43a72218df50dbc2ba0db855215399890dbda3615799790b6c58673d418f06383a601183220db858e160802231283e215c82da48c83b24069b410f8c18e0e980460c88c4a68482db3bf819a244418f06381d600880460c8a39a8828c9235f88868dc80220118322063a39a35f81d61cda20a324883ea0b803a00782da35e86850e9e49e00883a61f080460c88022063a67a88243a70118322008818e882a67a01183220db858e0088582063a20a8e68c9207583a60f880023488c5e20a9ec635a80460c8836e1638582008818e882a39a3248c4a20f9ebaa0b817a749822224943e301183220db858e00885827a080460c8836e1638582008818e8e6a20a324800220f9ebaa0b84baa069b410e9c0460c8836e16380221609e82684973e48c814e6d084ba7ae436f0118322008818e0e9836e9279fd67af84d213584a26e2a5729909f2d0dbe49e0db973e003436f91c80460c88022063a20a148817a8e686a2146a68e0039a122baa84ea0381ce0e78e024da93520db936d0e9c0460c8857a008800e684973e0f883a633c43e30118322003973e0f8819a4dd43e32ba9a12011832215e80224ca82326d2a2d605343b35cf9a120e9d23205343a37038586709436b0da9c821549c5d0dac58215a9f6102dc0b60b7c6f216085526b940b702d858215a83b102dc0b61549c620c79bf1008cc4a0b7a47201185962f884620078aea008832f9a18aa1008caea8b5884e0fda47231287fe000883e011859636383c22f88462008801e006a69299b8d6e19b8d52109832227c84ee92788620c5836a176821225d83a624f83a20cb90726b093563bd43a70e985821549c626fc9ae60c784de51443a71bc83a615a8ef60ecdf660c79d7d0e9c91a45f9c850dac84e0fd8b02011832217c8c0e34c844a2c88c1a0ae855215a98ad0b7c0461658be299b866e1ff800221384028fc800e91c883e1e38d8e0f08462007a69235e8d6e0c8867e17aa68615185ce50f90d234ba49e243895624c898e180a0da0f882de1ca869a0da83a60ec890517ac00201185962f8a69299b8d8e35e866635b866e10989f232e85ea13b467f011832219f944a3bf45eb011832217a8c0e1b886f222f84ea9da48bf725856a7dd46e3160855271884e271c45eb011832222f882a1b8893218080460c883e217a86f324b9ae90f8c0460c882aa1dd83e25f897761bc9c8524cc0460c881d299287763c4444b112839e0e8492f15a9b71249c1d299282aa4de86f24eb491b02d9451165c04684883223908bda47e8462410801e026859620f83c2030873e9a149075f8877656b46cf8118dda81f467f10087923bf43832418382160858673a9cfe26b9bfd030d2c619fa25e030855676089ae7e843830e0859a49c467f19f86ce49c4573)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8858216399790cdc09e0aa934d0b4c2d20aa8c4a4c842d34c4809e4c242bb031804d0aac2ba1f882a90aec9e20aad3d204ec04204e41fb1c2885504ec13a011998e3908d5236393f207e82aa2baa3e207a931e4c193c50aacd8e0aa93f2011931a50084fa0d493c241da4ae3aea3da4eb41fb4d2957e07a934904ee35e684865e3958139044c11201341d3853878106ac1aa62f98d216198ad06ac1aa1b69a3506ac5821669a4d063c2ba06398be15498ad063c56a1559a3503dc33e1a840b707e856a1559ffd01dca7a15585827e8404301d818e12685ee01084c22f681d6213804632e8002902883e2a481ea1cc800e34886e23108c66160856a11ba14629e9f6635a81d101dc04217b804601d80b6345883e0c9875203d866e19892c62e782d234fa1a643da17e3f0890217781a90b4c36a72940f701180b6321807617b8042109a5ea0f08f1a0308cfa21740b701185ee01080f621380760b48752126880a20f83360e083ba34887320c98bee02d82de96e82720fe8ba230a90c23fa87160c6844102dc0461d4880a03a84020da85024b1866e02d87163fc908e30c88a622da1460fe45032e79b0a34f90ca42e4403011880a19992c66c290c23fa866202d87150eec0760b4842634c8c420ee8d6a13b41ab06a9c4d0eec04617b804220f833601d884e0b4a4f285183fa34c8c421b88c620e0875212681d3011842632e800213b8d3a14092c62ed8dd620281d208883ba100831a3558b461c54503109885d0e0c0760b484260e08d323108cba2ba847721788710e0c1ea2c4833617b804201180f60b4849a01d880a348897e0c9a1462fb83820feca7a1549c690e0cba20e040f703d9c790e0c38230a433717b8042011884e0b4849a01d880a736800e2c483fa07a8336348897e0c9a1467328ba28428383430908a3a2433707a804634c8c621b8893e4fe432771c838273442d3008807506adc521549c5503ddc9e1549cd901dc5ee13080431ff807607a884e0fe804603d8a922998c9201040f701d8c9203d8a66010c42e010953a1ea40f701d81ea21380760fd83fa324842e0118aea03da28239182d22448e162f6802200b801e11b923205089c503dc84e01d83f60fe923207f959e35480f64d883264c740f758b8362533981660a80f625781a90c9c7f236383c10b4caea011a282244a86e21383f60cd413b99282aa4fd407700380763248046008884e00084028d7883e1cb817a10b889231285ee17487be170893211d86e204e8d322638326225885e0b48a9216087590b4c022011842e22482d2241879256744771448d2208842d310b86e204e8d320ab898e21788960c94077312850237385ee01182ea6288002324842e20f82d237787c61cba57200b801e05e81860608d2238d8e3a4028ad2268847620a8c42051818e249807626d450317b8046628884e0008402324842e20f800e1cb818606082d22248e3638e8a922b4833f62b857662742d320f872e061817a1f1804617b800e0ba884e00084021a1833a0cf86760b4873e17086b61408df20638926194867d0bac78a0ba858e1609eb91e2dc8672a857670c467b7fe858e7b1460f15d9c39168dfa61689ff90f6c18a15d83da6d045f313a907d0fac8622b4409b2f6809a1184337956868507ac1ea21342af0ab9cfa3759cb90abcdd252042373099b9507ac3fa011892a0fa83f620f81ea91c87c619e84c21cc86e2348860e0ab8336354866e08d85f21e294a202d99551e2c4c21dd893e4d5931517cc92a1d484c21b885f24cc941602d893d17cc6f6509423724a84c21b88ef683e80b64d5893e08d93321bd9fd50cdc92a1cc8d228a784c21838d162f680c2955a55a026846213d85f2084878a0cd47537189c861549ca919ec83e1f181ea0fe804624a83f607f8c9e1cb867a34887522f68bd24e8475320f81ea1cb83f60fe80461f181fe327867a25f83961708d221448b1e007a47224a8b02118818e95c93a23778e3662d81cd19ec18200ea29e956879a38d875219e479b2ba95e63d242371559f8a7e89fa66dd84de08d47331cc879a160856a22f8dde7d947331cc89ca155a53a7ea479b1e69c861549c611e6ca0637783831549c9507ac83e0fe804624a89f207a83fa011892a27c914a20f81d60fd860e2f3890a0f085d234b8b1e282879a007a55a1188382310885d282c1d62214a073779c71222e0828108dd2813472f3248799086c58e749821a6d043d70f5887230e8cfa0f3872d0f5cd6235c86ca51883d5221cb762214873391887239048872e086c90ecceb60ec472f36b872d0e9db460e9402b10b80290a9c95e0a947bb6d187b9197c88a197477f10b877d1e6c8860114773191879914ac4b61dc420b1f78209083c9760838529280ce7a2788216027959e27acd7a44c804224a81d5278c09e2788a6627a914e2ba80423588d7254e86c927add86278452b3418529278ce7a270c09e567487338584ed1b2c4ee15bc34a39242fb13683e1062c18a) (ReplayFast.packedGroup 6 0x2b812e34b85de172a05a7eb85b2208841e058869a18686f23ed828a3a7412f6f080ae81aa07622c806281f88f634a84e65d985de1728d023afa05a7eb96a23b981620dd87a607641070c0806e016835604b40db0c0805a03680aa01b9bc204da06a018821681d88b2800827a12a8106056c4de81141070418eca3ee861504dc13634d8b7205641370c0815a0258bca04d415b01b805a0c0812d04dc056863412f27c85c609e406f01b8272798406f04b805a10a821634a8c0e86aa64281a868a0569cd645289f201b808618a86e217085c614e846e179863e7578d3a0a283ee80b412f01685ca05689f1016df560169bc20569f560169bc204ba06a86aa07e80084b62fc8052085914a167a5a6095412f7d5812e81f805a6f0a00204d9d5e093825a097865227c413712d8ba22fc82963e3908e30b88ae04d412f7d5805a6f0821604b9efa80085b2452849e25c8dfe105412f7d5805a6f08052800807b1b8804639aa045016d07a0148216016807a229812e81a82a681f88ba04d42a70c08056854412f22c8135016c0b2018805e016a06a7be9d961678662811a02e800869285c407b08580b20418ece419830281d800e2c48969015e29e0034053085849a0159efa452805281f8c5631983028f4a07681a8bbe01e812e6f088b2798825275780ae231412f01582cd014c056452815a308812e757805645285b205ba0026f0850a01485ca821862281a81a302581c9014c12e75780ae0159efa126821601481370c0a07504bc0560d59149015c056068a07d015c1366f0812e27c9cd6800849a0858c6613da1467d5a06a0c0a07609e88b217580568219b6e3af41a304d812e27c8c2214485c60c0827904dc12e27c9cd6800821604d84f213fa1467d5a07e81a81a21939d5e175825e34a41a30279e62096827275781a281d4257757825a798412f80082560a9812d095c2560c0c98a00342570958d350a9c8328114257800a04620c8c66793a06a81184f67d586e26f0a00212682161aba086347a076003893a22c973e51b890a52ba726114412f504a0020fe849a0859efa16c914a05b836e81f8ba6095a1ee01e805e01ca06a6f09d9609a812e04d8866093877a21d83022ca82a5095c36e81f85b2452816e800897207282566f0850a0259d5e172a06a188a0850dbc5b24529efa800849a0858c56319a3d281a8bbe01ea1ee25c9bc20959d5e02b836d0ddc61e97397650dbc07a2ef8216003898a81d88b2231425745285b209591250d5c25279842cf05691490a9c20a11c429f12b86965264247021835613c8b62118420b011800e5cf81ea24a9cd607e8a91080cb2609b8b2d07fc20202793461f981fd080c80a080800e1db9132027934607fce824d240d7834824615d858270f408f19b808e1308c922f480426288e3a03d8e36073853e035801a020829e07f8c8e2748ad21d383760a98b32084881e02081d619b8d6e0b389ea120820a01982e90a9c66e13081d6262a8820f58f4a09e89f627e89fe17186de35b889a0ba83ea019429f035808219b808e13080426288e3a03d8e36073853e0a78c8e2b483760df82ce101429f19b829e0a9897a1ed429f19a8995035c66e02384c2324804203d98a238e8e3607381d621780d60a78896448802a0a9429f035866e02384c232498a238e80f60758e3607380422178cfa14f8c8e2748ad20a787d60dd849217e81f20a9c40a0df40d719b808e1308c922f498a238e80f60758e36073885a010885e33e853e48c81fe32389d22b4874e0a787d60dd849222785fa07c80d60318b32470881e307a6ca0e68dae1ce838259f96865e082aa0a9968d023ce3638e808e19b856e103836e24b46b704890091aacc420d242bb01f81660ae41b706d9bdd014c05e01446a327ea41d19fc0961ca456f05b81c90d7c35e93f9149152caea140452f2ba856d145c98221e44831448482145845614b87710fac54a31083ce30741e780f9fe21549f8d078c74a0fa400b078800a079467b2b2859519dc6761328fa119ddfea1349ecd197c5826be45af161859a6ba446b2d9896100dc5b227c89621a68be200d865e16b846a1b3465f9dd85861549fcd0c9df7215a9c9102dc0b60c94657195865e160856a772465f2859df5195c9de70343a30e89e62782858270943a3195859a0e8465777d858a70646532678d29121d41e12194b9001cbae32ba13200142f70bda745182c9e24d345ef270980500ac3761fa864600a87610fec42610b85b10d5c4f299a422b234822a16185767c5424719e9c91064c2aa26b90524f6a2ea45988425c580e70b493ba4ce91664f589ae4d68e764f782464fc80e61dd83561bd93a622a81910d5c2b21aa964d091d3d639d86564f7407701d83f9067c35655b40f303c82460b4819e02780fe18245bf02485a9140ce4a13ece1e218444328095a1100df567578efa81f43bb16f8e261bb8e610e0c09e28095290dacaa628e435329d88150cfc01e11842ab0aa93dd03dc0f6)) (q (ReplayFast.packedGroup 6 0x5e44e0058c0e2f3846d040c00255b868252c40db03e80ad011c90e16e40230118022036804602791ba21040db0368046027958d036c04628080220114053340a20e1f2878e01489562b640b300086e644c404700097ed008c0223a08e7e00380b2000809e46e958e0f4955a1db804502cc0020088e8239f809e46e958e0f4880636aa25a1fe402300080225fc40af00081a6546408329889823d2407b00084060df406b45286fa16c40473cf88063904043020807a00240230279585000c00201080220718045008c06a008404b47e804901ac83e02b804227c85d2349883e02b804227c87be011806a115884e92780b200e854902cc7be01a804227c804617483f61f480b22c88d2d02cc1aa2c0842602c802e0c596fe14b40b315289f102bc92a01140ab160858a002408b16b9b99020c0820d99ccd020c59a18b407b807858273c407311a86f901ac06a00880460108002071406b20f80423908046000a25a2138d6e24a81c627c866e165943e1738d2634b84fe319898e25487d2106406311b85a651d405f017806a14c934202781920188d1a460405f07a805d01ac2aa0278609018c06207a82aa45987ca14c406301782aa41493d9017cc4a07e813a502405b9038111014cd0234b400b016800a8218052082805e34082a9016c00e800800a82180520169bc208982327579cd605981be02485d616c405b018807e016a002002a0860148d1e25fa07e24aa58e4b2832275784f27d5a04620c8341018e002002a08673589f208785d6757405b800a07608e9cd608b9d5e08fa58e6f0400b002876900dc81a0a7400b00d9bc2800805a08c9cd60899d5e059800a024805206f405b082a00201680528118e7200d9bc2800805a0028cd20178d2613d86ae7d5405f81188328004037082800a0189412002805e27c8036014808616a40630189f5600d80c6800805e7eb8c7e27c800a021805218d879e22988d681fa06a2e885be14a4063002842601789f200d82ba0318086800805a0149aae6ac84f217fa33229c82f2232a0469af8a2617686be81687567e1881a59c40370179fae0028086016805275781620189f5613c85fe8cc83ca0c688a6235a07e811a06a2e8a61242d90c28508fea985824600d868a1c44063757a0027eb8c7e016800a1198bfa980a1d63e08f8e1b8a13e423a07e8118436822866e1999d9680b86920a386322d08dde100405f017806a0189f5501ac00a1579cd6021a002016805213ca3320f288a6235a07e81a8ba2984908e3ef85b61719d5d018c00a017855e735a0020168bfa0189d5e087a5a5018c05e018a17e3eba002811805a173a05a2068611018e0022fea046016a622982a05a1739d5d017c00a1b889cd016e046002805e024a002016849a33480526ab9ab213884de12ba07e6f09f5601b85fe990a33217d8a720bf88ce1b18a25017e002002842601489f20179bc281184e212ba07e7d586e217fa64230385c20bf80de0f8405b0169bc2017c15a800405b126800a01480c60218146800806281f88e6126805a800806281f800a014808696580c60518a72233a7ed016c00a126a00227c85c67d584b601ea07d002defa002805a017806a6f080c6452849a1e783ae81f406b132a001017c05a0029efa80085b245280827d58bfa173a05a0179bc206e921281a84163d9a17e988a045017c0827d5800a452a0027be8052017a73e01c8f8201a8f6a02c408300285c616c4073452a0020169efa9cf90da036406b02585a9016defa811805a131a001016c05a6f0a0467be805201a9d9601c85b2020808aa0180aa111a08a2efa06a96089be26e835d022c00a1719f567be8f6685f80ad020c5b27be806a7658072002805a6f080c681d805281f8ba62fba7fa3dc8f7a1a18f164238c2e22988ae81a808a2f7887e8ee80ee26a831a0a282bd01ae0460408f6616c805a6f0808200280c617180ee7d5828a0a8a02e1a48eb23e0806a84f99c5040c00a8119efa85f85b21719f5602be15e320406b7be843e111806a2469cd502ac43a7be405b8008cd234a800a16c8bf64529efa132a07608f805e27688a622ca06a2f28096015887d002defa757914a80085b202a9bc201784ca041a076248800a1a98fb63eba116421950e96f400b8009d5e05b812e81d892208980ae01681027d58ebe3b28ee64218fba0028cde18787a6170a059041dd5e80080aa6f082267be84ca01780ae45285b201481060c681023b08f6a036867e02c4107757a00202a9bc20899efa45285b205b80520b4810604be046014831e2569d95041e0021328a12036c83a105a07e230a06902ae0024529efa1da80da02a80ce7d5849e97e8f823da8106105a06a2309a3e81f410701f85b205b805207040db1da914a01f85b205b9d5e80083fa334804e349879e211849a7d5a04624e8832a0c40b381a8bbe111406f1a6855d018c4e2811405b12c80b221a4053800806e6f0813681a83020368062214805a10a80520858106757827a) (ReplayFast.packedGroup 6 0x4889a60de81e219141677c485768064153444800d053c1fa003413b05b850102cc00204e80b215a9b7d04ee07273b856a7f1412b014895e06f875e0a541171e6800d043e31a00340ab043811602a9ff5049c3be02a82da734408b02285ae197411704380aa166a015044caea003410f7239cea1619cc902cdce26bd9cee23d80b103cc96e00840c3280800d00ecdba021803a19686d5026c5821639ec101edda26c48226740400f0038d7a01e87ba003407b043800e2968cc63cf8a769028d7a044800e35e810e3cf8a7602680c201e811637b40c30038d7a328a40a0438cc632e8f3e29d8a5a27f80f20b0835611780a2081409b0038d7a902810e29b8a5a9bb8f3e130809a03083c1044c3aa2588685043d98e00340f3003913224a800e44ca40a075884a04e814e01480ae0ae80f2275400f0d79716043800e04b83663a081121dd81e9044c12e003810e0d98e82082410f0d78112109842e05c40373cf9412310803621740d329c8021028c94a0cf851d018c3ce838404732e85b100dc5b214e914a16c8036253816e028898500dd14a01180ea000914a16c816e07280960188036169947608a88b200888f6314877e34b403745285b205b803624e85a6478403716c914a05b81ca24a80ea9b780ae034812e01a8b762d9800219d85861649eba1bf870617c84ba0f79e8231a85c648c812a5c683660c78035034c16e35e85a61a140a309985b9018e3f6161a3f615d9f0d016c126016405780388b6806401725f8021002c34a2514003000800a0058ab6015800200280160288625005c1520028002003898a24d80d2005809247e81ca310816a3f68f4a2c089ee2c68c8a06a84ed005c0020038152262800a034893607d802200580623108c0e06b40632f08c9284b816e0184017043818a0dc801622c854e7bb415324a8001028c97e003400b000800a24a40370db81c5002c30234b800200d85b200285ca12980a28f380ad028c16e06840370028302000803645a859d00dc0d28f38699002c30200280020088036024a146043855a15b80166dd40370088002253822a00d88ba79383dd00dc94e00281fe04340177e888b27e9400300380022628199000c1760088016000800a0aa804204388b21629cc9005c002452819a0288be6005851600340170058002452859e066827a31981c1005c0028519149000c03613080028518002008803600580b6076817e22d8165000c00206689820034017348800300080361308bda0758152005818e0d28c3e008418f168810e05f88b2059daf21559b75005c0023458036168815205d80220438016126816622c817f73285567e840170548176008810e0008036130819a075800e51b99d28958f4a02b8016199823a43e907105dc19a0af8aea003415300d819a09e84c207580a28518f1a0b281ed000c19a09e80361308bda06390ae07580d2028a1463c686a229590be054834a59281761e5817e00042ef04881cd00dc03606683020b8c27a1758d3100dc19a2f080366e29af215e9b4a3488d16045827a0ed9bc61739bb2396832100dc03607d80210afe31a00341f748c800d00dc19a00d8d2209e403700d819a348828607d800e22983f20c59b3900dc19a34885ce17585c6085810e00d88b27d2a06e81484b220886ad00ddf4e81ea05600da03d066c0520e7819a27c817a152800d066c0520e7868e06684c2171881e06e419b01482be066868e34880b6003897e008a14607688b638242bf014868e066839e1718d22003897e14480d9066db8a6bc860606681e9076db8a0769ffd0aadb8a1629af1067c0520668442067427709f88a2014423f09d823d093c2e2171823f158805108eca669798065012c04a46941ff08a857e22c9eed076c8b67fd41af12980ad034c8f60348021039cc4211b40b322d8021017c06678c405301780520cd82a9014c1fe5c581da014823e03980b204b40530df82be1c0812e0df823a28f81da0afa34e06ba3de09382ee014437f027914e4d187023a0812d0ddca62008420f509809e08340db01780da00841c30708d29000c0021ad42f700082f50dbc00212140f300080f1067c00206742ab00082a9039c002039406700080650d9c00214d40e300080e106bc00206b435f00088f10d5c0020f1434300092890c8c0024a5431f00087ad0c5c0028cb42d3000a0310b3c0028d642bf00091650aec00210442a700083fd0a8c002461429f00098090a5c0025fe428f000961d095c0024a9424f00093a508fc0024ee423b00093d5083c00252c420b00097b507ac00255b41db0009339071c00250d41c317589f1005c4f6005418b06283da14141bf2ba800225d8b2627d820e4488b3106ec39a14280ad06ac4263858aea2178e45069c73204b41930c480dd059c2de6bc9b8a6dd83926f1415b0fe86a9048c002048413b3178a6e35e998e89695da1e1413712e84de7cc412f00085ed044cf3e340a1ba1fba4922008dbe2a9947a11b853a0ee410748c8021))) (q (q (ReplayFast.packedGroup 6 0x207407377b807284b884676985ba78a9e222ec8c7208b861a5168fb1046ddee6c8823e132807276940e31c79dee038847a045c0ae1389e15038c71e77b878e1c385c61c6842a04580ae13984ce6c89da6021a66a0c28c168e480e1045c00204584f2157824d045ddee0009da62e981163da8fb22048f0e7854117126843d044ca66003410f0238a25025c216025410b085813d03fc21666a40f708582a5014c28601440ef09f8051039c28201440db2628051035c25e01440bf09a805102ec3e601440b706c805100dc00200d40b315682b5012c04a19540ab2e2888501cc07215740a70008171028ce42026c0023cf40972298145008c8d600840933178021023c8ce008408b23a8021020c8da0084077239802101ac8e20084063082809e557405b0a7809e56840570fe83e100ac2b2083401f8ba800d006c0021f0400b000834a1368e4d000c00a24a801a003800a000802a0168c92117801e00b805648c8141015c112002802a0168b0201d805607e812e018806a0208e1238d819e0ab4083324845e060859607389b216098cd018c112002800200a805a324845e0188b2e07e812e0ce8b0201d80562228e360e281cd01ac05a00a80760448dde020858268b806a1d64083015805a00a807604482ae62d806b38d82ed018ca6229a8395016c05a01580760448e461cc808d016c0561308bda000808611880760758e1a3858e3622081a500ac05607580020448e1e024808600a802e14f8766199a28100ac00e000805607580922f68086118805a0028e1e018802a0a98c9201a80922f68002021846213c807601581d60448d1a8a0a2c602e885d018c076015800a018a836069406b0208056002806a025408338780820608186045408302080922f6800202184623878056075800a016a3b600a800a0148342228408332e80020248bda021846238780560758112046808a020853e1d08915025c5a20c985821549c6d024c05601da57200381fa02a408f35e812d01dcd2201580021b8800a035806b003923204a8021018c2ba195400304480020fe80623928e423868e1e385806a2f880e620d4063000801b27c914a0fe81123928e4238584fa2f886ca00784623108835000c00e002892a48c8cc6112a6ee008801a000800a0148112130809a0188e4613e817a02f8d2271088b602c821a6ba4063075811201084ee06f801a1308c9e03d9232331844a9bb8022048800a0238e360298ad2073812a060837a035849234881b9015c00a24a401b002892a015801a10981120109d4213b4057015923200340573318462007801a0028052008805635e80ae04b860203e8235006c42632e8cc600280520448d2201891fa1188222006801e01084ee20a8022015866601d85ce028899619ea586084407700082de036800d015c00200280520448e4613e80ae03e82dd010cb7a35b8871002c112010800a01581d6018800a0108d16348805605481120038b020f983f248c82ce8e181be9e889ee303807609686e23bc84c20a4852101dc042003923205483f20028d2200880ae32e805609e809205e8076117409300082de03f820d01dc00200280423488112003a38648ca7a230381520fc83e60c5a6ee00882ce015a28602484c201d82de19988b208e81e5024c04200381be044800a348805609e81520fc83e60b38e1e83b8c8e8a1808e000a38648ca7a230389fe27b83169bb8bc244d802202b8b0207589d28e881f202286de029806602585826e1809222c9fdd025dcb672c88b26bb409323f81367f8408b14f816a0134083324817a03b85ce191845d015c112010800a015842647e806332e8c4211d40570488042002815209b82520158d160228626008826604480823038c4200380ae08089ee0188e1e8248c8e1ec8372062856611f88b212c9ec1018e12e018408324d80420448cba11d405706f800d002c042054808209b826601586260258bd62bd838e283888e24d811200240570548082099800209b804223d8022015855202d810a10b8091042db7e22b88ba6de40b7000805615488f6008850e0249fc67f088b26e04093044816e32484fa02d8e4647e9d42217405723d8022024810a0159b91042c8ae22e9b8d024c8f6024802102dc8f6008800202d816604288b26e585766d5410b250a01102dc8f6008800202d810a22e82d6015410b116800102dc8ae22d869d020c08200340b300085761609ae1026c0b2026860e72340b37329eee15e9ff5020c08295c898a67480ab04b8dde0ba40830038082008800e02c800226282e285180aa02d40b300380422f681d6054827225999d204b87323248bda34ca51606a946102ac0b222b8075024e01a6e588b2804408b044810d010c11204380924528e422f889f20548112008a14602a8042049810a0228462007832d042c1128f8408b0448e4a4528be2056404322b88b601082720228001024c11204e815209b811216c810a02481222518e1a38583fa34d80e72f380e61a6416b) (ReplayFast.packedGroup 6 0x7919e3a75a9c1678f8bae0e18671004c2c60bc834d002c006002a64222a849a0018016002804e0118012303a64200886b204e9dd220985de77a85da74181161b086c61a286e20218bce10a846e31b80622119dde08b892218680b63ed8fae0988fca421828a9f48cd9018c006303801610a800a1b882f9008c022046404f1b88c0e021a64210a806ea0585c2146819201540471268006005800a008801204e9dd5008c6e2303a64210a864218f86b2122400b1268006005804608f806e004800a04e9dd21379b19002c49a0018016011823e01b91fa00880622f38c0e10a864a199846e01385de0da8009013c006303849a005804608f80220188666192806e10a8bce9428009011c0220188006303849a17185da894a731008c01200885c6176a46a1379b2a6c687226cb4023001823e005849a2f391fa303842a14b800d004c0060058bce12680120119d0a08f802247e896201b88c27829dca77f8c760588bae86040470018c0e12685c6176a732011811a18e8061004ddf60058006303849a99086e21f68062011806ea0585c20159dfa1908011011ddf6772a4ee1c886b277e40170018c0e10a849a005994a6519da277c84d26c7a642033806a01285b213080462f0807e11b886e01c804e02d8096022810d013c04e0ec865a93b806101cc07e0bf831204280b501ac0160019da277c84d26c78072171806a09d4073211881d005c006303801616c8bc210a849a01c807a008804611ba64202c864204e40b377484c6767407b001801616c8bc21268c0e10a85da9cc811a01186ba037846d01cc0060058d2216c401700185c6005881e09d4017171806a008801604a406b00085ca1518d0e001402323780e5005c07a13284c66c94013018871e01c40071269db2008800677d9e0677c84ea6c78016033806a47e8bda70389661479dca057801261e9e0e31f85263e98ede9f09d66198811a04985da04f4013772815e0219df61a280b2199866e77ba4ee75980123b4a7c102cddf204c899a04b4007126800676c80b213884de6cd813647e9c22160851e778802200580d275b866204680ee176813e01840d305785829f08e923b49e6a85085de9859e7502cc49a76c800647e81360089e42705844e160801614780b220b861902cddd2057849a1608fae3eca1423b590ea9f080ee1989d69008c0220d69e4212d9dbd008de061b49df1005ddb212680ce021810a02580d202c80d6008800615c801602c80d203885da04686662a04017228801600340e31358426038812e199866e1c0811a88d85da04f82f5008ddb2021849a033810a02580d203580b21099df677c9dca008811a77e86661c8813201887d615080e278281d243940e32f683a604b40231268086033810a0259dca78180b217685de7429e0e05881b66f79e023e780228499dfe2e880e215c88ee70340e377da27278240d71269db202c851e0019e0617080d502cc9662f680b1035c0860339df677e80d60bf82f21718241035c34e3ad806219880e102cc08603383fa09183a201285c205b8432013406b0019e0677c84ea6c784be76e849a01a83a201285ca02f8d2901ac0067819df213a9b1e12684be76e80ce76c80863499df661e85de172811a77e89f20569dc9001ddb21268136050806a16184e212d844e76f814600185e217785ca744880e02c9dd1001cd2a79280d602f8c727449c1696e9e3a001809e108414776c849a01a84e2113808612d9dbe033994e65481422e68136161810a02580d20548b622de8c123069e4a0bf82f231ca2aa17a81560519dd1054c49a01a84e276c844e12d9dbe0338086042809603484960bf834e19ba0f22a0812d01ac136050858676c83fa790882613784ae6cd9dc6033808601a8496054810a02582fe034834e1f686620b18062789804e1c9851a77841530219e42209858605485de1729e6a04689f2778815b1c886be1ae80b60ec8061054cd2a0549e7501ac0863048d2a79d806a054c0d602f9d1e708a5ba1089e6d01acc1279d8c7234a8b7a2d880ce65799620428096008806a79b8c1a2eb82fe0bca2aa17a815677881471f3a615050de461389e7104fc42a15c823e0338086387876504ec11a03b80621f785da990804a04f84de744813a78c413f6bf9b2a04ec1d249340ef04685da177804a1c6a4ee049848e045872678c9d1604d9e66137816231f9bde42c8f9e3e98faa3f28eee424813a27c80ee706413b7998846796892208b8cda0778b4e44a413778c84e27974127049806293b813a42c84de04d413b018a64204ea75a797413b01884e204dddd21c99e3104ac0da003412704685da045411b1c3875601841171709dce743804a1779e2e6f7a1423eb9dee7869e162098f0e78980ae7869dee2099dce74384de1319b22769811670489f203bc21e34880ed045c84647e9e2278a822e02c40731719dee01c811678940730469dee78685ca1709e2e787881201c411b04680ad01cdd0e77b8072704821e03b8346)) (q (ReplayFast.packedGroup 4 0x2c7f6003830e2ba80a2896809a02a83fa0cc885d001c006002801212c84de76f4013001800a0059db9001c00a00e802200480a61268006021802e47e8276031800e2cda826052808900bc0062f3849a536800e2cda35200c8089008c49a004804a0018d2216c89f22d580221e780be00ba60d008c00a00e40130028012008803b6c79b1612b9b25008c0121268006002891e01b802276e9c0608c812a014402312c801712e9df1004c00a004801676f80120059b6a76a4017002801676e84c6766401712b84a276840130028016004993a65184ae65340171268006a058bce022811200c8c0212680060228d2e00380da29a80fd004c49a001806e0218bce04880160088012264827600e803230180ca0038096036403b126800601b80862f3801600886e210b853a0d4402312680fe05280c604a8275005c006048849a01b86e2021a81610b800a020807609d80c6264801204280160a696fe008804600e8065011ddf27919e3a7059e3e2eb867223e809e40d8745005c006021849a01b807609d899200480821b8a81610b80460c180920054047001801201d8082048849a1b8800a5bf8022005803b00e8055008c0060238a263798e41005c0660179df2) (ReplayFast.packedGroup 3 0x3809e00a8376000829603c8b35000c022002831a03d809e003828e0b98362009a43a3d5a28e000a37e0f04003002809e0a382e604b80225c280ae0c6810209280ea000402f003809e00b402b009812e008800e027802a0ca802f06f829500ac00a027828d009c022002831a03da202003402302683fa0038aea3908e4a362834a03694d9007c00e390803600540030008735002c00a04a800a00380ba8d9400b007814e0028d8e028400b003801200280172ba809a010a25a20d401300f802698381d5002c0a230889e60f0812e002809e3548bc61e882d200d806600a811d))))) (q (ReplayFast.packedGroup 2 0x30809a14c8059000c1ea00081060034003002809e0a38002053800604b80ae309802203e800e29a80a2027800e095812e29180223628016006802e06586e9001c022004809a00740030038aea0088002002809e03d82a200180ae02680a2010a25a51880363494003008800a0c680f6) (ReplayFast.packedGroup 0 0x800e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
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
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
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
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31439 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 1 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(zp true [7,47,59] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1618 87),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z162,(zb 57 3 (by decide)),Z162,Z162⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1889,(zp false [9,18] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [14,62] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1213,(zp true [14,26,59] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3105,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [47,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1432,(zp true [21,31,35] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3395,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z906,(zp true [11,14,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2661 120),(zp false [5,17,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z189,(zb 63 3 (by decide)),Z189,Z189⟩,⟨(R u87 Z1083 87),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [21,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1284 90),(zp true [14,47,59] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z609,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z609,Z609⟩,⟨Z1504,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1504,Z1504⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3454,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 3 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z969 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1782 u102 102),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1109,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1109,Z1109⟩,⟨Z2093,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2093,Z2093⟩,⟨(R u90 Z2988 90),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z404 u88 88),(zp true [26,59] [32] 0 1 (by decide)),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk45.1.2.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,19,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3500,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 51 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z999,(zp true [11,35,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1862,(R (zp false [5,29] [46] 0 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨(R u126 Z2769 126),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1185 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2201,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z2201,Z2201⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z485 u26 26),(zp true [35,62] [32] 0 1 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1403,(zp true [19,47,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk109.1.2.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3352,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z772,(zp true [7,28,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1602,(zp true [28,31,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3553,(zp false [20,33,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 0 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk1.1.1.2.2.2.1⟩,⟨(R Z829 u78 78),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1627,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1627,Z1627⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z175,(zb 59 1 (by decide)),Z175,Z175⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u87 Z2833 87),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z348,(zp true [19,35] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [14,28,47] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1437 u26 26),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2435,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,⟨Z3415,(zp false [17,39,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,(zb 38 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u90 Z923 90),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u38 38) u102 102),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,5] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2666 120),(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z193,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨Z1097,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z2048,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2048,Z2048⟩,⟨Z2946,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z381,(zp true [21,47] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1292,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1292,Z1292⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,14,19] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1510,(zp true [21,41,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3462,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 44 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z981 87),(zp true [11,26,59] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z255,(zp true [11,41] [32] 0 1 (by decide)),Z255,Z255⟩,⟨Z1113,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1113,Z1113⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,30] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2999,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1362,(zp true [19,31,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3318,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1573,(zp true [26,35,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3510,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1003,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1003,Z1003⟩,⟨Z1875,(zp false [5,53] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2787,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z300,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨(R u87 Z1189 87),(zp true [14,19,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2205,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2205,Z2205⟩,⟨(R u64 Z3063 64),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [37,47] [32] 0 1 (by decide)) u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1409 u92 92),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),(zp false [39,54] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z776,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z776,Z776⟩,⟨(R u87 Z1606 87),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3560,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 11 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u64 Z1634 64),(zp true [35,47,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2628,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z179,(m.conC 0 (by decide)),Z179,Z179⟩,⟨(R Z1064 u23 23),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2006,(zp false [9,39] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2878 120),(zp false [6,17,20] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z357,(zp true [19,62] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R Z1227 u56 56),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,11,62] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1468,(zp true [21,35,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2479,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3432,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z932,(zp true [11,21,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1731,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨(R u120 Z2672 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1101,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z2058,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z2058,Z2058⟩,⟨(R u126 Z2973 126),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z388,(zp true [21,62] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R u90 Z1341 90),(R (R (zp true [19,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,14,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1516 u94 94),(zp true [21,47,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3467,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z991,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z991,Z991⟩,⟨Z1833,(zp false [5,17] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2731,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z269 u38 38),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1128,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1128,Z1128⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1383,(zp true [19,35,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3322,(zp false [17,20,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,21,62] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1579,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1579,Z1579⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3522,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1007,(zp true [11,47,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1881,(zp false [6,18] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [5,33,39] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z324 u23 23),(zp true [14,26] [32] 0 1 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1193 87),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3076,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [41,47] [16] 1 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1418,(zp true [21,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3380,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z811,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z811,Z811⟩,⟨Z1610,(zp true [28,47,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3581,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1643 64),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2653 u56 56),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z185,(m.conC 6 (by decide)),Z185,Z185⟩,⟨(R u87 Z1070 87),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2020,(zp false [9,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [6,18,30] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(zp true [21,31] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R Z1278 u26 26),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1489,Z1489⟩,⟨(R Z2485 u128 128),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3437,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R Z959 u23 23),(zp true [11,21,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1778 u102 102),(zp false [3,20] [40] 1 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,47] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1105,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R u120 Z2081 120),(zp false [17,20] [40] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z2983 126),(zp false [9,17,20] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z397,(zp true [26,41] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [19,28,31] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3263,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,19,31] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1522,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1522,Z1522⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3493,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z995,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z995,Z995⟩,⟨Z1850,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1850,Z1850⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z276,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2177,(zp false [17,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z472,(zp true [31,59] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1397,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1397,Z1397⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3326,(zp false [17,20,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z750,(zp true [7,26,59] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1588,(zp true [26,47,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3546,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,(m.conC 9 (by decide)),Z158,Z158⟩,⟨Z1018,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1885,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R u120 Z2818 120),(zp false [5,39,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u87 Z332 87),(zp true [14,41] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [14,26,28] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [47,59] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1422,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1422,Z1422⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3390,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3390,Z3390⟩⟩,⟨⟨Z821,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z821,Z821⟩,⟨Z1614,(zp true [31,35,47] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3587,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 29 2 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.1.2.1⟩,⟨(R Z826 u78 78),(zp true [7,47,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1621,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1621,Z1621⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z164,(zb 57 5 (by decide)),Z164,Z164⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1890,(zp false [9,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u87 Z342 87),(zp true [19,26] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1215,(zp true [14,26,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1433,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1433,Z1433⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3403,(zp false [17,33,39] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 2 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R Z907 u26 26),(zp true [11,19,26] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨Z2662,(zp false [5,17,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z190,(zb 63 5 (by decide)),Z190,Z190⟩,⟨Z1093,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1093,Z1093⟩,⟨Z2044,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [21,41] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1286 90),(zp true [14,47,62] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1506,(zp true [21,38,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3455,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z971,(zp true [11,26,31] [] 0 0 (by decide)),Z971,Z971⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,31] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1110,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨(R u120 Z2094 120),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 Z2989 126),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z405 u88 88),(zp true [26,62] [16] 1 0 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [19,31,38] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z688,(zp true [7,21,26] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R (R Z1544 u26 26) u62 62),(zp true [26,31,59] [] 0 0 (by decide)),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3501,(zp false [20,24,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1000,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1000,Z1000⟩,⟨Z1869,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1869,Z1869⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R (zp true [14,19,37] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2202,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2202,Z2202⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1404,(zp true [19,59,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk109.1.2.1.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3353,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z773,(zp true [7,28,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u87 Z1603 87),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3555,(zp false [20,39,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 1 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u64 Z1629 64),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z176,(zb 59 2 (by decide)),Z176,Z176⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1939 u102 102),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2867 120),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z353,(zp true [19,47] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [14,28,59] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z559,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u38 38) u102 102),Z559,Z559⟩,⟨(R Z1439 u26 26),(zp true [21,31,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R Z2457 u16 16),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3417,(zp false [17,39,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨(R u90 Z924 90),(zp true [11,19,41] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,5] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2667 120),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z194,(zp true [7,14] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1098,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z2049,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2049,Z2049⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z383,(zp true [21,59] [16] 1 0 (by decide)),Z383,Z383⟩,⟨Z1293,(zp true [19,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3211,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,14,21] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1513 u94 94),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3463,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z986,(zp true [11,26,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z259,(zp true [11,47] [16] 1 0 (by decide)),Z259,Z259⟩,⟨Z1114,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1114,Z1114⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z429,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),Z429,Z429⟩,⟨Z1365,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1365,Z1365⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3319,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,21,38] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1575,(R (R (zp true [26,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1575,Z1575⟩,⟨(R u113 Z2521 113),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1004,(zp true [11,41,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1876,(zp false [6,9] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z309,(zp true [14,21] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1190 87),(zp true [14,21,26] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2206,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R u64 Z3065 64),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [37,59] [16] 1 0 (by decide)) u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1410 u92 92),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(zp false [39,57] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3373,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z808,(zp true [7,31,47] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u87 Z1607 87),(zp true [28,41,47] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3572,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 0 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1636,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u38 38) u102 102),Z1636,Z1636⟩,⟨Z2648,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z181,(m.conC 1 (by decide)),Z181,Z181⟩,⟨(R Z1065 u23 23),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2008,(zp false [9,51] [40] 1 0 (by decide)),Z2008,Z2008⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z359,(zp true [21,26] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1254,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2241 107),(zp false [20,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,(zp true [21,35,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R Z2482 u128 128),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3433,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 39 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z936,(zp true [11,21,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1754 u38 38),(zp false [3,17] [40] 1 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u120 Z2673 120),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1102,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z2067,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z2067,Z2067⟩,⟨(R u90 Z2976 90),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z390,(zp true [26,31] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u90 Z1342 90),(zp true [19,26,41] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3260 u128 128),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,14,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1517 u94 94),(zp true [21,59,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3488,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,(m.conC 10 (by decide)),Z87,Z87⟩,⟨Z992,(zp true [11,28,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1837,(zp false [5,20] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z270 u38 38),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1131,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),Z455,Z455⟩,⟨Z1384,(R (R (zp true [19,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1384,Z1384⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3323,(zp false [17,20,39] [] 0 0 (by decide)),Z3323,Z3323⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,26,31] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1582,Z1582⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3524,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,(zb 54 0 (by decide)),Z139,Z139⟩,⟨Z1008,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1882,(zp false [6,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 Z2815 120),(zp false [5,33,51] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z325 u23 23),(zp true [14,28] [32] 0 1 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1194 87),(zp true [14,21,47] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3080,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1419,(zp true [21,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.2.2.1.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3382,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z812,(zp true [7,35,47] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1611,(zp true [28,47,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3582,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 4 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.1.1⟩,⟨Z883,(zp true [11,14,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R Z1646 u16 16),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2654 u56 56),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z186,(zb 62 4 (by decide)),Z186,Z186⟩,⟨(R u87 Z1071 87),(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2021,Z2021⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z366,(zp true [21,35] [16] 1 0 (by decide)),Z366,Z366⟩,⟨(R Z1279 u26 26),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 Z3189 126),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z596,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1490,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1490,Z1490⟩,⟨(R Z2486 u128 128),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z960,(zp true [11,21,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R Z1779 u102 102),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1106,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨(R u120 Z2083 120),(zp false [17,20] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 Z2984 126),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z400 u88 88),(zp true [26,47] [16] 1 0 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [19,28,47] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.2.2.1.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3270 64),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1527,(zp true [26,28,47] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3495,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z996,(zp true [11,31,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1853,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1853,Z1853⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z285,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z285,Z285⟩,⟨(R Z1144 u88 88),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2178,(zp false [17,54] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z477,(zp true [31,62] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1399,(zp true [19,38,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3328,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z755,(zp true [7,26,62] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1591,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3547,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,(zb 57 0 (by decide)),Z159,Z159⟩,⟨Z1019,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1886,(zp false [6,30] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2819 120),(zp false [5,51,53] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [14,47] [16] 1 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3102 u92 92),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [47,62] [16] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1423,(zp true [21,28,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3392,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z822,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z822,Z822⟩,⟨(R u87 Z1615 87),(zp true [31,35,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3589,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 3 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(zp true [7,59,62] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1625,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z172,(m.conC 2 (by decide)),Z172,Z172⟩,⟨(R Z1038 u88 88),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk45.1.2.1.1.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u87 Z2828 87),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z343 87),(zp true [19,31] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(zp true [14,28,31] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨bk107.1.2.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1434 u26 26),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3412,(zp false [17,33,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 3 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.1.1.1⟩,⟨(R Z908 u26 26),(zp true [11,19,28] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [41,47,59] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2663,(zp false [5,17,57] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z191,(zp true [7,11] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1095,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z2046,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,41] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1287 90),(zp true [19,21,28] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z613,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1507,(zp true [21,38,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3458,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 44 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R u87 Z979 87),(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z244,(R (R (zp true [11,37] [16] 1 0 (by decide)) u38 38) u102 102),Z244,Z244⟩,⟨Z1111,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨(R u120 Z2095 120),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z406,(zp true [26,62] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1360,(zp true [19,31,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.1.2.2.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,21,28] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3503,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1001,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1001,Z1001⟩,⟨Z1870,(zp false [5,30] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(zp true [14,19,47] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2203,(zp false [18,24] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3047,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z495 90),(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1407 u92 92),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp false [30,57] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3357,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z774,(zp true [7,28,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1604,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1604,Z1604⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3557,(zp false [20,51,53] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 2 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1630,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1630,Z1630⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z177,(m.conC 8 (by decide)),Z177,Z177⟩,⟨Z1042,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1042,Z1042⟩,⟨Z1996,(zp false [9,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2869 120),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z354,(zp true [19,47] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R (R Z1225 u23 23) u56 56),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z565,(zp true [7,11,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1466,(zp true [21,31,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2474,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2474,Z2474⟩,⟨Z3418,(zp false [17,51,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 2 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u90 Z926 90),(zp true [11,19,47] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,6] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2669,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,21] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1099,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z2054,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z384,(zp true [21,59] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1296,(zp true [19,26,31] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,14,31] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1514 u94 94),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.1.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3464,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z989,(zp true [11,28,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z261,(zp true [11,47] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1115,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1115,Z1115⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [28,47] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1369,(zp true [19,35,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,21,47] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1576,(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1576,Z1576⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3519,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1005,(zp true [11,41,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1879,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1879,Z1879⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [14,21] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),(zp true [14,21,31] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3067,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3375,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z809,(zp true [7,31,59] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1608,(zp true [28,41,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3575,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 1 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1638 64),(R (R (zp true [37,38,59] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2650 u56 56),(zp false [5,17,20] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z182,(m.conC 7 (by decide)),Z182,Z182⟩,⟨Z1067,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z2017,(zp false [9,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z360,(zp true [21,26] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1275 u26 26),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,(zp true [21,35,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2483,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2483,Z2483⟩,⟨Z3434,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨(R Z957 u23 23),(zp true [11,21,35] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1755,(zp false [3,17] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2678,(zp false [5,20,33] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1103,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨(R (R Z2075 u38 38) u56 56),(zp false [17,18] [40] 1 0 (by decide)),(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u126 Z2978 126),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z392,(zp true [26,35] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u90 Z1343 90),(zp true [19,26,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3261 u128 128),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,19,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1518,(zp true [26,28,31] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3489,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,(zb 48 0 (by decide)),Z88,Z88⟩,⟨Z993,(zp true [11,28,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1838,(zp false [5,20] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z271 u38 38),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1140,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2155,(zp false [17,51] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),Z459,Z459⟩,⟨Z1385,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1385,Z1385⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3324,(zp false [17,20,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,(zp true [26,41,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3525,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,(m.conC 3 (by decide)),Z141,Z141⟩,⟨Z1009,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1883,(zp false [6,24] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2816 120),(zp false [5,33,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z328,(zp true [14,31] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [14,21,59] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2225 43),(zp false [18,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3099 u128 128),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [41,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1420,(zp true [21,26,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3385,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z813,(zp true [7,35,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u87 Z1612 87),(zp true [28,59,62] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2575,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3585,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 5 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R Z904 u26 26),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u120 Z2659 120),(zp false [5,17,33] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z187,(zb 62 5 (by decide)),Z187,Z187⟩,⟨(R u87 Z1072 87),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2026,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z2026,Z2026⟩,⟨Z2893,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z369,(zp true [21,35] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u90 Z1281 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u126 Z3201 126),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1492,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1492,Z1492⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3451,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z967 87),(zp true [11,21,47] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1780 u102 102),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1107,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨(R u120 Z2085 120),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z402 u88 88),(zp true [26,47] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [19,28,62] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2294,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2294,Z2294⟩,⟨(R u64 Z3271 64),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,19,47] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1533,(zp true [26,28,59] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3496,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z997,(zp true [11,31,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1856,(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(zp true [14,19,26] [] 0 0 (by decide)),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2195,(zp false [17,57] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z480 u26 26),(R (R (zp true [35,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(zp true [19,41,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3339,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z758,(zp true [7,28,31] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1599,(zp true [28,31,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3550,(zp false [20,30,53] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,(zb 57 1 (by decide)),Z160,Z160⟩,⟨Z1025,(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1025,Z1025⟩,⟨Z1887,(zp false [6,54] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [5,51,57] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z335,(zp true [14,47] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨bk107.2.1.1.1.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [47,62] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1430,(zp true [21,28,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3393,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z823,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z823,Z823⟩,⟨(R u87 Z1616 87),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3591,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.2⟩,⟨Z828,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z828,Z828⟩,⟨Z1626,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1626,Z1626⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z173,(zb 59 0 (by decide)),Z173,Z173⟩,⟨(R Z1039 u92 92),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u87 Z2831 87),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z346 87),(zp true [19,31] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk45.2.2.1.2.2.2,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,11,19] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1435 u26 26),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3413,(zp false [17,33,53] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 5 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z920 90),(zp true [11,19,31] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(zp true [41,47,62] [] 0 0 (by decide)),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2665 120),(zp false [5,18,20] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z192,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z192,Z192⟩,⟨Z1096,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z2047,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2047,Z2047⟩,⟨Z2942,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z380,(zp true [21,47] [16] 1 0 (by decide)),Z380,Z380⟩,⟨(R u90 Z1290 90),(zp true [19,21,31] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1509,(zp true [21,38,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3460,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 44 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z980 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,30] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z247,(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),Z247,Z247⟩,⟨Z1112,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨(R Z2097 u102 102),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1361,(zp true [19,31,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3317,(zp false [17,18,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,21,35] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1572,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3506,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1002,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1002,Z1002⟩,⟨Z1873,(zp false [5,51] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u126 Z2778 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),(zp true [14,19,59] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2204,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2204,Z2204⟩,⟨Z3052,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1408 u92 92),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.2.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3359,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z775,(zp true [7,31,35] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1605,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1605,Z1605⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3559,(zp false [20,53,57] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 4 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u64 Z1632 64),(zp true [35,41,47] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2626,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z178,(zb 59 4 (by decide)),Z178,Z178⟩,⟨(R Z1063 u23 23),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2003,(zp false [9,33] [40] 1 0 (by decide)),Z2003,Z2003⟩,⟨(R u120 Z2872 120),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z356,(zp true [19,59] [16] 1 0 (by decide)),Z356,Z356⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z579,(zp true [7,11,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1467,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1467,Z1467⟩,⟨Z2476,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2476,Z2476⟩,⟨Z3420,(zp false [17,51,57] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 3 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨(R u90 Z927 90),(zp true [11,19,59] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,9] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2671 120),(zp false [5,20,24] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,21] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1100,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1100,Z1100⟩,⟨Z2056,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z2056,Z2056⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z386,(zp true [21,62] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1306,(zp true [19,26,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.2.1.2.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3237,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z618,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u38 38) u102 102),Z618,Z618⟩,⟨(R Z1515 u94 94),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2505 49),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z990,(zp true [11,28,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk107.1.2.1.1.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z268,(zp true [11,62] [32] 0 1 (by decide)),Z268,Z268⟩,⟨Z1127,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1127,Z1127⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1371,(zp true [19,35,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3321,(zp false [17,20,30] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z724,(zp true [7,21,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1578,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1578,Z1578⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3521,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 53 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1006,(zp true [11,47,59] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1880,(zp false [6,17] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(zp true [14,26] [16] 1 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(zp true [14,21,35] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,30] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3070 64),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z512,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),Z512,Z512⟩,⟨Z1412,(zp true [21,26,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3378,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z810,(zp true [7,31,62] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u87 Z1609 87),(zp true [28,41,62] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3578,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 2 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u64 Z1640 64),(R (R (zp true [37,38,62] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2651 u56 56),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z184,(zb 62 0 (by decide)),Z184,Z184⟩,⟨(R Z1068 u23 23),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2018,(zp false [9,54] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z363,(zp true [21,31] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R Z1276 u26 26),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1483,(zp true [21,35,62] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R Z2484 u128 128),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3436,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨(R Z958 u23 23),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1756 u38 38),(zp false [3,18] [40] 1 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2681,(zp false [5,20,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1104,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1104,Z1104⟩,⟨Z2080,(zp false [17,18] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z394,(R (R (zp true [26,37] [32] 0 1 (by decide)) u38 38) u102 102),Z394,Z394⟩,⟨(R u90 Z1353 90),(zp true [19,26,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3262 u128 128),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,28] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1521,(zp true [26,28,35] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3491,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z994,(zp true [11,31,35] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1849,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1849,Z1849⟩,⟨(R (R Z2757 u38 38) u56 56),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z273 u38 38),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2175,(zp false [17,53] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z466,(zp true [31,47] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1386,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1386,Z1386⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3325,(zp false [17,20,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,26,47] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,(zp true [26,47,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3545,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z146,(zb 54 5 (by decide)),Z146,Z146⟩,⟨Z1015,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z1884,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1884,Z1884⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [5,39,51] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [14,21,62] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [47,59] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1421,(zp true [21,28,35] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3388,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z820,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z820,Z820⟩,⟨(R u87 Z1613 87),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3586,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R Z905 u26 26),(zp true [11,14,59] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2660 120),(zp false [5,17,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z188,(zb 63 1 (by decide)),Z188,Z188⟩,⟨(R u87 Z1082 87),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2032,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2032,Z2032⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z372,(R (R (zp true [21,37] [16] 1 0 (by decide)) u38 38) u102 102),Z372,Z372⟩,⟨(R u90 Z1283 90),(zp true [14,41,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z604,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z604,Z604⟩,⟨Z1503,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1503,Z1503⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3452,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨(R u87 Z968 87),(zp true [11,21,59] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,(zp false [3,24] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.2.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1108,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u120 Z2092 120),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2987 90),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z403 u88 88),(zp true [26,59] [16] 1 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [19,31,35] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [17,18,20] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,19,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1540 u26 26),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3498,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 51 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z998,(zp true [11,31,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1859,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨(R u120 Z2764 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1147 u88 88) u94 94),(zp true [14,19,31] [] 0 0 (by decide)),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2198,(zp false [18,20] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z483 u26 26),(zp true [35,47] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,(zp true [19,47,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk109.1.2.2.1.1,(zp false [30,51] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3351,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z764,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z764,Z764⟩,⟨(R u87 Z1600 87),(zp true [28,31,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3551,(zp false [20,33,39] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z161,(zb 57 2 (by decide)),Z161,Z161⟩,⟨Z1031,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1888,(zp false [9,17] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2821 120),(zp false [5,53,57] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u87 Z336 87),(zp true [14,62] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1212,(zp true [14,26,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [47,62] [32] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1431,(zp true [21,28,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3394,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1617,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1617,Z1617⟩,⟨bk49.2.1.1.1.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3598,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
