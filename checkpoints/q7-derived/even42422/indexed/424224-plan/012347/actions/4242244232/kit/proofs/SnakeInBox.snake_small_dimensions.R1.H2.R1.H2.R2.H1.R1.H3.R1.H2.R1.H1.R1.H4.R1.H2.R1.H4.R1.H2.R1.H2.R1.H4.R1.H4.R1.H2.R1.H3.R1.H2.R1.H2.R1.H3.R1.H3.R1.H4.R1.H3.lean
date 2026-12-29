import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s32046 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211225) (lf 3589) (lf 3589)) (node (lf 9998691925767180) (lf 15420594372684) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 48065177) (lf 7471616398224424) (lf 48065177) (lf 48065177)) (node (lf 61017) (lf 15964430192652) (lf 61017) (lf 61017))) (node (node (lf 9808650761) (lf 198981) (lf 9808650761) (lf 9808650761)) (node (lf 8034429470852228) (lf 7261743893483536) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 97855) (lf 7190830224801844) (lf 97855) (lf 97855)) (node (lf 48719) (lf 15964432289812) (lf 48719) (lf 48719))) (node (node (lf 10607664651) (lf 215971) (lf 10607664651) (lf 10607664651)) (node (lf 23801976461) (lf 14176644799512) (lf 23801976461) (lf 23801976461)) (node (lf 8106588688450694) (lf 15420574711884) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31773257) (lf 13494292351036) (lf 31773257) (lf 31773257))) (node (node (lf 11416121877) (lf 13216730873896) (lf 11416121877) (lf 11416121877)) (node (lf 7933291059) (lf 27411912732) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732878) (lf 6202225919532040) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64342709) (lf 8177090283216934) (lf 64342709) (lf 64342709)))) (node (node (node (lf 75399) (lf 218399) (lf 75399) (lf 75399)) (node (lf 13078217174158) (lf 11839088900112) (lf 13078217174158) (lf 13078217174158)) (node (lf 8202774059) (lf 13766475419688) (lf 8202774059) (lf 8202774059)) (node (lf 16934037458070) (lf 6204150601765900) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 27022144137) (lf 221517) (lf 27022144137) (lf 27022144137)) (node (lf 14103629321) (lf 14039194286104) (lf 14103629321) (lf 14103629321)) (node (lf 97979) (lf 7894105623393334) (lf 97979) (lf 97979)) (node (lf 58983) (lf 6274932737073172) (lf 58983) (lf 58983))) (node (node (lf 2285640201) (lf 21915299856) (lf 2285640201) (lf 2285640201)) (node (lf 46487207) (lf 12804386476060) (lf 46487207) (lf 46487207)) (node (lf 31327621829) (lf 14523737072652) (lf 31327621829) (lf 31327621829)) (node (lf 12745141264356394) (lf 6696735035905060) (lf 12745141264356394) (lf 12745141264356394))) (node (node (lf 14592728181394) (lf 15416273426467) (lf 14592728181394) (lf 14592728181394)) (node (lf 8527149196461202) (lf 6415946446563358) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10892382737) (lf 8174062599686152) (lf 10892382737) (lf 10892382737)) (node (lf 64075964) (lf 6909216464862250) (lf 64075964) (lf 64075964)))) (node (node (node (lf 9710085) (lf 203051) (lf 9710085) (lf 9710085)) (node (lf 7894515137982608) (lf 6766963657297936) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 25684698779) (lf 6768204365984812) (lf 25684698779) (lf 25684698779)) (node (lf 59093657) (lf 6626912825795596) (lf 59093657) (lf 59093657))) (node (node (lf 53288587) (lf 221527) (lf 53288587) (lf 53288587)) (node (lf 44386953) (lf 11565304664088) (lf 44386953) (lf 44386953)) (node (lf 25954181793) (lf 7261199774810170) (lf 25954181793) (lf 25954181793)) (node (lf 124579) (lf 8175850916707348) (lf 124579) (lf 124579))) (node (node (lf 21647138441) (lf 26212364312) (lf 21647138441) (lf 21647138441)) (node (lf 50155151) (lf 12531118139420) (lf 50155151) (lf 50155151)) (node (lf 28089931) (lf 14523474927652) (lf 28089931) (lf 28089931)) (node (lf 62772943) (lf 6697971986495524) (lf 62772943) (lf 62772943))) (node (node (lf 6414433838244998) (lf 26219704372) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10844766129644564) (lf 12803060560926) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 30253883081) (lf 8385993467518984) (lf 30253883081) (lf 30253883081)) (node (lf 203659) (lf 8597929704060976) (lf 203659) (lf 203659)))) (node (node (node (lf 10231303) (lf 213303) (lf 10231303) (lf 10231303)) (node (lf 13566757381) (lf 7893688206256144) (lf 13566757381) (lf 13566757381)) (node (lf 8740170269) (lf 7473266202549292) (lf 8740170269) (lf 8740170269)) (node (lf 104091) (lf 12940773718030) (lf 104091) (lf 104091))) (node (node (lf 4830534739116168196) (lf 209251) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 61699755) (lf 12389938391064) (lf 61699755) (lf 61699755)) (node (lf 27567426181) (lf 7262025213843520) (lf 27567426181) (lf 27567426181)) (node (lf 117413) (lf 12941583743014) (lf 117413) (lf 117413))) (node (node (lf 7330465535302796) (lf 42790940) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 17064489) (lf 15418152481820) (lf 17064489) (lf 17064489)) (node (lf 53843653) (lf 15971284734000) (lf 53843653) (lf 53843653)) (node (lf 124531) (lf 6696735304340518) (lf 124531) (lf 124531))) (node (node (lf 7610840062175368) (lf 26221277242) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 93751) (lf 6556135522326568) (lf 93751) (lf 93751)) (node (lf 124627) (lf 5780013988191244) (lf 124627) (lf 124627)) (node (lf 197903) (lf 8599304362041394) (lf 197903) (lf 197903))))) (node (node (node (node (lf 5639) (lf 218393) (lf 5639) (lf 5639)) (node (lf 10069194215795726) (lf 15421668114516) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50686617) (lf 7190416297325608) (lf 50686617) (lf 50686617)) (node (lf 60951) (lf 6203738284902412) (lf 60951) (lf 60951))) (node (node (lf 4758337233296296964) (lf 206149) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5299825683971458054) (lf 7473125005498384) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471211551) (lf 13218330214452) (lf 8471211551) (lf 8471211551)) (node (lf 30257029793) (lf 6274108103346196) (lf 30257029793) (lf 30257029793))) (node (node (lf 21378702987) (lf 199555) (lf 21378702987) (lf 21378702987)) (node (lf 49633963) (lf 11840967949340) (lf 49633963) (lf 49633963)) (node (lf 14114132549) (lf 28361953288) (lf 14114132549) (lf 14114132549)) (node (lf 6489412817325690920) (lf 16792827258940) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 4974931403244577796) (lf 15415754145832) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 5516420955310679586) (lf 28485658652) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16383207118022) (lf 5780425768183816) (lf 16383207118022) (lf 16383207118022)) (node (lf 126583) (lf 6908254392180778) (lf 126583) (lf 126583)))) (node (node (node (lf 83595) (lf 202021) (lf 83595) (lf 83595)) (node (lf 30241275545) (lf 13213483677712) (lf 30241275545) (lf 30241275545)) (node (lf 8471205403) (lf 15415742873640) (lf 8471205403) (lf 8471205403)) (node (lf 31765077) (lf 6907838048785420) (lf 31765077) (lf 31765077))) (node (node (lf 7048439728771718) (lf 216399) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14105727497) (lf 6344065068055576) (lf 14105727497) (lf 14105727497)) (node (lf 50163359) (lf 7261199237939254) (lf 50163359) (lf 50163359)) (node (lf 120549) (lf 8385995078131732) (lf 120549) (lf 120549))) (node (node (lf 10876100105) (lf 11566789447704) (lf 10876100105) (lf 10876100105)) (node (lf 50160295) (lf 15415736553500) (lf 50160295) (lf 50160295)) (node (lf 31329723081) (lf 28361956366) (lf 31329723081) (lf 31329723081)) (node (lf 62772939) (lf 8596691142857764) (lf 62772939) (lf 62772939))) (node (node (lf 77335) (lf 26217607212) (lf 77335) (lf 77335)) (node (lf 8201201189) (lf 7190002638284830) (lf 8201201189) (lf 8201201189)) (node (lf 13040392777) (lf 7329775102217224) (lf 13040392777) (lf 13040392777)) (node (lf 122046) (lf 8176266186360874) (lf 122046) (lf 122046)))) (node (node (node (lf 39129733) (lf 220461) (lf 39129733) (lf 39129733)) (node (lf 20003) (lf 11564230922256) (lf 20003) (lf 20003)) (node (lf 13081982624922) (lf 12804939609132) (lf 13081982624922) (lf 13081982624922)) (node (lf 47643) (lf 6697968765270028) (lf 47643) (lf 47643))) (node (node (lf 72205) (lf 221531) (lf 72205) (lf 72205)) (node (lf 61170345) (lf 7048714587756568) (lf 61170345) (lf 61170345)) (node (lf 13288409751712) (lf 7472855764734010) (lf 13288409751712) (lf 13288409751712)) (node (lf 30724709) (lf 8388194101403668) (lf 30724709) (lf 30724709))) (node (node (lf 21647137417) (lf 26217568284) (lf 21647137417) (lf 21647137417)) (node (lf 13080367549582) (lf 14180391872540) (lf 13080367549582) (lf 13080367549582)) (node (lf 61707915) (lf 14523476500522) (lf 61707915) (lf 61707915)) (node (lf 122575) (lf 8386821859342372) (lf 122575) (lf 122575))) (node (node (lf 19253271211028) (lf 13426115510326) (lf 19253271211028) (lf 19253271211028)) (node (lf 47539861) (lf 7472302250819614) (lf 47539861) (lf 47539861)) (node (lf 28105347729) (lf 6909074462504968) (lf 28105347729) (lf 28105347729)) (node (lf 209815) (lf 7331842055243824) (lf 209815) (lf 209815)))) (node (node (node (lf 43848327) (lf 212283) (lf 43848327) (lf 43848327)) (node (lf 5263726380768838660) (lf 7190138198191120) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11122667829094444) (lf 15416279744556) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 25475661) (lf 6626775655276558) (lf 25475661) (lf 25475661))) (node (node (lf 23257750155) (lf 205711) (lf 23257750155) (lf 23257750155)) (node (lf 8200149547) (lf 6768201681630232) (lf 8200149547) (lf 8200149547)) (node (lf 7473132551373956) (lf 7473268886903872) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 12942120613930) (lf 118375) (lf 118375))) (node (node (lf 6040083) (lf 12391424747550) (lf 6040083) (lf 6040083)) (node (lf 46488233) (lf 14182002491420) (lf 46488233) (lf 46488233)) (node (lf 28105345677) (lf 15971287879740) (lf 28105345677) (lf 28105345677)) (node (lf 64874163) (lf 8174891259944998) (lf 64874163) (lf 64874163))) (node (node (lf 15482395) (lf 14044996081728) (lf 15482395) (lf 15482395)) (node (lf 10915272581735462) (lf 7893141671663656) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 15725791765) (lf 7328126371634188) (lf 15725791765) (lf 15725791765)) (node (lf 211217) (lf 8598068753628220) (lf 211217) (lf 211217))))) (node (node (node (node (lf 34323) (lf 215325) (lf 34323) (lf 34323)) (node (lf 5155429569463331854) (lf 30115950688) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25817606296) (lf 7050091124785192) (lf 25817606296) (lf 25817606296)) (node (lf 126681) (lf 6907425731921932) (lf 126681) (lf 126681))) (node (node (lf 27015844487) (lf 214345) (lf 27015844487) (lf 27015844487)) (node (lf 48057991) (lf 14587887921168) (lf 48057991) (lf 48057991)) (node (lf 50691767) (lf 14042963941428) (lf 50691767) (lf 50691767)) (node (lf 30256771232) (lf 8174064210298900) (lf 30256771232) (lf 30256771232))) (node (node (lf 41755279) (lf 19344930832) (lf 41755279) (lf 41755279)) (node (lf 46488229) (lf 13765120637980) (lf 46488229) (lf 46488229)) (node (lf 5912387943877872708) (lf 14527762571272) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333140648) (lf 16795511613520) (lf 31333140648) (lf 31333140648))) (node (node (lf 28628560531) (lf 12392634017836) (lf 28628560531) (lf 28628560531)) (node (lf 25146780339) (lf 7048440515153950) (lf 25146780339) (lf 25146780339)) (node (lf 16383071587470) (lf 12940772145160) (lf 16383071587470) (lf 16383071587470)) (node (lf 126647) (lf 6626916852327466) (lf 126647) (lf 126647)))) (node (node (node (lf 6836920372497540) (lf 197927) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25946305169) (lf 15412515321872) (lf 25946305169) (lf 25946305169)) (node (lf 5660817894048293914) (lf 12392622745644) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25473561) (lf 8596687921632268) (lf 25473561) (lf 25473561))) (node (node (lf 11278859) (lf 214357) (lf 11278859) (lf 11278859)) (node (lf 46486183) (lf 7469964983286808) (lf 46486183) (lf 46486183)) (node (lf 17071677) (lf 13768354467894) (lf 17071677) (lf 17071677)) (node (lf 120551) (lf 8175026282980372) (lf 120551) (lf 120551))) (node (node (lf 10884489741) (lf 13424765463576) (lf 10884489741) (lf 10884489741)) (node (lf 62750385) (lf 12804923349020) (lf 62750385) (lf 62750385)) (node (lf 8177095005538440) (lf 14525081352212) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120493) (lf 7330466055086116) (lf 120493) (lf 120493))) (node (node (lf 40185491) (lf 13768097304628) (lf 40185491) (lf 40185491)) (node (lf 15717393957) (lf 6556821374921758) (lf 15717393957) (lf 15717393957)) (node (lf 13040392721) (lf 6907837511914504) (lf 13040392721) (lf 13040392721)) (node (lf 62017) (lf 7330605104653360) (lf 62017) (lf 62017)))) (node (node (node (lf 43326085) (lf 197939) (lf 43326085) (lf 43326085)) (node (lf 85667) (lf 6767238535206928) (lf 85667) (lf 85667)) (node (lf 96829) (lf 7472304129867820) (lf 96829) (lf 96829)) (node (lf 38427) (lf 8386818638116876) (lf 38427) (lf 38427))) (node (node (lf 3896777221) (lf 215393) (lf 3896777221) (lf 3896777221)) (node (lf 87595) (lf 7893139524179992) (lf 87595) (lf 87595)) (node (lf 104131) (lf 7895892866672698) (lf 104131) (lf 104131)) (node (lf 30722597) (lf 12254120535076) (lf 30722597) (lf 30722597))) (node (node (lf 28093784717) (lf 25007256604) (lf 28093784717) (lf 28093784717)) (node (lf 16380783053966) (lf 13218583964700) (lf 16380783053966) (lf 16380783053966)) (node (lf 10891856397) (lf 14526160865322) (lf 10891856397) (lf 10891856397)) (node (lf 56913) (lf 8598065532402724) (lf 56913) (lf 56913))) (node (node (lf 40185493) (lf 15419383005238) (lf 40185493) (lf 40185493)) (node (lf 49638037) (lf 7473126884546590) (lf 49638037) (lf 49638037)) (node (lf 14390073069712) (lf 8597924335351816) (lf 14390073069712) (lf 14390073069712)) (node (lf 204041) (lf 8389847126954032) (lf 204041) (lf 204041)))) (node (node (node (lf 43855495) (lf 201023) (lf 43855495) (lf 43855495)) (node (lf 24337795717) (lf 12801181512720) (lf 24337795717) (lf 24337795717)) (node (lf 50690747) (lf 7260511774731316) (lf 50690747) (lf 50690747)) (node (lf 24418845) (lf 7331287736023054) (lf 24418845) (lf 24418845))) (node (node (lf 27560059533) (lf 199029) (lf 27560059533) (lf 27560059533)) (node (lf 8199099917) (lf 7190826466705432) (lf 8199099917) (lf 8199099917)) (node (lf 101959) (lf 14594330372160) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 12942925920304) (lf 62771943) (lf 62771943))) (node (node (lf 40708755) (lf 13216058474526) (lf 40708755) (lf 40708755)) (node (lf 46486161) (lf 14045636759580) (lf 46486161) (lf 46486161)) (node (lf 53840525) (lf 5005819820644360) (lf 53840525) (lf 53840525)) (node (lf 16271067733) (lf 8175028698899494) (lf 16271067733) (lf 16271067733))) (node (node (lf 49100435) (lf 14594751899712) (lf 49100435) (lf 49100435)) (node (lf 48064167) (lf 6767791512250408) (lf 48064167) (lf 48064167)) (node (lf 32940337813) (lf 6624851241478156) (lf 32940337813) (lf 32940337813)) (node (lf 220433) (lf 8599305704218684) (lf 220433) (lf 220433))))) (node (node (node (node (lf 75397) (lf 210207) (lf 75397) (lf 75397)) (node (lf 25677346447) (lf 7469551592681488) (lf 25677346447) (lf 25677346447)) (node (lf 95803) (lf 7894516061208616) (lf 95803) (lf 95803)) (node (lf 108183) (lf 8596275604768780) (lf 108183) (lf 108183))) (node (node (lf 27022135941) (lf 212301) (lf 27022135941) (lf 27022135941)) (node (lf 5513169417) (lf 12389920552984) (lf 5513169417) (lf 5513169417)) (node (lf 50165431) (lf 15417353486388) (lf 50165431) (lf 50165431)) (node (lf 54885) (lf 8174201649253396) (lf 54885) (lf 54885))) (node (node (lf 41754247) (lf 13424494929936) (lf 41754247) (lf 41754247)) (node (lf 49633957) (lf 21237873692) (lf 49633957) (lf 49633957)) (node (lf 5912387943877872648) (lf 28361955340) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31332602024) (lf 8174203796737060) (lf 31332602024) (lf 31332602024))) (node (node (lf 28635902613) (lf 13425307579436) (lf 28635902613) (lf 28635902613)) (node (lf 32664022707) (lf 6767240414255134) (lf 32664022707) (lf 32664022707)) (node (lf 21274189) (lf 6203737748031496) (lf 21274189) (lf 21274189)) (node (lf 32298555) (lf 7331291494119466) (lf 32298555) (lf 32298555)))) (node (node (node (lf 18092549) (lf 207143) (lf 18092549) (lf 18092549)) (node (lf 13215790084240) (lf 6766276462525456) (lf 13215790084240) (lf 13215790084240)) (node (lf 25416263339) (lf 7260510700989484) (lf 25416263339) (lf 25416263339)) (node (lf 59093717) (lf 6908250365648908) (lf 59093717) (lf 59093717))) (node (node (lf 44898955) (lf 210263) (lf 44898955) (lf 44898955)) (node (lf 31317118601) (lf 6555858496933912) (lf 31317118601) (lf 31317118601)) (node (lf 50691773) (lf 14592988194870) (lf 50691773) (lf 50691773)) (node (lf 124651) (lf 7331288541329428) (lf 124651) (lf 124651))) (node (node (lf 9575653213214728) (lf 15419375140888) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 62740135) (lf 14179318126620) (lf 62740135) (lf 62740135)) (node (lf 104011) (lf 28369305660) (lf 104011) (lf 104011)) (node (lf 105133) (lf 6697284791723044) (lf 105133) (lf 105133))) (node (node (lf 41758355) (lf 15417364758580) (lf 41758355) (lf 41758355)) (node (lf 15719492117) (lf 12528182651934) (lf 15719492117) (lf 15719492117)) (node (lf 25469457) (lf 6697143594672136) (lf 25469457) (lf 25469457)) (node (lf 199555) (lf 6909079831214128) (lf 199555) (lf 199555)))) (node (node (node (lf 51726981) (lf 212277) (lf 51726981) (lf 51726981)) (node (lf 7125357093) (lf 11839108831248) (lf 7125357093) (lf 7125357093)) (node (lf 8202775085) (lf 13767012290604) (lf 8202775085) (lf 8202775085)) (node (lf 113355) (lf 8176262159829004) (lf 113355) (lf 113355))) (node (node (lf 6047406597) (lf 197987) (lf 6047406597) (lf 6047406597)) (node (lf 10492233063875594) (lf 7049264343574552) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5840188786643076100) (lf 7261750335934528) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 15964972306468) (lf 61196997) (lf 61196997))) (node (node (lf 28097987217) (lf 26222821404) (lf 28097987217) (lf 28097987217)) (node (lf 12868137) (lf 13219120837660) (lf 12868137) (lf 12868137)) (node (lf 11686719445829644) (lf 16795916888106) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 53809) (lf 8599302482993188) (lf 53809) (lf 53809))) (node (node (lf 40184457) (lf 14594750326842) (lf 40184457) (lf 40184457)) (node (lf 64318101) (lf 14589766969374) (lf 64318101) (lf 64318101)) (node (lf 43603) (lf 8177086256685064) (lf 43603) (lf 43603)) (node (lf 203021) (lf 8597929972496434) (lf 203021) (lf 203021)))) (node (node (node (lf 9808646663) (lf 213313) (lf 9808646663) (lf 9808646663)) (node (lf 6345029317903492) (lf 7472300371771408) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50690741) (lf 7260786652640308) (lf 50690741) (lf 50690741)) (node (lf 58043085) (lf 12116141563924) (lf 58043085) (lf 58043085))) (node (node (lf 14041896524426) (lf 203659) (lf 14041896524426) (lf 14041896524426)) (node (lf 8199096845) (lf 13214572118040) (lf 8199096845) (lf 8199096845)) (node (lf 27041351) (lf 14045648296008) (lf 27041351) (lf 27041351)) (node (lf 62770855) (lf 13080633310258) (lf 62770855) (lf 62770855))) (node (node (lf 76309) (lf 12529536101416) (lf 76309) (lf 76309)) (node (lf 25950509713) (lf 26875039772) (lf 25950509713) (lf 25950509713)) (node (lf 14919441935) (lf 6905775927597064) (lf 14919441935) (lf 14919441935)) (node (lf 13096641922902068) (lf 8175715893671974) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 8194894349) (lf 15419385626688) (lf 8194894349) (lf 8194894349)) (node (lf 48058007) (lf 12392085874728) (lf 48058007) (lf 48058007)) (node (lf 7755433910044820) (lf 12116139466764) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 202005) (lf 8177094309748804) (lf 202005) (lf 202005)))))) (node (node (node (node (node (lf 5637) (lf 213273) (lf 5637) (lf 5637)) (node (lf 5119330265992800268) (lf 27423207500) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 50687657) (lf 7893828866436136) (lf 50687657) (lf 50687657)) (node (lf 45591) (lf 16789063919628) (lf 45591) (lf 45591))) (node (node (lf 9808654857) (lf 200005) (lf 9808654857) (lf 9808654857)) (node (lf 10347921624810502) (lf 7472850127589392) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8740697655) (lf 7261198969503796) (lf 8740697655) (lf 8740697655)) (node (lf 48671) (lf 16789066016788) (lf 48671) (lf 48671))) (node (node (lf 10611335695) (lf 217465) (lf 10611335695) (lf 10611335695)) (node (lf 46488235) (lf 7895888303269912) (lf 46488235) (lf 46488235)) (node (lf 102985) (lf 14596209420366) (lf 102985) (lf 102985)) (node (lf 31773225) (lf 14318926078012) (lf 31773225) (lf 31773225))) (node (node (lf 11422413333) (lf 13770111881256) (lf 11422413333) (lf 11422413333)) (node (lf 7932765715) (lf 15420836846620) (lf 7932765715) (lf 7932765715)) (node (lf 6020685853485730830) (lf 6624438387743752) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64334517) (lf 6274935689863210) (lf 64334517) (lf 64334517)))) (node (node (node (lf 83591) (lf 220447) (lf 83591) (lf 83591)) (node (lf 13078081645710) (lf 12388846811152) (lf 13078081645710) (lf 13078081645710)) (node (lf 8202769947) (lf 14041353328680) (lf 8202769947) (lf 8202769947)) (node (lf 111193) (lf 6274519346467852) (lf 111193) (lf 111193))) (node (node (lf 5921439234722948) (lf 210255) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6587435529) (lf 15413589063704) (lf 6587435529) (lf 6587435529)) (node (lf 50165407) (lf 12806281786422) (lf 50165407) (lf 50165407)) (node (lf 58987) (lf 6626776460582932) (lf 58987) (lf 58987))) (node (node (lf 6581132813) (lf 26210267152) (lf 6581132813) (lf 6581132813)) (node (lf 50160299) (lf 13216704909340) (lf 50160299) (lf 50160299)) (node (lf 28104297097) (lf 14525079255052) (lf 28104297097) (lf 28104297097)) (node (lf 122603) (lf 7330053738222628) (lf 122603) (lf 122603))) (node (node (lf 7471476828873860) (lf 15416291016748) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8527424074368146) (lf 6556683935967262) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 25469519) (lf 6203875186985992) (lf 25469519) (lf 25469519)) (node (lf 64872127) (lf 8175853869497386) (lf 64872127) (lf 64872127)))) (node (node (node (lf 18098693) (lf 204075) (lf 18098693) (lf 18098693)) (node (lf 15418974875792) (lf 7259544870211600) (lf 15418974875792) (lf 15418974875792)) (node (lf 25684694683) (lf 7190416834196524) (lf 25684694683) (lf 25684694683)) (node (lf 56988313) (lf 6697281570497548) (lf 56988313) (lf 56988313))) (node (node (lf 44906123) (lf 210267) (lf 44906123) (lf 44906123)) (node (lf 61166245) (lf 6345027140737048) (lf 61166245) (lf 61166245)) (node (lf 50690737) (lf 7472306008916026) (lf 50690737) (lf 50690737)) (node (lf 100003) (lf 8598063384919060) (lf 100003) (lf 100003))) (node (node (lf 28089589385) (lf 22591328284) (lf 28089589385) (lf 28089589385)) (node (lf 62750375) (lf 12805997094940) (lf 62750375) (lf 62750375)) (node (lf 54368971) (lf 14525085546532) (lf 54368971) (lf 54368971)) (node (lf 122603) (lf 6909078220601380) (lf 122603) (lf 122603))) (node (node (lf 78361) (lf 12806293058614) (lf 78361) (lf 78361)) (node (lf 10844766129637396) (lf 7050089782607902) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 28105872017) (lf 6626912288924680) (lf 28105872017) (lf 28105872017)) (node (lf 206083) (lf 7331429738380336) (lf 206083) (lf 206083)))) (node (node (node (lf 18619911) (lf 214327) (lf 18619911) (lf 18619911)) (node (lf 5262036981152760836) (lf 12388864649232) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740166173) (lf 14179329154092) (lf 8740166173) (lf 8740166173)) (node (lf 29583053978) (lf 6625951021549582) (lf 29583053978) (lf 29583053978))) (node (node (lf 4830535838627795972) (lf 201065) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8245948021818506) (lf 6767926803721240) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28641168005) (lf 7473131447949376) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 14315973287974) (lf 64342725) (lf 64342725))) (node (node (lf 7330465535302792) (lf 51179548) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 12866065) (lf 24995984412) (lf 12866065) (lf 12866065)) (node (lf 27567950477) (lf 14525089216562) (lf 27567950477) (lf 27567950477)) (node (lf 32303731) (lf 6907841538446374) (lf 32303731) (lf 32303731))) (node (node (lf 79387) (lf 13769707917376) (lf 79387) (lf 79387)) (node (lf 8470160935) (lf 6767241756432424) (lf 8470160935) (lf 8470160935)) (node (lf 108179) (lf 5991120222297100) (lf 108179) (lf 108179)) (node (lf 200975) (lf 6909218880781372) (lf 200975) (lf 200975))))) (node (node (node (node (lf 9735) (lf 220441) (lf 9735) (lf 9735)) (node (lf 10069198377858070) (lf 28496949332) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 47534745) (lf 7471891276133416) (lf 47534745) (lf 47534745)) (node (lf 6165082517612825622) (lf 6274107029604364) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 4758337233298133510) (lf 209221) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 10351222038742022) (lf 14038132103184) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 21861400081462) (lf 13768086032436) (lf 21861400081462) (lf 21861400081462)) (node (lf 30255981217) (lf 6625951826855956) (lf 30255981217) (lf 30255981217))) (node (node (lf 38084235) (lf 201607) (lf 38084235) (lf 38084235)) (node (lf 45438605) (lf 12390725860380) (lf 45438605) (lf 45438605)) (node (lf 10890807817) (lf 14522662278152) (lf 10890807817) (lf 10890807817)) (node (lf 31333388969) (lf 15969267273796) (lf 31333388969) (lf 31333388969))) (node (node (lf 4974933052512019460) (lf 15419379335208) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420680164066322) (lf 30096277532) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 14321487285390) (lf 6273006981097480) (lf 14321487285390) (lf 14321487285390)) (node (lf 31780407) (lf 7330466860392490) (lf 31780407) (lf 31780407)))) (node (node (node (lf 99979) (lf 204069) (lf 99979) (lf 99979)) (node (lf 25946308241) (lf 13763241588752) (lf 25946308241) (lf 25946308241)) (node (lf 16524273195) (lf 6556685815015468) (lf 16524273195) (lf 16524273195)) (node (lf 23374361) (lf 7330050516997132) (lf 23374361) (lf 23374361))) (node (node (lf 7048439728771716) (lf 221519) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 23800925861) (lf 6414433812757528) (lf 23800925861) (lf 23800925861)) (node (lf 97951) (lf 7472305472045110) (lf 97951) (lf 97951)) (node (lf 124645) (lf 8597101312237588) (lf 124645) (lf 124645))) (node (node (lf 10884489743) (lf 13422886408216) (lf 10884489743) (lf 10884489743)) (node (lf 46485135) (lf 22580056092) (lf 46485135) (lf 46485135)) (node (lf 31327621769) (lf 14522663851022) (lf 31327621769) (lf 31327621769)) (node (lf 62772907) (lf 6274934884556836) (lf 62772907) (lf 62772907))) (node (node (lf 8139287) (lf 12806024623156) (lf 8139287) (lf 8139287)) (node (lf 8201201173) (lf 7260371382986782) (lf 8201201173) (lf 8201201173)) (node (lf 21273161) (lf 8174200038640648) (lf 21273161) (lf 21273161)) (node (lf 64609470) (lf 8177090820087850) (lf 64609470) (lf 64609470)))) (node (node (node (lf 43324037) (lf 198961) (lf 43324037) (lf 43324037)) (node (lf 22051) (lf 6345026066995216) (lf 22051) (lf 22051)) (node (lf 13081982620826) (lf 7050091661656108) (lf 13081982620826) (lf 13081982620826)) (node (lf 42571) (lf 6909074999375884) (lf 42571) (lf 42571))) (node (node (lf 3896777227) (lf 207763) (lf 3896777227) (lf 3896777227)) (node (lf 31319216777) (lf 7189452077160472) (lf 31319216777) (lf 31319216777)) (node (lf 35395) (lf 13768891338810) (lf 35395) (lf 35395)) (node (lf 27576901) (lf 8599300335509524) (lf 27576901) (lf 27576901))) (node (node (lf 23794621065) (lf 24201947164) (lf 23794621065) (lf 23794621065)) (node (lf 16380783056038) (lf 15417347172380) (lf 16380783056038) (lf 16380783056038)) (node (lf 8247326714725514) (lf 14523744937002) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 56937) (lf 8597928093448228) (lf 56937) (lf 56937))) (node (node (lf 9857674860046344) (lf 14044993460278) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 64318131) (lf 7894514719031326) (lf 64318131) (lf 64318131)) (node (lf 30253882001) (lf 7331286930716680) (lf 30253882001) (lf 30253882001)) (node (lf 222127) (lf 8176266991667248) (lf 222127) (lf 222127)))) (node (node (node (lf 39657095) (lf 198973) (lf 39657095) (lf 39657095)) (node (lf 5263726381305709572) (lf 12526303603728) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11122667829090332) (lf 6767930561817652) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 25475613) (lf 7330463102296078) (lf 25475613) (lf 25475613))) (node (node (lf 27552717451) (lf 213361) (lf 27552717451) (lf 27552717451)) (node (lf 6588487181) (lf 7894101596861464) (lf 6588487181) (lf 6588487181)) (node (lf 8036082504795268) (lf 7895481355115584) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29151847) (lf 13079559568426) (lf 29151847) (lf 29151847))) (node (node (lf 7088659) (lf 13424498599966) (lf 7088659) (lf 7088659)) (node (lf 50684589) (lf 14594320924700) (lf 50684589) (lf 50684589)) (node (lf 58041037) (lf 16795921606716) (lf 58041037) (lf 58041037)) (node (lf 16937804211378) (lf 6626916315456550) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 41760403) (lf 14182024780864) (lf 41760403) (lf 41760403)) (node (lf 10915272581735446) (lf 11842330056744) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6128983214411523140) (lf 5780426305054732) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 213265) (lf 7331843665856572) (lf 213265) (lf 213265))))) (node (node (node (node (lf 4650039322884967428) (lf 217373) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 21650814607) (lf 10464695169040) (lf 21650814607) (lf 21650814607)) (node (lf 24474898584) (lf 7190828614189096) (lf 24474898584) (lf 24474898584)) (node (lf 111255) (lf 7329638200133644) (lf 111255) (lf 111255))) (node (node (lf 27022135943) (lf 216393) (lf 27022135943) (lf 27022135943)) (node (lf 8104935117636742) (lf 15412521648144) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50691743) (lf 14180402895924) (lf 50691743) (lf 50691743)) (node (lf 30256767136) (lf 8596276678510612) (lf 30256767136) (lf 30256767136))) (node (node (lf 27824824975) (lf 26210220048) (lf 27824824975) (lf 27824824975)) (node (lf 49636013) (lf 14039999593500) (lf 49636013) (lf 49636013)) (node (lf 5911824443228325896) (lf 14311929716744) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16042568028328) (lf 5992772710976548) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28635900563) (lf 13424502269996) (lf 28635900563) (lf 28635900563)) (node (lf 25146254995) (lf 11566109970462) (lf 25146254995) (lf 25146254995)) (node (lf 107089) (lf 14315161690120) (lf 107089) (lf 107089)) (node (lf 31780469) (lf 8175029235770410) (lf 31780469) (lf 31780469)))) (node (node (node (lf 68101) (lf 200999) (lf 68101) (lf 68101)) (node (lf 30241272465) (lf 19358824464) (lf 30241272465) (lf 30241272465)) (node (lf 25685227187) (lf 6767929488075820) (lf 25685227187) (lf 25685227187)) (node (lf 31765065) (lf 6274931663331340) (lf 31765065) (lf 31765065))) (node (node (lf 11279883) (lf 217429) (lf 11279883) (lf 11279883)) (node (lf 31319216807) (lf 7892177451498520) (lf 31319216807) (lf 31319216807)) (node (lf 17071665) (lf 14043232376886) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 8597238751192084) (lf 124647) (lf 124647))) (node (node (lf 10884489737) (lf 13425302336536) (lf 10884489737) (lf 10884489737)) (node (lf 62743183) (lf 13217241782300) (lf 62743183) (lf 62743183)) (node (lf 8177644761352328) (lf 16795911120916) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61708973) (lf 8174890991509540) (lf 61708973) (lf 61708973))) (node (node (lf 41759383) (lf 14042975213620) (lf 41759383) (lf 41759383)) (node (lf 15717393941) (lf 6767927609027614) (lf 15717393941) (lf 15717393941)) (node (lf 21273105) (lf 7330049980126216) (lf 21273105) (lf 21273105)) (node (lf 31769153) (lf 8175030041076784) (lf 31769153) (lf 31769153)))) (node (node (node (lf 51714693) (lf 199987) (lf 51714693) (lf 51714693)) (node (lf 87715) (lf 7048713514014736) (lf 87715) (lf 87715)) (node (lf 8740173365) (lf 7894516598079532) (lf 8740173365) (lf 8740173365)) (node (lf 63003) (lf 8597924872222732) (lf 63003) (lf 63003))) (node (node (lf 6047408653) (lf 217441) (lf 6047408653) (lf 6047408653)) (node (lf 14376786475) (lf 11840182573080) (lf 14376786475) (lf 14376786475)) (node (lf 100933) (lf 14593525065786) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 12941315307556) (lf 26511909) (lf 26511909))) (node (node (lf 28097979021) (lf 26221245468) (lf 28097979021) (lf 28097979021)) (node (lf 16380781481102) (lf 14043220831260) (lf 16380781481102) (lf 16380781481102)) (node (lf 12502469133) (lf 14527771484202) (lf 12502469133) (lf 12502469133)) (node (lf 56881) (lf 7331840444631076) (lf 56881) (lf 56881))) (node (node (lf 42283671) (lf 24470417462) (lf 42283671) (lf 42283671)) (node (lf 64322229) (lf 14040011151390) (lf 64322229) (lf 64322229)) (node (lf 15421268400272) (lf 7331424369671176) (lf 15421268400272) (lf 15421268400272)) (node (lf 206089) (lf 8600953361059888) (lf 206089) (lf 206089)))) (node (node (node (lf 52252295) (lf 203071) (lf 52252295) (lf 52252295)) (node (lf 30783394469) (lf 7050087903559696) (lf 30783394469) (lf 30783394469)) (node (lf 25416264365) (lf 7893830477048884) (lf 25416264365) (lf 25416264365)) (node (lf 59095765) (lf 8175712672446478) (lf 59095765) (lf 59095765))) (node (node (lf 11839114384516) (lf 202101) (lf 11839114384516) (lf 11839114384516)) (node (lf 8200149541) (lf 7261195211407384) (lf 8200149541) (lf 8200149541)) (node (lf 20746823) (lf 15418964099136) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 13080364874800) (lf 64869095) (lf 64869095))) (node (node (lf 47000211) (lf 13426109218846) (lf 47000211) (lf 47000211)) (node (lf 50684561) (lf 14183076237340) (lf 50684561) (lf 50684561)) (node (lf 58038925) (lf 5990982246471688) (lf 58038925) (lf 58038925)) (node (lf 16271059509) (lf 6697972254930982) (lf 16271059509) (lf 16271059509))) (node (node (lf 49100427) (lf 15418957791267) (lf 49100427) (lf 49100427)) (node (lf 48064151) (lf 7049266491058216) (lf 48064151) (lf 48064151)) (node (lf 29718055573) (lf 8172963624921100) (lf 29718055573) (lf 29718055573)) (node (lf 212243) (lf 8389848737566780) (lf 212243) (lf 212243))))) (node (node (node (node (lf 83589) (lf 213279) (lf 83589) (lf 83589)) (node (lf 11016497343630) (lf 10464719286288) (lf 11016497343630) (lf 11016497343630)) (node (lf 8471737907) (lf 13216719601704) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 6203875723856908) (lf 126663) (lf 126663))) (node (node (lf 22722978441) (lf 215373) (lf 22722978441) (lf 22722978441)) (node (lf 14103629349) (lf 12802238986264) (lf 14103629349) (lf 14103629349)) (node (lf 25684700831) (lf 6768205708162102) (lf 25684700831) (lf 25684700831)) (node (lf 58981) (lf 6274520420209684) (lf 58981) (lf 58981))) (node (node (lf 54345359) (lf 13216054804496) (lf 54345359) (lf 54345359)) (node (lf 45435533) (lf 11842310131740) (lf 45435533) (lf 45435533)) (node (lf 5912387943877871624) (lf 14521858017292) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120427) (lf 6204153822991396) (lf 120427) (lf 120427))) (node (node (lf 28635900549) (lf 13767023562796) (lf 28635900549) (lf 28635900549)) (node (lf 32664020627) (lf 7470927861274654) (lf 32664020627) (lf 32664020627)) (node (lf 10892384785) (lf 6625950216243208) (lf 10892384785) (lf 10892384785)) (node (lf 125661) (lf 8175716430542890) (lf 125661) (lf 125661)))) (node (node (node (lf 5511685) (lf 208167) (lf 5511685) (lf 5511685)) (node (lf 15414813339792) (lf 10877036149776) (lf 15414813339792) (lf 15414813339792)) (node (lf 25416263323) (lf 7471616935095340) (lf 25416263323) (lf 25416263323)) (node (lf 56994505) (lf 7330462833860620) (lf 56994505) (lf 56994505))) (node (node (lf 53287563) (lf 213335) (lf 53287563) (lf 53287563)) (node (lf 46486181) (lf 6766964731039768) (lf 46486181) (lf 46486181)) (node (lf 25954187953) (lf 15417621921846) (lf 25954187953) (lf 25954187953)) (node (lf 120515) (lf 8175713477752852) (lf 120515) (lf 120515))) (node (node (lf 19499129481) (lf 20432569880) (lf 19499129481) (lf 19499129481)) (node (lf 50157199) (lf 14591636559900) (lf 50157199) (lf 50157199)) (node (lf 20748875) (lf 28371402820) (lf 20748875) (lf 20748875)) (node (lf 31466821804) (lf 7330603494040612) (lf 31466821804) (lf 31466821804))) (node (node (lf 41758343) (lf 15417347180084) (lf 41758343) (lf 41758343)) (node (lf 15717386773) (lf 6768202486936606) (lf 15717386773) (lf 15717386773)) (node (lf 28105874121) (lf 6908249828777992) (lf 28105874121) (lf 28105874121)) (node (lf 199939) (lf 7331292299425840) (lf 199939) (lf 199939)))) (node (node (node (lf 6907426824589445) (lf 219445) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6050564613) (lf 6415944567515152) (lf 6050564613) (lf 6050564613)) (node (lf 8202775069) (lf 7473128763594796) (lf 8202775069) (lf 8202775069)) (node (lf 113307) (lf 8387368393934860) (lf 113307) (lf 113307))) (node (node (lf 10342373893) (lf 200035) (lf 10342373893) (lf 10342373893)) (node (lf 5372024290913567754) (lf 7190001832978456) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5840189336398889988) (lf 7472856570040384) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 16789606033444) (lf 61196965) (lf 61196965))) (node (node (lf 6203464102779016) (lf 27423184924) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737020433) (lf 14043757704220) (lf 8737020433) (lf 8737020433)) (node (lf 11687544482993164) (lf 14525088692272) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 27566641) (lf 8600951750447140) (lf 27566641) (lf 27566641))) (node (node (lf 56963733) (lf 15418170064954) (lf 56963733) (lf 56963733)) (node (lf 32932981397) (lf 15414400696350) (lf 32932981397) (lf 32932981397)) (node (lf 42515) (lf 8388192490790920) (lf 42515) (lf 42515)) (node (lf 204045) (lf 6909217538604082) (lf 204045) (lf 204045)))) (node (node (node (lf 3359904261) (lf 215361) (lf 3359904261) (lf 3359904261)) (node (lf 8034429471640226) (lf 7894512839983120) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50690733) (lf 7894105354957876) (lf 50690733) (lf 50690733)) (node (lf 113365) (lf 12253580518420) (lf 113365) (lf 113365))) (node (node (lf 14041895736452) (lf 211321) (lf 14041895736452) (lf 14041895736452)) (node (lf 10559441249522700) (lf 7472851201331224) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 20745735) (lf 14595404113992) (lf 20745735) (lf 20745735)) (node (lf 64868007) (lf 15966851354674) (lf 64868007) (lf 64868007))) (node (node (lf 11415071251) (lf 13424769657896) (lf 11415071251) (lf 11415071251)) (node (lf 25950507665) (lf 14183613110300) (lf 25950507665) (lf 25950507665)) (node (lf 14918913551) (lf 7327988395808776) (lf 14918913551) (lf 14918913551)) (node (lf 64349909) (lf 8386822127777830) (lf 64349909) (lf 64349909))) (node (node (lf 9996488740972556) (lf 25812594752) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8668436843023510) (lf 6556822717099048) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530516) (lf 12253578421260) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 205077) (lf 8388200543854660) (lf 205077) (lf 205077)))))) (node (node (node (node (node (lf 9733) (lf 214297) (lf 9733) (lf 9733)) (node (lf 9998691925764108) (lf 27431596108) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 48059033) (lf 12529524829224) (lf 48059033) (lf 48059033)) (node (lf 60999) (lf 5851894561392652) (lf 60999) (lf 60999))) (node (node (lf 4757210232804084740) (lf 202053) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 10351222039006754) (lf 13763254194192) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 8740697631) (lf 7472305203609652) (lf 8740697631) (lf 8740697631)) (node (lf 115297) (lf 5992633124538388) (lf 115297) (lf 115297))) (node (node (lf 9505142734590982) (lf 219513) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 45438629) (lf 14588961663000) (lf 45438629) (lf 45438629)) (node (lf 10890808901) (lf 15420843147342) (lf 10890808901) (lf 10890808901)) (node (lf 27562537) (lf 15968193531964) (lf 27562537) (lf 27562537))) (node (node (lf 11422415381) (lf 14591120418856) (lf 11422415381) (lf 11422415381)) (node (lf 7933290003) (lf 27680349212) (lf 7933290003) (lf 7933290003)) (node (lf 32132931215) (lf 7328125834763272) (lf 32132931215) (lf 32132931215)) (node (lf 32943483573) (lf 6626779413372970) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 99975) (lf 198949) (lf 99975) (lf 99975)) (node (lf 21650813585) (lf 12526286288912) (lf 21650813585) (lf 21650813585)) (node (lf 16524801579) (lf 7895890450753576) (lf 16524801579) (lf 16524801579)) (node (lf 25473621) (lf 6626363069977612) (lf 25473621) (lf 25473621))) (node (node (lf 7047339141565572) (lf 213327) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14105727525) (lf 20432566296) (lf 14105727525) (lf 14105727525)) (node (lf 50163359) (lf 7050093003833398) (lf 50163359) (lf 50163359)) (node (lf 6381115388755739682) (lf 7330463907602452) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10876100109) (lf 21917349912) (lf 10876100109) (lf 10876100109)) (node (lf 46487183) (lf 13766462820380) (lf 46487183) (lf 46487183)) (node (lf 31329718981) (lf 14526153000972) (lf 31329718981) (lf 31329718981)) (node (lf 120523) (lf 8174478674646052) (lf 120523) (lf 120523))) (node (node (lf 14592727393412) (lf 15419380383788) (lf 14592727393412) (lf 14592727393412)) (node (lf 8527424342803602) (lf 6767790170073118) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393745) (lf 6274243931687944) (lf 13040393745) (lf 13040393745)) (node (lf 126190) (lf 8598066337709098) (lf 126190) (lf 126190)))) (node (node (node (lf 18106885) (lf 207147) (lf 18106885) (lf 18106885)) (node (lf 83491) (lf 7470651104317456) (lf 83491) (lf 83491)) (node (lf 25145726619) (lf 7471891813004332) (lf 25145726619) (lf 25145726619)) (node (lf 47691) (lf 8175025209238540) (lf 47691) (lf 47691))) (node (node (lf 53302923) (lf 212315) (lf 53302923) (lf 53302923)) (node (lf 31317117577) (lf 6415395885439000) (lf 31317117577) (lf 31317117577)) (node (lf 50690721) (lf 7894518477127738) (lf 50690721) (lf 50690721)) (node (lf 8530729332999330) (lf 8176263233570836) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23798817423) (lf 26216517660) (lf 23798817423) (lf 23798817423)) (node (lf 62738063) (lf 13218315528220) (lf 62738063) (lf 62738063)) (node (lf 53843595) (lf 14522670142502) (lf 53843595) (lf 53843595)) (node (lf 62770895) (lf 7331290688813092) (lf 62770895) (lf 62770895))) (node (node (lf 19244814706696) (lf 13425310200886) (lf 19244814706696) (lf 19244814706696)) (node (lf 49638067) (lf 7190827272011806) (lf 49638067) (lf 49638067)) (node (lf 30253883025) (lf 7330599735944200) (lf 30253883025) (lf 30253883025)) (node (lf 207763) (lf 8175854674803760) (lf 207763) (lf 207763)))) (node (node (node (lf 10235399) (lf 219447) (lf 10235399) (lf 10235399)) (node (lf 5263726381306497570) (lf 6556819495873552) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8201198109) (lf 7895890987624492) (lf 8201198109) (lf 8201198109)) (node (lf 113245) (lf 6626088460504078) (lf 113245) (lf 113245))) (node (node (lf 4830535840238408708) (lf 209257) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 88621) (lf 7893826718952472) (lf 88621) (lf 88621)) (node (lf 30788651653) (lf 7895343916161088) (lf 30788651653) (lf 30788651653)) (node (lf 64342693) (lf 12117486886954) (lf 64342693) (lf 64342693))) (node (node (lf 7330465535301768) (lf 13422887981086) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 17064465) (lf 13769684058140) (lf 17064465) (lf 17064465)) (node (lf 53843597) (lf 14526165583932) (lf 53843597) (lf 53843597)) (node (lf 30729779) (lf 8174478943081510) (lf 30729779) (lf 30729779))) (node (node (lf 8141339) (lf 13770118172736) (lf 8141339) (lf 8141339)) (node (lf 7395364375) (lf 7259822969346088) (lf 7395364375) (lf 7395364375)) (node (lf 109141) (lf 6202226456402956) (lf 109141) (lf 109141)) (node (lf 203023) (lf 7331431348993084) (lf 203023) (lf 203023))))) (node (node (node (node (lf 9739) (lf 211229) (lf 9739) (lf 9739)) (node (lf 10069198377858062) (lf 28505337940) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50680473) (lf 7894103744345128) (lf 50680473) (lf 50680473)) (node (lf 111315) (lf 6625950753114124) (lf 111315) (lf 111315))) (node (node (lf 4758337233298133508) (lf 211273) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 44387975) (lf 14175571057680) (lf 44387975) (lf 44387975)) (node (lf 25954186911) (lf 7262023603230772) (lf 25954186911) (lf 25954186911)) (node (lf 30256771280) (lf 6696320571557908) (lf 30256771280) (lf 30256771280))) (node (node (lf 21378702983) (lf 213919) (lf 21378702983) (lf 21378702983)) (node (lf 25413638821) (lf 12803044293660) (lf 25413638821) (lf 25413638821)) (node (lf 14112033289) (lf 14525078206472) (lf 14112033289) (lf 14112033289)) (node (lf 31332864681) (lf 16381584137284) (lf 31332864681) (lf 31332864681))) (node (node (lf 4974933053048890372) (lf 22591369256) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955041973266) (lf 6063278089326622) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 16383207117966) (lf 6624850704607240) (lf 16383207117966) (lf 16383207117966)) (node (lf 126707) (lf 8174891796815914) (lf 126707) (lf 126707)))) (node (node (node (lf 83603) (lf 207141) (lf 83603) (lf 83603)) (node (lf 30241275537) (lf 14038120544272) (lf 30241275537) (lf 30241275537)) (node (lf 5658706694147429402) (lf 6767792049121324) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473609) (lf 8174475453420556) (lf 25473609) (lf 25473609))) (node (node (lf 71179) (lf 211285) (lf 71179) (lf 71179)) (node (lf 44388005) (lf 6555171302161432) (lf 44388005) (lf 44388005)) (node (lf 98881) (lf 7894517940256822) (lf 98881) (lf 98881)) (node (lf 117443) (lf 6626913899537428) (lf 117443) (lf 117443))) (node (node (lf 6581131785) (lf 11841667356696) (lf 6581131785) (lf 6581131785)) (node (lf 62743207) (lf 12392604915740) (lf 62743207) (lf 62743207)) (node (lf 8177645701663940) (lf 14525079779342) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 6626778608066596) (lf 61707947) (lf 61707947))) (node (node (lf 14430743) (lf 13425309676596) (lf 14430743) (lf 14430743)) (node (lf 15719492147) (lf 7893690085304350) (lf 15719492147) (lf 15719492147)) (node (lf 10891858449) (lf 6204150064894984) (lf 10891858449) (lf 10891858449)) (node (lf 64609470) (lf 6626917657633840) (lf 64609470) (lf 64609470)))) (node (node (node (lf 51712645) (lf 201009) (lf 51712645) (lf 51712645)) (node (lf 26147) (lf 6415394811697168) (lf 26147) (lf 26147)) (node (lf 12944407090330) (lf 7190829151060012) (lf 12944407090330) (lf 12944407090330)) (node (lf 42523) (lf 7331287467587596) (lf 42523) (lf 42523))) (node (node (lf 6047406603) (lf 211297) (lf 6047406603) (lf 6047406603)) (node (lf 61166217) (lf 7259820821862424) (lf 61166217) (lf 61166217)) (node (lf 101059) (lf 14043769247802) (lf 101059) (lf 101059)) (node (lf 27576869) (lf 11704364717092) (lf 27576869) (lf 27576869))) (node (node (lf 28089588361) (lf 26219669532) (lf 28089588361) (lf 28089588361)) (node (lf 16378902432910) (lf 24190674972) (lf 16378902432910) (lf 16378902432910)) (node (lf 105037) (lf 14525087119402) (lf 105037) (lf 105037)) (node (lf 29151825) (lf 7331428127767588) (lf 29151825) (lf 29151825))) (node (node (lf 19253271211016) (lf 14594749278262) (lf 19253271211016) (lf 19253271211016)) (node (lf 32930883237) (lf 13215377424414) (lf 32930883237) (lf 32930883237)) (node (lf 30253879953) (lf 8175711867140104) (lf 30253879953) (lf 30253879953)) (node (lf 198921) (lf 8387373225773104) (lf 198921) (lf 198921)))) (node (node (node (lf 43851399) (lf 203069) (lf 43851399) (lf 43851399)) (node (lf 24338846373) (lf 6768200607888400) (lf 24338846373) (lf 24338846373)) (node (lf 11122461266434076) (lf 7049405540625460) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 24422989) (lf 6697969033705486) (lf 24422989) (lf 24422989))) (node (node (lf 23257750149) (lf 215409) (lf 23257750149) (lf 23257750149)) (node (lf 8199099941) (lf 12802255254552) (lf 8199099941) (lf 8199099941)) (node (lf 8036632260609156) (lf 14182013508672) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 14316510158890) (lf 27577895) (lf 27577895))) (node (node (lf 13380115) (lf 13424767036446) (lf 13380115) (lf 13380115)) (node (lf 46488209) (lf 15418957791260) (lf 46488209) (lf 46488209)) (node (lf 54893197) (lf 15970863195728) (lf 54893197) (lf 54893197)) (node (lf 125557) (lf 6697285060158502) (lf 125557) (lf 125557))) (node (node (lf 41760395) (lf 14182435036224) (lf 41760395) (lf 41760395)) (node (lf 10915272581729302) (lf 6415947788740648) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128138514200037396) (lf 6202638773266444) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 215313) (lf 8176268602279996) (lf 215313) (lf 215313))))) (node (node (node (node (lf 69253) (lf 218397) (lf 69253) (lf 69253)) (node (lf 25677872795) (lf 6062176698642448) (lf 25677872795) (lf 25677872795)) (node (lf 25817600152) (lf 7261197358891048) (lf 25817600152) (lf 25817600152)) (node (lf 108231) (lf 8174063136557068) (lf 108231) (lf 108231))) (node (node (lf 20573393541) (lf 221513) (lf 20573393541) (lf 20573393541)) (node (lf 86569) (lf 11565283686424) (lf 86569) (lf 86569)) (node (lf 99007) (lf 7895892061366324) (lf 99007) (lf 99007)) (node (lf 30255718560) (lf 6274245542300692) (lf 30255718560) (lf 30255718560))) (node (node (lf 54338191) (lf 13422884311056) (lf 54338191) (lf 54338191)) (node (lf 46488205) (lf 14589757504540) (lf 46488205) (lf 46488205)) (node (lf 5912387393181747208) (lf 15961199519240) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 16042568028328) (lf 6203878945082404) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 24333593221) (lf 12530072972332) (lf 24333593221) (lf 24333593221)) (node (lf 32664021683) (lf 6345027946043422) (lf 32664021683) (lf 32664021683)) (node (lf 10892384841) (lf 15964429144072) (lf 10892384841) (lf 10892384841)) (node (lf 31779433) (lf 6697972791801898) (lf 31779433) (lf 31779433)))) (node (node (node (lf 3412485) (lf 202023) (lf 3412485) (lf 3412485)) (node (lf 30249665177) (lf 6062589015505936) (lf 30249665177) (lf 30249665177)) (node (lf 25685227179) (lf 7049404466883628) (lf 25685227179) (lf 25685227179)) (node (lf 23368217) (lf 6626775386841100) (lf 23368217) (lf 23368217))) (node (node (lf 37558923) (lf 218453) (lf 37558923) (lf 37558923)) (node (lf 44387977) (lf 10878109891608) (lf 44387977) (lf 44387977)) (node (lf 17070641) (lf 14180671331382) (lf 17070641) (lf 17070641)) (node (lf 118467) (lf 6697969839011860) (lf 118467) (lf 118467))) (node (node (lf 9575653213215756) (lf 13216056901656) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 50157223) (lf 13766999693340) (lf 50157223) (lf 50157223)) (node (lf 8177645701663880) (lf 28364587050) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 117453) (lf 8597103459721252) (lf 117453) (lf 117453))) (node (node (lf 40185479) (lf 14180414168116) (lf 40185479) (lf 40185479)) (node (lf 8201194005) (lf 7471615056047134) (lf 8201194005) (lf 8201194005)) (node (lf 25469513) (lf 8174474916549640) (lf 25469513) (lf 25469513)) (node (lf 49729) (lf 8597242509288496) (lf 49729) (lf 49729)))) (node (node (node (lf 43330181) (lf 202035) (lf 43330181) (lf 43330181)) (node (lf 91811) (lf 7470925982226448) (lf 91811) (lf 91811)) (node (lf 8740173357) (lf 13217256472620) (lf 8740173357) (lf 8740173357)) (node (lf 6237280849675981850) (lf 8175849842965516) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 10342375949) (lf 220075) (lf 10342375949) (lf 10342375949)) (node (lf 10488934528992266) (lf 6415945641256984) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 11428729413) (lf 15418158792762) (lf 11428729413) (lf 11428729413)) (node (lf 119525) (lf 13078754262052) (lf 119525) (lf 119525))) (node (node (lf 23798817417) (lf 25812566044) (lf 23798817417) (lf 23798817417)) (node (lf 90673) (lf 15417615608860) (lf 90673) (lf 90673)) (node (lf 11687544482993220) (lf 15971283161130) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29139505) (lf 8176265381054500) (lf 29139505) (lf 29139505))) (node (node (lf 21649238665) (lf 26220228662) (lf 21649238665) (lf 21649238665)) (node (lf 47532693) (lf 14177450105886) (lf 47532693) (lf 47532693)) (node (lf 15421268398224) (lf 7331836686534664) (lf 15421268398224) (lf 15421268398224)) (node (lf 208137) (lf 7331292567861298) (lf 208137) (lf 208137)))) (node (node (node (lf 6977933276680327) (lf 209815) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 24338844293) (lf 7190825392963600) (lf 24338844293) (lf 24338844293)) (node (lf 49641141) (lf 12531135441972) (lf 49641141) (lf 49641141)) (node (lf 59095757) (lf 7331425174977550) (lf 59095757) (lf 59095757))) (node (node (lf 14038137640068) (lf 205173) (lf 14038137640068) (lf 14038137640068)) (node (lf 6588484109) (lf 7472301445513240) (lf 6588484109) (lf 6588484109)) (node (lf 27038279) (lf 7262026287585352) (lf 27038279) (lf 27038279)) (node (lf 61198023) (lf 15966582919216) (lf 61198023) (lf 61198023))) (node (node (lf 47001235) (lf 21918969886) (lf 47001235) (lf 47001235)) (node (lf 25950509737) (lf 14595394670620) (lf 25950509737) (lf 25950509737)) (node (lf 7754883078391948) (lf 6202088480577544) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 15729994293) (lf 6909078489036838) (lf 15729994293) (lf 15729994293))) (node (node (lf 12803069781130) (lf 15418975371328) (lf 12803069781130) (lf 12803069781130)) (node (lf 64843443) (lf 7471478959269928) (lf 64843443) (lf 64843443)) (node (lf 32939281045) (lf 11291505739788) (lf 32939281045) (lf 32939281045)) (node (lf 220435) (lf 8600954971672636) (lf 220435) (lf 220435))))) (node (node (node (node (lf 99973) (lf 215327) (lf 99973) (lf 99973)) (node (lf 13078217176214) (lf 10877012555792) (lf 13078217176214) (lf 13078217176214)) (node (lf 8471737899) (lf 7472853348814888) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 6626088192068620) (lf 102039) (lf 102039))) (node (node (lf 27017945737) (lf 216397) (lf 27017945737) (lf 27017945737)) (node (lf 6587436553) (lf 13214557419544) (lf 6587436553) (lf 6587436553)) (node (lf 50165431) (lf 7190418176373814) (lf 50165431) (lf 50165431)) (node (lf 51779) (lf 6626364143719444) (lf 51779) (lf 51779))) (node (node (lf 7258857692533894) (lf 13426105548816) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 49633933) (lf 12392068042780) (lf 49633933) (lf 49633933)) (node (lf 31325523653) (lf 14522663326732) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 6274522567693348) (lf 29152811) (lf 29152811))) (node (node (lf 12389946041476) (lf 14591657289772) (lf 12389946041476) (lf 12389946041476)) (node (lf 6556824359486610) (lf 7893140329486366) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 13040393801) (lf 6907425195051016) (lf 13040393801) (lf 13040393801)) (node (lf 125629) (lf 8386822664648746) (lf 125629) (lf 125629)))) (node (node (node (lf 9705989) (lf 197931) (lf 9705989) (lf 9705989)) (node (lf 15418974878872) (lf 6063276210278416) (lf 15418974878872) (lf 15418974878872)) (node (lf 25416259227) (lf 7893829403307052) (lf 25416259227) (lf 25416259227)) (node (lf 56994457) (lf 8174887770284044) (lf 56994457) (lf 56994457))) (node (node (lf 40705675) (lf 214359) (lf 40705675) (lf 40705675)) (node (lf 23800924809) (lf 7048439709847576) (lf 23800924809) (lf 23800924809)) (node (lf 50691761) (lf 7050093540704314) (lf 50691761) (lf 50691761)) (node (lf 120483) (lf 8597925945964564) (lf 120483) (lf 120483))) (node (node (lf 21647138445) (lf 21917397016) (lf 21647138445) (lf 21647138445)) (node (lf 62750379) (lf 15416273426460) (lf 62750379) (lf 62750379)) (node (lf 28088907) (lf 31193907304) (lf 28088907) (lf 28088907)) (node (lf 122479) (lf 8175028430464036) (lf 122479) (lf 122479))) (node (node (lf 48053911) (lf 15419382480948) (lf 48053911) (lf 48053911)) (node (lf 10840916898629652) (lf 7471889933956126) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 30253883085) (lf 7330462296989704) (lf 30253883085) (lf 30253883085)) (node (lf 201607) (lf 8175717235849264) (lf 201607) (lf 201607)))) (node (node (node (lf 3936775) (lf 220469) (lf 3936775) (lf 3936775)) (node (lf 13567808037) (lf 6556682056919056) (lf 13567808037) (lf 13567808037)) (node (lf 8202770973) (lf 7895341231806508) (lf 8202770973) (lf 8202770973)) (node (lf 108235) (lf 8598474628040716) (lf 108235) (lf 108235))) (node (node (lf 10346576397) (lf 202083) (lf 10346576397) (lf 10346576397)) (node (lf 10492234942923786) (lf 7260370577680408) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5840189336935760900) (lf 7895069038252096) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 125669) (lf 12116950016038) (lf 125669) (lf 125669))) (node (node (lf 7329364009621640) (lf 30107549724) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 17064493) (lf 14181197181980) (lf 17064493) (lf 17064493)) (node (lf 11687544482990092) (lf 14526162438192) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 41521) (lf 6274522836128806) (lf 41521) (lf 41521))) (node (node (lf 42283657) (lf 15419384053818) (lf 42283657) (lf 42283657)) (node (lf 32930876053) (lf 6345029288220712) (lf 32930876053) (lf 32930876053)) (node (lf 109267) (lf 8599298724896776) (lf 109267) (lf 109267)) (node (lf 206093) (lf 8175854943239218) (lf 206093) (lf 206093)))) (node (node (node (lf 5509489161) (lf 219457) (lf 5509489161) (lf 5509489161)) (node (lf 8033879178167428) (lf 13213498376208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49638061) (lf 12806013350964) (lf 49638061) (lf 49638061)) (node (lf 113357) (lf 12940775290900) (lf 113357) (lf 113357))) (node (node (lf 14041896524420) (lf 213369) (lf 14041896524420) (lf 14041896524420)) (node (lf 10559441249519628) (lf 7895063669542936) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 54366919) (lf 7895895282591820) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 16791485081650) (lf 60657319) (lf 60657319))) (node (node (lf 11416119827) (lf 12804414010408) (lf 11416119827) (lf 11416119827)) (node (lf 13217941246096) (lf 14595931543580) (lf 13217941246096) (lf 13217941246096)) (node (lf 6020685853485732934) (lf 8172413332232200) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64349877) (lf 8175853332626470) (lf 64349877) (lf 64349877))) (node (node (lf 9998687764228108) (lf 26222850112) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50687669) (lf 7049403930012712) (lf 50687669) (lf 50687669)) (node (lf 8599858840176788) (lf 12940773193740) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 206101) (lf 8600956045414468) (lf 206101) (lf 206101)))))) (node (node (node (node (node (lf 34309) (lf 217369) (lf 34309) (lf 34309)) (node (lf 81439) (lf 27700031566) (lf 81439) (lf 81439)) (node (lf 50686633) (lf 6768203829113896) (lf 50686633) (lf 50686633)) (node (lf 36375) (lf 5992632050796556) (lf 36375) (lf 36375))) (node (node (lf 4758337232222555140) (lf 204101) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 10351220159693830) (lf 7262018771392528) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8740695583) (lf 7894517671821364) (lf 8740695583) (lf 8740695583)) (node (lf 12391577405141072) (lf 6203739358644244) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 9505144613639174) (lf 221561) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 25412589197) (lf 15413595389976) (lf 25412589197) (lf 25412589197)) (node (lf 9816541705) (lf 15421648453716) (lf 9816541705) (lf 9816541705)) (node (lf 16267907625) (lf 16380510395452) (lf 16267907625) (lf 16267907625))) (node (node (lf 4973805503337735172) (lf 14594745608232) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5514450355327091730) (lf 15421642156060) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32132404879) (lf 11015016163336) (lf 32132404879) (lf 32132404879)) (node (lf 16868812368052) (lf 6697148158074922) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 75403) (lf 199973) (lf 75403) (lf 75403)) (node (lf 25946308249) (lf 12801165244432) (lf 25946308249) (lf 25946308249)) (node (lf 8471209515) (lf 14591109146664) (lf 8471209515) (lf 8471209515)) (node (lf 23374409) (lf 6696731814679564) (lf 23374409) (lf 23374409))) (node (node (lf 7048438653193348) (lf 215375) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14103628297) (lf 6062590089247768) (lf 14103628297) (lf 14103628297)) (node (lf 97975) (lf 7190830493237302) (lf 97975) (lf 97975)) (node (lf 118501) (lf 8174888844025876) (lf 118501) (lf 118501))) (node (node (lf 6581132809) (lf 26212317208) (lf 6581132809) (lf 6581132809)) (node (lf 62743211) (lf 14591099686940) (lf 62743211) (lf 62743211)) (node (lf 31325522569) (lf 16795909023756) (lf 31325522569) (lf 31325522569)) (node (lf 120491) (lf 8385584908751908) (lf 120491) (lf 120491))) (node (node (lf 14592728181380) (lf 23128240172) (lf 14592728181380) (lf 14592728181380)) (node (lf 92725) (lf 7049265148880926) (lf 92725) (lf 92725)) (node (lf 21274129) (lf 6626087655197704) (lf 21274129) (lf 21274129)) (node (lf 126142) (lf 7331841249937450) (lf 126142) (lf 126142)))) (node (node (node (lf 37032581) (lf 216365) (lf 37032581) (lf 37032581)) (node (lf 18979) (lf 7892863572529168) (lf 18979) (lf 18979)) (node (lf 13081982624938) (lf 7894104281216044) (lf 13081982624938) (lf 13081982624938)) (node (lf 63069) (lf 8597237677450252) (lf 63069) (lf 63069))) (node (node (lf 7118946179815563) (lf 215387) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 46486153) (lf 6767239608948760) (lf 46486153) (lf 46486153)) (node (lf 50684577) (lf 13219135520826) (lf 50684577) (lf 50684577)) (node (lf 117349) (lf 8177087867297812) (lf 117349) (lf 117349))) (node (node (lf 28097979023) (lf 23128201244) (lf 28097979023) (lf 28097979023)) (node (lf 62750351) (lf 14042952394780) (lf 62750351) (lf 62750351)) (node (lf 61710027) (lf 14525086070822) (lf 61710027) (lf 61710027)) (node (lf 122599) (lf 8175715625236516) (lf 122599) (lf 122599))) (node (node (lf 9857674860046344) (lf 13218609922102) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 47539877) (lf 7261196016713758) (lf 47539877) (lf 47539877)) (node (lf 30253882057) (lf 8175024672367624) (lf 30253882057) (lf 30253882057)) (node (lf 208131) (lf 8598067143015472) (lf 208131) (lf 208131)))) (node (node (node (lf 37556871) (lf 210235) (lf 37556871) (lf 37556871)) (node (lf 5263725831013024772) (lf 6767925729979408) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5694805928496355356) (lf 14591646017580) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 25475669) (lf 6626363338413070) (lf 25475669) (lf 25475669))) (node (node (lf 4830535840239196676) (lf 212331) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 6588487205) (lf 12527377345560) (lf 6588487205) (lf 6588487205)) (node (lf 8036632798268098) (lf 14044574554176) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60132005) (lf 12254925841450) (lf 60132005) (lf 60132005))) (node (node (lf 75283) (lf 11841668929566) (lf 75283) (lf 75283)) (node (lf 10700453749739536) (lf 14044563013660) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54893253) (lf 14527776202812) (lf 54893253) (lf 54893253)) (node (lf 64349875) (lf 6626778876502054) (lf 64349875) (lf 64349875))) (node (node (lf 15481371) (lf 14044585826368) (lf 15481371) (lf 15481371)) (node (lf 10911423350197270) (lf 7470929203451944) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 15727897109) (lf 6624438924614668) (lf 15727897109) (lf 15727897109)) (node (lf 206095) (lf 8175856285416508) (lf 206095) (lf 206095))))) (node (node (node (node (lf 34315) (lf 212253) (lf 34315) (lf 34315)) (node (lf 10069198377856014) (lf 30107562080) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25817606312) (lf 12804402738216) (lf 25817606312) (lf 25817606312)) (node (lf 111303) (lf 6696319497816076) (lf 111303) (lf 111303))) (node (node (lf 20573393543) (lf 213321) (lf 20573393543) (lf 20573393543)) (node (lf 60641959) (lf 7895887229528080) (lf 60641959) (lf 60641959)) (node (lf 50691771) (lf 7895342305548340) (lf 50691771) (lf 50691771)) (node (lf 15491466895520) (lf 7329639273875476) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 38084231) (lf 211867) (lf 38084231) (lf 38084231)) (node (lf 23801973389) (lf 13215362726940) (lf 23801973389) (lf 23801973389)) (node (lf 14114132489) (lf 14311926571016) (lf 14114132489) (lf 14114132489)) (node (lf 31333140680) (lf 15970877886544) (lf 31333140680) (lf 31333140680))) (node (node (lf 4974933053049678340) (lf 26216558632) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420955310408722) (lf 6766965536346142) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 16383207115918) (lf 7328538151626760) (lf 16383207115918) (lf 16383207115918)) (node (lf 126695) (lf 8597104265027626) (lf 126695) (lf 126695)))) (node (node (node (lf 99987) (lf 208165) (lf 99987) (lf 99987)) (node (lf 30249665183) (lf 14175560022032) (lf 30249665183) (lf 30249665183)) (node (lf 5660817894048293930) (lf 7893691964352556) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 31769177) (lf 8385581687526412) (lf 31769177) (lf 31769177))) (node (node (lf 3938827) (lf 212309) (lf 3938827) (lf 3938827)) (node (lf 31317118629) (lf 6766277536267288) (lf 31317118629) (lf 31317118629)) (node (lf 8740698673) (lf 13218598649910) (lf 8740698673) (lf 8740698673)) (node (lf 117411) (lf 7330601346556948) (lf 117411) (lf 117411))) (node (node (lf 10876099081) (lf 13423423281176) (lf 10876099081) (lf 10876099081)) (node (lf 50160271) (lf 12530044393500) (lf 50160271) (lf 50160271)) (node (lf 7614145052117128) (lf 14522665423892) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120525) (lf 6697147352768548) (lf 120525) (lf 120525))) (node (node (lf 14433815) (lf 13218341486644) (lf 14433815) (lf 14433815)) (node (lf 7126927893) (lf 12390743697438) (lf 7126927893) (lf 7126927893)) (node (lf 25469517) (lf 6626362533106696) (lf 25469517) (lf 25469517)) (node (lf 62049) (lf 6697286402335792) (lf 62049) (lf 62049)))) (node (node (node (lf 39131781) (lf 203057) (lf 39131781) (lf 39131781)) (node (lf 84643) (lf 6556132301101072) (lf 84643) (lf 84643)) (node (lf 13081846043802) (lf 7261197895761964) (lf 13081846043802) (lf 13081846043802)) (node (lf 63051) (lf 8175712404011020) (lf 63051) (lf 63051))) (node (node (lf 10342373899) (lf 213345) (lf 10342373899) (lf 10342373899)) (node (lf 8174891678910600) (lf 7470927055968280) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 102083) (lf 14181208202298) (lf 102083) (lf 102083)) (node (lf 30722629) (lf 12116681580580) (lf 30722629) (lf 30722629))) (node (node (lf 23798817421) (lf 26220194844) (lf 23798817421) (lf 23798817421)) (node (lf 16380783056014) (lf 12806265531420) (lf 16380783056014) (lf 16380783056014)) (node (lf 10354461197) (lf 14525355555882) (lf 10354461197) (lf 10354461197)) (node (lf 29151793) (lf 8175853064191012) (lf 29151793) (lf 29151793))) (node (node (lf 19253271209992) (lf 15417633194038) (lf 19253271209992) (lf 19253271209992)) (node (lf 49638053) (lf 13765133242398) (lf 49638053) (lf 49638053)) (node (lf 15421268400328) (lf 8386818101245960) (lf 15421268400328) (lf 15421268400328)) (node (lf 200969) (lf 8177091625394224) (lf 200969) (lf 200969)))) (node (node (node (lf 52240007) (lf 205117) (lf 52240007) (lf 52240007)) (node (lf 23264053893) (lf 7190413076100112) (lf 23264053893) (lf 23264053893)) (node (lf 11122667827517468) (lf 7190143030029364) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 24422941) (lf 6909075267811342) (lf 24422941) (lf 24422941))) (node (node (lf 27552717445) (lf 218023) (lf 27552717445) (lf 27552717445)) (node (lf 6051088909) (lf 7050088977301528) (lf 6051088909) (lf 6051088909)) (node (lf 8036632797480068) (lf 7895893671979072) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 15965777612842) (lf 29150759) (lf 29150759))) (node (node (lf 4938833749578622995) (lf 13425303909406) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 50684585) (lf 25801293852) (lf 50684585) (lf 50684585)) (node (lf 58038981) (lf 15971293122640) (lf 58038981) (lf 58038981)) (node (lf 16271074901) (lf 7330603762476070) (lf 16271074901) (lf 16271074901))) (node (node (lf 49102491) (lf 14594341644352) (lf 49102491) (lf 49102491)) (node (lf 50163379) (lf 6556685278144552) (lf 50163379) (lf 50163379)) (node (lf 6128983214411523092) (lf 6273007517968396) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 216337) (lf 8177093236006972) (lf 216337) (lf 216337))))) (node (node (node (node (lf 71301) (lf 220445) (lf 71301) (lf 71301)) (node (lf 25677872783) (lf 6765864145661968) (lf 25677872783) (lf 25677872783)) (node (lf 25817075864) (lf 7472303592996904) (lf 25817075864) (lf 25817075864)) (node (lf 126675) (lf 8385169370662924) (lf 126675) (lf 126675))) (node (node (lf 22720877189) (lf 211277) (lf 22720877189) (lf 22720877189)) (node (lf 6587436581) (lf 11840162641944) (lf 6587436581) (lf 6587436581)) (node (lf 50691743) (lf 14592719759412) (lf 50691743) (lf 50691743)) (node (lf 52837) (lf 6696458010512404) (lf 52837) (lf 52837))) (node (node (lf 41754251) (lf 12391421077520) (lf 41754251) (lf 41754251)) (node (lf 25412586125) (lf 15414394371100) (lf 25412586125) (lf 25412586125)) (node (lf 5912387942937561096) (lf 14519710525452) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 31333126312) (lf 6626091413294116) (lf 31333126312) (lf 31333126312))) (node (node (lf 28628560517) (lf 12804950881324) (lf 28628560517) (lf 28628560517)) (node (lf 32662447763) (lf 6415396690745374) (lf 32662447763) (lf 32662447763)) (node (lf 13040393805) (lf 5851894024521736) (lf 13040393805) (lf 13040393805)) (node (lf 13237654830239832) (lf 6909079025907754) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 9703941) (lf 204071) (lf 9703941) (lf 9703941)) (node (lf 30249665169) (lf 6344063994313744) (lf 30249665169) (lf 30249665169)) (node (lf 25685227163) (lf 7190141956287532) (lf 25685227163) (lf 25685227163)) (node (lf 31765017) (lf 6697144131543052) (lf 31765017) (lf 31765017))) (node (node (lf 40704651) (lf 221525) (lf 40704651) (lf 40704651)) (node (lf 61166247) (lf 6063277284020248) (lf 61166247) (lf 61166247)) (node (lf 21998972991536) (lf 7895892329801782) (lf 21998972991536) (lf 21998972991536)) (node (lf 118435) (lf 6909076073117716) (lf 118435) (lf 118435))) (node (node (lf 9575653213215752) (lf 13426107645976) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 44912271) (lf 14041878648860) (lf 44912271) (lf 44912271)) (node (lf 8177645701662856) (lf 28366159920) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 117421) (lf 6626916047021092) (lf 117421) (lf 117421))) (node (node (lf 48050839) (lf 14182431890484) (lf 48050839) (lf 48050839)) (node (lf 15719492133) (lf 7893827524258846) (lf 15719492133) (lf 15719492133)) (node (lf 21271057) (lf 6626774849970184) (lf 21271057) (lf 21271057)) (node (lf 197891) (lf 6697973597108272) (lf 197891) (lf 197891)))) (node (node (node (lf 51718789) (lf 205107) (lf 51718789) (lf 51718789)) (node (lf 84517) (lf 7893138450438160) (lf 84517) (lf 84517)) (node (lf 8740173341) (lf 7472853885685804) (lf 8740173341) (lf 8740173341)) (node (lf 113363) (lf 7331837223405580) (lf 113363) (lf 113363))) (node (node (lf 10346570253) (lf 221537) (lf 10346570253) (lf 10346570253)) (node (lf 10492234943190562) (lf 6767789364766744) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 11428727301) (lf 7191381591232576) (lf 11428727301) (lf 11428727301)) (node (lf 64344805) (lf 14315704852516) (lf 64344805) (lf 64344805))) (node (node (lf 28093784713) (lf 25787400220) (lf 28093784713) (lf 28093784713)) (node (lf 6588486161) (lf 24459111452) (lf 6588486161) (lf 6588486161)) (node (lf 5984022775292528652) (lf 16383600024618) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 53841) (lf 8177090014781476) (lf 53841) (lf 53841))) (node (node (lf 42283669) (lf 13219146793018) (lf 42283669) (lf 42283669)) (node (lf 64318117) (lf 7895889108576286) (lf 64318117) (lf 64318117)) (node (lf 15421267873936) (lf 8176261622958088) (lf 15421267873936) (lf 15421267873936)) (node (lf 198925) (lf 8175717504284722) (lf 198925) (lf 198925)))) (node (node (node (lf 70153) (lf 211265) (lf 70153) (lf 70153)) (node (lf 30783396517) (lf 7261194137665552) (lf 30783396517) (lf 30783396517)) (node (lf 49641133) (lf 6768205439726644) (lf 49641133) (lf 49641133)) (node (lf 115421) (lf 11291507836948) (lf 115421) (lf 115421))) (node (node (lf 7189451020506244) (lf 207221) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8200149517) (lf 7894513913724952) (lf 8200149517) (lf 8200149517)) (node (lf 19172871) (lf 7473132521691208) (lf 19172871) (lf 19172871)) (node (lf 61197991) (lf 12943194355762) (lf 61197991) (lf 61197991))) (node (node (lf 47003283) (lf 26213937182) (lf 47003283) (lf 47003283)) (node (lf 23801975441) (lf 15420031537180) (lf 23801975441) (lf 23801975441)) (node (lf 10892381711) (lf 6624300948789256) (lf 10892381711) (lf 10892381711)) (node (lf 13096848487663668) (lf 7331290957248550) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 8194897421) (lf 15418957792832) (lf 8194897421) (lf 8194897421)) (node (lf 50163367) (lf 7893691427481640) (lf 50163367) (lf 50163367)) (node (lf 8600134121530564) (lf 11703822603276) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 198933) (lf 8176268870715454) (lf 198933) (lf 198933))))) (node (node (node (node (lf 71303) (lf 217375) (lf 71303) (lf 71303)) (node (lf 13078217176206) (lf 11564209944592) (lf 13078217176206) (lf 13078217176206)) (node (lf 16525326907) (lf 7895065817026600) (lf 16525326907) (lf 16525326907)) (node (lf 126615) (lf 6696456936770572) (lf 126615) (lf 126615))) (node (node (lf 27022140041) (lf 218445) (lf 27022140041) (lf 27022140041)) (node (lf 14105727527) (lf 13764315330584) (lf 14105727527) (lf 14105727527)) (node (lf 50165407) (lf 7471893155181622) (lf 50165407) (lf 50165407)) (node (lf 54887) (lf 6696732888421396) (lf 54887) (lf 54887))) (node (node (lf 74257) (lf 15419373043728) (lf 74257) (lf 74257)) (node (lf 6626779844921484) (lf 12529507520540) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31327621831) (lf 14523468636172) (lf 31327621831) (lf 31327621831)) (node (lf 28087851) (lf 6626366291203108) (lf 28087851) (lf 28087851))) (node (node (lf 14588969297028) (lf 14594746656812) (lf 14588969297028) (lf 14588969297028)) (node (lf 8527424343074466) (lf 11840987879454) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21274185) (lf 7329637663262728) (lf 21274185) (lf 21274185)) (node (lf 113341) (lf 8597928898754602) (lf 113341) (lf 113341)))) (node (node (node (lf 18094597) (lf 199979) (lf 18094597) (lf 18094597)) (node (lf 15418974878864) (lf 6415119933788176) (lf 15418974878864) (lf 15418974878864)) (node (lf 25684698795) (lf 12530061700140) (lf 25684698795) (lf 25684698795)) (node (lf 59093705) (lf 8597100238495756) (lf 59093705) (lf 59093705))) (node (node (lf 44899979) (lf 217431) (lf 44899979) (lf 44899979)) (node (lf 31319216805) (lf 7470652178059288) (lf 31319216805) (lf 31319216805)) (node (lf 50691745) (lf 7190831030108218) (lf 50691745) (lf 50691745)) (node (lf 124611) (lf 6909213512072212) (lf 124611) (lf 124611))) (node (node (lf 28089589389) (lf 20432586264) (lf 28089589389) (lf 28089589389)) (node (lf 62740111) (lf 23116929052) (lf 62740111) (lf 62740111)) (node (lf 20223499) (lf 14522669618212) (lf 20223499) (lf 20223499)) (node (lf 29152847) (lf 8597240898675748) (lf 29152847) (lf 29152847))) (node (node (lf 48049799) (lf 24201982004) (lf 48049799) (lf 48049799)) (node (lf 10844766129644580) (lf 7894102402167838) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 28105874065) (lf 8174887233413128) (lf 28105874065) (lf 28105874065)) (node (lf 201987) (lf 8386823469955120) (lf 201987) (lf 201987)))) (node (node (node (lf 10228231) (lf 210231) (lf 10228231) (lf 10228231)) (node (lf 13569905189) (lf 6767788291024912) (lf 13569905189) (lf 13569905189)) (node (lf 8740170285) (lf 14041890199596) (lf 8740170285) (lf 8740170285)) (node (lf 108187) (lf 8177086793555980) (lf 108187) (lf 108187))) (node (node (lf 4829408839209325572) (lf 207203) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 49109675) (lf 7893689279997976) (lf 49109675) (lf 49109675)) (node (lf 28642218693) (lf 13769696645184) (lf 28642218693) (lf 28642218693)) (node (lf 117445) (lf 12254388970534) (lf 117445) (lf 117445))) (node (node (lf 7330463521249416) (lf 30115938332) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 12868113) (lf 14593515615260) (lf 12868113) (lf 12868113)) (node (lf 54893259) (lf 14527773057072) (lf 54893259) (lf 54893259)) (node (lf 25303558692912) (lf 6626366559638566) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 56967833) (lf 25007288378) (lf 56967833) (lf 56967833)) (node (lf 8597930391455892) (lf 6415398032922664) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 108227) (lf 11014211902476) (lf 108227) (lf 108227)) (node (lf 208141) (lf 8177091893829682) (lf 208141) (lf 208141)))) (node (node (node (lf 9804456457) (lf 222127) (lf 9804456457) (lf 9804456457)) (node (lf 8034428933981316) (lf 7191375148781584) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 13219555535020) (lf 7050092735397940) (lf 13219555535020) (lf 13219555535020)) (node (lf 49759) (lf 14315164835860) (lf 49759) (lf 49759))) (node (node (lf 73231) (lf 214393) (lf 73231) (lf 73231)) (node (lf 23801976485) (lf 14039205845016) (lf 23801976485) (lf 23801976485)) (node (lf 52792967) (lf 14595940984908) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 13081975487548) (lf 119401) (lf 119401))) (node (node (lf 7121154581) (lf 13425306530856) (lf 7121154581) (lf 7121154581)) (node (lf 91699) (lf 15420568410140) (lf 91699) (lf 91699)) (node (lf 6020121941324106766) (lf 11014210853896) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64342741) (lf 8176265649489958) (lf 64342741) (lf 64342741))) (node (node (lf 9998691925767188) (lf 26894725192) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 48065193) (lf 7190141419416616) (lf 48065193) (lf 48065193)) (node (lf 8600133718083732) (lf 14315162738700) (lf 8600133718083732) (lf 8600133718083732)) (lf 208149))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8639bb237ba1966e2a19e708852a868cdaa388619f0b49b3e3688da66ee9baa3b3899a80961978639bb237b904a0b49b3e01e848e86584d61318d8e866c52a38861978639bb237b82d26cf87626ee856e864cdae388618f41282d26cf807a1238d9a70884d61529b7a189a181862c0e6149618702ba085860c74e12882d26cf9b9654087521db9b8a6ee87e23b39ffd007c5b20078d4985fc3e60f8806185ec496418907a143801216c617733e8f41843e0c66ec42d384382d185cce3a6ed4f6f3db802585bd06248490961b3616b3dd8025859cece6ee613f25788d1842d1f243660c32568821479c492142850e1f180c26e986766c251e33cf8175464cbca2f49baa442c99a3b1cae22774ac32658d9e2f489b92a9c98a6c94a9f31d8bf5235cade2b08cc50b4d1e26de849e0b485ca37084fa13d80a26bd85ee1e79b950b4e13e6e5a0c26eea10a00c80660289af602c9baa02a82d26c742d748490a10b4cbd236783f223591e26de849e6899a1e0b488de236895e20c9ba60b5a1620b69b8a1e387de1ce42d71278ec23b29b8a1e387de1d042d32f48d9e26590da3e08ff244291e60c6831e26d89ba3bc82d20b58c6a2a98a9e3b18caa46490170e68f973e59015858cef20c691ef3e291ed842e1626c7a13e6e5a0c26ee88d61278dc213e84fe182878e6d99b8a12588423b282da1c6a10a42a91f2420616312787aa37084fd857c6866e96123848882d856c6826c2615726689dd854cde2388614b26589ba3bc910e851d1d247a613f1e78dc284f462f12780a218b84f184fc49e18c84f5830e0c2182a0fb372849e83e60c3372849e830a0fb1eb84f5830db66372849e18c9b9683088322109b8a1e6a0d600c84fd830c7ae18d9af618c9b966d9849637288d64789b7a12784fe02a9b1e25aa0f9235c49e1d3a13e2358832830a14a37084fe00ca1466eea0d618286326e29b662109b95851c74e830849e37084fe02a9b1e8528772851614b830874e3dcc49e3dc60c3852a13e23588321d3849e8308dca140803202aa0d66c79b8a1d5a1273ce9b95830e14a6eea1266e2a0c26e587728549b1d849e14a1d3849e1d99b1e02aa125854c74e853c0aa84b60c3852a13e23588321d3a0c21d3a14a84f88d620c880623f60c3127a0c1852e13e235849e1829b668529b8a85188321d3883a6e987de1cf873a3b382e66ee87726c7614b1829b6684f88d6210a14718c9b95850d212418613f1249b5215684966d9874e84ec49e370860a13d48d71d3849e84388d61728f7337084f5235c74e84391e26de849e37084f613f863218d860a02a9b966bd9b666c783f2842907a3dc90d6235613712780b237384fd84cc50e0309b0984bc49e8494f933528f92470612b3ce9bb9849cdc214061230eb9b25832e0ca6d9611f3ac9bb1846ce4a331610b478a10a6de611741892124254ffb21c8ff9844c49e3728ece14080321d0610f1619bb24788eb26de48d725a88d5842e10a18d9af5842c16217585a9478c6224786107419a103485907d83fc2da1c360fb0fc816217888ce16aa0ee43560f726680b237389d583cc99a02c8dce2764ffb39385c53e2cf8a3fe60ef484907983ace4e39d60e7419921642960e30a79b25837d1963ee60db3ec91f244260d73b38745478c576127a0d26ea91e201980a202a9af66c78dc213d874e1e387ae1e79b8a6ee9b9612682da3b28bd20fc831a8358fed478c5768349baa12784f213e874e1ea878e1eb879e3639b1e6e29bba6e582da2f4849a3b28ef2478a0d73dc90a21c6884220d9b661919ba5834c49e02c8dce13e60cf47c9051062ce5a06285c5832c8726e560c73a79bb5830c73a1cf8032355850182fcce631c8d1d82ec496030850d82dcfd282cd21e40c60af36c8e1d67acc1640e920245e55036cf9b961da9b1d53fd5022db8b5653f550367a94fe2cc950167acb662d399e9543d4c657080fe64554ff5438b3e53f60ab02f8dda14360a75f58e0a62c60a30628cc55c8e09239d4e3338c9722381979d481d206827d1de44957275d38e025d74e333828e025c94e2f38c8d4e38b609b2ee8c72310609714f852e6d060932de8a862c5608f124848e1259e25822ca4a28e8c4180fe03e1118a6f0f68061298ca6e3078a61821c99a2fa8dc627760833648f2a384607f3948cc581ed21a45760773378bda0fea073458a06f480902181accd60fe8d0e819d01e486919d818ca762ab605f32c8d19816c9fa2a18b762c5605716f88ee22560532e3a04f33a8d19812cf223d6867e225604740c921e40060430f388b6218487b21e8186171603f0dc83d6111603b36b8e1d80dce5e80cce6a362602f80b96c222a967980bc8ae231988d80acd060f2a00d809ce6239b8d89808c3de10e601f241a01b1c087d5805cc36308814229960134e0937e362600f243a005802c3c204d881d801c35e105417705b81763316003125883a16b5fff0b98741708c48e1335af3708807a01b9af1708dc2201a9b39) (ReplayFast.packedGroup 6 0x1e58d5635c8ed26c79bba86d808236884d64168e2a4658a068229112039dbaa037c9962f489b5032db7a0b49b3e007852e6d4852a1f884aa1529bb237b85260369b0a03880e60128042688883203287421d387921e59b1e6ee808236880de6d985c236a8d89037c48e173816616a908247c905213540cb3558ed21ca8c422098c8638a401f6de84aa0b49b3e12380ca1f880de20c918a6d985ce0ed88463b185266e5856e1e28e366ec887e35f8ec21cd8ece6ee8be6412921241e91b23e0801e0599bb61a29b092f9c2d26cf848e68884ca1338776019808a01e9b1e0189baa6bd81762f9834921fc2d26cf85ce12a848e7ff887e6c79bb6020868a1339b0a4128166484907a16a48470b49b3e3598df237b9bb66ec8d9a21f43b720c9a2200a804203980e203688466c28ed23b3872a31083b66ee518b6de80ca3fec6723decea66ed487f12a82d26cf848e1738e3a16b908247c905213284ce1d380827ff9b1d211c8321f884aa0b49b3e00a803e01080da1d09b0a1e29b96211904a4139212485907a426887e6d98ac70598f8121fc2d26cf85e621f9ba625786ce08f824686a43b70b49b3e368848e173816616a908247c905213287766c783b60ce40df6de80ca1f884aa3fe8f7a01080da146873a1d29b0a1e28d566e58846412921241e80de6d98e222b14ffb6de80ca37c8dee84340df05980dd3dedb7a03287e212a852615ba11d007ce3a375801d3b1c2d26cf85ce211904a484907a03781666c2868a1a09bb66e98e3f38ea0012b1dbb26de80ca292c67283140df0b49b3e179848e16c8f8238e883a8579bb5032db526de84aa0b49b3e1239a22032921241288466e5878a2928e3613380660008006022808201e9baa6c79af626682e60ce834a0ed83a20eb8be638f8d563b48176310806227f80de2758ac633188760fa873a1f7844138fc2e612a82d26cf848e7ff87461f0883221c85066d9906684085a938dc2d26cf8bcf368a129292c4aa0b49b3e17285ea1739af66d981723fe48470b49b3e22885e62119bba12a8ece86587960b49b3e1239a2236e884a13184ce5408da63669ffe6ea9bb21fa899a02b8bea82289d9212cdba0b49b3e019808a020807a6ea9b1e6bd899a2fa8ec5211c48e368876e13240cb6d49b7a1bf84aa0b49b3e123906241e8a4a38d874e1e4878a1e59b1e6e59bba179a13e3de9b6686e884a20e88460b49b3e1238082131905647491ea3689a26687a1ca16c8d3e3518e3e142850e3bb8ef20328f162f387d632a90c24869189872c2d26cf8da21238012058850e6bd8d423768ef26ec8bd236a9baa02991913dece4e0b49b3e1239b7a6e585e602084c641491f24368fb28719af60fca1b26c2817e3de61c705c861617161b3057824606f613f0b49b3e1239b7a1799b1e02084c641491f24369b5220ca1ba84f9b65292d07a41882d26cf848e1f08a4a1418d3e37780120309bb66c2a1c616ca1b1871c2d26cf85ce86cc67e6d94e376d49b7a12a82d26cf8e361ce87423b39bba86c82d26cf8da220c848e86e9b6621f88726e99b96257876e86384c986ed07a41885ae16a8d3e86bc012143613f20c887e84f9ba538dd07a6de84aa0b49b3e123804e00c805e0b382ee0b99b1e0208e3686b873e3558d723b08ece6ee8da21dd84d241591d23fda1b686e85c687186126e561c70b49b3e1dd808268886166bd83f20c68bca2f4a1c36eaa1bf23589dd86ec2d26cf8082123877636884d241591d247a907a6d985b20589af64648ef186dc2d26cf85ca17385c66d961af0b49b3e86ba1b317985ce83261af20c82d26cf9b1e020848e16b9b6621f88726e99b96540895e131904e414921647c909a43686ce233823e0fca1ab6bd86160794e370b49b3e0b99b1e020907a4189b526de848e34c8d3e14380120309b0a38d88323e09b6621f88726e99b9654085e625784d2863d05247c90da2344f8312385ce16a4e370b99b1e0139b7a12a873e3b48ece6ee82d26cf87760b49b3e020848e34c84d241491f24368e363de9b6638e9bb61a38f4d3dec67617186166e985ca1849af66e583f225788dd292c2d26cf848e1f087e26d4852e1424a3b05882d26cf807a6e9848e4128a3a16c85aa34c883220e884e70884d66e59b8a14a874e18984aa6de854a14b9bb26d48dee1f88526010873928ed04a0b49b3e01e9ba61239a224208f8242aa18e6d48f7a13584c634d8d8e3688d9a369852a14b9bba6ec9baa6de862638b8e226e58a3a2928d6635b8de620e8c428659b8a1f18711865c7961f982ea1d04f7b8639b5241f8f7a419904a0b49b3e01ea1966e961a736c881e20b87e61fa83b6867e08a3108dea38a61971d382d26cf848e8659bba8679c2234b850a1f087c66e284aa3b39ffe1cf88ee540619f36e874e0b49b3e688852a14b85366de9bb21899b965408e2238b87523598d6e37a8de66e29ffe3c387e631d8c41865c2d26cf8da21db9c226e5852e1899b79863d04a0b49b3e01e84a2)) (q (ReplayFast.packedGroup 6 0x412921241e879738f8ec616a41cb0b49b3e019808a01e9baa6bd8ae218a81f5056c4aa1e58ece1d040cb1c980e200784aa0b49b3e68880ca2a688d62339baa6bd8da6022918a47181ca0569b961e288661d08ed33b48f4d056c0e247182d26cf808a36989961c9848e35c815a1358bca41689ba444d19644451c70b49b3e17785f283241cb20c82d26cf848e0728fb23eb91f2484905241e84d635c9b9621c85aa6d9518b058815e6d9864a6c2415b0fc9b1e6c987920eb8341032c0e220c801e05685ca189860618a88966d99af6032918935cc4aa0b49b3e1d3876e85987411cdcdaa85440cb0b49b3e01e848e42091f241483b66ec80ca1d387961cd40cb00785921c984aa0328741056c15a393872600784aa0b49b3e1238642193864a6d49bb66c28dde0308e763558d8e36f8daa1d09baa6ec874e0228536134850e8509049056c72612a82d26cf9b6605685da4719b95056c15a0199b6603888320079a1e2258d72412921241e918b0b49b3e123866285c85ad35cc01e0ed9bb21648a9336a8e763588e211cddbba36884d5056c72612a91c605643b70b49b3e366848e462415b0b49b3e1cd9b966d985da00780e2225897a35c9af601e815a015872620c84aa6889b26689828a0638cb22a48e763558dba36f87426ee87926c78bfe0ed83f259d5a270b49b3e12386fa14a85926ec85aa366908283384cd35cc01e236e0e207e47376d9801e1cd9af683881ed1cdc2d26cf807a6879b96176872600784aa68888da39d8d7235d8e4a1d08cc61e4879633d9b1e6ee83b61cd9675236c726038883200784aa0b49b3e1238d5636387421d387921359b1e414873647c90da236518b13584ce8609189687c72612a91c71e287423fccd5635c8e751c9c0e20b49b3e688804e00c82ee1c985ca4719b9621c9b661778ff1471c5ca0b49b3e68885f23fcdaf62b9c1f6233caca2b98cc51c9c2d26cf82e66c7808203887260bb82ce01780320138832007848e68891c66e595021cd88ce6ee8dba23690da47c90523fc84d60c68da62f2a1c1233c2d26cf80821238da2135905241591f247490da3fd830e233838683047370fc9b261cd9af5471c2d26cf82e66c7808203888320078e3621c9b66413877684a518b14d9b51413c2d26cf848e135904a484907a16b85aa38e8ec70599bb61999b090edda222f28bd26ea8dbe86f40e300780e20ed918a6e5460315885250edc01e46c82d26cf80e212a904e1cf8ece6ee873a0b99b1e1dd86021238da202084d641591d23fd82ce3b188220fc83866bd83b60c5504f038801e413918b261862623f504f1f89b521fa87e61f08602038801e12a82d26cf9a224719bba3b3a0d60b99b1e5408082462904e6ec91b2464504f0b49b3e1238d9a3768536135904e4849049464c59220b8f0e33d9191471c7de6e98602038801e4719b960b49b3e1db896263b985a20e86066d951eb0eb882d471c01e46cc98e6c9504f0b49b3e123904d464cc7a8678bf1462c2d26cf848e3638dae1359bb24128dda14d9212413d0621424ec718080e212a82d26cf848e1cf873a3b382ce0b99bba6c78da2020877613590564748ff60c3838620848473768e11180c2d26cf84aa00780e20399b661769b961728601039c5ca0399b96180c98623f40e70b49b3e17c80e66bd40e300784aa0b49b3e1e29b9603885f21769af66d980e705c8e4e18040e30b49b3e1e59bba36887926c780821e29b961d3801e12a848e135904a484906241e80e203988461d287c21f787e26e99b5221f9b6605c86023958d671929bb66c28dde2f9c0c2145487f20e85ae16a8d3e0048515211c04e00c9b261cdc29e18a81e50edcbd26ea8dbe00c9191039c0e20b49b3e12387966ee8da21d387926c78082135905a465911241591d23fd905247c8fb2412921241e878a6e584aa6889af60fc83b621f9b5221185366ec80e61d2803201782ce0ba831a2f28bd26ea873636c89da8228de6362473735487362a689dd039c2d26cf87966ee8da21e49b1e0209a221f987ea38b8a0682280e521fc01e19686521909bb66e98e3e6d948471e49b1e1e282d26cf848e1e59bba368874e02084d64129212418801e211887e377864e6ed487f0b49b3e123864a84c48476bd907a4189b960b49b3e1239b6605885b286e8d3e20ea0ba6e9865e6c2473707281623939b650edc7926c7878a6e583f203882d26cf848e1e59bba368874e02084d641591d23fd801e12a852a16485621ff9bb26d4874a00c805e0b3831a2f49baa2f28dda0fc82d26cf848e3688082135905247c8fb24139216471904a484906221181ca2a689d2281a081038c7966ee874e1e49b1e00780e21cd85920ed48470b49b3e123a1ad180c60217147371d387926c787966ee80e203283b73ca9bb1038cec20b49b3e1238da202084d641591d247a8eed032cd663558e21007c4aa0b49b3e1239a226de801e14a852e1529b526ec87e237b852600f804203880ca1ce874a1d38792) (ReplayFast.packedGroup 6 0x12d87c66d4865a1589bb6375a1926ec44b7374800e6e9801e6e282d26cf848e12d9bb6193865a1999b666d49b0a2138dda03081666ec85ba36b908247c906a866850512dcd420039ba60079b8a0b49b3e1238dde3759b526ec864219585666d99b0a213816616e908241f91f248590aa438871e1c48a3a0b6874e8489b1d0f9c84a0039ba60079b8a0b49b3e1238f3a6e588361d483e617685f26d99af619286426c29b5203087c6145906241a921247c904a43985ca134a0e228e852a1be43e70079b8a0b49b3e1d4800e6e9883612384d64129212418907a16b89de6d99b5219287c62f99b09038c51600485b9003c2d26cf848e038852a1309b6600385ca17385da17784ba6de9b966bd8652197866225d9b526c29bb6030816638e8dde12d85ba42091f241a91ba14587c21f9801e6e282d26cf848e6ee83e63b28d4912dc2d26cf84c26d9800e1739b7a03886526d486626ed8dde38e865e6c2816603085de6bd85da6e584ba12d85ca0079b8a1238f3a6ee8eca0f98d4a47090ea41d8f8e145870a00943e768889966ea8ae202983e5130c0e20b49b3e191866a6de852e6d4400f03882d26cf848e00391f24208be26de852e6d486861a087e9003c0e214a801e6e282d26cf848e414906a46e84c22fa865219786626d49b0a6ed80c238e8dde145897a1f0800e6ee881e1d3884a135400f12387623b2800e1354beb13090aa41480e214a82d26cf9b7a14b9b520079b8a0b49b3e1239a222fa9bba1d88eca135800a022808201e871a6ea9b1e6bd88422b89b961c9c63a1c94beb1fb82d26cf848e21284d61d3a18225c881d130d0aa3df80e214a801e6e282d26cf848e34d8da212f9bba1309b1e0b687161c687c22109b9625c87e71e9881d130c2d26cf8da26ee8da66ea80e21308d3a34c848e02b8bea8218a9a2b89af605885b242291963ee81c61f99b7a194865e6d49b0a03080261ec82ce0d247e703882d26cf852e091a15a6d440e30079b8a0b49b3e12380e26d4865219a86861a09b7a6d99bb66c285ce1f9908247c9052437518b123905241a84ce0008505038c0e246c9b95038d18a6d9801e6e282d26cf875217680e146cc01e6e282d26cf91b246480e34629b660b49b3e35c81ca4129b0a484868e0389bb546cd18a6d9801e6e282d26cf848e1739b7a19786626c29bb638e8dde82e90624199212485904a46d91b23ce9bba3688eca134800f0038d4946cc01e6e282d26cf91931d8a129462c01e6e282d26cf84a6191867a6de9bb637791e64189212412918a17a85e66bd9b9621a8d65462c01e6e282d26cf90df35c904f1d887528499bb935cc2d26cf848e13184ca019808a020807a3689baa6c79af66ee8ae28214d67393a1c5061c1863314be3198a1720b49b3e123865e16c81666c241fb36e8f4107cc1f200b81f928ec95a24549df19087966d94883842905121fcdaa37b856638840e338e80e11fadbb66c287e738e83b5072c0c212387e61438d2e34f84ca07283b51f9c48e41890664849216412907e1328d320ed47333088f49189d1d243743b705985b1038cdde85e40cb3398bf5007c01e46c862603287e26d487de6e980e21cc87ea1f987221f0801e0b49b3e1239a222209b1e540808221f9b6622289de0ed85ca4719af62338e4e193864a6ed9b0a3778e760308daa1459bb24188536484904a13443b721f9b660b49b3e12383b64129212418864e35949df0b49b3e6888da236689dd0edc2d26cf9b1e02095021239a220ed487f0b49b3e6c780825409b961239a22176887e484904a0edc4d60ed8da2277dbb235c9bb9220c6266e580ca1f89b521f79ba61f0801e0b49b3e1238882172860618a9b666bd887e4848a39220c6266e580e20b49b3e6888be26ea89de6d985da688801e03886262f89baa2779b6603287e26d487de6e99b961c887c20b49b3e123887e484904a22083b66ec859286948830b49b3e01e9af62b88881277c0ae36f899a22288d6277a0863b1ccf63d04be31899b9603287e26d487de6e980e21cc87221f082d26cf848e2698da60228ec66d985da2f8904a484887f418907a21f4be36e582d26cf848e13584ce0ed876e14a9bb26ee8daa2f847970b49b3e176848e1e54ec703287e26d480e21c887c20079a222228ec64719af623388813b1c2d26cf808a369848e193864a6ed9b0a37780c21459062484904a133852a1bea0e247a82b938dcd3e1454be33c38e2238b8be2236cdea297488302788d9189c0ca1f89b5203888320078e3621c88766d988821894e3f33d817535ccdae464462726182d26cf848e688862635c8e3e6bd807a46285aa420908a47c91964148fba13385366ec8daa689823e0718a9a39d8f3e8464e3f233872535cc2d26cf9b1e3ce80826ee87764134883038801e21d9a2217291c66bd88ce478a0e207c472702783e747881f5072e0ee41240cb0b49b3e1c9815a6ee8da20388832007848e03283e621d888a2209b966d99ba635c85da07284d6))) (q (q (ReplayFast.packedGroup 6 0x1c19005183c3ca0d5860e1054dd3811839125dc35625d415727f8c41054c15200a815535cccee3d04d3b36a8e2534dce863a38d8934bcf6a5f14beb3a497c91c4cbb21c44be71c888912f8d21e4664bcf0f6821210d47973158bb21e54ac746a90f92a9cbb231583560c183924009006487921a40c915e1058c922f74a4b09083f928ec9360dea021277c93a0384977341890a0f48415212ca361fcd15e1fad21a44747e748091611e5cbde0e4871f457921a4014717457921a40d47132f7916248090220ff470f3788f491c2d1aa4104707486901d1b3ccee348466b40c921e43b46130f2a02a183c3fe16ed0324879019141c36680844cf3188d0d130c3da10e44bf02284cd12dccf226f8bf10b4c10e41892123e6415b37e8df631040e33c88f4d008c15a3b3805e362401f1288dfa862400f0079b8a0b49b3e1239a220089b7a038800e17285ce17a85e66d99af66e584a6393817221e88ce0399b1e020875e0b684b612f84d24129212428871a3b2a12912fc0226de82d26cf800e1798bce6e544b768880226de82d26cf800e1739b661799b9617284a6393887a17a9af6233854a12d40e702781f5003c0e20089b7a0079b8a0b49b3e12385061309b520039bb21528d72412921241e90a212f871a0068f8203944bf14180226de82d26cf800e6ec854a35c904a484907a1309b52038848e35185ae039ca4a6d9400f0089b7a039850600386c635c400f141800e6e980226de84be6e5895e038a18d142d1aa40444bf14180e20079b8a0b49b3e123850a6ee8da23b285ba1e89b1e02082da12f45bb14180e20089b7a0039ba62598aa663b88ee616450b14184c26d4856e37ba191141c01e6e282d24139b3d039c0226de800e6e9896603944c30089b7a0b49b3e14b801e6e2800e6e987c6038848e35c904a48490624288506005870d12fc4d61c682d641240e703880226de800e6e9801e6e282d26cf80e66c284be6d4868a3de44bf1f1852e1b3909e47c84be46240e70089b7a0039ba60079b8a0b49b3e12380e66d487c614b80c21b3a11614140e703880226de801e6e282d26cf84c21d89bba0399096484907a2b18ffa6d944c303880226de801e6e282d26cf848e3a99bb619c9b660598f82420907e47c921641490aa42680e66ee8da23b284d60028719039c0226de82d26cf86ce14a852e1528ea66d49bb26ed8df286440e30039ba60079b8a2139b66038866e00880e60af9b7a0b49b3e6bd85ea6c28246130852a1529bb237b8509145e0ce3f2450b6e9801e6e2884e6d984a620d9b9620c8e4e184887a171803e14987f2111946a2428aa652844c30089b7a0039ba60079b8a2139b66038866e6c280e66bd82460b49b3e01e85ea0af88366e5848e13084ce3669bb2184856e51e44c30089b7a0039ba60079b8a2139b66038866e6c280e66bd824605782d26cf807a17a86726ed88366e5905247c8fb20718e9e2a68e4e18484b76ec83e736a8e75039c00e6e9801e6e2884e6d984a620c8d65038c00e6e9801e6e2884e6d984a620d9b9620c80226de82d26cf848e6d487c614b80e26c2867e6ed8dde1429062484904a0398d666bd40e70b49b3e14b801e6e285ea4648d71038c0226de82d26cf9b5214b801e6e2800e6e987c620d9b962139b6620c848e07f80c21a8850639590624199212485904a3dd80e235c87060399af601e815e1338d3a00940e7129817218385c5038c4a60b49b3e17aa1b605c9af5008c00e6e9801e6e282d26cf848e0f99bba1d88da23b2802220c884e20d9b666e584a619286421939b0a6d49bb603087c637785164189066484921641290a61c5800a0b684d66c787a203940230079b8a0f99bba3b282d26cf8da21d8848e1309b660389b52196865612d9bb66c2816616e908247c90aa46e871a0088d4a375887e6ec40e31309b660079b8a0f99bba3b282d26cf87620039ba612387c61c490ae474906e421866a6c286666ed8e3a37780e119ac1660308e3616e44c30079b8a0f99bba3b282d26cf87620039ba6123864a190864e6c29b526ed87c60308dde1c4a0e614543e70039ba60079b8a0b49b3e12384c20f98d8e34b8da66ea866a19286421818e4e6c29b5239d87c60308ae23ce85166bd9b9641885f220d8752258921243588d119ac4c20f9800e6e9801e6e282d26cf9b66213870a6c286566d4866a1f1908247c84bd19ac00e6e9801e6e2884e19a44bf34d8d2e123906a42a850a12f87111c2c00e1c282d26cf84c20f98d9a6ec81fe21f86a51c2c4c20f98d2e0039ba60079b8a0b49b3e123864e19686666d99b526c2884e1f180c2059851684185b9130c00e6e9801e6e282d26cf848e34f84b66d487c61309bb619386666d99b0a21380c21459066485907e19ac79684944c30079b8a0039ba6130883684944c30b49b3e12384b66d48d3e0079b8a0039ba61f18e3a6d9864a6c280c2145906648590a635187121d4a12512dc642196a1726d943e70039ba60079b8a0f98dd2) (ReplayFast.packedGroup 6 0x12a87391cfc4aa1cf612731fa12555bc93655b615b3c68ed5359c4a6359418b1298189814cc7e814615308aa09184fccce1e5612b1048ca22bf44cf3188cfe0e69052133470f3c7870d832c306832612733a8b8e3475b0b44790060e38c0e0d58a325cc8b6e6c2513f46a913d1fac7ea44c61231fc8a215f2d1c23cb4213084821a01851db0d990a5448cdf60e24507114850540cd12240c91264768bea84997ca84a8f626348c7e31ca12184acf6256957cb4498bea1b0912240c8f6256998d233b86ce34697ca11c8b9a0ab82b238b98b282981066df5b53341835610557cb40c97c938dccde0c08e3540cd12640c8c823da9bb9422c49e4225033449a12a22b8f6a2fa86c26ee86ce1149b52242896e43b921e40ca02a3d8987e84ccf222538f4d84ad1da449a1273d89891448cf6a449504348091212b1d0422b1896d5c6d71a25b502f43f902d848d8b26338106847ccde0c0838a3758e35845c8a23d054a704194a5843c366112813a0f050ab47c90a95f1d0224138389449cbea62a97c63d798a644997325f2e10220a57c75f2973262a8bea3d798a633b8e063208d2234684662c994a21b1a11662782065f19896814989a3389a1e3f5921a44ca10d5f1c1025f161172fa94a21b186fa2e08b7a38b989a07c81aa71e57cb5f29a266294f8327e8b863e0610f06aa10b29d8ab5428cc7a428610325480e12f6cbb22f660e706a8401838c9423d360d70bf8cde832cee61e55bb733797d70c087955c6c70643c51db6ed971a4768cee0f28d062fa86c25f593524d389de61fa00e243903248790ee25b88a22308f426188f02831c94281bcf4e4648f515f5cf6247657c75f5826e44892023f651db6ed971a2fa91da62a912756383560f28d061038c6e5f19002403921e47790324498416240958e31b8e0633ba06e821cc223d3608322883fd81bd58e3488d1a11c8b262e68b8a625989e041a0072798a3147dd1463f451db6ed8c8262a91da31498a227790a220751db2fa9bb662a8e063208cee5c683ca34186ce2778d1a11998662c994a23c586c620788ea3d08eda3cb91f647f921e4809032476a0063afa04b2408e7a3d451fb33891f9810c6c225b47130c28711808c9aa28860030c283fd7ffc7661d683fd6edd7ce6ed9bbb3d898d11f6d06a1f65bb73da97cd3e1c0264658f85428cf064285bb30d583916eac0fa0e65ba752681aa61b57c70d597c56e2c7063f55b1f827900d5c6d71a6c79b5145ad1aa45a5b535cf8f625cc4fe343f8fe16cfd04e3f6514748791456c7c3de6899b1e20a882e6c9c8ea2f95b1f689893620a439f02381e50e2c39e30183896c2c45a5285a2733b97c311491b15c6d71a5f057d341390f55c6d7d25c65a232ec8c520c28ee63378bdd2fbcbba2fb5a1f06a8b3609a44b72ee84b55f5ce0e31981022798b4228c57d325180e223a881d5c6d71a5f0d73a3da97315c6d71a20a89460f788960d997c211157cf62997cb3d798a95f1c3920e682f20bf8302041985a62898962a7cbba33d8f062a757c319f8f515efc222121515f315915d428cbba33d90a1438c3020ff4beb2fa892243857bb37583915c6c93a0f7a04a55b500b33881aa402a06e0fe56373b68f410c9c3360c9806155bc37a540c3de111547b3808a3151ac3ce22d82fe0ff51fb06a83f947acefe3bd8d89479c30a3378ee61c451e333783020d58795471ccb62244bf72ee8f062fd51c381e91f9047c12a0478061248cf222488f4d430c7d621890c2434d21a43451bb2ec89aa2f550bf48790bd46ccc8234851933a1918945cd21e45c8c15462cf1a3c78d89458cf423918dba39d51531bf87d534bd1de4544beb5ef963634b90e2464971a462947a45897d211a956e5f58c6e0d783ca34191b20e490024879032801841224082062fa8f5146dc0fe0e6518b5f5846e46251b30bf83025ee97ce23c8ec73c18ec5464d7d6117918b3d797d1438d7c63d897d534bd6365ef8d2e5c68d060f2835e4388c4646297c645897d23208c7255b97ce0c08cde0e487964008eda487903233ba00642589125f0518b311835e5f5a02a40c921e4008f665f48c8231c956e5f3915f0c08391438d16243850df3c5a019407c91e238899134bd6364378c223098c4634b97d23208c7255b97ce33783023fe97be55b835a0e49006486901e5f18e3642997c134bcc223fe8d2d437d15e24b90de458cf5e5f550874218f4d457cd2e438c6ce5f450df5f48d2232d8f4e431cc3e10e50af1c0a041429c94680850a30cc8bf5427cdee389509b05d8061425c8e23d0508b36d84f5421cc3e420c91a808507f08aa059032cbba032504743f904541eccea2e58d1d41bd03a1f5906b48090c5418c392414d1a2413d2024025013305900248791713fec92e3d34fcb0d689123f24be32f890313f2cc6233f83d237484153b5cbc23b54fbb2518f593e0c2262c54f7b2ee8bf52fbc9be2fb4f772ee8bed3a7ce460f94e370f388ae0ff4dfb0e48df70ff8dd7)) (q (ReplayFast.packedGroup 6 0x563d7ce4848cee87392125f398aa33ba1d656387fe52896666288302877989603f8e02212989a3498b7a62789e628c912a3e5a1b5877d2125f38cee6c261db1c183f9875d58e31b98a9212c9aa336884a2f650634188cf1874c0a627561cf31c8d2186ec356081838e869d04e83f619f2798206867a0fd1c7c71e2f7619f4108a316c2cc7e348588326982f22fc52173c889523d652136208b261ff94a256392123448d1686e989a62a8c6e86798a22ee966633881aa485a1a6409870644ea10a6278b8262580fe3809b09872c35631b8a76081841240e903e45f904e34b83922c08afe0bc8c0a3de8eda3a58f2d867d58e62a8c6e86e989a620921234487fe5288cda8678c2e59981aa0c0a1a640887e62f68bde26a8eda625a1ba62698824848b826278a7656396660c087fe52881aa3368d122c98f42228840a871cab6870d13a409619f867a1bf2558f4d869c40a0fe88a20f1a1a586ed8824848d163448b261ff94a25638b8e2de989662780fe31a89e662a8e0228c912a3e5966686d98a2485838986dc3020e261af0338149474c20647461ab2518f4d055cd2e40f40d70358155869cf423318dba3928e75867c7fe11c5883563921233b98aa31b87fe528966611ca0aa34698a23088c7e3378302625a1023d380fe38098662519b0a0d698821c187960f38eda845e1160ff619b3288aad859cc168278a311fcc7f22f560ff40e914e47452131ff8485449d18a3d24b0f81f8b0e2a54a2f0d683991ffc7fe2c997ce85a8a2e62697ce5998ce2563845a5cc83561ff8b264498b566258c7e04f98aa31b8cee85998a248592120e44a2f5f387fe2c98cea349958e5f3845a5cc83565998cea1ff8b26449a19a6278a86867989631a98aa380a0fe03b82820a4812e8248aea30789e236f89a628b89da44a92163e5838d83fc7fe2c997ce62aa16683f619f81497cd866d7ce1ff8b3e8149895859d58e31b97ce11697320d596661ff8b264498cde8598302484838d865d19a864e0b2104617316e8411848c9aa2f68aaa459d13a459483f336a1211ffc7fe5f3a1722e5989a2e698962e2989e5638c6a62a8e0220f89e65998ce2864a12326aa1222f6483f0bc8cee59983020bf98a220f9859864d8a2863cc721b3618b28887ea2aa547b2799479860ccc22c84dc737189d585eca862c461731ff97ce85accee34958a73288afd0b1c6e20b147ff1ff966656398aa31b97ce344845a2e58b9a2e28d165cc989a625989e0f2835629d89e632a98a24858392400a0b245184168128af9485c2f20bf8f7a3c1985932acce20c092152fdcf86352483f31c8bf51ffc7fe599a16a62aa0fe11697320f2958e0d58c6e0e6900282c8416104900681e87064138d0633b823e4498bb233783022f69a2244892120fe89a601f829204f815e62589aa62681c62ba8fb629c862632a883e23447ff629958e599921e468904e335a16a44984ce0e2835a0bf87fe619616b59997ce116973283fa167563835603b91263378302484915d857ccee852cc7e34652130f29002401a0b21c192111ffc7fe616612b36c89d51c7c71e0e360ff628a0ab3398c7234660973808a3581dcf6e3fb606b02c8dce140572329d8af9487ccd6343521b02b89d5485c9aa2f6916e3e5915d484c4120fe81fe06486e20af52032af8cc547fc35a45751f33378d0e4689183413915d3e7d1823e751274499665477caaa2be914644b51d3340a129473ce825c851cb3918e751c4ccde1c4460f341860d46fcd9e85251ab2eca075465ccfe81a4aa73418aa5008c4aa00844bf36984bd0edc4920ed46031288601463c53a8255187126a0fd43fc54282a441b34184191c6c49a1c6450f124850d16cc49616c45ab12585a916dc49616d45af12585ad26cc99626c49b726589b526ec99626e44cb12384c9135c48e1354aff3408afd2f7cbb22f74bd72ec8bd5108cd0610844133418411107cd061074b073408b052becd022be4b033408b01134c48e13444c712384c50b7d0fe0b7509343f909142ed0fe42e502b46a90293dfd1f23df5183485a169441d216441513b4779139423d1de4234fdf4778fdd3fad2023fa517f48091fd390d21a3904f8f4868f8d44cd21a44c50b348690b145ed21e45e50cf48790cd43ad0ea472511743a91153f3d1963f34fa74658fa53fdd1d23fd4f6f4848f6d3f0d2123f04e434738e41352d1be3524cab4638ca945ed18632a4c1745f8c1545dd1823054feb45e8c153f9d17630542df3fa82dd3e3cfe60b740273e380253dfcf7e0094513376849214461130d784173418415343cc6233cccfe3434bef31d8cf22fb600f341a00d843cc868434ac30218ac11e6c79a8444503127850113fc49e13f49cf26689cd276c99a276487b129887913dc49e13d44fb12784f913cc49e13c452712885252ffcbba2ff4bf32ee8bf12fecbba2fe4a972688a95274c99a27449d726689d5280c99e28045c712985c51d1c4aa1d1474b12a87491d0c4aa1d0473b) (ReplayFast.packedGroup 6 0x2d597cd890c97210e617733aa17588fc30231583ca374623b2e28d2588dcc5231995f588ad08230986cd888c926883c222110608782186cd740ccee3488c223fe50c732d892e4318ff96c3cc520e29b0e401859a81ea20e740616734089e685953431b38c224d0620f3ca8bdd5f2cc525f28bdd5f5ccde0d697d586ec3ca6d461b73d089723d361772e58d25848cc6e03f8a2d845c9e667a5c430d79c41811c70a4325f1f88a842178dccda26aa20d77cdcfa1d49ced718c81a2038341710c9124374dd30d78dd28445737279973545ad16a1e05c1371f85de7c75c0f668870265b5ba73098d21630d8c27039ba67c285f27105c0f17385ea1799c496e9c5da1779c69630d8c27969c121789e35630d8c270385ee78f58c317585d270658bb17385ea71858b702a8dca14058ab2449df1622d96e3b998e537acc5e37a58730d58dd26d4585b33697cf29da1215cdc0fe86e572f0d7835a55a4deb3148c6e5814a3f2948a3e3104de737a8de631055fb2d58849566d72e5668c5e31b8c6657e572f3128c5631395f9566d60a3189a0d561ccda2ad91662f748831328882237554f370863614054af0d6839152ac9aa2f654a70d5977145ad16a42d450b432850a0e4525f0bf83912f8c706100434f2f894410d0c34e00c8341482c0fa5294a4b48287fe0658a4a567925e2489875497ccee11797360d5846e52a925e62b8c6a03f8cee11797364ce933e473988a28ba046873525f0f28c7e8148d1a62d8b8233881aa88898c1473c91e62a9095470c97e26291623d38f423978dba4624f2700b8149292c7fe065920a2488f251c7c3560f28c560c08cde1c78bde456916e82c902e2928411448cc4e8484f271178f2655383ca562835e11b942a33b8cde5698c523c591225648e0247395866888ee64709665473cb6e497925a33b8bb223c8f423b68efa3c091ce4568bd626a959680d8f1e4d0c92a3d351cf341835e82c914645ca11210491d2278890207f959a4738f51448c3ca31fa05234695962e081aa88895993c9c30233b8cde1178f265cb835a5cf87963b68ee63d088f25ca4f27315830233b8cde11b83ca0d594ae4d08f2661a80fe1c78eda3d088a244853430d583ca0c08cde4d091fd52bc302337949a4d0c7964d09005414ceda1e54f270d583ca31f8d1a3c98b820fe905261c53433b687068455053081a1711c5c4161c58bdd3c9dba633aa052346986a2c98b7a03f9872279a1b9065c19686d98c9065c7fe2488f25009c1aa06589b244580253c9d7ce4828f265688f5e5694f271ff8f261158302337897e2628f8e61e98d252b835a47f87964038eda3b98f4e3f78f426178c3e32d8cfa203844662e8bea07f8b661b180fa09b4f8f3d7987e52c835a2dc90513c9c7fe11d823e61683023378bb21ff897e26283921e59002401904e3b6a0b21c1a07a4688bda265a1765ce98d234183ca1048f263b983fe0fe9172057807e0318f7e87398793dfd3421ff988e234909647190da1bf8f8e3df617733c8f5e2d7a17662f549b47f949988ccb0a2ea622f20d88d188ac1562c150530e49052510622736e8ece3c36217413838d584c9a233154433338cf1482c7fe80e846e1179442584952e59d8c5633b967e885966a03f8e024828922597520b3c58a2e400850a82c920a8738f2e5988eda425621733ba052458c97e26291623d461b73d798cd826cc3e111603b59e8f5e59f5b270f79b256f9ce163868d8962acdba81b58a336e8f0d627ce46362589b081a1b62c058970818411619c02a149585b0d6835652684565cb57cf5f3959e31898c95f3cc5631295a1481d11641747ff1ff97ce32092061b34e833a28e8236257333de8f760cb89d736f89d5599cf163cb563730f8f4d528c8a258d52071ff97ce3208cee346a216119966640c94a262681aa33881f211497320f283a60eb881620298aa61698660d7a2226278b826258c663809206278a2266288bf23de8efe82689d683d8ef63c7803280e87426f99c2a1d79c89889c9aa0c291a9481c7fe5f3966662a8c8233b8d1a11994a211497320f2a2166268ce206a903220298660d7a2226278b826258e023198f16205985a0eb8b6688998a22fc8f7a2698eda28892063cb62270c2883d888cb6629d8206887c41240da21b44c8ab5885c7fe5f3966640c84525cc84665288c8233a8d1a2de989e081a05262589e62c983ca341880a62a98663198f160d7a0fe1048fea40f8c9634b8afd882cf4a3d38e7a240a20a2c162130f28415883cbd64598ab9882d1564118419881d01a82c9146875e1d6104620382c841987fc16a07961fb30d8a6987dc9fa2c461f33088c3e0f049d302989d187bc9e65c8423336f89d908bc44608b823201851d327991d187acbe233c4dcf373a155879cb6233c5dc77879dc614d9dad877e1de2f761e32f6a1df81e919e33c61d73038afd873c9120f4a11186dcca2104558f27e8ba5484c9023d347ff5f392121ff94a25638b6e2d998968499899)))) (q (q (q (ReplayFast.packedGroup 6 0x246843d065c0264d0881a55180264d09c62206880e20181960b2970e3b9830623896aa58b835a24683de1e58892332a22642542cb5c38dea3b983060b2890224b976e5df835a14290dd0b2c3063d396aa5b08f1a0d687021cf879673d8cca26298a1065d342009880606596aa81196c1065d342009970e0c183563b9879633292be4ae91cd009d342206880e201802606582ca2c0877a0d7a046575a0d66684b0324782ca06580264d0881a203880623898a232d8cca37a83ca1de8b025818ee61c488ca81595a12c0c35e0f282fe0e490061c1a07a0ff9a22232a056632477b572996e62283560bfa2490b2cf5e065c0260f2881a201a2460658cd60b295ce65c8356318951e0e4a13e65190064138eda425870681e91a233e83fa2f6921e2a899650b2c81a009840e5cb8196335a2460f29c620b2877a3188dd20e489024018eea1c1a0811dec2ca20680260658cd689183ca5828c4a2c090361de870681e95fe0ff8bde33e94a12c0c81a87395da1b7901d0b2c81a009819689183ca203898a25f82ca5828c4a6288cb633e95fe1dea1ce576a0565698b5e06e91951decc4a335903682c870681e919a0fe8bda2a88cf10b2d342009840e206847625f898a263972e0658cd689183ca203895a3188fca0e49002401904e82c870646884120ff83fa48781fe23281922c98a4a0af858218f8e6239b84a63d398a24628cb681593c1065c81a89180260f2840e4d0880625699765839a0e508941e5cba23e3378c56240891249799aa4018f4e1b787062388f1e3c689920ffa0262328195009d342718881a20388060b2a2462c088a2262898625c80265ed99766838cde23d88e263499aa1c08f8e1de88e223d8f4e3d48c3e3c68e4610e873e21e9d421739d353e3c3ce507942242d902a10181ba3d38f526808f1e3c68353391a031009cb02261898a009881a0b2a246718880631888a273c97a22388352535916a53843533e3835288894a53e3cc62335951e0e49782401904e1c191a2102921e0648b2608882c12c0c02620682ca89193422018b025ed97b25298c62547915e89297824138eda46890964878cfa2d797a52c0c02620682ca89193427188b020d68f8e26384564218c62497904e468921e49d8eba751527700993420b2881a8918b023e38456421835a318925e41391a2487895a2328a4a2d78b7239c9515421c35a6839526337915e89290063b6870644c946a66a909633e9a02328c1aa0fe8ca22d98ab53e3cb0271893420b2881a891802624b8eea26486ea63488ca73e4eeb0d68c624979cfa41388ca468899248786ea1bd8b7252c4b032019c624d082ca206a246009892e65d99723128b02232987e1ba899211594d60688e726594b0373e898e1159d465e894d5009c81a0b2956a24b80262c0898a58d84412c0c80e2069342583960a8918b0257f81a250d84561bd89912c0ccfa62841a33128cde2d881aa33c91964678ca28864027206934208881fe08d960a5838c4a8918cde50d8b7233c919e81e8bde3ba8bda1c1919a45191ae2ec927649f96023d48e7a2c08b063288c0e27989f67ff82de0fe81a200942cb206934237a88060b28f8e24b891e42197ae5de976a45ac35a54750873379a2245b8f9640b946a47f97613e3c92e2479562555955a1e0cee6688830a22d870245a42cb2069342718880e2018f8e228898a26195123b99a220c2916e42e87820b2901e3d795ca1c095d50b2cf8e201880e2069c624d0898a5449a2245b8f9647f8f8e2288806203881a71893422628986544830a3b99a2245b90ba1e1a07a467902e3e58cde37a90865109b0e73c840a2c980ee09985ea06482ca23d9499421d76e421946a650551f0bf8cd643155133d388e23c6873e55982fe3d79c0e73d50c75ee94693e3cf8e431881a4d09565431c806203881a71893423e390c6263951254788b63d797ae66883de81562672c28ba5418cb62418626302381e9547cdea3d7951d67eca762c057a333597a20e282660968cf281984095e8ccd6401904e1c191a21028262487551f0bf97ae65b84560d6951e0e490061c198a23328cfa10281aa67e55132568a4a23295660bf9d465e8845654486be54757a30bf88ca37a97ae5da8cd6628835a33e83925e8900606e8706102551389898a233e81f254481ba6f8626333581a610290221c1904e467a2660e255673d79605431cf8e4d09c62206880e26486ea43182fe73e88ca3d798c93e3c81a4d08dea7188806898956626486ea1bd8f8d559c80e7188ee6337830a263a24a30497ca55998a1899c26648762632069342718880e431898e3b98cde0c298a23d38f125f295673cd8eb275550c73d7956643198a13e3da2245b8f9647f830a73e88ca3e39879811dc42811a1cd897c5be223625b0d784120818f523a495b9895c3e21d062530d683565d053432039342262897e893ccee628624b3378795529c35a52958a33d38f1a6288f41891e2465c4830655262470bf830a58257cf) (ReplayFast.packedGroup 6 0x18899a2fc412f0e68f7e203881a04b8f5e570412f374839a3df880e04b8f5e5d7412f031881a203839204b805e00e899a24b8f4e33d8c220ce8bf10e4c80e0e68f7e3d7937d04bc80620380c60e68f7e418835a318881a3ba892e04b94c62dc969a335921e133919e468950e44c904e31d83920bc84b664881aa31d84b66488cf62fc89a62ae412f04b80c5425cefe36f8f75418cf5e63a50530298fcb05a81e93f1c4a2127859d3cbc0aa02c8bf1374cdd23bac39a3d78f7d37ae21a4674dd30e68f7e203881a570880663a80c63cb8dd20bc8dea2409b5282c919a3ba921e5a64eeb2da8b5e6458cfe6484deb20380c60e68f7e20695c220198ea3cb8dd20bc937e4e08ee9374cc624df93823f28dd263e89023d48e863a38de93cbc80e0f296990e6c0c6206880e2018ce631c906225f845e11ba0aa2c98f2e570969a5d794a653183ca0e6a0522e08fc6648992626982062fc84120bc90950e6d4c65d795c2645950e31a839a400a0b245191d242d99253f1c3ca2c9a0522e0992264981aa3388a762ab8206864912d3cbc0c6418845e25f8ce631c880e43782f22fc899a3cb92d23fe4f2f0318ce631c90de0bc8bf2266906225f90522038f2e0f483ca48b91ea5a14f2f0318ce631c90de0bc8f7a3b68bf2269899a418a0aa11b845e25f881a203880649d8f164708fc654ca25a40d903a44c917e49f95b23198e023cb527f2c9a0522e095b649f95b93f1e0aa2c98ce631c82f22fc89a611b8f7a266845e49d91c20d78a3625f92964b58b824da8fc54b5c97e4d88fc54a5e0aa2c98ce631c82f22fc899a8728ace25f93663fe522f12a84a62239355470d22e25f8fc73d391c23bd8fc5325d03e34b903a3418c9549fc1aa338a06149dd5aa52da25282a8b2631c8ce628d98da8148b82637a1ca6384a3731b8e0203f839a6c78a35437c0c6418a0aa11b845e206880e20190de56a96825d094b689490860f29002401a0b21c1841247e82066378b7a63850df82a8b2611b845e437946e58595520d68c6e42190064038706827927647e97528148b7a5d397265d580fe80152774b492d658583ce5d191eb33991cd437cce643783d20f292964a691ce5a150df82a846e25f8ce6437923248b8ff9437c35e3c590de1048206873927e8969086401870647e91ea49d527f42d969149dd0b664651eb2de98f24da936e47350df40e904e421903e34b90361c1903a3418b2654c91fa56da0522de95b256e8c66325c2062798fea3258afd432e1da40d50b73a48f51425d03606a8ce2876508731b8391418e18e03140af3dd80ae3de50532628d213dfc0c6206880e20186de24a8f7e41498e626288e223d98f661790625d689121af9de5418c8f66179696069898a4de93720dc8eea0ce809e1af9bf1414c92a1b78992031880e33d892a4de93723fecf4e4708f1a3f1cf1e8094ed33b4873d02bc0ae0ce4f8f32d88953dfc80e03193724de892a530812e5d688066398f7e400a0b233da1ce47398f504bc45604b4f7f203881a56f8806639835a64c8c6e0e482f2203892a4de93720318eeb33d8f4e3088f523de8e863bf918937accf647a909504bc12e0844cff31d84b5328ccf63314c1771383f27ca4b033588e1d249ccf686d8c223de412f1bd8926088a22210f812e3098cb629bc09e0298bf1084c37208443db34b8c150ddcdaa16742130848372110843e0dd8a6d04bc37288882220dd843e0ad83da04b8061085c2160878061282c0a255340c70099342206880e03195c23d795bd031c0264d0880e28280c65a54aef0f7843d26bcffa3d48e4636f9189031ccfe2038a0a4d0802664a8302337880663999323c5881a37a8aee64791fe40090061c19132031975a2c08ca253040c7337830281e8bda26b870682c835a2ec93764de93722568d060f2a23e873917210483fe0fe890263d80c605788a206e91ce3df8cb68154b031158b0133fc80e2829342009992a0c08cde20198e60d690512bbc80e2829342009992a0c08cde20198e60d690524de937233ea1b63c78f1a80d4a0b0099c6220388063188f5e63a992e0d68cce5a683024579006413a07a4688bda51089a62c98eba2d78b722d18b6a64894c6649991633e86f68168a8673c827a2ba47970d68f163338bb23188cfe0c091fe0f29002401904e82c91721c1a07a46884120fe8bda5108aee031815e01f824a2828aa2082870b26c91063f141970659df21d78756769419773d9dee1da9da1009c1963d780265c481960099c62206880e201a2465ab954a0d687965b18fca58c8eea5ab96c63f296321c0870a5198b0324b963688843730f5837210e470b5ab96c63f296320d68b0273d97021ce8cfa0f5837289087093baccce31284560e4946641391a22dc8cf11e5c81a55288065ab835a3338c4a1e583923b6904e42591a233e8cf22d797012c0ccce3129061246c7025e04197009934206597151ded20626c470b1cf8ece3d0450b244835e71083d2432870a10842cb)) (q (ReplayFast.packedGroup 6 0x5a381ae71353273cd9f3d4a5c6fe4a68026248929663a93a64ea919245a8cf633b8cfa65c9976659830a06892d653552971bf929a00989224a587024ef93c25b1919233d8cee33e99a6496999a0c281a253892d71b992d326484620318825464c0263d38c223d498a226191914a6c0263d38c223d4888e47184a639598a247380ae266864e2fc83ae40752971bf80264e0937e4a591c647352975a685ca0098f5224898fa22e929619386e653181a626b9c4a2139c9126bc0263d38c2e30881f233e89ae628529763e88ba264929604b88254a5d8fa0f3844e118846a24694c6496a1ce0698cd62f8cbe240d527f3d796c147ad68606994b93cbce4637084ce14040af3088cf626180ad009c98a0094dfb33593aa4e98c4a0c283fe1c1919e33c8b5e0d49965261ccf6425492740187060fd40af02b80563cb43738198401009c8f23d38c2224886ce37e892647a8986249837237e8f4e30886ce248802612c88e33d79805009c9223d48f4e23c88e230886ce0098dfa24988a23918f3a3cf8c2242e92924628dbe3dd927e1e1cf5e5aa878670352933d793a142ecf5e4e74787688830a45b90ba1e1527f3d7988949dc18a395887a331498724888f23d38c221b38dfa2498f5220680c63d7939e4e8927d249d27604b92760dc8dfa3d38c221b388f23d48e863d789265fb8e061ac89854a3c9127e249872618daa77a527700987020dc8f4e30886ce23888f623c892249d928e606898620984b243786b2767528f49d80261c08f4e3d488e230886ce4ee93b623c881a031927f39180af33d918a3bf80ad49dcf5e37e437337e8f4e30886ce23888f60dc91d11f6c54278a437337e88f62488f4e30886ce3d488f2009837226187023c48c3e04b88264378bea49d972a244a1ce0d79de676a903a14b87d949dc702110868a49fa2221b1949537ec02623888f623c892237e989261f87026184dfb2488f523d38c3e23c88e20098dfa4a49276110868a199a2224a394e14a4d276110868a1c0866688894c64a3c6be49fdde61f19db949dd946110867e199a22253586be779884e7724dfb24888f223880263d38c221b3925a23d891a49d8df945ad69a5b187025ab4dfb24688a2209916a04b835e1c096c65768cd60f282fe3188df945ad5ce63a96ae65194a645a5277261881a437928e49d98fa49f981d4a3d8ea602927f1ac84b276752771c089125fc86b2779491b5d7891a5dc525b64c99aa1c09975009cf4e23888f630b8f52009818a395887a48ccf3e33151eb3d798e5479cf5e63d516b318951d437cc3e30884f202580aa0f0506314b8be93cbcc2213384c2462804a0e44ed34d1932a496932e4a38c5e45a49af05d8a6e07944b73d799410dccf5e61e402724888f223880263b49dcd02bcc2202b40273cf8f3a3d48e4623c8f4e308802620680c602bc0ae3dd8dbe13040272618f3e24888f22388ed223d8f4e3c78f1a30b8f523dc8372014805605d8352009437323c88f63dc892220989862388ed23d384b60dc802700988534189c161739c65009c8f63d48e4639d8daa23c8f722618f4e30886ce24888e23b48bea3cb80266188f5e61740273ce8f3e3d38c2223d8f523918e7636f8f7626186ce24888f22388ed2228802626b90de21491d33d7988d214c852244987659791c331491e5437cf5e5ce4f2f7d79e721529fb926bd89261f98aa5cf450b2c38cc512dc8f223d8f722618f3e3ce8f5239189222388ed23d38f1e3c68c2e30f8c2239a8e2213384c218b84b60fa8cc623589a23dd83520d284a23cb869241881fe4c8932e4b3934e142932912dcf523d38c3e30b8f1e23d88e23918e6a13384c218b8c221b3892223c8ed23c6844288889ae0d48f7e12da0123d78925418c5de1759e553dfd3463d7934d26bc9863cf8f3a23d88f2308899a3dd834a3cb8f7e12d89ad3dfd3264a681a648c4f2f7059c667239c8a6f785ce3ca8776618462f23381e688883e9130c05a01791890dccc3e30880e607c81f604a83c1009c99223c88f60318f723d48e464078f4e30f84c217184420dc862e0098eeb7119f0617a9e39249d37a4dc918918bc3722648f3a23d88f226b862e00d933a4d389264a349af00e933e4d49292249c34a3b9830a759462f031899223d8bea3d38c3e1108c221b38f523918f1230d89ae4628daa888a266296862e59e98d26328ee6337830a201ce065f2462f18b8f5e633830a59f462f3d798ce62f98b252c8c4a382810257e44b726185a23cf8f3a23d88f2308802612d89263dd8ae2039402726188f623c802618b85de1758f72795462f009898623c8806719862e7958f3a7da87767508dd30278349201c8f2248882623d85ce30f8c223918dd23708e6a70580e620181f1374cc3e30884f670584ce0d2a1fe201c2760f044cf00d803a46244b71339c4671985ce12d9c15133c4ce17785d612d9e55133df0617a9e3a12dcdc23cb8501102cce206e84050fdc3f632484090e6ca5a1668a5d0e4c33a) (ReplayFast.packedGroup 6 0x149804a80945ab351884223490da43590aa83b801b1c6801a16a400b3518d3221088d2436a0ce42a84d6002871945ac8362348d9a02290df436a0ce1354787435a0ee16b450b12c86fe0098f4e3c78f1a1e1a02612c850a1eb84b214284da2488f4e3c7804a14984ee33e8cf613aa15600986fe4718cee1d38622182863686887aa43791e645a925a21388367c29ebe1f1853e4bd525b364925a7b99f6e75a9fc614f8bd24c3525b3b288427139f4274f83f201d82da2f4a16145ad16a7d288427f4516b21388367cf50df4f08f5e4ee450b33d84b21bf80263d48f4e3918f3639b84ce130850937ec0564624ae7312a1dd1e1ccf63cd849e0168036142c7be204833d12cc6fe00989221428cee47184b21e1937e3d793711e1cae61c093be3d793b512cc50a33d80c61e180261bf850a4718f4e3c789228688dfa47990de1c084b222d916a381963d12cd25a37e80261e18f4e3c7a1a247990de1c0850a12c8f1a248927e3ca8f367f4525b37e80261e18f4e3c7a1a247990de1c084b23c689222138836496927f4eaa02661f525b009850a3ca9325479d1e621388367cd51e77f388427d150df3d38f1e12c8f1a43798624e0a025437c50a33b937537ec0261bf850a4718cee437933e37e50df00986fe14291c633e8cee33d84b2248925a45a98fa62493421bc92d137ecf4e3c780261bf850a4718cee33d8cca12c8f1a3c48dfa43797ca49f830a47950df3b998564d6a02537ecf5e668478700986fe14291c633e8cee33d8f4e3c78f1a3d489224db89924b480c6209844e0eba1a24a38dfa50d87861c08672437875676087c674c47871bf91c633e8cee33d92924c8929612b87561d9878550dcdfa4cf8e061c098025ff963e51f81a26014dfb496891a45a83ca4d0870222d8dfa65c534366694e206899a54a3d28e4d091e64dd94c6648925a246992e2d9a1ce0d3cc4a0d3537738194354a3e1a24dd94c624698ea63e928e5fc53774dd94373d797ed4ddcf5e63d94c25d698e64a3c6c64a3536f1938f514d0d8ea38197d94c8d2961d5875e7a35297760883675d5293532969e64f993a0689941479d1e663e50bb06a8271142c0263d38c223d498a2391850a12991922668bf219389af0098f4e26483ae02b450b1bf80262238f4e3d48e4630898a226184c230b8c3e142919202b80562688cc60fa844e2648666110450b1428f4e3d480263918c22628898613384b2014849e26b932239c90b926bc6fe009888e12c892226b8e7200998a23d38c223d48e4626184ce24884b21bf888e26b849e014850a42ec1ea1b5863d2b9d0ba4e949af4ca87024cb450b1bf80262238f4e3d48e4630898a226184c212c8c2e20186f239c8992118845602b84a201483ea1428691201c6e63d4802639198a23d38922264846211b80ae4d38ed24c844b31bf80263d38c2e3088f52172929a20198a22618e463cb84ce130936e12c86e6180c5ca26498c211581760fa8ae512ccf4e3d4802612c85ca20186fe4a68c223cb89ae18093424db9f2a6309296248929246484a27af87c650d90b94a4cf4e3d4802612c85ca20186fe4a68c223cb89ae18093424db98c24a589224dd929250dc98e1b353777ca87c61969ebd4dbcf5239184a61718056464460320d884218085e617c9c6e1939c4d180dc1e79085ee1939e5d12cc8061bf929a4db937646484b223292a112cc6fe172929a201936e248937646493863d48f4e0098f2e26b84a663080463c7860212c86de4be539f2de8d194ddc6fe172929a201936e0098f523d38f2e39189ae3c7892201280564e285c6630937618084b21b792fd180de8218087c678b537720186fe4a6936e23292a54dbc02648b935a464536311a86cd4cece464b5c5ca39d48071bf85ca4a680262488cf633e933a20192d626b936e26480c620983ae4d99c6a6f893621d787667069ca637284f54d9d36606e81a6537536f201933a33b8cf64a586fe4a680263d38f1e24880c63d4a1a2196936d068c30a06852d733d802624892d54dbd0de4cfce063d79819437def27f387c612d48074ce8cee33d8cca4a586fe4a680263d38f1224890de4b486f647988ca1d687565af880659051eb0c081a1437c9223d480261bf85ca4a6929633d8cee4ce89ae33e91ea4cf8f4e031864e172882626390de4dadbee1769be94cfc99203188260eb933d47ad1ea232936751381ae5ad533f4cf9362232927d4d8d4ba1ab97dd4cfdbda1d591e54ceccfa33d86fe172929a0098f4e248933a26492d203188260ee89ae4cf88b220d88ba511968e58e81ae1ab9c6d4cfccfa33b85ca30d8c223d4933e1298e56171802e0158e9213c918a2e98daa29a94fe4d5de8a72685ea7dd533f1728f2e630533b33e8cee17280263d48f4e248864e1b989ae4ce8e92199865a2e9933e4d09f2a1f19ebd4d0c5ca2139c921778f2e7a0533f4d0884e7249cda4cf9fc94d0dc4a7339f324cfd33e09294494cfc1ba06994d14cec8b220d88ba2109446))) (q (q (ReplayFast.packedGroup 6 0x2fa92d22e98a6a53f9e76003854e7ef40070098f4e3c78f52248800639184ca1f185b6002867214984b600a803e39a865a07d98c1002cf4e0018f5239187c616d802612c8ec61bf800a20487be002891612c80263d486fe19388121298f4e3c787c686884ca0068ec647187b24738f423b68d3235197d6292930d351ca4a4a24d334958a4b1ac8e067b4491712c80261bf88121298ec6245889247183de1ec91ce3d0972e4a0941a4b18eda6ed491712c80263d486fe0018e462048f4e1f185b63b187bf17188d200b804e3c0833e1ef400b3d48f4e3c787c6868800639185b600284ca00684b21bf80263c68c36308888e3a48a4a2458e064ef93c246283523828f0236f8d3266549173d38f5239187c6002802612c8ec63c78f1a24892fe4be918a0d48f023d08cee204891534ccf422998a5a33b8ba60a686e66304a4b7bc9e321769ec9245d8125fd9816590981a55c88e32d7835a47c47c720384b1002cf52391801a00184b20098f4e3c7892220c87c614288d2002880e14947c720c8f52391801a00984b23b180061d386fe3d38f1e2488f0237087be04b88121f1852600285c600b804e0cf47c700a80420cf44cb3d4801a00984b23b18006220864e132865a00244cb1bf80263d4800639184b23b18882193888e3d38f1e3c68d326248e763c08f4233b91d1002c00a7b088367af44b73c785263a18509006c4b23d38f1e35184b22038f4e0018f5239185b600687c61bf80263088922132864e263888e1b388e247984b5238c7c6292884e20d9e3e14d88e260244cb00687c624884ca1ec8916292ca4a5fd49173d38f52001801a39185b600988362458c1714d853e79647b312c88120098ec61bf8922224888e47183de12987b1292ce066514917009899200687c60018f4e3c78f1a3d489224bc92f660283524588cee23844cb00984b20018ec622088123d38f5239185b600687c61bf89221329e667de85f21769c7a7c68d66129889247183de1eccf4247392da3b6939a49891e24a744cb00984b20018ec622089923d38f5239185b600687c61d386fe25684ca7a3883617b85d22459c2a79290e635990aa47191863d087b274844cb009892214b85e617385ea4bc92f67cd9c9e3fe91c6359401b00184b21d380263d38f1e3d484ca391801a292812e16da1a27f39f8a1799e9d292c4ca0068f52391800612c80263d38f1e1938a4a1338c1512dc4b66514a4b36a8dc2292401b3d4802612c8ec6001874e25688821938dfa36a8dc236f801a7d14dfb3d38f5239186fe009888e00184b23c78f1a39d8d324798d47203a1a134cd32e4cc8351305c80e86884fa292df467a785da7f348d31298e5637e85c5220c95a264881229247cb527966206a9885132c7ca3d480061328e463d386de16d8bea14d898e76a47cb0098f5200184ca391864e3d387ca1b786e616d9e8279085e27078eae7a68ada07c47cb13280262639dd61769dfd1e1cdfe012803a266931e0518a663809305142c0460129189132cf4e00184b21d3802604b88123d48e4616d8f1e3c68922132850916dcdc213384f9142c02626485b62fa87864588f365958f2a14247873ac9e5e7db8eae17c9f862b69c6d132c4ca150853e16d9b7216bc09616acdc213e44cb39186fe2fa84ca3d08cfa4718e76370850a3ac9f6e3ca88ba607450b7e39fd21799ea1132ce463b68f023c18e761328352494930a5f592f1132d30e4bd92561f29bb5001c4b21d380263d38f1e3c68f123d4892225685ca1428f423918e6e39c8eda3c184ce85587ae203a1a200184a6181861680988121ec84ca16a87c61f285ae16d930e4959bb64a245b714d853e79745af7e29d827a79fce7fb9caa14b8da60fc888116ad2f64e693aa4e592623818cda5f283024a744cb2488f4e3c68f1e009850a12c880e34ca1a23d087ae39b8e723c18f5239184ce85585ca1d3895a1329efa7bf9ef278c808a36990de88b44cb009850a3d084b200186061ec8f4e3c78f1a18589222038d321eb85ca1d3895a1328eb278a44cb132905618985aa237a22e70f83f274b45ab3ac9ecd132cd9a13584ca020807a1529bd9001c9223d38f1a3c7802614284b22038d328688f421eb8e6e39c8f063d48e46133a156172874e256800616a9eca7b09ebe789916a7b145ab1bf888e3d085ca1d385aa16b9e427ca8d9a14d88821ec9d3e305862a3ac9f0d16bc7c6496883678f85364bc92f680945ab1bf888e7d191e649f400700989223d38f1a3c7850a12c880e8688f421eb8e6e39c8f063d48e46133a1561d3895a001401b0069e9d002c8422139ee5001c6fe2238d3217285aa00291e6496801a1f19efe0019ef1006dfce7fb80073698005002cd9a001800a412a0ee0b5801a2139ee614d81ca73686663ac9f6d006c5ae3518019002cd9a13584ca02285367ba400721088d200290da435a0ce83b84d600185b516acd32172928e21088d216a87854a3de8278b884e49fc7c6496d3864e2a02534cc4a2) (ReplayFast.packedGroup 6 0x248812e1228022223862d0d4c3521e19df5122c1e611583ea008888d04bc026006800a3d38f4235d8d5a0018f1e248812e00887bd11dd3aa4a0941a4b1972e6ed412f006800a2688f4e30b8cc60098f4235d8d5a3c78922008801a002935201780560098f4e308888e0108f5e4d240431b3845e0fa401b00180263d38c2212a8d5e00d849e1298d7a010801a11d812e1ef81ee39d8f7e2b38d1907bccf633ea15504bc0360148ae207b401b129849e00d8052009812e292812e1728f4e3c786ea868801904bc4a6009849e12886f2264863e09e8691010c4a612784a235780060098f4e3c78c36308812e11d86f218f899211b82920a88a5e387859e01087da4c68f5e4c44477129802612a888e11d848a2038f7e33b8805122d34e00180263d38f1e8688bea381804111dc4a600984aa2238d7a127805a00d805235780063d38c2e30f87be11d8e76180829e18b447700d805233e81f504bcf4e3c784768688476129802612a8d7a127848a35780063d38f1e14a8caa1b987be04b9e727ed808a36984be416911239d8a9a26c883b2818e1d04bc02612984aa223932e248932a4d389124b386de264845e1138ed204b4477129802612a888e127800611d8caa2459e7a7eb9fba7c985da20e932d32ac4a6127803601480261ba8a4b18f8e7207a491735e8d5e39d84a612784aa00180261b987be4d38e024cda0523d793451b9c03601481e511dc4a6127803601484aa001802600685ca07987bd006c02600180423ac802600184a612a888e12786e611d9e5679b801a1b5932d1b9c4a600984aa22380064be8bea24586e61b59f59245d31a12a80063d38c227d78f5e26386ce4c446e712984aa20e86d67c1447701084a600d84a212a804614d84ca7ae9eda7b5814620e88120ec86e648b404312984aa223849e1289e7a7b89fae7ee9f26176883a4cb92fa14b86d67d9400b00180263d38f1e3c68f52248800a010899234c80c6435a1a281b8e6a3a48ffa32d8cee36f84761e58b9e2458f024b4882653f83ba7e79f027f79eae7ef918e179873e8158be9245c02681b8e6a3d480422648ffa33b8e923d38f1a3c78d32031a1a236f87962e78476435800a248a02624594fe07c9f9e7c09eae3519061245c0c626492d211884562208dfa351829205c81f602789167b49e667e59fa67539b7e7e78bd214c8a1660e49175668a4a1799b4278c9eaa7489eb614e8915292d59a7bc9fda7fa9d7646389172f4891632a479730d8c221e5447700980422648ffa33b8f523a4a06e39a8f4e3c78d32031a1a230d8c2211d87972998a5a0ab8ba511dc02601089923fe8cee81b8d8e34c80c624890de11d84621158e323808a4a1e58e0660e47973818795292ce0659247975fe983e1e5957911dc02681b8e6a3d480422648ffa33b8e922e78cb63d38f1a3c78d32031a1a2435800a30f94fe2928476111a02619f87c607c87b1292c0c620483ae0ee87da4398916292830a3ac9d49439ce025f950df00980422648ffa33ba06e39a8f4e3d48d3203190d6002892243792d220983ba1f697f252496566119852068984d437c02681b8e6a3d480422648ffa33b8e922e78cb63d38d3203190d60028f1e3c68c3e248881280987c6437845611181f219f98c1437d59a11d8caa1f68292439916214d90de7b351633ab9e61439c54a14f9c0a17b9e2d1f6c7da152853e1549b2d1f6c7da15385366d147db1f69b31437c5f214d9c35436de6a17c9c7d32ad656611980a6139842560972e32a50d73c78f1a391a02616d4e5737287ae3c34dfb37e9f367a385ce7de4dfb37e85d21799e4937ede661769f19351cd467a39c9e17a9f79351cd4671e85e670a4d4717c85ee7994d330098cf63b19191010cf4e3c78f1a8098041292d6563d79651245cf5e61246e71da9d29010e06e39a86e601047c72fa8e0682944cb132854e14d9b49132dee214c9b8d0d4dda276f853677d4043002a06e0d48f4e308802636a800630d8f5201087c63c08f4233b84c91f1cf4e3088986009a24e36a800630d8f52132cdc236f8e921b78ba62fa8a5a53f9ede7ef853679d40434db800a81b83520098f4e3c6892201091923e3873d010cf4e30889860098daa3c68c363d489223c08f4233b8f8e370874a031804200c8bea26388123a481462e98a6a53f9dc50d4e06e3d38f1e3c68f52172835213286e607c47bf1ef87c67c885f271147c717685de72047bf78e9e6e1789c15132c6e613247b31ec84b21ef87c617c8eae7cd47c73ab9c591efceae79247b312d87b217885da3ab9c291ecc7b23ab9e8d1ecc5de3ab9c9d12dc4b67a285de72644cb3d380263088dc236e8f4236a8dbe4db8cee30d8f523a48ba629694fe26384b278184b717885da70944b37cc9c5617c9e45006de7220e9e39002cf523918f4e3c78f1a462a0263d4865a3d38c22261802636a80063c78f1a30d8f5224889920318672149802a00f80420348e923fe8cee33e8f8e07d874a37080c66308882)) (q (ReplayFast.packedGroup 4 0x2805e33e8cee32d80063d38f1e3c68922031a1a201080ae815874902bc0ae3d792bd02bc05e00e833e3d7927250493160c08e0675840434ea9282506940a4b188e2508402304b801a0028f4e2668d76356802630880226288bf226b86d639d4023204812e0098f42006800a2688f4e30b8cc6266803a35d805e0158d5a01280063c78f1a30d8c223d48922008874a01080ae6288e761eb880e149a1a20fa84561bc898e0d4445726484560518a662eb8e920e4d4fe7d88eb27ef40af006800a3d38d760098ec602b4023006800a00e805e015804a0098f4e30880223b18391008c026628801a00289a23d38c2e33183de04b8f423b68d7635680063c7892239d87ae203a1a211d804a1498eda35d8d5a008888e1818992132846e3d78489132c03a012814618087da1329e79180d22a4c392ca4a2871e495412f0098f423b6801a00289a23d38c2e331803a356804a3c78c363088f522488e7204b88d2222864e19c929a0f7901e3b188121eb880e220a1a211d8f5e1228d1a11b8ada0518d461f68785122d3a249c92be5f5941104bce72009801a0028f4200e8d5a04b87ae140412f39c8026006800a2688f4e30b8cc63d0803a35d805e0158d5a3c78c3e) (ReplayFast.packedGroup 2 0x273139e35008c2e205e8061006cc7a04a832e0f0400b3938dc21828e75001c02233d80c60088cfa006800a3568d7639d8f4e32d804233b899a01780060098f1e3c68f52248a1a23a486d681589921d284621e58ba60e440430088cfa006800a35d8d5a39d802233d801a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,99006),(2,53565093),(3,27952979976),(6,7505286945907333),(7,26757124263),(8,3500503850672786564),(9,4087239075467788),(49,55673513),(50,16797808044692),(53,8670227179314823),(55,5840788570236004868),(56,97463),(57,14041897835146),(71,3500503712831706249),(84,13766483845257),(85,171807),(86,15903245291158),(93,29583022731),(97,15146523645579),(98,27295045803),(101,6626916073285685),(104,3418735596812817),(114,938299795181423119),(123,30659676804),(124,27425579149),(126,60143804),(132,3501489495608205956),(133,6836920374337156),(139,1792762621682012202116),(140,28506688132),(177,7329984498965640),(178,6803455871890574),(180,5316783586016496644),(181,199475),(183,7803123112586258451),(201,3843905110712587398),(208,28501422229),(211,38545959504),(220,12426413599896588),(221,8069338562644104),(226,37587527688),(230,7614145052117161),(231,11839114384521),(237,10492233063878159),(246,6038981728046451734),(249,31468132524),(253,19524392069132),(258,5118802502559740948),(260,19657937923086),(261,19662099985430),(262,19662099985422),(263,19662099983374),(264,10066995192540174),(300,1921854083217636743722),(301,3753620840730614315),(303,10278584209918498),(304,33213237395),(305,10277415978813956),(307,33213237381),(308,10280715587439108),(309,10280715588487684),(316,12392635386500),(317,15692245061797),(318,15691170269828),(319,15692244011652),(320,15692245060228),(321,15487432736409),(322,33213237383),(323,20217226874374),(324,10351428197436934),(325,150287),(329,15829951401606),(362,23129574020),(363,23129574025),(364,20492642702858),(365,17005162877093),(366,147229),(369,16105367230090),(387,1659510221278818836),(388,1659615777616837140),(393,204605),(410,164639),(435,59093152),(441,23128252557),(449,213789),(450,9541847003204100),(451,119527),(452,2092772301066222106),(453,548644650502274721262612),(454,10774259677816338),(457,14458520152717),(460,122073),(461,62771880),(462,12806297577106),(463,16655125670067),(464,16654588274322),(465,16655125145234),(466,16655125669522),(478,10315903189158404),(480,4263158111562269),(486,16860746438821),(492,4186671745716000813),(497,13767024890412),(498,3681493428235425805),(502,6203878968185385),(505,215893),(506,170825),(508,11583642247670340),(511,25814925356),(526,31333140553),(527,960818955081270725652),(529,6489412817049899047),(530,960818955081270700040),(532,3212766672973224491),(542,16105769883291),(543,61170343),(563,28239541389),(565,28239563418),(566,4205497314038876296),(582,3357094069227513374),(584,98999),(585,19318233638924),(605,19662509981209),(609,60141781),(620,11406618723912196),(621,11406619797654020),(622,11406619798702596),(627,15696548434117),(628,14595962014349),(629,27432946308),(630,15696547383940),(631,95927),(640,15833181032070),(642,47270541),(651,19253279076872),(653,2182561995069598737),(654,25146769567),(655,8671395412546198),(664,15970888681608),(667,15147331820165),(676,31326296232),(677,16108059989642),(679,28641159828),(681,4087236653235737),(688,22280833894933),(689,19731230259248),(697,4088065321902100),(699,13081841319566),(702,11759150178276422),(703,11757088458443790),(704,31602362568),(705,11759150178274318),(707,2208356487244576005770),(755,11016496292491),(757,11970670340647492),(758,11969020535539732),(759,11970670340647444),(760,10104245042033676),(761,6697975105284762),(762,23129511976),(763,32805067465),(764,15147331848340),(765,276136600307031751799606276),(766,16796599290004),(767,16797136160916),(773,3392910653373043239),(805,1356409126571194286091281),(808,28643529882),(828,24202299093072),(831,28642218644),(835,24202299088921),(843,217935),(845,16662251275426),(846,31333126312),(849,4185967232828887085),(850,7281835314229838882),(857,48846477),(860,64078524),(881,16863704746628),(883,14595961211524),(884,14592727393421),(885,146201),(889,16042699105430),(890,12426416296858636),(893,9893138809500692),(894,4185967233640484909),(907,61182120),(909,9998211568384537),(911,28643498635),(912,14680281729242154),(917,32946890917),(928,8531072656442530),(935,32139221164),(945,55933109),(949,33081648818),(954,1644936749329871821354),(969,7047339142091398),(971,17005836064933),(987,7009925527627107332),(988,24204365989),(989,16797136956100),(990,16797136956052),(992,14252096437905),(993,7298155903778819076),(994,207637),(995,15212555105962),(996,7335878509758284834),(997,221977),(999,4776140112451341316),(1001,207625),(1006,33080047263),(1008,199439),(1009,15966585308808),(1010,14038138165892),(1011,207631),(1015,217873),(1016,221969),(1017,7498148007314492438),(1018,7588219999861902358),(1020,63805612),(1021,204565),(1026,9892103855810577),(1028,5066204208534424598),(1029,29767351151624),(1034,219933),(1035,221981),(1036,13217269045277),(1040,215881),(1041,221983),(1043,215833),(1044,14045251968653),(1050,215863),(1051,10106032023692310),(1054,15490927116433),(1055,27836912273),(1056,13287999749782),(1057,19257700396052),(1058,16035842445477),(1059,217901),(1060,221997),(1061,30793642197),(1062,2032931708715415178372),(1063,16042292236455),(1064,55929497),(1065,25140739734),(1066,203571),(1067,5660817893913029149),(1068,213813),(1069,106174),(1070,4902736442195976712),(1071,211767),(1072,577218187818277337052182),(1073,850137573983458176020),(1074,10104240880494604),(1075,211771),(1076,213819),(1078,2253679091003568709677),(1080,5119331988141257753),(1082,208745),(1087,20217629262857),(1089,201541),(1090,15696546568836),(1092,207685),(1093,208709),(1096,1660320842412233236),(1097,16386702279842),(1100,213837),(1102,217933),(1103,219981),(1105,211791),(1108,10919471987846678),(1111,19252869607958),(1113,174925),(1116,7444104811786046486),(1117,7786378383466204182),(1118,7444245549811274778),(1119,215929),(1120,28942315827734),(1122,17005177570466),(1123,8174062585270823),(1125,1750498381620848652),(1130,1588262417285523468),(1132,30256742553),(1133,9857681303284753),(1134,6128983214411520585),(1135,2111701426682226692),(1136,4263158245243418),(1138,32137910444),(1142,25140739737),(1143,1016231068905857649732),(1144,7982875949593),(1146,3418735590519313),(1147,191253),(1148,3418735993172502),(1149,171793),(1150,9997656972077073),(1151,19252876425753),(1152,15146525498010),(1153,166693),(1154,3608941315416666633),(1156,126015),(1157,62484127),(1158,15695473642133),(1159,24202295917081),(1164,28238772890),(1175,9857678619980310),(1181,4313196262131849387),(1205,31466821677),(1230,32137910317),(1237,1921854294323869284397),(1240,30255710873),(1241,7190413071374861),(1242,3068228997557279244),(1243,49898155),(1255,15491466895053),(1296,24202298042960),(1306,9998691797842457),(1310,5912986078204957192),(1321,12528182637079),(1322,6128138514198729236),(1323,19253279076884),(1343,14183645126737),(1344,13081841052814),(1371,25146769038),(1377,1071499419523528271884),(1379,7895689151745680),(1412,29583050394),(1433,13237654558650423),(1478,19593791305776),(1480,11759150178277958),(1483,10878109904407),(1484,4403268670222078105),(1485,813100675710062962705),(1519,7894515138244751),(1520,30256742041),(1521,38258616328),(1522,2183901960995908116),(1523,1660426739395105300),(1524,164633),(1525,7982882241049),(1558,1588263248643527188),(1561,15829951401605),(1564,3100489518952980),(1568,15147331783189),(1573,10068163423644689),(1574,3085762254072306215953),(1575,8531072930383010),(1577,11757088457373198),(1581,16860476164757),(1582,4401504215877573157),(1584,6626779440683053),(1658,5174290599591316502),(1662,11759150178277902),(1671,4902701257823887886),(1672,23380884744733),(1673,59063961),(1724,6907425749764101),(1730,30256763552),(1735,168729),(1737,13081847360159),(1743,144145),(1748,19662099985433),(1762,146193),(1769,30256742551),(1770,9857677008317457),(1772,19253272785428),(1773,7982875423254),(1774,15416273437228),(1785,4367733621030212258),(1796,2253679302109797833253),(1800,10280714513697284),(1856,30249664671),(1991,520199608483262426000398),(2048,5119331988147550746),(2049,5912387943879447048),(2050,1021805332695650875811985),(2051,19662508932634),(2053,8706509853774489),(2054,5588619562386745878),(2055,5588619768545176086),(2056,3027142627610009571910),(2057,16661034392226),(2058,19662508932637),(2059,7894104281219645),(2061,16661037286562),(2062,30109882396),(2063,1792762621681473227908),(2064,21998972991529),(2065,8322989976095),(2066,56895),(2067,30255718605),(2068,59087561),(2069,25550477978),(2071,30255718603),(2074,26488166565),(2075,30652595362),(2076,174877),(2077,4992312894565125124),(2078,213845),(2079,16455553885338),(2080,10005362009977876),(2081,59079840),(2082,8671395410446998),(2083,22860613667),(2084,15489719176334),(2085,5912986078203381768),(2086,16999253881998),(2087,217929),(2088,15146515510411),(2090,59091664),(2091,31333126341),(2092,211743),(2093,147217),(2094,10351220562611727),(2095,30254932128),(2096,24474890305),(2097,30652593826),(2098,4263642637021718),(2100,26486067365),(2102,166669),(2103,207629),(2104,126139),(2105,5119331438385443857),(2106,30655207595),(2107,199467),(2108,28506688165),(2109,27432946341),(2110,32928518309),(2111,7568867561991580686),(2112,93855),(2113,153383),(2114,11687544483518988),(2115,13833995626641),(2116,19662106279450),(2117,2649236786990756434454),(2118,31598945434),(2119,2995146319999496),(2120,9859949053882897),(2121,30252831392),(2122,16039071025796),(2123,24204364420),(2124,183),(2125,26488164517),(2126,24204103845),(2128,199463),(2129,204661),(2130,30256767177),(2131,24204364437),(2132,15489719176337),(2133,15696548432516),(2134,64087730),(2135,59089097),(2136,553570147306865314505732),(2137,558200063828146558086152),(2138,59089056),(2139,10383794400940048),(2140,19589218446350),(2141,30252810385),(2142,16383207119558),(2143,6838640511356036),(2144,16383070516878),(2145,32936921749),(2146,491976252532953694112836),(2147,59091616),(2149,24262142864398),(2150,5984022775290934796),(2151,491939214894153164399112),(2152,61197480),(2153,5064866169173584910),(2154,64583327),(2155,7047339143139972),(2156,4829585862192536068),(2158,19662099986969),(2159,126111),(2160,170781),(2161,10033878994818060),(2163,38401764895),(2164,15695473642125),(2165,3085761198471752987662),(2168,1750639676395390996),(2169,12391577135651345),(2170,19735533105232),(2171,11759150178277961),(2172,16995225774216),(2173,16383207118025),(2174,8706511870202504),(2176,28389473530894),(2177,5136923763748385806),(2178,4434362221341717518),(2179,13078217174161),(2180,19662099986966),(2181,14818671324571656),(2182,14678216110543884),(2183,435196975901418305625100),(2186,15487835390111),(2188,8424486196027535),(2189,7472851211039256),(2190,15491464511633),(2191,2994939625224729),(2197,8527493062551195),(2199,13081982624941),(2200,14038137640073),(2201,8424486197076111)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32046,get4 s32046 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32046 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56651d347d9a1d30ec226474845a32c8cb62c58c3a10d572b29d8b360818ce206a83ca887572728689b15c3c23e56f8b6e66e56ab0c098715a4c30218356830f4890a10653473c88e924d148e3451a0b256c412704988e1474c45a47451cf31391cd010ccde010567b2cf9859599ccf65cc4c972d08c9558fcf6a53e56373da99d9585c68a16756132508f59581d2ca18f548b52280fe60e55fb6f4825a735422b3a48229426cb6a4265447451a0b2081841f107841a30398a51fdcf2225387f6511437f2e1837d575cdc21368e75572cbbe58455c31ad826956fcb6a2dc94e52dfcbc23c3422b08a8b7e56eca862c6510f3fd910d56dcada2b28b1156cc2066268c0e2c14b773a48a862dda1f556accd287955a329d959b081a1d5563c8ba662509b2d199b10dacc320da9099560c8ba1ff4bdf0c08bdd55fd986244995555ec036016833955ce132652556705d81f5558c8ba526555b2da8b5e66b555702a8349554c70e4cb554f23ba25d2a9cee62a947f712a84a21fd55473c180c924cc72224c5533250a085547c3ca0bf9871148c53a18042c704f82c50dfc9fa2c74123048837e148551312a84a6223550f36fa155537c8c65264a272798b2a289538729d9385534c9423d454cb0e59b1e80154c3027833d52ecdd66ec54b739e9449033c0ce01854ab01b84d108cc2322ba4c8b3228401274cad227454a3024833d527cb9682f549b33881ba10054971bf88614cfd33e1064f8f2398f8d51bc94251b547f069840124cc93251bc8e68974a6f29b81e9512cb2a87b544734d93352abca768708aad510e20243b54370818a76881840150cc1aa87191c53e3c5be3e34e073818e0260853b726a93b54ddca764dd53b73148cda2f5539f29d9341396ce5a331539b4c19ff14e5cf023be8d894d9cb5680853332d981ae4d9934149fcc7e4cc4e5b49f88963968a954e1c9e686253772cd8afd4dccc2e3d240cb31c80c94d9c26a3f8914109bcfd209b53633f482694d6c2f22174a372d989aa28d53472538f594d0cb6606b8ab54cfe0b609a53373c88f494cccb82346532f36a8e1d0b4c91602f82d14cacfa604353276758a762cc8ab54c8cf023be8d354c7cf423bda0254c6c13e29a415b05685254c5c4a212984b637e8be94c4cd5e35b8e1d4c3cd5a35a8e1d379cde6387530b55f810250c4dcf02c8dcd4c1cdbe27352ff1c3a1a14bec7aa4bdc0aa13f52f336e860535ecd5e35e8e75371cc720328dc621752db0628cc54b4ce4e1714abb12784a618f4ab32ac8c8a2ae52cf290a1294b2cdc213f529f03381454a6cdba36f8bfd4a5c91e3d45293299958e298528f081a2094a2cb1a2c889fa2eb527f8288895498db3e09c46c31b086ba2fa525f336a0c9496c99e2ef8c4138fcbba38f525719686523d640b71618a4202d4523087852249549ff3088c3e3c8a009238c9fe238525727f80e91fcca6a2978db2855411b32183c2050881d045c7f228840030458002046525324f8aed48bc6ce48acc2286f443f10f844232d9ba5479cf4e81b8c2226151df3c88f1a1d0494b0de894a1104d1f3078d1d2c7c22a3a48b1d474cb8a3478c1e3098b163308435473ccda52a47cb4d987c9471cce283951a70d6925d212cc4e212483f313883d2f9cc6e599460739386052b9ccce2b9493b24e8be52edcc6e28b42df2ed82dd464ccea4e7518f31ba23512fc9366c9448f12384bd461cc4a333a1e1113c366113485f31c885d45acc824d851631179d01442c7ba62d50ff23a8ec5420c72a856444f11390812c3ccc60608b0d439ca76477501f2d88aba4078475437c3de33e8cc5435c13e2e74ffb31c8ce63dd4fab266899e35a8d5a31f8b9a2968a5e04f8e211f6cb923fe457b15e84f912dc7da3ea918e78c85466d544b312d84b1418c8863314b5b2d680251c5ccde1c54ed33c88ed137accd22cb8a7637a8475407d13a4694ffb266899e04e8c862974fcb72e8f2a72c4fab1f69b7e79985327b44f7f333837211d4ecf15f888938cce323da8d8a32a8ecd3b4c36e3104ecf3628ca64fe492f22d83ce0ff441724b80050d3c34e10547170c283ca1c54e333628caa5084d8f2308d8d37cc1ba0fd46071818e75363c30a337861134cdcf61d89ced32acf623d793f2329c92a0014c133388c6a0c097cd217cce62fc485b2178ca62164a4f32086cd292cdee86849af0298dbe44249932b3a0f5245c49243f48e314680e9234c0d205145ab02885a9222cdb602884f9220c3d26d4481304d8479162cdb6162878702584f915cc5721e148073588e751f4c0d237c85251f3cdee14947bf5e489aa5e147971e287f51e1cdee03485251c7c7ae3d046f331699b5180c0be18046eb0a68ba51b5c23e07a462f0308603377850d132c0c2376850d122c3ca33583f911dcc4a51044631f48c121f344574458fa90e4cc8211990790d4cc3e3d286863d3432f3b3874104bc08e09d8fc904acb122c882862eb40af2938db202689d9010cbde81c91f9) (ReplayFast.packedGroup 6 0x567836a2faa1762948152482484b5108cee3498b260da92ce52c916a2099b0a1b388e22fa942a562986a212810661ba176294925150ac8f21b38c2250a8a9a548542b3c58cde50a83025f2952f3b68d7150ac6ce33b8d260da8a5245a8bea565a17650aa0861b1897a77a484b041830221254b3238836a40c48e351092ce0da88e22568a4e20a48e323887fd482d20a6ca48e351092ce0da916a59f8bea33b9b0a59a8e0e3498b261b3a18e59d8c522ec965e3c5952e0d6810685996722388b7a0548a5259b930626a9bad510d44257d87fe3d8967d510c36a57d90314b3c9225fc92cd4d3d44225b52cf0da892240c967d494c1526ca48e311ba23909bc206238826d0dad2ce0388369206ccde5a4436b4b396620da934e141881a1ff925263998e23d48e7a2288cee56887fe243835e3a498928148f6259f94b262c98c60f297dd624cf6259f94b263d98bd50dcce250d5253598836a4b38816494534f4b396620da881620688fe494cc8233b86ce35c8f4e34683ae3c68f523918dba3c38e762b3885d203cc56494436b4b3836a00188210dac80e1ff98e23d896624b38f4e3d48e466478f1e20387fe1d3934e4d4918a4e584e66008d721e88f624d3935256998ce59f9892462835a0c09bb6241a11e36f8daa7469d820da9d7d65bd1fe3758e35598d96e1ff9bba598996f4b38005650c3ca61c593f600993b3b697d564acc6632550c330090c1431cc6a43158f33389599598cf6a1ff52cf4b3966224a97f1598d66224a87fd598cf6a63452cf63c92ce5fc89565cf52cf63c87fe3d8966220598f21ff95a625098924b3991f3b1991b1e89545598d8f259887fd63dcce250d98c563cc0c625fa18d598c95a598894e20856632028cee5689a2624089426389662639cf625cf58e33d8987d598d8e2598965a811967d638c3ca3d8986252c88c2621c6ca54152cf633988659f473f219878a1cf486f21b88cd474ca42474509f2b492cd417cdb28744eef125816602e8f6d037c0860374e1302a87aa13c4567159909d350c6623d2436b3688a1a153836a415905e85190ea3bb8d42384457b0258579637d8de76685f277458df17885de76958db1eb85763dc551754581a606b9701632ddde1789e09545d51606e946562dd8b66fb85ce6fa58b717a85d676658ab1759dd1629dbfa1749bed628c5ca07c51f72f480860b68eca1d9a16146fcbd20218eca1d991bd3f5c2060f281a61ad826a322cfd23f591f61c18c895f4d7d225b525324283d2494589b31f8b82817a1f5107d14a40d841d481cda626d9206123588f121847e0d99501622c90e88f5887337830224288ae183587b2428ac68734b072798b422c158770c08bd9617cc6a61c4bdf3378bdd5f1c2fe5f183f5616c2f255140430c08c56010585733a8b7a2ba584f33783020fe584b6e283f5611e0b28844d2b1198d290cbc88e22583e20cb584333b8d1960fd71a10054370f281aa2cd9435607d10e406581b1198a4d494c30661c4e533948a95460c2224944dcb4609021270ccc232d8b9227081de2ba47bb37287b95c9cd965c94d3f0f7894622543b7850a0ee82e8d3e0ed51d31648e252bfca764748afd605df4e2869b65604c0726bc580b2558f59061c18a393818617158071bf8ed5600c8ea35c57ff243890a65157fb12a84a622757f72f087451b0c36610d44233c5835e2448c6608183d232584211acc6c21ff86b21af948152add9e77285de6fc436b36894a90d8c3620da57f33d887fd5fbc1f233e81755f9c57e42257df2798b420819f1d5f6ccde80057cf2d388e15efc44a4764c431148d290efc3be0e98c41186c57618642cb11782c9247c91e00155f725f8005548c8f235c8f4a3c091c953cd52232994f1560c3de56055233d89521560c93e81550c70bf90c5541cac6844443b10e97be111548b22b95814a6d29a2ff8f7a2b88c76874530b4c2948a04180fa541530b4c295f55eecdb22764d2b3208d295ebc75e1d99db5186c61a1e784f55e8ccae3d0577f36d977b37b8e211dcc6521968f51053c03e00b814d1dbc7725de977e1db875275947735e887727a5876679b47731d5877279f57a37449d161d69d255dfd77a756876275e577b1dd876a1d79fb126ec08626e576f5db80820229d6d5dbdd160219e855dac2961be4a532948e2d5d8cd9a1345053414812e29756fb2e6a149568c46646c51b731a91b54d8c206238936147bc46a46c510f451a0b20f295a12abcce20328ffa0bc89a62ab83f530ecb8a30e43170b68bd23b2831647b8ef126ec31644389b90c3c2da0c34a8f2a38b210b8c2e20fa4ccf3338cd233596f9122c3ca85c8489101cab687084055d6c9460f78f4e3d48c3e19f8445115c45626c575736d84fd4bdcbc62ee83491eec7ba4bd575302e806a090810d5d3cd9624589b244190655d1da220c2916e40b83f5396c9460f78e595d0cb0e826573b088956d06fc0760fc81bd5ccc0c2143559b0bf860d0c4e0760c451f7451a0b2)) (q (ReplayFast.packedGroup 6 0x2bf8a3a24d956e12f84860a2937a3c38ee676189667554aff4af92721f694120c089a22ef90de5008c6e4e894ae4018706560934a2318df1296c41611742cb0b2845d141cc3e86a444f1178a5a11383665fc93da25197be141950248f93f207f8f8e4d286b65728cca2688bbe437940229d9331296c45e5fc804268993b924ccf160d691711f6ccf657245976238aed10ec9460f7a0e230f8439117c45e4b9846b3d88049117c04224792dd104c9a22ef8cee33142cb33b95c9012c0422688bbe4f082ca01290de4bb404b4b1845e10492820d582ca012899a00e89a201783ca5fc94222e5907a33a949e8498c462ba941a0cf93fe064830246a984e73f9022285a215117c4124a0840e0b2804a01093c24b1845e2478479117c3ca26689a22e58cea11b8aea4fe81920789352231845e406a0b280aa1324ea445f266984e506935a0fd441301093c201282ca0e494224f687da4ff8b3a31692c63358cf2466a0b2165a02a27793a90b2d6720b2981a01242cb4f6804a01093c24a082ca50884125028b2e4b1921e468904e4679132466a0b23348a7646092ee117938211a93aa80a859724793f911ad2c650289324d481ba2ad445f318845d104c0424f0891e104445f0bf9bb1104d40a4f680424f0804a0b294222cb847a0f7928250892c65ce822224f93aa111835a30991f23dd94190b2d2c64a0940a3ea93fe304981e506404b01093c24f6899a00e899e015924611a8b4a4b182ca4fe8b4e1b2845e012940a07a84122bf81aa31f92ee6fc8a3a20a858e1648a65012c45e4f680424f0846a2d292464a0803a015804a84993fe05280fe16592ee08e9891165c9a22ef90dd117c2ca01093c211a89a22ef8472437846a0b2847249193fa4f680424f08b4a1b28b4e4b1803a015940a07a81aa1048c7e1178d12572445f266803a267804a71d8a5e296859605144134b1924650281aa00e805607a93da11a8b4e4a0804a4ff814a2e8986d0b2cb4a01280560b2823a01093c2117a2290b2d3da01093c24918b4a3b4846a4a092c60b292ee0d583ca104903e34b972a502a0524a593fe39e8b053b4c1fe08192ee0b2c3de0b24b4b2d292ee49194224f680424f089a22ef90de57292c65028cf606a8dea5064b4b491846a4a094224f68b4a08183564b183ca865921d11ad6724f696764bb804a015823a11a91b24b1924600e8056482940911ac0424f0846a39e94d111ad6764bb92c60f2846a4fe924632093da081804a015823a01093c22ef899e2d38afe3b4894250293aa0d7890e5f79cea2e393fd59dc0424f097f250891db11491d93e3d5ca25183de35f805e3e385be84c8742227404335d8d7e3618d6a3568e3220c967601058b30d7834d624c2066bf520b07a9209438ccd6438586f03f9af55f4c4161f14f7733d899a00e805e2fc97d23dd586b7cc9f161799e455aac44a0d996a94d3c2064d357f334296715aac956883404359c80425aa8f6220c899a00e805e4b1928233b87c684093aa0d68a525fc9419607c99a00e805e5fcc85e3fe97d33c183391b0c2221b05727116a17550cca764c3cce250c510b2ef899e31e8ed1010c83235d8d7e3618d6a356804238c843f33b87c5010c04248e8d7635f8d8635a8d5a088895638c845a10f4cab217910a3fe40434fe88324f6803a012823e2d38caa5aa926e31b8cee1f1a1024e48f160d68042814930e4f2814a03f8e0268aa165010c83233b87c684092b24f489a233b8bbe33183c649b8d7635688226478e764f888fa54b80415aac83233b9a261f14cab32a93f90dcc3ce335921e06988ba0dc566f59b9e5e79085d6707569387aa211482c20648251b333a91b159fc3ca37d9bb1503c4521b353db5038ca63d893d9572c3de572567733b91621f1567335f8d863568d7635a8e3159bd66e17a85de7c3566f71b85ce713566b22e947d598c2063f49a1d40cc35640c565f00b80320fa559f06e8f7d565c2a207c4d933648a1a03745ff17f8579564d8ca700517b3408a7645e93b53e4c3ce31a89aa06a830246a44931248dde3e4558b6cd853a78b443710d8cc23e055233b69801532e07e46254b306a8025510c942479542b0d6a0192bfc2061b2972a3038afd4edd12e2ad4c9b3258fea32698954b3c3ca60791f9494c1fe4cf515b45c915a4ed51b70818b42279835686991b547bccea47b520b06a9bbd45acb8a34a503331a80fe8674e3733790e12f8cce206a83ca2f8a00d045cc4e26a8b2a27981152b9c30a2b94a533728e3525cc0725c948e35f491b519ac96e19aa029212c3ca31596a90e5c35a6ea436b0e5836a80e482725c80051f1c05601783ea572436b0da8ca640c439751092ce0da8bea86388e252c8cee1b3916a6c28d263118b26209987e63395a662c835a0c081060e5900681e91ce62f8b7a1f194ca63148275108cee6c294b245a88e286392ce0da8bea2098e0e3ca986a62b97d656448270da92ce52c916a20994421b38c2233b8d266c2884a548a18e) (ReplayFast.packedGroup 6 0x15c8151071c06e16681c66a4873626d460315c929d071cb2601e85ca01b8bba02b9aa20228da66a6876a135905a444811232e8cae18a9a3a2ba83f22a8945a2db89b1044c06e0448bba02b9aa269a84ae01e806e1809a5e68e823e02285ca0ab82aa0a09aa618f9a562a88f3a0579ab2071a0da2b046032ee8bc60ec94a1044d20601b40db0aa9a6901bc96a36a896a685806e14c9a8a37b88de6a48592388406f1cf81126a99a161809a5609480ba30a8cba2c588de6a4896a16480da01b84c6521948e4168b3a4ca473f01e88de1b69a91180da162379a921959a8a14c806e18041132379a92685806e04486566a28532180c4c6412a14218041132379a921cf9a1669580ba25a88de6a480da01b807a1728cbe32e8c2a30c8b0a2749a6a131905a3e98da26a881122818bae2ea8b221988446463411301b8cbe32e8c2a30c81121de83862a684822e984461988b21368ccba30a8a4236c91d22ea8de22c84b0b237921e6a449d368588de4959a9125ada166aa896a28792966a9496b6aa896a6a989d2262496b25a9a162379a9201e825e4b749d36aa896a08f9a1601b854e131905a3e988de6a480da2749a5602e811269a83862638485274daaa25a823e0368c2a3068b0a8998baa2b38a6525ada1601b854e131905a3e9a0de2379a92036807a172896a6a98e966ab89d204380ba02f9a561959a89274da1628189d268e8da22a681c60579a560a3a231368ca064878bad25aca1e04380ba02f9a566a2868a3a69aad237c8de6a9896a26dceaa6ab496b2379aa625a8eb66aa496b68588de6a9826601b8546131905a3e98bba378926612880366a280be0438a0628597ba6a848df68588de281929625a92a66aa496b68588de4a59aaa28191f66ab48df685806e15184c64168fa64829a562379a3a096810e02f9a8a1a2923d237da16151806e131905a3e9920a69580da09f88de899923d237c07a1728969036da1636880da6aa86273ac9a91036da9201b8546131905a3e9904a85092e64829a561899aae1489a8a15b8dee03693361494627151806e131905a3e9920a6958dae4449056189807a1728b0a1a29a8a02f810e044823e096838668e91ba69788de47c896b2a68ad21de9aa1237c07a1728a426a88da603789b66ac83020c1869e1e99a9a25a88dd4b9ca066a491f66ab92a7378932d47dc06e15184c6412a1421489a8a15b8dee34e4daf32b8c1a3464da36858dae368852a16485626aa9a8a02f806e131905a3e9807a30b8cae3068d1a18a9a3a4a591f604352972ee8a062869aa22b3930536bccae306898e3484da36858dae4a544c701e85ca70884c63688d9a1d39ab21a79aa9180c6661959aae1809a894a5c07a49592964a992df18a9a394a9cc2e47dd1f63d352975208f6252452733789265495cc2e14c92566a24daf32b8c1a36b49d32ee89d101ec07a30b8f4a448c6623d34ef3286912136bcd220ac8d19262ce966ab473f2639a691a7cbc22ee8dad15cc3ba69a407b6a4927201e8f3a6ac407b6a4836a17a9a3a01e854a14b85466aa9a8a68584a237b857203392661fb869d01ed2721cf807a2629a69259cbd2697473f1d387760279a5d01ec07a368927213490568518bba26b9aa21cf878a1e89a966978eca2f48ef11cfcbba26b9aa22f0809e6978bd23bc990a3b29a961cf89666a752736a685e60da52672f08bbe36a989d48fcea66ab407b2ee808a01e9aa226b9a39487c2b269a49d32818a1a2879aa22749aa5482c0ba093810d18ec63a2b69595027c09e4bd52070a49a6947dc2420969a561979a910eac3aa69a40cf0238bbe2f1816a03351f32e894fe6a943ab2ee8bc60ea833d46ecbba2f194c13f3cc1a331462f2bc862e41c8fce08251b331391b946acc363d18b11466c2ca11f4daf36b8f0d463cb7a11f45b338e860284185b1460d8b652a444f1af844d456ca1a26d512301c974d3e3c49e3e3477b0228779430cc6e52b501f24797d1404cd9e47d41173368115117cc6a1174fc702292053eecc5661d473f1f7873d3eac0ee6044bdf3158bdd037cd9e0374ecf1878ecd16ac63616a4f8f3f193153b4c6be4cc40b716680b5334ccd24074df33139679344cc7a5994c2733691212d2c3ba1674b2f33596912bfc8c651f477b369877a1234a5b4298c3e3ee4a3b25590b508dce920d9895608d980a1118c3686044bf22d870224483d20d7959a6508c8e430446b3148bb234089e6456445f2d0973510fce721ff42cb33b804b34998423208471010c46a117843e01082ca01293da4fc92b210483c634089de4e48f160d784be48e981a3ea981e49b93ca4f8918e27989372ec901247f44bf625972a4f4a05264a93c9117cf5e012444f069826910fc91e010c2ca10380425fc843e4ee42cb010845e5fc844e0b293ba4a992662688bbe33b981e84093b2331938a33783020f191fe5f590063b687068208d710b2d7f211382ca49c845e012803a35f805e35692be1f694120cf830229693f2))) (q (q (ReplayFast.packedGroup 6 0x3c28f790c3c4a212986950c1d01a3019845022c08a6d342d70c282fe57a422f0eb876d073c3065b541c768384525ec408b0229ef106fc2fe756884e74e414f5be8471044c63e042d8c20da40c7370837502bd1a63009429026db6e1509f79022c54e78b40830de8222111407b2f197f501dc93e08b401716b801501bcbba30a8c1a54393060268a69005c79e68640130059a7e01b8096004879e022406f004801669f806e0059a7e004879e1618632422406f18c9aaa0059a7e004879e30a8c1a81a8a663cea14e6ac9a5e685801669f80121e7a06a6a88a1a0209a921548bba2f48d9260e9102156a1422459a89004c01669f807a1ea806e697801201e9a9a0059a7e32f8bba18d85aa26b9aa21e387ae16085866a5889a6ac9a166aa81464048bd2286948a664406f004801669f8bba03185a9004c07a6a6801669f8bba68e8076004806e1e387ae6979a966ac83f24049aa20248dcd004c0122ee80c501dc0826a49a9a68e85ee01e801669f8076136836901dda160059a7e01e80826a49a9a68e85ee004807613b825a25680ae6aa87365de9aae6a2852214ea16d02bda9a68e801669f807a1ea9a5e0fc87ae6ac80826a485523ca965501dc0826a4801669f8bea154853a6aa9a8a36d8dee1fe986613e40130209a926a69a3a17b807a0059a7e004802a13a80961388bea1ff9a16154853a2579aaa6a29a9e1fb87cd004cbba2f180120cf9a9a68e9a5e0fc807a0059a7e2ee878e1eb9a966ac90126a88dce01d8582024ce7283440772ee801669f9a9a6979a3a0fc807a1e39a961eb9ab24049aa23738a9a83c8eca0b6849a01d80120209a9217b874e1279a1609681ce3ec8fae42a871a20d9a9e02b809269a40af0209a9268e9a160969a5602e815e3db92222e482bd024cbbe2f1842e0858471004c0826a49a9a68e85ee01e874e0059a7e0e1809269780760fc878e1eb9a966ac82da0c38eca3fb8ff60b58fb63e8871a86c88366959a9e15c9a1609681be0048682042853a6a240930059a7e1ea807b2f18bc232f807a024889901ec1122f1801669f8bba5559a3a6a68bc22f187466a5807a6a7883669783f21d5968501ecbc22f187466a59a9a0209a920059a7e01e87c20449a3a17b87ee6a280ae02580aa6859a5e14e83f21d5965a137963902bda3a0209a920059a7e4b2814e1609aaa685825a01a80ad01ec07a0449a39053c5865d541472ee8c2a3068a6629a8ad237341130058a0a69f407b0059a7e01e9a16037c096022c5824b2407b0648bc22f187466a59a9a020801669f807a6a2808a15680de02a960638440df0059a7e15680826a49a9a17b819269783f2596963a581855200a87ce6aa40db2ee8bc6555408b0059a7e156808901ec06a0209a920969a9a2f08bc61d19a960059a7e2ee807a1d68e566ac407b0209a9214e80ee0059a7e2ee8c2a30680da01e8dce83c8ace29a407b6aa8dda0209a9214e80be6a88a1a043807a3e640db0059a7e2ee8db603685861a792fa6a897ea2599ab1036c01669f849e2f08bbe2ee8dce83ca06a84d8e666f940af0209a9214e80be0059a7e2ee851241c8fa60438a06286a0f26a840931d087de22540830059a7e1888081022c01669f87561d69a5e1ee9ab1020c01669f808283e801615d9a7d020c01669f9ab202085760058e1269f40830059a7e69785768349aa20209aaa36d888a5f9861a68e878e6a69a960fc9011020da5e0059a7e15da0d26a88bd20209a1630a8c323068dfe2868a6602283c2263809216a9a39024cbba62b8cba32b819202499ee2ba82b21be409306e96e9022cc2a306808237f8a666859aa22868cba2ee8cae4c29a6a0a782b268e9aa62ba8aa267b40830059a7e0208dc215e4083005862269f406f0258bba2f187aa0ec8345005c0160249a5d005da6a0369a56020808a6aa801601b9a8a14d8dda03084c6412807b850850d01bc08a6aa865a262401701b83ba0369a560059ab2020808a6aa807a12b9a9202b854a0238292131904a85084ca6a2856a23440db0229aaa189808a6aa866626240af3ce863d005c01601e85ca020808a6aa8d9a1dd84d6416911201b80ae0519aa20378a126a982ae69a40af00580da01b401701e85ca020808a6aa8d9a1dd84d6412a14201b80166a880ae6a281461638111051c08a6aa806e0268bba6a48dbe2768a463ad9aa5044c08a6aa8dda14d81125cc9a55044c06e026860102bc06e026856a0348572051401701e85ca020808a6aa8d9a1dd84d641691124158ff6412a14201b84ae2f08bba2f18bd22b080de53c8a0602b852a163856a6a28dda5cc9a56044a1ae0239a3a06a831a00582da1449a961f087421e2863d044c06e15a858e02284ae2d29a6902bca9a2ee814e53c408b01b807a1728bba16680ae6a8808a36981120249a5e07183aa6ac8bd253c8776135905a4448f8a2b080de2a68a06053c15205383860c781aa8989a390eac7a61a7409301b80920ea41c7044806e16681c66a98a56) (ReplayFast.packedGroup 6 0x3ac86ba3a995a623e8db1049c412573843a576890649e9282038895a2558cee48ba1be3d4a06e1168c2230b8e863a493226108d7218e88fa1368dc239a95a659b8ba204986f910ec412038927a4a089c1104c0e210487ca52984ea1e7881a10e47cb038993e4ea93a6270479f22888ae651952e5f5441310480e22558f4e8218f523088f1a3c7845a3a498420108b261e793a665194d665a83ce22ba03650c99651e7c0e20c08c560d697d652b8a523b690064ef8d721c188a223ea0361f2879d104c0e225183de5fe8412270443b2949781038c43a30180e2240884a37240e3038843a36b8c066228dcb3da97b510ee102372895a10e4dcb2c18dae65b8c0536bcf6a65d4d4f73e9e022f49e1134dcf6a507479f337879d328c9560d14c073da960d2d2c9460f7889d1e7c3f61e783025764b073da99a91c4cb362d243070f297da0c1871128cce920108d35276d71a5f649cb2e5a04d234c3560f283023378dca0ff44235c6892d071cca610880af02b81222348d0a0718a4d234d9e284c997224383ca320941a50586ce11994f21b289ca66989c2234992d272e02a82c90ee24388ae25b4123329842204899e1108cf6210849c32508f524c898011e7c3ce22b8401108c0ae3298ca23208a4e114846653c97920f298424f893de84c99560d7879e661a1ce27690361c189ca10888de471972a52299d23a4895f3989125108cb8e46499b610899d1165c946165479f25083ca3d48e7a3a499d25ca820662588de40fa05234b8b0666d471f2318369053c14e6c24133167879e1c740af04c8d4e28c895e04c89c2301941a505895648ba06e11694f21b280ae36b99a502bc8ae241896e43b90f243d90be1c1904e02b89ca64b4c0704c8a3227097b20f2a00e40f8d2e2578cee3298dd26699532250a0e211c8f5230896fa3018e7a61099f66818b9651288dd374c3ca803a0b243b903a41a904e243941a5058cee22b80ae25b992e1b286ba3ac8ea653c836a5be88fa5548db335c93227f94daf0f7893e5fe8cee57288f6368ce6a8314d4f3d8960928cc9c284c9971272cf0235c88fa39a836a2c288dd270cf6204c495f04c8ca6048c95e3d89a0d020c37a020822204889c280f413332995ea678a1326558ca233b89ca237813223d97920f28a3253c84723689b0a66d4a3333b835a5be99b63808a3240e914e88489023018f5252d99d128ccc6e45f904e2f991a628c413327288de32999e2328a13265595ea31b99860f38d4e53c8b6636899b604c982e03e83961b1900e3f790b9368ce0284890063e5870648391c62f988a254b4d4f66188de33b99e25be99b63808d4e364c45a48b4d4f678979287389da40d903a1c1917e2c28be60da8eda23e8d71272cca66788ca284c995657aa05266d95522728e721ff8bea53ca12203f8b6e06986be4984beb2e58be928cd52264249cb678a05266d8e0233b995631b998627294f284880fe2db9002403a0b2827a1ce2ef8a325e499d22788b7a2a1a0923499ade1098cc5272d98667899563c5835a4f893de2e5a176610845a30897922768f4a55fa1ce3a3932240e906a80d98061f5413331f8ca62a68cee4f893de1b38472049e1be255a06e30f8c363d48e1a1358426049a03e04c89ca2994cbb39e8625328cca66788f5e6774c072508b8a3a48b1e30d8f592fae0e2308a04d2efcc6e03f94792d4d01644a4b4b06a8ce229d910e4ed4b3b4a28ba52cbccc22244b0f32c8f412c2c3ce5584aeb39c83692b4c2062798b428824a570fd8a476e28271276d792642a04667849d343390ad26dc3ce59a49b3329895d263cb2201048e7239898b16f8d3d25ad75a34f496706983f5257cf6a3d799e1141c50642948df2378ca667148f70f7894686a84d63d448df3d899fd234c8c254142d70f282fe61741cf0b581ce54e48a71e28dd1201c80622985e617a9ca5229d0da7e048077a59e6a17b9c311fed86a20185da1fe48072019e89222c7767da48532148ee9063ccb232d818d21edf1a71e85e27de484f7dc9c721789f1120dc5d617b9f35201d86a1749e611fedf321739f751fbc7ee1fe85da1799dc91fedd9e1749d991fbdda677485ce77847df33691b11f3cc6e54747bb33d8ef63d047a70f28356372984d1daca0a1daa12d1e2c04e00c81f51decbba328476b02582b51d6c2fe12f47572d589aa2ac474733d8bfd1cfdc321759e511cdc04e00c81e51c6d19e343468b23d83691a0c9aa2d4918518fc6aa099824e57e463716f836918cce8e3c79611189c7321b3461b0d58c622cb4603485868a11045af25e800515cc302402915d148c1aa40a913e86691c5144d71a2bf44ef13b88c222996c513bd69a22b98f913ad7fe5dc89065e044df0f291c1136c87a4b640e705d80e5135cc2e5d044472c38445032cffa48680c9131cdc2188857a2b3862283ca0d215f8a6912bc5de1789a85126cd4e20143c3058853217785b10b4c06a0b443ab36d857e388437733e8ae90d1c04281b431f)) (q (ReplayFast.packedGroup 6 0x2e283325cb8ce6053807684c84ea2c988ae0b58ce2262a02a18490360bc8afe44c885e29d89a62aa498b55a979e431975d0b5d7a657f99f20b5992122bd5da66698fa63c97811c7c4be31c8f76863a0aa2568b9649089890ccc07612fa18e31ca13225693aa65188ae0f389861c794d61b28bfa65991c6406a0b232584525dc83323a48a463d24c974ea93a6262a18d2fee1321c794d612f8c7201d99460f388ae863895a464996a2fe845213a934e5dc4bfb4ea93a6262c9c211c471f01da13265188ae12fa18e82a8ce6256845a2e595a213a8b065dc996657398f263a45bf255a06d0ccd9665dc943665a431f84ca0c101de13212f8076228871e8638ce631c895a250a0e22fe898a16f8f525448f1a08f84722318a320cc831d148cce206a852225b407732584be31ca132250a0e23d48c3e3a48e86010898647984c213393a65fe80761b283c624f92e932dc90e6214c9712f8bfb86389423d48e920108bfa11992425104bfb2508f523a480423a1a0e282a8c7243f898647984ce490957a2e58b9a3714be382a8f062b38ff9148d0f243e870614898820fd4b073c18ffa551833633b814e2754aff58082fe6494a4730da00e5a093a653581fe081918a2a3996919ad47629186692b1c8ee0da4a47535890e51d49d35ea89e65e7498f26789a226344bf2918b062748dca24280e207184be4288f6a64c88ae0f38d3659c91e62538dae541835e80a8eba3a9903640e903e434906a34b90ae8078c9e3c48c0a2be8f4a3a49a09294c366112a009291c0e207184be31e96722618d3683149db33d94c912fc9da2748a463da80e20719422507960e5ed99aa64c82fe12f91e62539975291cf6a27689d203881c658397b666a88ae242897682c90ee3b188fa2948369276c95a03881c627790fe20849d33da941e50880e207189c325591e524fc90e54141570559449231c88e895889501dc3de24f97fa01d4413241896e10490ee32389d1230e15a28c47cb2718bf916ec0b229845672c58041144ccb63d044db0f283ce5e0443b26a9c71108dfde7a285367bb441322b84210c1ca4626d423736a8565038e13208d80e232098422c9843a13684ee14485ba0f297da409913a4068d8e104895a5ff94d60c194463b6996a2588ac665945bb10480e208d9a2651d86ca84c84da5e083ce144843a13b84ea276451310e851284c98e9144c23610e84da10494c60389a265d798fa0f384ee320a00e0d78be2648919281499262319915136c4da23084120388236476895a27782ca2c985120f28d8e5f694d6406a0b245189423d48e7a3a495b265a451308d89de33b84da230830a10480e24768cde4ba94761b287ca5e981aa0fd901a409870682c913a43c85ba25b85122408f4e3d48e6e3c68a311f2c0e208d91da10494761b292ee4ba84da230830a39c973e06983f61c190f225b890239aa06d136c0e208d91da10e975e0f28412531937e4e08cde27798ea80390361c18afe6188e6e8314413038981a08dcf6a08d843a64c97b6363a13265d42373daa10213688c20c280e2270952608d99aa10483ce1b289d908dc95a54982361f28b4e68249c35aa80e1258ccfa39c88fe3d047cb165958207f98d2069984a11344db10e8f6a64c443b0388802038843a3208a4e11484661f2896213699465dc94d60f389c26599436471996a409913a2b1c1aa3a4989a1d59961270d8422c9919239c996a3f58369136c43a0388a4e11484661f284da258ccee1f188a222b871e35c93be5e094e239c8f023be895e66687123a0999d136c43a0388a4e11487ca13a8cee1f18cde25884da2b1a02a2f8903666694061c189b62704ac733b87c633792ea5e097a60f381aa471902644e89c216ed3421d58a765e7927e5ea44db39c836a13683ca80a85ba2bf44db1b284da5e0496310e80e229384521f284ea33b87c61198c82337924251d94e20f2a02a0d7903640e903e1c190d234b84022589516270c36a23e8d723c08efa28c895d258cd0649098422c98bb239aa052464950a5468c4e2798fea3c48f4a39e8a324c88afa8568c9e52547cb10e98023c087ca4e993aa83147cb10e80e229384521f289621c789c280a835e40e906a838946e3c491511f2c43a0388a4e11984522b186ca1f289c34bb92ea2704ac7490924627048c73138ad23c48c951f2e02a2438ac51e7ceee412976110ecf6a10e80e265d97b680aa0b243b879e66a88ae65d97b6243881681098511e7d42250787ca1e7863318ca0251f2cf6a10e87ca13a836a23199765eda02a301e0b243b8a531ae896d212ccfa39a8f42397932244947cb0da8f6a10e99765ed83ca80a90361c194de68094225078da11e7cefa420451361fa02a5cf443b0388cde3da82360108956507a06e39b96aa54986ca0da88c610e99aa10484db0f3851110ec8ea25a441365d890666a4127535890653840e384c895a2088412573843a576812655a80e233b895a053955280aa0b243b88ae241896e49e9282) (ReplayFast.packedGroup 6 0x1cdc9963e746f71cd83e91b7c11219f82451a9c49e37083450bac2ea1ce46a37f79b962869fd51a5c6963ae8eae7de469b3b5a0251a5df763ac9fdd142db5e1779b3510cdf361779e8d091c432091850913fc52e026809613f45eb0a08dca77845af1759c99159c09a7b39c6a7de82d26db455301d93e9133c99e268856510cc4326f340870218f5219d84ce021898e39384a63d2918a36a8169142dcd20929f75133c0861918f5110cdc6a0959c990aec256730427700f8f25091c2620919ce107bd0621a840ab6a19ab617a9a45026c09a02a9ecd046cf4a3c78f1a370849e3988e31021c086046816b05a9f7e3a59f7905acea63ac9fe502ac09a02a411b386811902ac5526d340873ad811a05a857a18880861bd85aa83492fe3d48f4a1cc898230d85b629982ba3978a8e2e74087263857a1888dc212793368318f4a1b88c2230d85b63c684fa8348f7227492fe3978a8e00c80aa299874e3a6874a2e7851a20a83861b79fe275c80867ea416b0468576046862232986f9046c11a1a9869504bc05a0fa411b04b86a604485ae1a6827e09e82764dc8f4a16780c64cd8c2230f8c363798a5e26b8ae202981ee3b18f42208a186046412f4dc86a6044869a05a8f523d28c3604b8e5e39a88ce56d850a10c823904bc6a6044869a16b84ce04b859d133cdaa3d286a6044869a05a81f239884ce07a492b4cb8c3630890511a5c92a1a546a716b86e23ad86a51b7ceae3a89fe512bc01212b9a4514fc58e14f41fb2ce8f6e32c81f91b4de0e3a89e051a9c6a616b86d20da86de2558c163d64f6f39d8e4a2ce4f5b11f8d35305c98e1b48f4a3c68f1e25fc6e680d81f116bc5ae305869625f9e0e3a99de13c2da866ad85ce00445af16b8c1537fde8e72785de7cd4cff2b68cfd34dd8de6fe4c172748d364bf852f14b9ece3059f7936ccdfe36c9ecd257ce6e2574ddb0fa8779151c5467969b6e1539f7936bcdae3769b6d258cf5a6c8453f14f8f09093c24e2584f6767381a26444ddb3769f753d6dbfa0909cc114fc53e7268242738453f09782526f3453b17281e5026c09a14f853a6e64dff36c8dfe796406b02f8069073c1ce56b4eb71978f5134dcd360aad2fe274808a0aa8eb534dcf5a27492fe34d4f5b3d689d3274807660c8f5e60d4f5b4bf808934dcd363ad4f0b6e59aee0929b053bbceee7f68a1e6e44eef2848a166e64e873a18eee0929ce614d9cc53bbdc1a14d9c9d3addda67708536782408b3ad80893bacc362a34eb73ad85361509b353adde8e6e685327bc4e9b7f69b921509ee93a1dc3a0929cc9399c67a81b4e2311e9de1386c5864bf4e133d896ad0edc3b63e64dff14c9b6d258c96271a4ddb0949cd1374d6da2fccf5e5b749d359596463d99651152cbba31e8bf205d89d10efc3be208452f152852e14f9e8d152de2e1529ef1372de0a14f9dc136bcdae6e582566c1406b01a810d093c24e6bb82466c1424f093825a6f34553154853a7bc4dc76b59aca2f49a61151c5466cd85527a3454715285466e64db3562854614b9b4d36bc2660939ce1365c0ba0948209363c6860d14d370ee848534bcdce3b1a06933fc2a618a81f115ecdc21888579123c3b6412848d32dcdbe8744c9f50f952a03f9649325d9ca67789aa66e4c8f17286f92fecb6653d4bef50b95de04095752f8ca321988ab92cdd45208196d11efc7be5e24b0701d947206a97892bfc5ea7694a471728a452bec07606981ba53a4a6f7a49ca21779f39291d8c2425a0e9085cbba0854a3f50d99d928aca2a52081065394a2b03f80fa608495306a98251e5c37a2548f221e548ef23b851281549d30b88cc5262c8161be49636db8242734495b560836924cc99e268804249682262c88f46110477f00b877d246ca3e38748af3378ce2237486355383691edc45a141477f2a282311c9e102208471f3c188210c5cb364b3408702183151b0cd96456466b2cd910d148c44a1b0451b18898d9136ccde3ee44bf32996d5104c0a6427431736783150f0c09e1c9433331b89310c7cb4240c42d7081933d085c17629b412733f87b62fb40e30f8a17e085851a1a840773d880e207181261b2833204984be86382d611490a201d84da13b831e84c84ea82a8b263398c72148893e5e9431f01d82d6428895a2588eda12f8c72464a05201d8332049a18e0b5845242884da13b831e84c84ea82a8b261b2896e43b90f243da0b242f90ce45190b2410a02a246979e27497aa5d7877e118885a21884123238c9e0bc983e2be885e0f08e962698a290c7ccb65e042d7049823e12fa18e25684720b5831e3c1a18e3398c722ee8d7226188fa184ce76472a11a10a8f510b5c4be2f8831d049c33201d84be82a8b26863a1320b5846611490a2538812651d84ee19a94c60d7a02a3a9903640e903e434906a34b90ae8078c9e3c48c0a3d28afa3a495190b5c4be8638c723dd871e0b5845a49089c10b5c07612f895a0b58b0613b42d712f895a2c184be82a895a8638472)))) (q (q (q (ReplayFast.packedGroup 6 0x2db88a20a199120e297c50a1c286324807623a88fa0e0998d0e8c26e01d804284083a20ef811e0fd93d627043f72db80762ef912a3e5a1224e389c10efc07622883b607499510edcbb22db80762288d022798bbe446911e0cc870681e8e3668883ce63588ea64d43a3840826e01d804281488a24f1994a074839b270811d074c35a01d81d20e2c1a610f43831ff86be0ba428701d88a223e95461ff82f2069838a37581f909be05209b96d25b2953a51496de0a18b422ef80fe44a8f968408bb65a8426f0e0839a81483520b28b2611c8f625bc970a58c80fe1b28cba09b439b0e08352228839a0e88f625b186ca84096ae0e9c35a24188e10e8c8ea1c9439b814831d0e0cf6255243533d894650c7cf625bc430753e99be676845e5e642875b2953a51496de5b4828658742eb06983050b8d3ce01d92b50b3d79201d96290b1c07658642c3536807651342bb51c807650e42ab5e18076588429b539807651541fb10083f633781f90a1ce020c7427f28889e657942475eb9dfa1dd9da1088cd522c0420319f8aed07ed85a07141db0d681d30c0892645741cb2d3944505ac35a241870280784622168c023028a2e0e593765c8820216c415b09582626b8412f0979bc9047c1c612f40d32818e2901ac05204b4003034806a1958001046ceee1a840d3000877205a81ca04685aa32989d20348545046c15a329813e09381ca034c0020348dc21e1811e04641cb000856a05680021288ca604f8dae0938ada2e98e92263895e07e4193809897d05ac16a292800105ac56e000415b05a806a000865a0a9829e1b4406b01a816a16a80d30008ca60d481924dc93363d289d24bf8c2215180d2056419332980021a1811e3d38daa2748f221f4854505ac192000816a1948f5105ac002064806a2928169064c002196800219c8112370811d01ac0021588069063dcce1779cc5059c50a6bb40876cd9b1a1d79b8501cc0721b0406b021806a000411f1288e92363408700084a23a486721a183461a98f4e36f8e6e36a8e6a3088c360da8dfa15a8a662e78eae1fe406b15b8169000c002329806a16a92fe274852e022862a5da406b0008ca6021806a04781661be89d23a492fe1998e722e9813e3a18421059c086329800201a82aa047ce4618885b6448409b15492b901ac002329808604792fe274852e0268dc202584fa39c806a04f827e091411f0008ca64bf89d202685ea0008ca64bf89d214b8dc2026809613e860a13f849e059808639184ce0b0918a3d389562f893228568f4211e872e063811d059c00232980864bf89d214b809a37080960a182ae13e8e721828e921a489562e7813a3728e2101ace921a3867e1a98111000c0860008666021800201a8166133862a0648e8e1988f4e3c6897d064c6e200041670a98ada09f406b0008ca60218e921b88666198813e3d38c2230d859214f8ba62ea8ace1638a65000c08607283b6074806a06480862b881ca000868e3d3932e3088c360e640030648cfa01a8e720da8086391829a39a81663c28176233869225089561bd819233e806a39c836a0218e46329829a39a81663c28176072823e4cb859a28180020b141673a480421298e65000cae214aa08e1fe8f0a1a488ce25089560b883ea11e976e0b383863ae9ece7349f0a6db9f7203081661cd8001064c192074c1ca1a541930218e920648e46329806a0a681ca3a785ca18581d21a3892a3d341d314a869225581d204f8dae050848278182ba77841d341794fe7bb9fd67a29ce21239f31064c1ca1a580863a48e46329806a0728daa3a781da0748616394932e16681921a382223d383463088c36130951237687f1064ce9206486920b189422558f46253847a20583a60ba8bba33da08a15242eb0ba836301d8f623da97150bac2ea26096da64399de656878266242eb3d796366738dea678429b1278dc228283be33e8f423be8e31072c06a0218e462b683be0728de23a286ea16741cb01a8ada02181ca09fce922e941cb01a8ada0218e460ef829a1678e9e18581d217280c609f852a3298e921a48e5225089563d1894e0ba805a36083ea1de83623d08cc63c39a8e6a19a5a004874e072436301684aa0118cae3cd891a0e088160e8876e4df8f624d742eb2b68e922e78a060108e9e07684120a88e460ef927224682ea3cd93220d888210bac5ca14a869a0ba87923539e023f19da50efd5d628243b7378869501acca60218e9201a813e0ed8ba61b782461a386a50edce9239a83b61a9834612981110edce723a480421a3867a0938112025849e212a12d04fc13e3d7963d04fd4f63d8952501ac0863a48ca601a813e1a98112129834636a869504fc9561a382c220482bd01ac0863a4806a04484a619e834639a90d6031406b0218e920108e8e3298e461278dc21a98a32462868e19e894e2f0806a472884a2e4a12e1da802a28083bd01ac23e14a85ca39c8b9e281813e16185663ac9ef27cd9c9e6e69ce60ed8069260d9e601d9715) (ReplayFast.packedGroup 6 0x7c4a20728cee23c801e11996fa0329552055953a5b784be5b28c6e3368b5638089aa07c8b8a4e196d107cce022d59399055ccee00796fa07282f623a846603288fa12881f22e2815639e8f4a3c48f623419712552970a5bc8bb23368c560d589aa10841573d8954a5b1970a5bc815625d41f333b96fa10398423068c1e3088f4a3d3868e1988b1e07c878a05d83ea3948fcd07cc2be03b8f625c4954a5c296f20d589aa104401f23e836a23a88f20bd840e12882ca11c90a2200801e2c994525ac96a212f81ae1af83d2244a1ce4cf90362cd91322e087565b2401f23e82f610388f211c81ca0b290a20078b824c1898a0bd840e23c847223e836a1ae81ca07c90a21288f625c4951610e96f1007c2f610388f211c88fa26281ca0bd840e23c82ca23e8472345880223a8cee00788162a4401f2e8840e11c90a20e893723d28c3611c83ba0078a6639da156597a1190e8c40e11c91ca007cdc236f88160ee8a6600784b63d896550e5c94242d433333683a10bdc2f623c922e0cc43530d68f1611a42f70bd846e11683310bdc8f20bd83335878f6258c42f723e836a23c8cee128874e07288a2114a1020d496de4ab945254e96a20d684c212f82f65b4927e28d96c90bdccda2ec86be2d9835a06b8c6e3408a763b4934244b913645091320cc904e42491d62bd8bb6421839617d85fa3af80f60bd879d0d4c8fa07281f213083d60d444c333b8bba31c898618443d723e84a284088ea3848a3a2d9836a06ba10233b81ca86f895630b8f1a3d484d649d83c60f5874a3d896c65c297122418bb23369c4e721885645e40cb31c8f0603244a307288f25c08f625b3440733881ba101440b1028c9e040953d123c07664194365d2446301d95de57489b610fe1c21d5442329d89e62ca917244b8aa9081c2065118fd206b95c1104cc6a2d48a25102c38603e8c9d0efc3ce0ef41cf2f280760c081cd0fdc9aa0efc302136a07210243a327990e50e2c1aa1d543075d297460b341d323799021379789032c98603241cb07280760e88cea07491ee56894fa07280760e881d2320919247b99da072830601d8cea0748c823468b2647b88a20ed843d0c1c1ca01d83a233a81d25f091ee5e641cb0e881d247b96de0e881d233a95a251983a20748c82464970a0e283be0e888a21b296c624281ca43ba1320c1438b0e88cea07495a251983a20748c82464970a27783be0e88cea0748c823468b26228838a1b290ee0c1c3065ab43bf0e881d233a97c258c43a30748c824648cea47b95a222883a201d83f60f2842210494be47094f226183be48d8042831441310883a20fd8cea0748c823468b2646491ee22883be01d83ca0108e721ff83b664193d6470841207144230e883f601d8cea0748c823468b2646491ee568a05222888fa23a90a21ff81c62ec8c52108829a53b82c2279842e117e132533442f341835e3c599ea873442342881c633783ca01d86be06983b607e998266c901a0baa0b2040a1ce60a880a65443f70e880760748c82464804233a97c247b95a222883f65d283be01d92e251c8e721ff81a65d19792104c98683143f70748c8233aa0525f091ee0aa83a201d95a251c8d1a2c988fa23a90a21ff97760b386be33782ea04088165c743b708183ca0698c8a11343a333a81d23208d1a2c991925f091ee568a0523d8945258796ca5b48b360e896a23c889de2b483d25ac43a32798c66341835e3c58c9a83f438b511a04a5f341d3074a17611b838a0e8954a01d95f10e8c38a074a176116846e2e5a0aa22883b60e88076071955e13795ad0edc38a07489ca3118c1e85d845a11b8b9682aa05223a83a201d81c655795de5748bb2341a132571a1520d7a1ce3c5a11657943a3074a17611b838a3d895390e2c1d22728c4685d845a11b8b9682a88a20e8838a0ed83f601d8cde0c0967e5e643f72728c2285d845a11b969a5b79632203a0e25b143b72728c2285d845a11b88a223e88ea0da83b601d8cde0c0979a484860d0ede176116846e5b796c658c89762428c050e8c3a2074a17611b83b60efce7223f43b72fa81d10e8c1d22728c2285d845a11b8b9682a88a223a83a201d81c633783023d3890220697760f383fe408904e47fa1325d943a307488ea85d846e2728c46308845a2e5a0aa8148f6204796b258796ca2ec83563d3890222090460e8822a5b443a334189e645d8f160e6e1325a8438b07197110e0c94e81b4307243896d09bc3ca081989682d844d074c82633a81d22de9192349919a3078c22824842e3d341d3814826e01d81d20b284722c986ce308830650b95de579955e27983ca4a3430709b80760748472863811e81483020c1826e01d81d211ca18e047a052228a086240881a51c978e5e1a1320ed41d309b81d201d926a010828739a85bd074c26e01d804281481d248d829a53e839a01da1025338f160d694ee2798d0231a8935074c26e01d83a284081d20a1811d074c07665788a2074428701da05266f80fe)) (q (ReplayFast.packedGroup 6 0xc081ca656837a1e58082121860103dc0ca01d88f200799e657b88ea66283ce026833222899ba09c99ca33e81da53d822a6758d02840995a0d68f1607c89c267740bb06e8ce21af8b664d0826a42e85fa2ac8a7629f80ba08380f603e8da614584d109cc8f223e80761ff88ea032801e6628b0a409913a06e95ee0f388a20fd8b566778ab23c189a61e8874507ccc6a38d901a408904e1f98335076c07623c801e03299ba31a88ea66288fa1ff88a206986be03f831e5c38cde09c8a566778fda0bc8f064108bfe269a09667940cb3da80ca23c8bf105ace7e3cc8a821698e41032c1da0f380ca23c88fa1ff801e22881f2428816907ccf5e03288f223e87fe007813e0dc95f1032c0ca076c8f223a83a5032c3ce03281da42888f223e87fe22881c60e58b5e56741db23c83820768e6a33e88ea1f183a203290a226c83ce3d7822a07ea06e0e2995e24098b1076cf5e5e640cb23c80ca0e5839a0d140cb0e0801e23c847a33583a239a834608a80ca24081f2406870682c919e86e8d0e0bd81d907cc8f20f3838233588a20ff81f20bc8f060498746554909a2b3861a7889e1e3ca9799076d09a34381da33c438323a88f20e983ce0e090a223c88fa1ff801e22883be05ac1c605a813d0efd6aa0e0c8f223a83820e9cf5e66343830e088f223e87fe00783a604f83732dc83710e9c8f20e8839a0e58e6a25580c90e8cf5e4fd439b33588f223e87fe2c287062d787190e5cf5e673438f10a8f4d0e2cf5e2d199d90e0c8f20d1cf5e57c43372ec83021369172283838d0bdcb462d782f50ccd2be01d93f10c7c6be03f8b6e0ba43075e5807658b42f75e2907e5e342c33a492890aecc4a1bc427f0f2834d081c4aa1298b4a4eb41f307c89b107ec3824d1804107cc3ce43841db31695dd074c7a284341cb37d90c105ac1a62dc8f7d055c33631d87c9032c22a0d1401f2098cee00780ca07288a20558c8268995a2610816a07488a2072801e33b815656881f2076820684c81fa01d927e09f82ba50d94ce81182c10aed982811995109fccee49f8042228801e07c815608195a20f28ce207280ca6898c82610816a2618b2601d8ac62be949a409913a2ad8a764f5a0c507cc156320801e33b95a203281ca2289a26610816a01d827e07c978d09fc01e032815668988a20728cee5688c82610816a2c182062c98f3a2ab420722881ca00780ca0559a2633b95a2320984205aa13207e898601d93d20b899ce653978a811a0c665f41fb0558c820078cee56880ca07288a2689984205a807664094be12381f32e081d33ce8d1105ac076071816a0f281da47081d252f91c612390262e0913a0e298fd05ac0765e68b060c1415705580cb007807607288a205a8cee23a88fa0da99ce66381f20f395a25be95f203299be0fd81c507cc8ea05a801e01d81ca22899ce53e81da6638b665e683ce4c38a7628e99d9076c3ca01d99ce53e831e471901a82c83964d1998e873995d05ac01e076801e05a83ca01d81ca2288cde07c8c8233b88ea23e9842568836a2c98afa07e901a409a0b244e82061d58ab629d827e49f997a873957109fe1320bd420765fa1ce08141f33148bca007816a103807607288a20ae8cee23e814e0da95520cc81ba23495de2d589aa380875607c91362e2904209f433301d88d257842bb0078cde05a840e01d81ca228847233b88ea23ea0866c2836a2408afa20695e2118942d05ac01e05a81db64681c505ac16a60681ca007807605a8d925e28bca228955e33b88ea23e814e5dd836a1ef83bd05ac01e337807607281da5e282ba33b88ea23e97760da89b6409913a0e293420aa8a7605a41db689801e01d81ca22888fa840836a2be833250b81da533433328e88fa0da833200781ca228a10233b8cde01da1be2558c2230f8c2e3d498421118b260f1949a409913a0e6939e579439b526902241380760c091fe6548a761014333007807607288a257888fa840836a6538afa07641d301d81d10c7c07628f94f90bdd9828739951081e132653416b49f978d007cca6007415784c8821007c156007a13233b95a22084157055868a0819466072801e08181562b188a205a831e5b796320bd96c50c7c20684c96ad05ad4660c797025b7969a6898cee5b1954a2d986ca241896e0e990ee43d96f242f90ce451904e49f816a5c2431f84096ad081c1561a2801e08181ca3d896ce5a296b20c7961e81183990c7d68a84096a2689953a0d692aa4ac925e27084bd0bdc6ca61e42072b1815720982f651985ca00781ca23f8cee23d82ca2c982f6055831e27783965c296de5ab890e081431f33b88f658c42f720982f63d894510bdc5ca00781ca23f8cee23d82ca2c9815606b8f6258786be25083963d496d239e9361055c1ca5c081ca007968e3d896ce458892258996a6247a0465ad401f12881ca007a18e33b88f21899b0a3498e7a2c981562e282f60cc831e5c48f6204743335b48f625c2431f26a83310bdc31e5b241573a48ba1) (ReplayFast.packedGroup 6 0xc9433700e91890ccc03a80d432b00ea02508bc03a362406300e806107aceda5f241e73a59b9906fd09a66e8b3e675419756f970e53d40ff74285d66f540f779385f271740872868125016c0f67049e69011cca601683a2011405b3da804701180763d892c1011cca6360849e35784aa4fa935e0078086016804607992e208b80fe4eb81964e381fa3c3419781193f503fc01e2509511016cca6007935e127805a00d84aa0ce81960118471021cca64fa808632993ea007935e12984aa07a80fe06f890222393ad07ac46607941bf329935e4aa88b6129805a00d84aa49a833a06f80ff329926a4d792aa1f393f5021d2e2011cca64d7805a00d81e6114833a4aa801e127803612a8046116845248d926a0bf81ea81493c605280fe0219b121d49b1507ac49e00d805212a82e207a81aa6f59bde1d49be1079e18e007849e016803612a834a079876d042c4a61278aba04241e73608d5e3c3405f64380765a5405717c9e4900ed672266803a31ca18e21783ae3dd404333b927d00ec05e010803a35d8d7e361805635a8d5a38c8cee0cd83320ca8b7a39c81e60d98d250cdccee40743335028f624f4405f3568d6a3618d7e35d8e320108cee49f8e1e329836e01d93fa4f28e022d5805e071816a45a8eda52c8331017c99a00e805e0cf8336071830226a9d890dbd2c63d892b10d9c2a209e84cd0cdd26e01d924d0ccd22601d92390cac04226689a261543237959e6a1d99d0d0c7cada813430f121844107ed10a0db81fa3578d821fd42fb67280765bf42f701d96f507ecc7a26181f90bad98e01d96c50add30201d928509cc8ca22c88be5ac426b6fc9bfa1799be9089d8de4da8d35086c3ca432a1b9084c35e41ba11107cccf64c741e34628f4d068cd561d040ef2d18b72517401b006841609c807608181a20f7894603b8bba31e8f5286a89861f689d903bc1c631282ea1058d0a09c81a25ef859607f80763358b7233c91ae3f8844e1ff8f5e39c80ee3d941a3006841601d83a5006c41601d83a2006841608481a20f380760b088b60788396471870646795aa31793fa27041e31058269006cd0a1058212068a10209c8c7a089836601d82c204f88b61128bce24c801a29480020c883b220780621bb821a0ad81e207c421306890a209c41a308482ea3428416089807607182c20688e720e542eb3d782ea105807653e42eb5aa827109acd0a39c822720c81b25228001084cf5e1058d0a0208002522821203bc23e10582723358d0a01d99e239c99ce06a822631295aa32191ae2058fe227492fe1b1826a03b92922698cd1089d9ce6788d0a0ae970e33c919e44c875666f42131058d0a020800252282720ba8d0a04f8366112a10e089832a010895608442eb39c80823428002105807667899ce66f8b5e11d82d31a0919e0fc91321d5422708984350b3c69e3d042c33d799110a1c8ca2594273105872610582720a18d0a01d834604f8e72074839647a81c50a1c286105807684081d207182ce64e8076105828609c808239c81d207183020e586820b083a22c38e6e3e08ca10b3cf5e65742c33d799bd0a1c41601d834509cc08225a807610587fe0208d0a00088ba0e9426b2d890b9080ca5a0808d3d08ac55e5df420f313936507cc0820f041db32982cd074c0823b141cb020893906cc08223f419b2b88cb5027c082027416b0078d71038c30e03840170058f71049c5420b440fb1318dcd03dd8ba1cf40cb4b498c1020c08200780ca23c80bb0d896d9020c8f201d80ca007808242899de33788ea66288fa1ff80f653d89b64098fde44e80ba6728b664d0844e29c8a7607f82c267540bb23c88fa01d87fe032801e03d94f602e809a0cc88a22dd99d62d383b60a1979503dc08202e801e23c80ca23a807666288fa1ff81d25e580f66728b0a406a0b2873880265640f703288f2007807602080ba074979604e8c8642899de6798c523378bb223a998a0f388fa1ff93e64fb88a22e4822a6758802656a1ce10b903627889f627c870681e8a5e10083fe26981b206682fa2f58f863b88ede05a8d4902ec0ca01d88f2007808242899de33788ea66288fa1ff99ba03e99ca03d80b903ec1ba10f8b0903dc0ca23c801e01d80825aa979667999ba42899de3148bb223a998a08a99d6279842e03e40bb53d86be5c382ea040881660c408300780ca23c807657b80825e580ba03d80fb84c995903dc8f223a80ca007807666288fa1ff88a2244a1ce206903667787060498b0a67240bb00788f202080ca01d979623a998a23e87fe02e99ca2c2901a82ca132873995902ec01e03288f201d95ee66e8c6a02097960d588ea6628a9a33e81da53d822a67589e62cfa1326568912873903a45f9042413906a6798e023c58be64308a2246f87d5020c01e23c80ca01d95ee23a998a23e87fe228874e10380f602099ca33881ba2c290263f7908e44e80ba53d837e4c94083032807623c801e679895657b88ea66283ce026833222881266778cde))) (q (q (ReplayFast.packedGroup 6 0x54485161ca83990d2cb4e2db99b102dd4ce12094f2117947253ea046536945248d834a1f380b631e89860db434b48d89020d24483117947253e94ce81194da0d794520f2874e3b98c52470871622888ca2408f4e3c685c9117c4821369452689845d120c4da31c848250380b5120c48284094cd120c4da0e187c21c78169117d4f204f80b605a8eda5f5845d10ec402101431318f8631025c09616e42832be82810b3c482089428351481ae5b3414712985c21594107224864622640fb03e84ea5e6891265740f303c8ada03c8cea329a04e3498c22320829e86f847103cc0f2628829e85a40fb13a998d03cc2a662840df18a80aa17b85f26a040db0a0961502dcca650b80765094017005857616a401715d8016019c44e10f401715d8bba024a0f232f874e02087aa1e387ae10f80b6004889a019807603680de6b28dc66919ac669880163678ca660b81ba0b699b604189b9037c0762ee85e222e9a4a68b8bd2329998502dcdc210f841600b8cbe1308646224406737084160198cbe2ee809283c8496168889a02d9aca3719a466b19a6200589965ba964e05882da03c81060c440b72ee85e26929a2e6939a422f488425af40932ee809202080b612882cd024c0b62ee8dce037858602440df02d8ca62ee8dce30a8c1a10e84a2112881616080de0518a6a03e8b8e121443b02d8bba0b3caea37340df30a8c1a2e4931902dc0b61eb80b602097a102dc0de02d40db6999a4e0fc9ad502dc0b63068c2a2998cae0b340b73068c2a2998a5e0368a0a01e8db610e80b612f450316085010a6c0120a69a461749a3d0a6c5e21759ab503ecbba30a8c1a68c9a7217885ee0049a6e37080fa17f864a6849a52090829a15f8c8d0a6da1269d8c2a3069a7a2998a1a0a646631769a3518ac62a02a463f21385d617b9f2d18cc84e1749c5117adc5a17a9c9d18ada3e1799a35188df7617c9e61187dc066fa87626fd45af7cc85ae7dd40f729b80f617885da70b461b1fe8eae37e460b1829e09185ca1e2859cb103bc61603b8b4e5c1461703b9461183ddda78185da76b406330c8c2a2f18061063c18e183460b6329dde70085da16a9db1015cdfe01585e2182461336e9339183dbc66f085da6f3460b1769c29180cdba05a45fb3839b7d17dccee3f3984117ac5d271e442316f9689104cca664240570159c59068c412108803206845cf2b698a1172c63623145c747391661d545bf01d8f625a645a732989fd056c08205640e31b880e10e2c0820e2440b07196bd092c23e0928076102415b056818914fc5a66dd40eb66f80765bc406303a8061092ca2a2fb415b1c88b2d04bc12e003824a0569b0104bc53e04b45b720b872220a45b31799ea9169c5e66ce459b1799ea509ac59a09a85ee2bf459b09a9de217c9d9d165d6de00699e50ecdac2331415b18f8159080c946080427309c854222e88aa5a240e70ec80e5163d95a00696a1136d4f600694510ecccf6136425720788220ec859d092c2560929ae914fc25214f412f57e826604b424711f82450c8c3221639d421d89d55163c75e22243d72b38bad091c24634c9d050bbcad6480407b2ba8082011807a3ce83fe230838101ee1320208ac601e80461ce804e0bb8f3e0e08e920f5458b1629eb279d8766747458b1629fc21d79d95162c7621dd9d5d15bcb5e2fe456b2d599b9159c336584455f2d78b460bd855d154c5526758b4e53d45532dc8b4653b43b706f80760ed454b157854a2cc8551157cb5e2d199c1154c01e15199d5152c01e67285473da80760078f625c5405f020801e151882601745470208f6a20982c1150d68601d98ed14fc63e57e824271d452f66280765b0442f10b958e5b643b70ed97062cf96ed0edcb6a2d196e507cc5ca07c436b17283b5032c5ca032403b00e8369145e25e0da439f172839d142c5ca1b94503172878513fc5ca3a744fb1728d2d0e6c39a0da44f723b83690e0c3820da44f32398369137c5ca55944db17288a5126c5ca12644d717297ed039c5ca03944cf1728ca9061c5ca06140171728015131c5ca1ac44c317292d112fc5ca42244ab17295950f9c5ca0f944a3172a069123c5ca5f9447b1728f8d11dc5ca84b446f1728ff111ac5ca35e44631728589114c5ca3cb444f1728f71112c5ca834418b1728189111c5ca1e64443398836910fc6220da443b172850110dc61e0da442f172a02d108c5ca13d441717284f9104c5ca13c44071b6836907dc5ca07d440317285c50ffce6e0da41b317281b10cac32a0da43f736f8efe3fe43df3b691e10f5ccc68468a950f0c0120f085d21739a850f0dab61769a810efc5ca85343a70e985ee1749ae50e9c3a66ba43b738ba0522a443a71789b5907ce05239d403b00e81f1078c03a078419300e81910e8c03a368439b00e86310e5c03a16f40e300e80e10e2c03a212438300e895d0dec03a81b437300e93950dbc03a831436700e93210d2c03a479402300e80210cfc03a85f433b00e8e810c9c03a) (ReplayFast.packedGroup 6 0x79f750ebc01e7bb43a30079c990e3c01e6bb43570079bf90d1c01e7a2433b0079b950ccc01e732430f0079dc10bfc01e6d342ef0079b210b9c01e71a42d70079b6d0b3c01e73942cb0079cc506fc01e6f340f3007888d03bc01e7af40e70079b5d026c01e6c1405b0078cfa0cc8efa3d0400701a80062ba809a25e8059026d5f601a40830079fde7d585da7ab406b0078e6a39780022ba8cfa3d08efa01a870e554833207c80e60a0406b0078aea01a80ee186406b01a8aea020828203c801e06f80563d78eae0268b9612c41bf0a7a17603940f3020828239a8e5e2ba931207c80e73d78099020c01e397800233e8f420dc8efa01a8e6a2ba83363d2870e0ce80822b68ae20a5829e03c8a620d881be183408300780023978cfa3d083721c38aea0b9801e2ba806a0ac87b101ac06a0008aea142838901ac01e01a80022ba811232388160b3a1be2558c3e3d486660c3406b39a80022ba82d60bf80820b280e60e2806a0bb42cb0b582c90bfc2d62b682c90b5c2d648a98410b5c01e8148e6a2ba8ada0e595520a080563d88e024f142270079e0503bc01e2b68111020c01e00484ae1788661000c002001897a0008aea57d8059000c01e2ba80ee0448ada39aa132020822600780020398271089cd2a2084083007822603b81122b68aea0b28081089c01e2ba80ee0f081122338d3e09c8e5e0118e6a0cd8ada33e838e349804d03be13203b86e220740ef00782d60bf80462ba82263978e6a2b68336183835603b42d700782fe2ba834634f82d50d1c2fe0d1847d0d5ce9256e865e3d543472baa132007829e0ac84b220785923ab80550bfc04605a8e5e13642e70078225069c1a618942d709c80010b0d80e01d96410a1cb4e0b542834fd80764b0426f3668536211426b09a9d923ae9d5109acea63a89d49095c01e36c424715d8c8e10d422f2bc8d95080ca162a884565d441e315d8415076c0c218b40ff1e380fd072c0765b841b3007a0aa00041a785d861205a41972d3826d036c0da628850a0e840db007896a06580da01d847e06c828206988161318c8e6fc41b3065847e06c83a1069c01e065847e01d813e0699bfa23282c264341b3007849e1298225065c16a36e80e70078942544836d036c0da039840e11c9531039c01e0368076277816a25a8eda11c955e5d9a18e0d69bb607640db007848604f820203983062dc8cd601d955e0698d0e467870603681960c090fe07641973358d0e468904e318807646583c607294ae5d940e703980760d195ed039c13e069848601d819607881b20bc83020bf99de6438cf63c180e5078cc6e67941b352e819602683ca04f807647e83a267241970d583ca04f81a63358c6206583fa12291964088252885419701d82fe0b0830204dc076074811d039ca9e2ff929a06583d66ff40db01d974a0bf828502ec01e4d5801e12085e617b9c25027c01e11f8269020c47e016407b0079e09017ceda679805e39a8f023bf99ce64499e22d78ae65b7405f00793f600085965e6805e35896de01e99e23c1803a232991101ec5965e6805e027808201e409f5e696de0f28e463c8995e0d78c366798f52240834e2c98b5e2d199ce85e9635017d3f60cd808201e805e67840830d7a132657407b6798c4a3d389023b6807a64487165b7407b3d293f60d9405f4fd833608b8e8e3d2405b00787ed013c002007c82601e801e020804e3d484523d3404f01e894206c401f01e804e3cf8f3a209809e04d8082011805e06c89de20880ba3c68f1e0cc88f60078f522198246169863a0ac8059007c82606c808201180ba3c68f1e0cc89de2088256007804e4ce84fe36fa0163a48b9d013c82606c808202e8f220118f1e3c6833230b8f3e3ce88f62508f5239184fe03688761d092320138e922a540db3d4801e0d888260208f22208825630d809e04d805e227858a0918cc215285a62c5828a03640bb83881e1027c826020804606c80ba02780e621b8e6a0de40bb3ce808206c82e627788220eb80ba277825604d86e246040bb017851618781a600780b9145c1b22778515095c082207413701e8f3a209813606c41e320981b104dc1e20028135078c13621a81e104dc9de172886a020881e20885ea04d825619c8f5104dc87221a8f525d68672091813616745eb21a936d172c0820118daa0db45c3308a1f916ed0de11c45a30ba88ba22a96dd091c05e0078245078cdc21278e5e078422f3bd8efe08b418b2cb8189160c5ea20d887915ac56a16085ee1789dc9160d8aa778456b6299bf10c2c30a07145672d78569156cbba2df45533d796d90b9c0820b988664778f4d151d6a25aca0465874517017854602d40af02b97110c8c95252041a367380765c040ef03b807615440ff1f8855a068405b016832221487621d980fd13acdba0de44db36e837a0cd8d4102ec0ba0d88bf102ec01e02e428701d81a60a183fa0f2974912fc0f63a58055083c7561fa820d125cbde81c984d120c62271d439b2508082)) (q (ReplayFast.packedGroup 6 0x329926a4aa806a3e482e107ac16a36e81d20118395006c01a04acf6204a401b32980ea07e845e07a96b2006852e1168c3a840816a0ba8a4e863a17666099363b695d2047835265f41fb329820603a81fa07fc13e00941fb32996b2006852e33ba10205a82ea64d8eda5f095d28488f96380920e2f9412b329807604a82825c5819f05a8dba0e540eb32980ea3d8819d07ac7b600941cb3b68169067cca600996ca4f1813e84c816a03a997a6528dba0e582aa873a04640d98fe1c1838a0d999ae054cb0a0e0413f250811713a8169010c026329819e010813e01d98363818e2e054811633981d2568882d045cca660898262d5982e26a816a4c18eda7fc81162e29829054cca604f8076010982206798260c89482054982e05a8eda2d64153329815207481fa20741533298c72339813e01d948206783220108e2e60d8e0609281520859af9010c04206dcc7e2e69841010cca604f807606d97e2067982633883225208b6633b816a0108dba60a855a29d87122ad971e4509a26198902e55d946a0b041b7067813e3298c7e01d982660d8cee05a81d201098425be8eda071982a2c983225208c5229d8712561971e0c09a2655d419f32982b6329a1320e2881d04fd6563298f62591413b0f082d628585e904acd0a00940fb329955a2d78b6a072405f32983b5009c02639a806a0db8ca60098cfa1868aea01383620178f5e10b406b329849e1298069009c36232980266798ca6009812a84c8e9237499ce165805e5e6995e676855e1a783ca0d781c60d38dea24080fa06e84f504acca60098f524cd890237499ce165995e2d7869e5e6835e09f81c5009cf5e3298026154804e4faa13204a842e14b88b664383660e0412b32993ea013836e2508f020cb990e2328635009cca6154861a33d81c6332804e3d793ea672813a57b8302009813e067848606a83fe11083363d389020868306840858e141835a14b83ce15c402732985521868cf60718f5e04e99ca009979632983ca57b8302314a13265698721e9890224481ba13d852d009cca6154861a33d81c63d7813a57b80261a58cca04a99ca4faa1021638f8247f99d64018a7644c8ab606e81b504ecca63d7851204e83061488ca64fa8552013819e06dc3fe0e5419f329819d04ec69600981b604e89fa3a48b2104ecca60138f5e4fa813a0e094d210b413b32980263d799ca15499d61c494f604e83ca3418c861868cf604a93ea0718c522eca1326568f160d781ea40d8fe684489e2240837a36f8daa29941eb329a1326568f166758a760f293ea1868cca44c8ab606e83fe230837a1bf890208441b732985520f280261868cca3d7812a67293ea07f81b66758a7607a8e7a67e914a45591324118ab610681ba24083fe0de41eb29d861a3328f520e0890206ea21a10741b732985523d793ea1a580260138e9287d83822e1819f036842d04acca6672856e2cc837e67540270098f5e329812a0d88dd2071802633382ba01399ce66f955a0b48cf104accf618680260d88f5e017cca60174027329836201393ea37483da00981d21a2990e23283823a28329009cca6009836232599de4c183da6728dd233899e666e8e0215993ea013820e3038c0a27b89ea04a83f20fb81b606e819e3098a7a0e08ca667999ba3198bda45b8e024fb93e64fa8e8a07a932e0ca9ffa3b0a15a3b88bf61bf82dd04acca667285663a49ff67869cb60a88bad009cca60d88c9667793060f68dd2672856666e93ea6798e7a3d48f4a30d8f1e1a880261718eda0bc83021a595ee0e0932e46a812a87c84aa3f246a33298e7a0d88dd267293ea06e8381083c83e0fc820d0f6cca60d899ca3748ce267999ba3808c6615999d629d89e60f68c9686243db329836266e99d62798d022e78dd26798e0231999ca15993ea0138bba0748cf6643955222d88ca6b6852e0e089de1988e7a65697965128f160d783d91a7cca633d805e18640bb3ab80b9062c006628401f0078189046c01e04644bf00784bd15ac01e15a418f007818d0a6c01e0a640f700780f5160c01e160408b0078089037c01e03745af00785ad0c4c01e0c441070078105015c01e01541670078165182c01e182469b0079591079c01e079410b0078109032c01e032403b00780390cbc01e0cb46970078b0d10cc01e10c40ab00780a9093c01e0934693007896113ec01e13e468f0078a45144c01e144468b00787b91a1c01e201468300798c919ec01e63746630078e5911ec01e11e463f0078d4512cc01e12c4113007811118ec01e70e46330079e2d18bc01e691462b0079c9d188c01e6b4461f0079ca5186c01e3d046130079c95183c01e73745ff0079b9117cc01e7cb45eb0079f71176c01e78045cb0079ee9169c01e6b2458b0079ce1152c01e6e745370079ca1145c01e783450b0079ef5131c01e70644af0079e85122c01e6ad44830079acd115c01e6c644530079b8510dc01e686440f00788950fec01e7f743d70079f790f1c01e6e843c3) (ReplayFast.packedGroup 6 0x8864e0798549000c17636f80d64b5813a02a806200089c603a822202b8e02015400300080d607e8262275417713e80d72b381b202a4003008817602d80aa018869200090a23c1816a0e6400302d813a0188dbe1288002059818e4ce849a03584be290a0ad05dc6663ad413b02a806236f802219286062b389be03a817604e80b505dc0aa36f802218189be00886421b8844a05d40ab0188dbe00880aa03aa0f22738ace001864a190813a02d86e205dc04238b808904ecb6e0ce80d62db858903bc0ee177863902ac06236f80aa2b38a42373802218180e34ce84bd035c25209083a1018cae2066849a11b846a07e8262064402300880620298ae226b8e3e07d4063018804d031c3fe0be8b320bc80765c1406305d811a04e80c600881fa0358d6e1268de237b81de0758aca00182563598042018827a19d907a0388fcd018c06207b40d7035817703180220a881a504ec0c600880a2370813a2b68b9a4b581f603a81fa08882ea05d413b00885aa04680d63859551035c11a6108c7e4cb40c7013802203198a2035813a04a40d71af80b5031c5ce00840ab857804d008c0aa0448022087899208780ea02a80c616082660af8a1a08340c700880c603581832e6804d035c0c602a80220448dc20888259008c0aa044802203580c606080aa0b982d603a42e716b813a0af8a16083c38e17580e5060c02213f80aa16b818208780ea04e820e28582bf18485d617c423b1268e25087c0c609881fb33b804d060c02202a8112035c586112402303182be02a81120a6810a04680b212881fa83d8dce1708c760358a9e0088326060877907ec11a02a81120318ade013826282aa0f102ac0c6393823a0b9811a0af8dbe19b817e08792d6130830607e80a90c1c10a235821602c833d0bac4361698a1a18842e708e8e4e031804e2e68b9603a92d60028dbe18f8eb209942d733e82635be804d08ecdaa39380c608e82be096d2d6093cb96013423b05f84c236a817b19f8145031c0b609380c6393817e19f94d210040c702d824e0b5825a03182622b58abe0138b7a044856a0b98cc605e842608e802a1eb84750b9c16a01340c702d824e0b98112393866e095804203192d5096c48a096862d0b9c46e01384fa05a84ce39542d71af82d50a1ccfe085407b0bb807a28685d9099c2d60a183d5098c26209983c209782e5099c26609683a1098c2d60ce82620e342ab1b186ca0ba4297026833214c82c90a1ca1a17a411b298811a03a41eb2058395054c43e0ed844a05482a60a5829e29880ea07a82862859e150a1c43e0ed81520a9829e78741eb10f83b605482960a79b29054c43e112857a6be81ea72f8a6205441eb10f83b60ac9c01054c61603a40db28680e902de13211c82aa02d80da07a40b711c80b60a1832a00982aa10783060f48322873816a40d838a1c18366054830911fcc7e03a44733d880ad117c67e19981110b8d54201d82e1110c5760ed42473298245036cca6036409f329809d10bcca616e442332985450d2cca60d240b732980b5107cca6117441b3298421103cca616d427332982710ffcca615743f332985410becca60be41cf32981cd0fbcca611f43e332993d50f6cca64aa43d332992350f2cca64b843b73298c8d0e6cca6121439732984710dfcca649a436332999c10d4cca6640434f329994d0cbcca64f3432b32994cd0c8cca6536430b32994e90c1cca651c430332999050bccca667542eb32997e10b8cca657842df32996b10b4cca664d42c3329997d0aecca657442b732993ad0aacca6514428732994bd0a0cca6635427f3299765092cca65dd421b3299749012cca6012421712d859e01042130e98a1a0c4416f05b8539083c3a60b58eaa15241fb2ee809283c41a332996ba01d9981065ccde2f2830a24b412b81480e902bcca604a821202b94fa07e82ea5b783ce009828233ba132045995e24089565e6804a0d7a21240d870647181a22ba8b7a065820d084cca604a96de00981fa0ba828216888b605a83820d9991102bcca604a8212253995e2408026364979a5b781fa0ba8cee56895f2206875a02b81d264442133298282053c116009412b3298076084954a00981fa0ba828233b816a84c8eda36e839658c814e25d903681e821604a81a1085cca603a87de02b81d2208421332981fa0ba8076084820e28e963224283d23a480263208282464916a068946605a8f4a2d986ca36e838230d833654592522a34213329807600981fa0ba9a2658c8cee84c83d224295a25ab94661b2828608484ee24f4213329802605a82820e283665458381083cca65c2807667641a332981a1081c66a59841fb329828207f41eb250863610383e2218a0e20e691dd04ac076814801a58c80ea04a8b962de946646d970904acca633aa052006804a04a85be01d92c20e2412b32983921d3a176208839201d954a2e5845a58c8ca601d89de82a82ea2039711006c0263648ca604a9a2607a811e05a8dba00680ea1178396))))) (q (q (q (ReplayFast.packedGroup 6 0x4b54023017801601e863e02180be02e80ea18f81120ab8b9634582161a386724c18eb23a580226e0407b00981b60208026005807a2e5800a01f858101ec0ea005a0aa02ba0f23808079020cdc2140407f00080ea83d800a084407b000807a17b80677e780666df407b01f86166be40672859f95017c08603040570218d2600940337ab85e67e7402b370800a4b582221604017015801601a8389005c0c6015800615e8002005806a00c848e2828272128805e03a808a2af90de00a82b204f83ed00ac0c60158006282848e01780ea031802a1a6405f0318056001848e11d80962e38025015c0560178576019405f0218056005849a02a857a031803201780b213883b6010807a03a8d3a382808a05482b21a0407b015805e13883b602c857a0098b9a0268a61017c05637081e1015c0c6021803211a849a015805e0ed405700986e25be804203a8d3a3828082015405f031805e00c80861b898a212c8ba62e89b0a045813e255807a0e540c71298646053407b050881601e40bf069802502ac0a2137408b000808a01f85e2605408b02283f9017c026017846a3a4811605a8f4a1978eea136408b72f85e27d5408333f85aa020405f0178b7a009405f017802500cc0be03a80322db80b5017ce921cc984100cc03202f80ea021805e1808089017d2d6392933a2c980aa2d58b3e0178b1a2c4828a347405f0bd836100cce6a01a80be2c980860178cc2009a1765c9a0aa0a782321df837600c80b20fa80062218379017cb260178a8617d8025017c0be0358b26017839217d8a8a14680c5035c08618640c7397800610e86e21038105030d6fa00940bf0098b2685740ab2c9933a031a1f6022c0ea03e8b560be408733b802501fdcae6bd9cbe29880d901ec27200040732e080e9018c46602d402b38080ad008dfa22869f99007df922869f9d000c022007800200a8ece04682a6091404f0b480765a7402b008802a196802200a864e0138daa01e404f00780020a1811900ac01e008804e00a80d60a7851500ac002007802a008404f0008022013811a035801e008829e3a88225013c01e33f802100accfe046401f0008062007802a013807e0b28242057808601c811a12c8daa022863201e80f6076852a039408b0008072046887e008407301f801e021802a018804e0b2824202d8072008408700a8062013801e01f82ca09080b600880aa00a8062013801e01f82ca09080b600084ae0d18a1607e826203a407f021804e00a8062000802201f80b60ed80c209081ae16485620cc8ef20b3407f021802202a807e00080220468592010407f0218e4e013802a01880020078faa008852a14c84ba0ed8642193808a0a585ca14283e60578a9a093807e0eb408700a801e0188022021854e14c843221f80ed021c02a018804e007818e09080b6177800217c8da63ea802208084b201cc2b219e404f00a8062000801e008864a195804e0a380b60ed81ae02185de03b807217c408706b84ae18c80733bc859210c404f0078022192802a018800204684b2097804e02d402b008802a06f8656008802a06f807218a86663a5853501cc06200784c618e853202f802200a81be00086123ea845e14d8dde14390723e980d608f828e0438a160e8402b0008612018802200a823e0ed807203a8a1a164862901ec0064ce4073008802a08f83b62818592008802a08f83b6018862a01c807a44040730088062000801e3ea8612131802a08f83b618a80721878dba25c8a9a4bc80e101cc52a3698072134904a01ee142245856218e407314a856218e84ca419907644190ea01c8ee609b402b00880b600a80b60008022046804f1b880e500ac2b20d5401f000802204e801e03c8119007c01e0188002184812218a8a1a06080e9007c022000806200a801e01e857e0ed809a013407b0008022046844208f828e18382ce0218331007c06200a8002008824202d801e03f811a0ac807a0c38242049869901ec02202d800201e8119048c022370857e060824e08e40ff00880f315f80e70da804d007cdc2000802218181fa19186e284e824e0dd801e056844618640c302d8242192860d01ec2b201e409b15f8e2e0ea8b9a31f88d901fca161c2822d00ac0fe000809a008864219480f21558dc2105803200b802a19583b600582b2030849a4b581fa149807e84640c30ed82b20108b9203a8236382860901fc94a0fa406300080220188166051807e0bf82ee0ac809b08a811901fc14601880e6059838e0308452048807e11587aa0ef407f0f18eca00085fe3678dc2265807e0b687660268bd22a681ba0c6933a3ff854a38e8491048c062059851a00840c3018816605180221b8878e113409b00085fe0f18bd208f8162370807e0088ac244091163f08fbe07082ee0ac828a046833a026857e12380c208284162cf8af203a854a055933a8148121051c062059813b1108021035c5920ed4063008806210d81fa1938daa051818502ac2b2008804e85d92f205a4063) (ReplayFast.packedGroup 5 0x88169004c03a102801202b802a0fc8116240804e2a98031013c05e48b401300a819e00a811600e838601f80320238902253a1ba013903a413a18e004403b00e81a200a803f3a4801d00ec03a0228032002803e0218712023c4720b7408b0068039021c026020c062293407f08f839501ec40602d406f2e580b5019cb8a02d405f11680b5016c002256404b0d380765a9403f0b080765ad403b0ae807654d40330b1824900bc37e01d924900ac2b601d92a1008c366007c0020e0401b6898025005c0ea2e680b5004c07647f811d003c35a01d816a3b69bb6047400b0008ae9001c03a000c0260038002006801e3938402008802e00f80120058006610802a0528b8e07c800a36e863e1a18f2a02b402b021800e000801a0078e4e10080220ee8d21008cc7e3208275007c00600581123708502000401b001801604281fd004c0060058daa042836e0018016000846204480de0218185001c002003800605c839d001c002023800e02d8016021802201a80062b68ae22b280121358539004c46230a809200480ce2c580ea00686b6174834a120401b32f9aba6af8a120ec40030068002003801e3598189007c026006800e02198a22b68aca0c78d260128c42306842d006c02600580020448e4e00686024b5401b005800204480de021818600580020068abe037810a00390de04f809d006c016000811200380b604b8e6a05f817a0324003000800a009a0520008026127801a11d802e04f84c1006c0ea009800e02d8016006836a007401b12784e60168d620008016021870e0cd813219c8f49000c002009801a02c84ce021846e3958619006c01600c8026370829a127800e021847610580024b5a11a0069b0a045842a07a401b01f8029000c01600c802600083a6397a05203a801a01783122869552160401b009a0520038086006804900cc026028800e6288ada2b2816e17d402300398a1007c04202b86ae04085f9003c00e02180c2554400f02f80220a8800e2b880a601b8086137400f02f80220a480020a8801629880ea00785d200c8066129800d019d8162848a1e6d84033000801600785d229880ea11e800e7d59f522859b69003c0160218e4e003861a16a8a0a0dc851e04c401f29880ea00c80660079b79019ca122879b7500cca6201980e9003ca6203a8002003803201e8a166df85e66d0407b16c9f95003ca6203a8002003807a287859a007407b14f8001003ca12286800d008c022009405f36f8ace)) (q (ReplayFast.packedGroup 4 0xd480022d9801a073802206a800e01d8316086805a00183ce47e902644ea109006c00e00480760d4800200680230058301006c00e01d801a08682065ca82aa0d7880a0a04017003804600f4003009808201d800e104835202b800201e80260d081ce005984209a847e3808b567638daa3788839005c00e0098076005806637c8301004c8b60018026003804604f400f009800e00b80220048049003c00e04a4023008802601d803600c402300e802601d80220f28031008c026003847e008807261040231aa802e081802601d83e200c400f003802100dc06a0cb40230098076008802632086ce205802e0ee804a02b8042383810201d8d5e35b805200d806a03486d60cb81aa6be402f0138026018803200b800f009803a01d81d2003805684c827d015c02607183de05a404f0098076015806601383e2189836605a404f00980760138a4e008c16a0df8021013c02601580160138c1286381c5013c026015806e01d832e012c022035403b009804e0008136002801a84080262f2803a012800e0b8403b00e81aa00984f200183ce072849500ec076006837e00ac19e009401301480361b58109001c026004802a00e8e8e001403b00a801d004c01200a8033) (ReplayFast.packedGroup 2 0x2802a00980ae002800600c8002003400704f8005000c8320008421003c002106400b0f68003002802600083f61a2800e0118a32007400300081c6009800e02b9a2245b902e011813e0658005000c0260038046004811601d83520008016255830250d8219004c8ae00380760048412))) (ReplayFast.packedGroup 0 0x11ca132)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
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
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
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
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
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
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3410:=zb 8 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  intro h16 h56 h64 h78 h87 h92 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32046 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z695 u16 16),(zp true [37,47] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1442 92),(zp true [19,26,41] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z160,(zb 33 0 (by decide)),Z160,Z160⟩,⟨Z934,(zp true [7,35,38] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1572,(zp true [25,31,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z304,(m.conC 8 (by decide)),Z304,Z304⟩,⟨Z1124,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1124,Z1124⟩,⟨Z1833,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨(R u56 Z2645 56),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z472,(zp true [19,31] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1255,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1255,Z1255⟩,⟨Z2020,(zp false [3,6,23] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u126 Z2990 126),(zp false [18,39,51] [] 0 0 (by decide)),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z775 u111 111),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1471,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,20,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z187,(zb 37 5 (by decide)),Z187,Z187⟩,⟨Z999,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u127 (R u87 Z1613 87) 127),(zp true [26,28,47] [] 0 0 (by decide)),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z354,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z354,Z354⟩,⟨(R u87 Z1175 87),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1875,(zp false [5,24] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2705 u54 54),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [21,47] [16] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1304,(zp true [14,25,26] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2056,(zp false [3,17,51] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(zp false [20,30,33] [] 0 0 (by decide)),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z828,(zp true [7,19,31] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1504,(zp true [21,28,31] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,24,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1029 92),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1659,(zp true [28,31,38] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,30,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z384,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z384,Z384⟩,⟨(R u87 Z1191 87),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk45.1.2.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u127 Z2827 127),(zp false [17,29,30] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z559,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z559,Z559⟩,⟨(R Z1330 u28 28),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2080,(zp false [3,23,54] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z3322,(zp false [23,29,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z899,(zp true [7,25,47] [] 0 0 (by decide)),Z899,Z899⟩,⟨Z1531,(zp true [21,38,41] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z269,(zb 48 5 (by decide)),Z269,Z269⟩,⟨(R u87 Z1083 87),(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1770,(zp true [31,37,38] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z403,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z403,Z403⟩,⟨(R u56 Z1219 56),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u118 Z1975 118),(zp false [23,51] [40] 1 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2893,(zp false [18,20,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z613,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z613,Z613⟩,⟨Z1360,(zp true [19,21,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3382,(zp false [24,39,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z746 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1451 92),(zp true [19,28,37] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z165,(zb 33 4 (by decide)),Z165,Z165⟩,⟨Z960,(zp true [7,37,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1584,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨Z2476,(zp false [9,17,24] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z328,(m.conC 0 (by decide)),Z328,Z328⟩,⟨(R u118 Z1130 118),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1849,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1849,Z1849⟩,⟨Z2652,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨Z481,(zp true [19,47] [16] 1 0 (by decide)),Z481,Z481⟩,⟨Z1276,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1276,Z1276⟩,⟨(R Z2043 u111 111),(zp false [3,9,17] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2999,(zp false [20,23,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z810,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨Z1480,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1480,Z1480⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z192,(zb 38 3 (by decide)),Z192,Z192⟩,⟨Z1008,(zp true [11,14,25] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u127 Z1617 127),(zp true [26,31,38] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z360,(zp true [11,19] [16] 1 0 (by decide)),Z360,Z360⟩,⟨(R u87 Z1179 87),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1880,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1880,Z1880⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z512,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z512,Z512⟩,⟨Z1312,(zp true [14,25,37] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2060,(zp false [3,18,39] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(zp false [20,33,51] [] 0 0 (by decide)),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 21 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1515 u125 125),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zb 44 5 (by decide)),Z247,Z247⟩,⟨(R u92 Z1033 92),(zp true [11,21,35] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1675 u128 128),(zp true [28,35,41] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk49.1.2.2.1.1,(zp false [9,39,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z390,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z390,Z390⟩,⟨(R u87 Z1195 87),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨bk109.1.2.1.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u127 (R u87 Z2833 87) 127),(zp false [17,29,54] [] 0 0 (by decide)),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),(zp true [14,31,41] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2088,(zp false [3,29,33] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z3328,(zp false [23,33,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z907,(zp true [7,26,37] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R Z1541 u62 62),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk45.2.2.1.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z276,(m.conC 3 (by decide)),Z276,Z276⟩,⟨Z1097,(zp true [11,28,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1779,(zp true [31,38,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2575,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [14,25] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u87 Z1228 87),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1982,(zp false [29,51] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(zp true [19,21,47] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2175,(zp false [5,6,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3392,(zp false [29,30,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 13 2 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z750,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [19,31,35] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z174,(zb 35 2 (by decide)),Z174,Z174⟩,⟨(R u87 Z979 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u127 Z1605 127),(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u111 111) u128 128),(zp false [9,17,51] [] 0 0 (by decide)),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u118 Z1134 118),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1858,(zp false [3,39] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z489,(zp true [21,25] [16] 1 0 (by decide)),Z489,Z489⟩,⟨Z1281,(zp true [14,19,35] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2048 u111 111),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [20,24,29] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z820,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨Z1489,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1489,Z1489⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1020 92),(zp true [11,14,41] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1629 64),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z369,(zp true [11,26] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u87 Z1183 87),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1886,(zp false [9,29] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [17,23,39] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [25,35] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1316,(zp true [14,26,28] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2064,(zp false [3,20,33] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u64 (R u56 Z3282 56) 64),(zp false [23,24,39] [] 0 0 (by decide)),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1519,(zp true [21,31,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z258,(zb 47 2 (by decide)),Z258,Z258⟩,⟨Z1042,(zp true [11,21,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z394,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z394,Z394⟩,⟨(R u87 Z1199 87),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1956,(zp false [20,33] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [17,30,57] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [26,47] [32] 0 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1345 92),(zp true [14,37,41] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2098 u120 120),(zp false [3,29,57] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3355,(zp false [23,51,54] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 30 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z923,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z923,Z923⟩,⟨(R u126 Z1549 126),(zp true [25,26,38] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.2.1.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z289,(zb 57 0 (by decide)),Z289,Z289⟩,⟨Z1103,(zp true [11,31,37] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1784,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u87 Z1233 87),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u118 Z1988 118),(zp false [3,5,6] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2960,(zp false [18,24,51] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1388 92),(zp true [19,25,31] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,(zp false [5,9,29] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3399,(zp false [29,39,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z764,(zp true [7,11,41] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1466,(zp true [19,31,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z183,(zb 37 1 (by decide)),Z183,Z183⟩,⟨Z992,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u87 Z1609 87),(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.1.1.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zp true [7,25] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u118 Z1139 118),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1862,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1862,Z1862⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z501,(zp true [21,28] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1293,(zp true [14,21,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u56 Z2052 56),(zp false [3,17,23] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk45.2.2.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z824 u78 78),(zp true [7,14,31] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1497,(zp true [21,26,38] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 42 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1025,(zp true [11,19,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u92 Z1652 92),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.2.1.1.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z379 u16 16),(zp true [11,47] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1187 87),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1890,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [17,24,30] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [25,47] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1326,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1326,Z1326⟩,⟨(R u56 Z2069 56),(zp false [3,23,30] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3318,(zp false [23,29,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z894,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z894,Z894⟩,⟨Z1524,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1524,Z1524⟩,⟨bk109.1.2.2.2.1,(zp false [5,33,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z264,(zb 48 0 (by decide)),Z264,Z264⟩,⟨(R Z1065 u23 23),(zp true [11,25,35] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1754,(zp true [31,35,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z399,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z399,Z399⟩,⟨(R u56 Z1214 56),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1966 u54 54),(zp false [20,57] [40] 1 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [17,39,57] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [28,41] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1349 92),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3375,(zp false [24,29,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z151,(zb 31 1 (by decide)),Z151,Z151⟩,⟨Z930,(zp true [7,31,41] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u126 Z1558 126),(zp true [25,28,38] [] 0 0 (by decide)),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1112,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z459,(zp true [19,26] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1241,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1241,Z1241⟩,⟨Z2006,(zp false [3,5,33] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2971 u62 62),(zp false [18,29,51] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z688,(zp true [31,47] [32] 0 1 (by decide)),Z688,Z688⟩,⟨(R u92 Z1394 92),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2203,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨Z3415,(zp false [33,39,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 11 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z696,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z696,Z696⟩,⟨(R u92 Z1444 92),(zp true [19,26,47] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z161,(zb 33 1 (by decide)),Z161,Z161⟩,⟨(R Z957 u23 23),(zp true [7,35,41] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1573,(zp true [25,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z309,(zb 59 3 (by decide)),Z309,Z309⟩,⟨(R u118 Z1125 118),(zp true [11,41,47] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1837,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨(R u56 Z2646 56),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z475,(zp true [19,35] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1260,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1260,Z1260⟩,⟨Z2021,(zp false [3,6,29] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u126 Z2991 126),(zp false [20,23,24] [] 0 0 (by decide)),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z776 u111 111),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1474,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1474,Z1474⟩,⟨Z2242,(zp false [5,20,24] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z188,(zb 38 0 (by decide)),Z188,Z188⟩,⟨Z1001,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u127 Z1614 127),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z356,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z356,Z356⟩,⟨(R u87 Z1176 87),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1876,(zp false [5,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [17,20,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z509,(zp true [21,47] [16] 1 0 (by decide)),Z509,Z509⟩,⟨Z1305,(zp true [14,25,28] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u56 Z2057 56),(zp false [3,18,23] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u127 Z3255 127),(zp false [20,30,51] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z829 u78 78),(zp true [7,19,38] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1506,(zp true [21,28,37] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,24,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1030 92),(zp true [11,21,25] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u92 Z1662 92),(zp true [28,31,41] [] 0 0 (by decide)),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.1.1.1.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z386,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R u87 Z1192 87),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk109.1.1.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u127 (R u87 Z2828 87) 127),(zp false [17,29,33] [] 0 0 (by decide)),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z565,(zp true [26,28] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R Z1333 u28 28),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2082,(zp false [3,24,29] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3325,(zp false [23,30,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 26 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z904,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z904,Z904⟩,⟨Z1533,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1533,Z1533⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(zp false [6,17,29] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,(zb 51 1 (by decide)),Z270,Z270⟩,⟨Z1093,(zp true [11,26,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1772,(zp true [31,37,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z404,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z404,Z404⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1976,(zp false [24,29] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨bk49.2.2.2.1.2.2,(zp false [18,20,33] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z618,(zp true [31,35] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1371,(zp true [19,21,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,6,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3384,(zp false [29,30,33] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z747 u16 16),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1453 92),(zp true [19,28,41] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2225 43),(zp false [5,17,24] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z166,(zb 33 5 (by decide)),Z166,Z166⟩,⟨(R Z962 u23 23),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨Z2479,(zp false [9,17,29] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u118 Z1131 118),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1850,(zp false [3,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2664,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩⟩,⟨⟨Z483,(zp true [19,47] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1278,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),Z1278,Z1278⟩,⟨(R Z2044 u111 111),(zp false [3,9,24] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z811,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨Z1484,(zp true [21,25,28] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk43.2.1.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z193,(zb 38 5 (by decide)),Z193,Z193⟩,⟨Z1016,(zp true [11,14,26] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u127 (R u87 Z1618 87) 127),(zp true [26,31,41] [] 0 0 (by decide)),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z363,(zp true [11,19] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u87 Z1180 87),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1882,(zp false [6,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [25,28] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1313,(zp true [14,25,38] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u56 Z2061 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(zp false [20,39,51] [] 0 0 (by decide)),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,21,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1516 u125 125),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨bk45.1.2.2.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z249,(m.conC 4 (by decide)),Z249,Z249⟩,⟨Z1034,(zp true [11,21,37] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z391,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z391,Z391⟩,⟨(R u87 Z1196 87),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1939,(zp false [20,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [17,29,57] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z589 u28 28),(zp true [26,37] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1337 92),(zp true [14,31,47] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2090,(zp false [3,29,39] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z3339,(zp false [23,33,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 29 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z908,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z908,Z908⟩,⟨(R Z1543 u62 62),(zp true [25,26,31] [] 0 0 (by decide)),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk45.2.1.2.2.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z277,(zb 55 1 (by decide)),Z277,Z277⟩,⟨Z1098,(zp true [11,28,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1780,(zp true [31,38,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zp true [14,25] [32] 0 1 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨(R u87 Z1229 87),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u118 Z1983 118),(zp false [29,57] [40] 1 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R Z2942 u125 125),(zp false [18,24,29] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,38] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1383 u28 28),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,(zp false [5,9,17] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3393,(zp false [29,33,39] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 13 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [19,31,37] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z177,(zb 35 3 (by decide)),Z177,Z177⟩,⟨Z986,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z986,Z986⟩,⟨(R u87 Z1606 87),(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2485 u111 111) u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z335,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z335,Z335⟩,⟨(R u118 Z1136 118),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1859,(zp false [3,39] [46] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2677 u120 120),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z495,(zp true [21,25] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1286,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1286,Z1286⟩,⟨Z2049,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,⟨(R u64 Z3053 64),(zp false [20,24,51] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 1 (by decide)),Z35,Z35⟩,⟨Z821,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z821,Z821⟩,⟨Z1493,(zp true [21,26,31] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1022,(zp true [11,14,47] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u64 Z1634 64),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z372,(zp true [11,28] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u87 Z1184 87),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1887,(zp false [9,57] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u118 Z2770 118),(zp false [17,23,51] [] 0 0 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [25,37] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1317,(zp true [14,26,31] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u56 Z2065 56),(zp false [3,20,39] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 Z3283 64),(zp false [23,24,51] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,21,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1520,(zp true [21,31,47] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z261,(zb 47 3 (by decide)),Z261,Z261⟩,⟨Z1051,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1051,Z1051⟩,⟨Z1731,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z395,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z395,Z395⟩,⟨(R u87 Z1200 87),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1961,(zp false [20,39] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [17,33,39] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1346 92),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2099 u120 120),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3357,(zp false [23,51,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 30 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z924,(zp true [7,31,35] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1550,(zp true [25,26,47] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk109.2.2.1.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 57 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1106,(zp true [11,31,38] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u87 Z1235 87),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u118 Z1989 118),(zp false [3,5,20] [] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2962,(zp false [18,29,30] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,47] [16] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1389 92),(zp true [19,25,35] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,(zp false [5,9,51] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨Z3403,(zp false [29,51,54] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z772 u111 111),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1467,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 37 2 (by decide)),Z184,Z184⟩,⟨Z993,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1610,(zp true [26,28,31] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z346 87),(zp true [7,31] [16] 1 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u118 Z1140 118),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1863,(zp false [5,17] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2681,(zp false [17,20,23] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z505,(zp true [21,35] [16] 1 0 (by decide)),Z505,Z505⟩,⟨Z1299,(zp true [14,21,41] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2053,(zp false [3,17,29] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u126 (R u118 Z3201 118) 126),(zp false [20,29,51] [] 0 0 (by decide)),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z825 u78 78),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1498,(zp true [21,26,41] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1026 92),(zp true [11,19,31] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1653,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1653,Z1653⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z380,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),Z380,Z380⟩,⟨(R u87 Z1188 87),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [17,24,39] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [25,47] [32] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1327,(zp true [14,28,31] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2076,(zp false [3,23,33] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z3319,(zp false [23,29,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,(zb 25 4 (by decide)),Z87,Z87⟩,⟨Z895,(zp true [7,25,26] [] 0 0 (by decide)),Z895,Z895⟩,⟨Z1525,(zp true [21,37,41] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.2.1.2,(zp false [5,33,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z265,(zb 48 1 (by decide)),Z265,Z265⟩,⟨Z1067,(zp true [11,25,37] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1755,(zp true [31,35,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z400,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z400,Z400⟩,⟨Z1215,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R Z1967 u54 54),(zp false [23,29] [40] 1 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2859 56),(zp false [17,51,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [28,47] [16] 1 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1352,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1352,Z1352⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,39,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3376,(zp false [24,30,33] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z152,(zb 31 2 (by decide)),Z152,Z152⟩,⟨Z931,(zp true [7,31,47] [] 0 0 (by decide)),Z931,Z931⟩,⟨(R u126 Z1560 126),(zp true [25,28,47] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨(R Z298 u78 78),(zb 59 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1119 u54 54),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z463,(zp true [19,26] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1244,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1244,Z1244⟩,⟨Z2015,(zp false [3,5,39] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R u126 Z2978 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,(zp true [19,26,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2204,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨Z3417,(zp false [33,39,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 11 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z697 u16 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1447 92),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z162,(zb 33 2 (by decide)),Z162,Z162⟩,⟨(R Z958 u23 23),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1575,(zp true [25,31,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2435,(zp false [9,17,20] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨(R Z323 u23 23),(zb 59 4 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u118 Z1128 118),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1838,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨(R u56 Z2647 56),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z478,(zp true [19,41] [16] 1 0 (by decide)),Z478,Z478⟩,⟨Z1266,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1266,Z1266⟩,⟨Z2032,(zp false [3,6,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2992,(zp false [20,23,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z808,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1475,(zp true [19,41,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z189,(zb 38 1 (by decide)),Z189,Z189⟩,⟨Z1002,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z1002,Z1002⟩,⟨(R u87 Z1615 87),(zp true [26,31,35] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2505 49),(zp false [9,23,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z357,Z357⟩,⟨(R u87 Z1177 87),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1877,(zp false [5,33] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [17,20,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [21,47] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1306,(zp true [14,25,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2058,(zp false [3,18,24] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(zp false [20,30,57] [] 0 0 (by decide)),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z830,(zp true [7,19,41] [] 0 0 (by decide)),Z830,Z830⟩,⟨Z1509,(zp true [21,28,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.2.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1031,(zp true [11,21,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u92 Z1663 92),(zp true [28,31,47] [] 0 0 (by decide)),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2521 113),(zp false [9,33,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z387,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z387,Z387⟩,⟨(R u87 Z1193 87),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk109.1.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u127 Z2830 127),(zp false [17,29,39] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [26,28] [32] 0 1 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),(zp true [14,31,37] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2084,(zp false [3,24,39] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z3326,(zp false [23,30,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 26 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z905,(zp true [7,26,28] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1536,(zp true [21,41,47] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨Z2329,(zp false [6,18,29] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z272,(zb 51 5 (by decide)),Z272,Z272⟩,⟨Z1095,(zp true [11,26,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1773,(zp true [31,37,47] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z405,(zp true [14,19] [32] 0 1 (by decide)),Z405,Z405⟩,⟨(R u56 Z1221 56),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u118 Z1979 118),(zp false [29,33] [40] 1 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨bk49.2.2.2.1.1,(zp false [18,20,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1374,(zp true [19,21,38] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2155,(zp false [5,6,23] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3385,(zp false [29,30,39] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 13 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z748 u16 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1456 92),(zp true [19,28,47] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z167,(zb 35 0 (by decide)),Z167,Z167⟩,⟨(R u87 Z968 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,(zp true [25,37,38] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R (R Z2482 u111 111) u128 128),(zp false [9,17,30] [] 0 0 (by decide)),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z331,(m.conC 7 (by decide)),Z331,Z331⟩,⟨Z1132,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1853,(zp false [3,29] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2670,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨Z484,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),Z484,Z484⟩,⟨Z1279,(zp true [14,19,21] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R Z2046 u111 111),(zp false [3,9,29] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [20,23,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 17 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z812,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1487,(zp true [21,25,31] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 41 0 (by decide)),Z194,Z194⟩,⟨(R u92 Z1017 92),(zp true [11,14,28] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1625,(zp true [26,31,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z365,(zp true [11,21] [16] 1 0 (by decide)),Z365,Z365⟩,⟨(R u87 Z1181 87),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1884,(zp false [6,29] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [25,28] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1314,(zp true [14,25,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2062,(zp false [3,20,23] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(zp false [23,24,29] [] 0 0 (by decide)),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,21,26] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1517 u125 125),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z255,(zb 47 0 (by decide)),Z255,Z255⟩,⟨(R u92 Z1035 92),(zp true [11,21,38] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z392,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z392,Z392⟩,⟨(R u87 Z1197 87),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1943,(zp false [20,29] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2846 56),(zp false [17,30,39] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1342,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1342,Z1342⟩,⟨Z2093,(zp false [3,29,51] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z3351,(zp false [23,33,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 29 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z920,(zp true [7,28,31] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R Z1544 u62 62),(zp true [25,26,35] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk45.2.1.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z285,(zb 55 2 (by decide)),Z285,Z285⟩,⟨Z1100,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨Z1781,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1230 87),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u118 Z1985 118),(zp false [39,51] [40] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2946,(zp false [18,24,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,38] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1385 u28 28),(zp true [19,25,26] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,(zp false [5,9,23] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3394,(zp false [29,33,51] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z753,(zp true [7,11,21] [] 0 0 (by decide)),Z753,Z753⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [19,31,38] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z178,(zb 35 5 (by decide)),Z178,Z178⟩,⟨Z989,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u127 (R u87 Z1607 87) 127),(zp true [25,41,47] [] 0 0 (by decide)),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R (R Z2486 u111 111) u128 128),(zp false [9,18,24] [] 0 0 (by decide)),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u87 Z336 87),(zp true [7,19] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u118 Z1137 118),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1860,(zp false [3,51] [40] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2678 u124 124),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z499,(zp true [21,26] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1287,(zp true [14,21,25] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2050,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,⟨(R u64 Z3063 64),(zp false [20,29,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z822,(zp true [7,14,21] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1494,(zp true [21,26,35] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u92 Z1023 92),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u64 Z1640 64),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,31] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1185 87),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1888,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1888,Z1888⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [17,23,57] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [25,38] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1324,(zp true [14,26,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u56 Z2066 56),(zp false [3,20,51] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u64 (R u56 Z3284 56) 64),(zp false [23,24,57] [] 0 0 (by decide)),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,21,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1521,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1521,Z1521⟩,⟨(R u45 Z2312 45),(zp false [5,30,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,(m.conC 10 (by decide)),Z262,Z262⟩,⟨(R Z1063 u23 23),(zp true [11,25,26] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1742,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z396,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z396,Z396⟩,⟨Z1201,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨(R Z1964 u54 54),(zp false [20,51] [40] 1 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u56 Z2850 56),(zp false [17,33,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z602,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z602,Z602⟩,⟨(R u92 Z1347 92),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2100 u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3359,(zp false [24,29,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,(m.conC 5 (by decide)),Z139,Z139⟩,⟨Z926,(zp true [7,31,37] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R u126 Z1552 126),(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 57 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,(zp true [11,31,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk43.1.1.2.2.1.2,(zp true [35,37,38] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1238,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1238,Z1238⟩,⟨Z1991,(zp false [3,5,23] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2966,(zp false [18,29,33] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R Z665 u78 78),(zp true [31,47] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1390 92),(zp true [19,25,41] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨Z3410,(zp false [29,51,57] [] 0 0 (by decide)),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z773 u111 111),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1468,(zp true [19,35,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 37 3 (by decide)),Z185,Z185⟩,⟨Z995,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u127 Z1611 127),(zp true [26,28,37] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.1.1.1.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z348,(zp true [7,31] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u118 Z1141 118),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1866,(zp false [5,20] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [21,41] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1301,(zp true [14,21,47] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2054,(zp false [3,17,33] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u126 (R u118 Z3202 118) 126),(zp false [20,29,54] [] 0 0 (by decide)),(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z826 u78 78),(zp true [7,19,21] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1500,(zp true [21,26,47] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk107.2.1.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 42 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1027,(zp true [11,19,35] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u92 Z1656 92),(zp true [28,31,35] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z381,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z381,Z381⟩,⟨(R u87 Z1189 87),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2787,(zp false [17,24,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [25,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1328 u28 28),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2077,(zp false [3,23,39] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z3320,(zp false [23,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 25 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z896,(zp true [7,25,28] [] 0 0 (by decide)),Z896,Z896⟩,⟨Z1527,(zp true [21,37,47] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,33,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(zb 48 2 (by decide)),Z267,Z267⟩,⟨(R Z1068 u23 23),(zp true [11,25,38] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1756,(zp true [31,35,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z401,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z401,Z401⟩,⟨(R u56 Z1216 56),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1969 u54 54),(zp false [23,33] [40] 1 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [18,20,24] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u92 Z608 92),(zp true [28,47] [32] 0 1 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1353,(zp true [19,21,25] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3378,(zp false [24,30,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z158,(zb 31 4 (by decide)),Z158,Z158⟩,⟨Z932,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z932,Z932⟩,⟨(R u126 Z1563 126),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨(R Z299 u78 78),(zb 59 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1121 u54 54),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z466,(zp true [19,28] [16] 1 0 (by decide)),Z466,Z466⟩,⟨(R Z1253 u120 120),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2017,(zp false [3,5,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2979 126),(zp false [18,30,51] [] 0 0 (by decide)),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1440 92),(zp true [19,26,35] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2205,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,⟨Z3418,(zp false [33,51,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 11 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z724,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z724,Z724⟩,⟨(R u92 Z1450 92),(zp true [19,28,31] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z164,(zb 33 3 (by decide)),Z164,Z164⟩,⟨(R Z959 u23 23),(zp true [7,37,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1578,(zp true [25,31,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2457 u16 16),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z326 u23 23),(zb 59 5 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1129,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1129,Z1129⟩,⟨Z1841,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1841,Z1841⟩,⟨Z2648,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z480,(zp true [19,41] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1275,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z2038,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,⟨(R Z2996 u124 124),(zp false [20,23,30] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z809,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1477,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 38 2 (by decide)),Z190,Z190⟩,⟨Z1005,(zp true [11,14,21] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u127 (R u87 Z1616 87) 127),(zp true [26,31,37] [] 0 0 (by decide)),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨bk113.1.1.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z359,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z359,Z359⟩,⟨(R u87 Z1178 87),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1879,(zp false [5,57] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [17,20,54] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,(zp true [14,25,35] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(zp false [3,18,29] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(zp false [20,33,39] [] 0 0 (by decide)),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 21 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1514 u125 125),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk45.2.1.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z244,(zb 44 2 (by decide)),Z244,Z244⟩,⟨(R u92 Z1032 92),(zp true [11,21,31] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u92 Z1668 92),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨Z2522,(zp false [9,39,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z389,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z389,Z389⟩,⟨(R u87 Z1194 87),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk109.1.1.2.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u127 (R u87 Z2831 87) 127),(zp false [17,29,51] [] 0 0 (by decide)),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1335 92),(zp true [14,31,38] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2086,(zp false [3,24,51] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z3327,(zp false [23,30,57] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z906,(zp true [7,26,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1540,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1540,Z1540⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z273,(zb 52 1 (by decide)),Z273,Z273⟩,⟨Z1096,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1778,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [14,21] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1222 u23 23),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u118 Z1981 118),(zp false [29,39] [40] 1 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [31,37] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1381 u28 28),(zp true [19,21,41] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2174,(zp false [5,6,29] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨Z3388,(zp false [29,30,51] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 13 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z749 u16 16),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z172,(zb 35 1 (by decide)),Z172,Z172⟩,⟨(R u87 Z969 87),(zp true [7,41,47] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u127 Z1602 127),(zp true [25,37,47] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R Z2483 u111 111),(zp false [9,17,39] [] 0 0 (by decide)),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R u87 Z332 87),(m.conC 6 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1133,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1856,(zp false [3,39] [40] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z485,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z485,Z485⟩,⟨Z1280,(zp true [14,19,31] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨(R Z2047 u111 111),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [20,23,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z813,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z813,Z813⟩,⟨Z1488,(zp true [21,25,47] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1019,(zp true [11,14,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1627,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z366,(zp true [11,21] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u87 Z1182 87),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1885,(zp false [9,20] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u126 (R u118 Z2768 118) 126),(zp false [17,23,30] [] 0 0 (by decide)),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [25,31] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1315,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨(R u56 Z2063 56),(zp false [3,20,29] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z3281 56) 64),(zp false [23,24,30] [] 0 0 (by decide)),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,21,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1518 u125 125),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z256,(zb 47 1 (by decide)),Z256,Z256⟩,⟨Z1038,(zp true [11,21,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z393,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z393,Z393⟩,⟨(R u87 Z1198 87),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1950,(zp false [20,30] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R u56 Z2847 56),(zp false [17,30,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [26,47] [16] 1 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1344 92),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2096 u120 120),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3352,(zp false [23,39,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z921,(zp true [7,28,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R Z1545 u62 62),(zp true [25,26,37] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk45.2.1.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z286,(m.conC 9 (by decide)),Z286,Z286⟩,⟨Z1101,(zp true [11,31,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1782,(zp true [31,41,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z429,(zp true [14,28] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R u87 Z1232 87),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u118 Z1986 118),(zp false [39,51] [40] 1 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2949,(zp false [18,24,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,41] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1387 92),(zp true [19,25,28] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,(zp false [5,9,24] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3395,(zp false [29,39,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z758,(zp true [7,11,31] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [19,31,41] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z179,(zb 37 0 (by decide)),Z179,Z179⟩,⟨Z990,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u127 Z1608 127),(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,18,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(zp true [7,25] [16] 1 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1138,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1861,(zp false [5,9] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z500,(zp true [21,28] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1290,(zp true [14,21,26] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2051,(zp false [3,17,18] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R Z3076 u28 28),(zp false [20,29,33] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z823,(zp true [7,14,25] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1495,(zp true [21,26,37] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk43.2.2.1.1.1,(zp false [5,23,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1024 92),(zp true [11,19,21] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [26,41,47] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk113.1.1.2.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,31] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1186 87),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1889,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [17,24,29] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [25,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1325,(zp true [14,26,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u56 Z2068 56),(zp false [3,23,29] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3317,(zp false [23,29,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z883,(zp true [7,21,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1522,(zp true [21,35,41] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z263,(zb 47 5 (by decide)),Z263,Z263⟩,⟨(R Z1064 u23 23),(zp true [11,25,31] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1749,(zp true [31,35,37] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z397,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),Z397,Z397⟩,⟨Z1213,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1213,Z1213⟩,⟨Z1965,(zp false [20,54] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [17,39,51] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u92 Z603 92),(zp true [28,31] [16] 1 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1348 92),(zp true [14,41,47] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2101 u120 120),(zp false [3,33,51] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3372,(zp false [24,29,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,(zb 31 0 (by decide)),Z141,Z141⟩,⟨Z927,(zp true [7,31,38] [] 0 0 (by decide)),Z927,Z927⟩,⟨(R u126 Z1554 126),(zp true [25,28,31] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨Z296,(zb 57 4 (by decide)),Z296,Z296⟩,⟨Z1109,(zp true [11,31,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk43.1.1.2.2.1.1,(zp true [35,37,41] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1239,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1239,Z1239⟩,⟨Z2003,(zp false [3,5,29] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R Z2968 u62 62),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z679,(zp true [31,47] [32] 0 0 (by decide)),Z679,Z679⟩,⟨(R u92 Z1391 92),(zp true [19,25,47] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨Z3412,(zp false [30,33,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z774 u111 111),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1470,(zp true [19,35,47] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z186,(zb 37 4 (by decide)),Z186,Z186⟩,⟨Z996,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u87 Z1612 87),(zp true [26,28,41] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [7,47] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1142,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z1869,(zp false [5,23] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [21,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1302,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2055 56),(zp false [3,17,39] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 (R u118 Z3204 118) 126),(zp false [20,29,57] [] 0 0 (by decide)),(R u126 (R u118 Z3204 118) 126),(R u126 (R u118 Z3204 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z827 u78 78),(zp true [7,19,26] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1503,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1503,Z1503⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1028,(zp true [11,19,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u92 Z1657 92),(zp true [28,31,37] [] 0 0 (by decide)),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,30,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z383,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),Z383,Z383⟩,⟨(R u87 Z1190 87),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk45.1.1.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u56 Z2790 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1329 u28 28),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2079,(zp false [3,23,51] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z3321,(zp false [23,29,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z898,(zp true [7,25,31] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1530,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1530,Z1530⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 48 4 (by decide)),Z268,Z268⟩,⟨(R u87 Z1070 87),(zp true [11,25,47] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1768,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1768,Z1768⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z402,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z402,Z402⟩,⟨(R u56 Z1217 56),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u118 Z1972 118),(zp false [23,39] [40] 1 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u56 (R Z2863 u54 54) 56),(zp false [18,20,29] [] 0 0 (by decide)),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1358,(zp true [19,21,26] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3380,(zp false [24,39,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z159,(m.conC 11 (by decide)),Z159,Z159⟩,⟨Z933,(zp true [7,35,37] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R Z1566 u78 78),(zp true [25,31,35] [] 0 0 (by decide)),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z300,(zb 59 2 (by decide)),Z300,Z300⟩,⟨Z1122,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1122,Z1122⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z471,(zp true [19,28] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1254,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2018,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨(R u126 Z2989 126),(zp false [18,33,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1441 92),(zp true [19,26,37] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2206,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(zb 9 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
