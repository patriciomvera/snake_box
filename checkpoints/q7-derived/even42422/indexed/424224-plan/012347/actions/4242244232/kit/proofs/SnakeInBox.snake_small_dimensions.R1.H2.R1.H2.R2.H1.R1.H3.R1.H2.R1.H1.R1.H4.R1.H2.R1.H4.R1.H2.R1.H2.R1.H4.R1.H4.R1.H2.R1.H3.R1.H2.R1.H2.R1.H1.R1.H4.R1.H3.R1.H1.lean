import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28395 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 31769153) (lf 3589) (lf 3589)) (node (lf 25677872783) (lf 24460684316) (lf 25677872783) (lf 25677872783)) (node (lf 8201201173) (lf 15972892725286) (lf 8201201173) (lf 8201201173)) (node (lf 60999) (lf 12254120535076) (lf 60999) (lf 60999))) (node (node (lf 27017941639) (lf 198961) (lf 27017941639) (lf 27017941639)) (node (lf 5513169417) (lf 17065011900456) (lf 5513169417) (lf 5513169417)) (node (lf 8202774059) (lf 11013942417416) (lf 8202774059) (lf 8202774059)) (node (lf 47693) (lf 6908253586874404) (lf 47693) (lf 47693))) (node (node (lf 6132957785691270) (lf 221537) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14645748269) (lf 28479367232) (lf 14645748269) (lf 14645748269)) (node (lf 25684700847) (lf 8175711867140104) (lf 25684700847) (lf 25684700847)) (node (lf 60657319) (lf 6909079831214128) (lf 60657319) (lf 60657319))) (node (node (lf 7471476828873860) (lf 11564232495120) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32124526223) (lf 15348371317774) (lf 32124526223) (lf 32124526223)) (node (lf 61709003) (lf 8600948529221644) (lf 61709003) (lf 61709003)) (lf 64875251))) (node (node (node (lf 99979) (lf 206093) (lf 99979) (lf 99979)) (node (lf 26147) (lf 6556134180149278) (lf 26147) (lf 26147)) (node (lf 32930883237) (lf 16247771682858) (lf 32930883237) (lf 32930883237)) (node (lf 126615) (lf 12254925841450) (lf 126615) (lf 126615))) (node (node (lf 37558923) (lf 220471) (lf 37558923) (lf 37558923)) (node (lf 44387977) (lf 13767268139054) (lf 44387977) (lf 44387977)) (node (lf 8809037429298330) (lf 6273006981097480) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 54887) (lf 8389845516341284) (lf 54887) (lf 54887))) (node (node (lf 23794622093) (lf 204143) (lf 23794622093) (lf 23794622093)) (node (lf 31855040141) (lf 29976733232) (lf 31855040141) (lf 31855040141)) (node (lf 101059) (lf 11703822603276) (lf 101059) (lf 101059)) (node (lf 8741766846058664) (lf 8176268602279996) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 48053911) (lf 14587878473744) (lf 48053911) (lf 48053911)) (node (lf 8386960790473870) (lf 15348104454164) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 62233229) (lf 6203875992292366) (lf 62233229) (lf 62233229)) (lf 17075377129684))) (node (node (node (lf 43324037) (lf 214297) (lf 43324037) (lf 43324037)) (node (lf 24337795717) (lf 21239463966) (lf 24337795717) (lf 24337795717)) (node (lf 10915272581735446) (lf 15349722937394) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 47699) (lf 12943194355762) (lf 47699) (lf 47699))) (node (node (lf 4830535840239196676) (lf 202053) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 5370334616419582986) (lf 7191379980619828) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8201198109) (lf 5992631513925640) (lf 8201198109) (lf 8201198109)) (node (lf 27576869) (lf 8597241167111206) (lf 27576869) (lf 27576869))) (node (node (lf 46473865) (lf 215421) (lf 46473865) (lf 46473865)) (node (lf 8316454742345868) (lf 15349980363784) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8036082504795268) (lf 8385169370662924) (lf 8036082504795268) (lf 8036082504795268)) (lf 62248621)) (node (node (lf 42283669) (lf 12527362665496) (lf 42283669) (lf 42283669)) (node (lf 23802501801) (lf 29979918396) (lf 23802501801) (lf 23802501801)) (node (lf 106185) (lf 12940775290900) (lf 106185) (lf 106185)) (lf 33485089513))) (node (node (node (lf 39657095) (lf 202021) (lf 39657095) (lf 39657095)) (node (lf 24607806119) (lf 12529510149160) (lf 24607806119) (lf 24607806119)) (node (lf 65367721) (lf 16797532219452) (lf 65367721) (lf 65367721)) (node (lf 128735) (lf 5992772710976548) (lf 128735) (lf 128735))) (node (node (lf 10615529999) (lf 211285) (lf 10615529999) (lf 10615529999)) (node (lf 8245948290253962) (lf 24989696058) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 17062723127) (lf 8596412506852360) (lf 17062723127) (lf 17062723127)) (node (lf 60132005) (lf 8174891796815914) (lf 60132005) (lf 60132005))) (node (node (lf 11416121877) (lf 51182656) (lf 11416121877) (lf 11416121877)) (node (lf 14914706987) (lf 14525079255052) (lf 14914706987) (lf 14914706987)) (node (lf 11547632701049864) (lf 6908250365648908) (lf 11547632701049864) (lf 11547632701049864)) (lf 62758575)) (node (node (lf 41760395) (lf 22581628956) (lf 41760395) (lf 41760395)) (node (lf 5516420680164066322) (lf 15349719267364) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128983214411523140) (lf 8596414117465108) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 59965)))) (node (node (node (node (lf 9735) (lf 207763) (lf 9735) (lf 9735)) (node (lf 7824008820896910) (lf 24997557276) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 15717393941) (lf 14523476500522) (lf 15717393941) (lf 15717393941)) (node (lf 114393) (lf 15964972306468) (lf 114393) (lf 114393))) (node (node (lf 5921439234722948) (lf 208177) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14103629321) (lf 23110647852) (lf 14103629321) (lf 14103629321)) (node (lf 25685227187) (lf 6624300948789256) (lf 25685227187) (lf 25685227187)) (node (lf 58042572) (lf 8597103459721252) (lf 58042572) (lf 58042572))) (node (node (lf 7259959083474566) (lf 199017) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14641547789) (lf 33079360) (lf 14641547789) (lf 14641547789)) (node (lf 13150432353438) (lf 8175849306094600) (lf 13150432353438) (lf 13150432353438)) (node (lf 12674634408839208) (lf 8597929704060976) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 8139287) (lf 6556269740055568) (lf 8139287) (lf 8139287)) (node (lf 25681548943) (lf 15350787246094) (lf 25681548943) (lf 25681548943)) (node (lf 14649955909) (lf 11428945218574) (lf 14649955909) (lf 14649955909)) (lf 8813030826419378))) (node (node (node (lf 3412485) (lf 211217) (lf 3412485) (lf 3412485)) (node (lf 91811) (lf 11978412153886) (lf 91811) (lf 91811)) (node (lf 64322229) (lf 16797527500842) (lf 64322229) (lf 64322229)) (node (lf 31765077) (lf 15965777612842) (lf 31765077) (lf 31765077))) (node (node (lf 53288587) (lf 198973) (lf 53288587) (lf 53288587)) (node (lf 23800924809) (lf 17065815605294) (lf 23800924809) (lf 23800924809)) (node (lf 8740173341) (lf 8313700577454088) (lf 8740173341) (lf 8740173341)) (node (lf 120549) (lf 6274522836128806) (lf 120549) (lf 120549))) (node (node (lf 38084233) (lf 218023) (lf 38084233) (lf 38084233)) (node (lf 25413638797) (lf 28361953288) (lf 25413638797) (lf 25413638797)) (node (lf 11428729413) (lf 13078212148236) (lf 11428729413) (lf 11428729413)) (node (lf 62773995) (lf 8389848737566780) (lf 62773995) (lf 62773995))) (node (node (lf 19244814706696) (lf 7472850127589392) (lf 19244814706696) (lf 19244814706696)) (node (lf 6589010449) (lf 15350788818964) (lf 6589010449) (lf 6589010449)) (node (lf 14918915599) (lf 6626913094231054) (lf 14918915599) (lf 14918915599)) (lf 17075373451444))) (node (node (node (lf 51714693) (lf 212253) (lf 51714693) (lf 51714693)) (node (lf 8034429471640226) (lf 11842323765288) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 48064151) (lf 15972895871026) (lf 48064151) (lf 48064151)) (node (lf 48667) (lf 13081975487548) (lf 48667) (lf 48667))) (node (node (lf 27560057477) (lf 206151) (lf 27560057477) (lf 27560057477)) (node (lf 5372024291182003210) (lf 12806267106358) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5694805928496355356) (lf 6696318960945160) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 30722629) (lf 8316453383075878) (lf 30722629) (lf 30722629))) (node (node (lf 13380115) (lf 213375) (lf 13380115) (lf 13380115)) (node (lf 6589011471) (lf 16385201724424) (lf 6589011471) (lf 6589011471)) (node (lf 20746823) (lf 6626088192068620) (lf 20746823) (lf 20746823)) (lf 62233261)) (node (node (lf 42283657) (lf 20434157592) (lf 42283657) (lf 42283657)) (node (lf 46489257) (lf 31197053032) (lf 46489257) (lf 46489257)) (node (lf 105105) (lf 16239310198804) (lf 105105) (lf 105105)) (lf 65399513))) (node (node (node (lf 52252295) (lf 197927) (lf 52252295) (lf 52252295)) (node (lf 31048683143) (lf 12804404311080) (lf 31048683143) (lf 31048683143)) (node (lf 65366681) (lf 16385215880254) (lf 65366681) (lf 65366681)) (node (lf 108187) (lf 6696460157996068) (lf 108187) (lf 108187))) (node (node (lf 21378702987) (lf 218453) (lf 21378702987) (lf 21378702987)) (node (lf 6588487181) (lf 24997576762) (lf 6588487181) (lf 6588487181)) (node (lf 8471211567) (lf 6907837511914504) (lf 8471211567) (lf 8471211567)) (node (lf 27577895) (lf 6909079025907754) (lf 27577895) (lf 27577895))) (node (node (lf 4973805503337735172) (lf 51182688) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 14910508559) (lf 15350786721804) (lf 14910508559) (lf 14910508559)) (node (lf 52792969) (lf 8175025209238540) (lf 52792969) (lf 52792969)) (lf 62773937)) (node (node (lf 8194894349) (lf 23110637596) (lf 8194894349) (lf 8194894349)) (node (lf 24609384083) (lf 16247770109988) (lf 24609384083) (lf 24609384083)) (node (lf 32940337813) (lf 8174888844025876) (lf 32940337813) (lf 32940337813)) (lf 33349183)))) (node (node (node (node (lf 71301) (lf 201993) (lf 71301) (lf 71301)) (node (lf 21650550928) (lf 33062940) (lf 21650550928) (lf 21650550928)) (node (lf 10844766129644564) (lf 15349720840234) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 108231) (lf 11704633152550) (lf 108231) (lf 108231))) (node (node (lf 7048439728771718) (lf 207155) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14105727497) (lf 23118528556) (lf 14105727497) (lf 14105727497)) (node (lf 33738290867) (lf 5991119685426184) (lf 33738290867) (lf 33738290867)) (node (lf 65119) (lf 6909078220601380) (lf 65119) (lf 65119))) (node (node (lf 6581132813) (lf 209257) (lf 6581132813) (lf 6581132813)) (node (lf 25413638827) (lf 14045649868872) (lf 25413638827) (lf 25413638827)) (node (lf 25683385502) (lf 6272595201104908) (lf 25683385502) (lf 25683385502)) (node (lf 65393383) (lf 8389847126954032) (lf 65393383) (lf 65393383))) (node (node (lf 14429703) (lf 12388849969168) (lf 14429703) (lf 14429703)) (node (lf 32128196263) (lf 16797520160782) (lf 32128196263) (lf 32128196263)) (node (lf 11688645605233676) (lf 12940773718030) (lf 11688645605233676) (lf 11688645605233676)) (lf 16271059509))) (node (node (node (lf 5511685) (lf 218385) (lf 5511685) (lf 5511685)) (node (lf 5262036981152760836) (lf 12528167971870) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25414683285) (lf 15349722413104) (lf 25414683285) (lf 25414683285)) (node (lf 23368217) (lf 12255731147824) (lf 23368217) (lf 23368217))) (node (node (lf 3896777227) (lf 211265) (lf 3896777227) (lf 3896777227)) (node (lf 31317117577) (lf 12531120761908) (lf 31317117577) (lf 31317117577)) (node (lf 8202770973) (lf 11703821554696) (lf 8202770973) (lf 8202770973)) (node (lf 118467) (lf 6626778876502054) (lf 118467) (lf 118467))) (node (node (lf 21647137417) (lf 207221) (lf 21647137417) (lf 21647137417)) (node (lf 31859235493) (lf 15346759126024) (lf 31859235493) (lf 31859235493)) (node (lf 5840189336935760900) (lf 16376747056140) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 62772907)) (node (node (lf 19253271211016) (lf 19360432144) (lf 19253271211016) (lf 19253271211016)) (node (lf 8737020433) (lf 29973626916) (lf 8737020433) (lf 8737020433)) (node (lf 11759152057322510) (lf 8316450161850382) (lf 11759152057322510) (lf 11759152057322510)) (lf 65400563))) (node (node (node (lf 69127) (lf 220445) (lf 69127) (lf 69127)) (node (lf 85543) (lf 11979754331176) (lf 85543) (lf 85543)) (node (lf 48058007) (lf 14526165583932) (lf 48058007) (lf 48058007)) (node (lf 38427) (lf 16380510395452) (lf 38427) (lf 38427))) (node (node (lf 14041896524426) (lf 216393) (lf 14041896524426) (lf 14041896524426)) (node (lf 25144153739) (lf 24452825142) (lf 25144153739) (lf 25144153739)) (node (lf 49637548) (lf 5992768952880136) (lf 49637548) (lf 49637548)) (node (lf 64344805) (lf 8389845784776742) (lf 64344805) (lf 64344805))) (node (node (lf 47000211) (lf 19344930832) (lf 47000211) (lf 47000211)) (node (lf 14911036967) (lf 29972568076) (lf 14911036967) (lf 14911036967)) (node (lf 52792967) (lf 6204150601765900) (lf 52792967) (lf 52792967)) (lf 17074789935)) (node (node (lf 7610840062175368) (lf 14588955371544) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 46488209) (lf 32807665780) (lf 46488209) (lf 46488209)) (node (lf 58963) (lf 6203739358644244) (lf 58963) (lf 58963)) (lf 63083))) (node (node (node (lf 9808650761) (lf 208167) (lf 9808650761) (lf 9808650761)) (node (lf 31052353159) (lf 17065010298920) (lf 31052353159) (lf 31052353159)) (node (lf 33333799064) (lf 16385217453124) (lf 33333799064) (lf 33333799064)) (node (lf 8811378329097370) (lf 6204153822991396) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 23526186631) (lf 210267) (lf 23526186631) (lf 23526186631)) (node (lf 14641550885) (lf 26876612672) (lf 14641550885) (lf 14641550885)) (node (lf 17062196783) (lf 6697143594672136) (lf 17062196783) (lf 17062196783)) (node (lf 62771943) (lf 8316591358901290) (lf 62771943) (lf 62771943))) (node (node (lf 24333593235) (lf 10464720859152) (lf 24333593235) (lf 24333593235)) (node (lf 25682075307) (lf 16797519636492) (lf 25682075307) (lf 25682075307)) (node (lf 31329718981) (lf 8175712404011020) (lf 31329718981) (lf 31329718981)) (lf 121577)) (node (node (lf 9998691925767180) (lf 12805997094940) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 32664020627) (lf 14522670142502) (lf 32664020627) (lf 32664020627)) (node (lf 8600134121530564) (lf 8175713477752852) (lf 8600134121530564) (lf 8600134121530564)) (lf 65121)))) (node (node (node (node (lf 75399) (lf 198925) (lf 75399) (lf 75399)) (node (lf 42283152) (lf 6415121812836382) (lf 42283152) (lf 42283152)) (node (lf 47539861) (lf 15350794586154) (lf 47539861) (lf 47539861)) (node (lf 126687) (lf 13079022697510) (lf 126687) (lf 126687))) (node (node (lf 11278859) (lf 210231) (lf 11278859) (lf 11278859)) (node (lf 31317118629) (lf 12805193364526) (lf 31317118629) (lf 31317118629)) (node (lf 6697975103968410) (lf 5780425768183816) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 24202299619416) (lf 8597928093448228) (lf 24202299619416) (lf 24202299619416))) (node (node (lf 18698144586760) (lf 207213) (lf 18698144586760) (lf 18698144586760)) (node (lf 23264578189) (lf 27413495884) (lf 23264578189) (lf 23264578189)) (node (lf 17070641) (lf 6202638773266444) (lf 17070641) (lf 17070641)) (node (lf 65393381) (lf 8601228507404338) (lf 65393381) (lf 65393381))) (node (node (lf 48050839) (lf 12526305176592) (lf 48050839) (lf 48050839)) (node (lf 8386960926004390) (lf 15346762271764) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 62233285) (lf 5992632319232014) (lf 62233285) (lf 62233285)) (lf 33484564149))) (node (node (node (lf 18098693) (lf 205077) (lf 18098693) (lf 18098693)) (node (lf 5263726381305709572) (lf 12803062133790) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8597930391455892) (lf 15972895346736) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 56994457) (lf 15966582919216) (lf 56994457) (lf 56994457))) (node (node (lf 10342375949) (lf 219457) (lf 10342375949) (lf 10342375949)) (node (lf 61166217) (lf 14592710311988) (lf 61166217) (lf 61166217)) (node (lf 17070645) (lf 15964429144072) (lf 17070645) (lf 17070645)) (node (lf 117349) (lf 8315628749348902) (lf 117349) (lf 117349))) (node (node (lf 42279565) (lf 201607) (lf 42279565) (lf 42279565)) (node (lf 8316454742348964) (lf 15348369744904) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 30791801541) (lf 6203738284902412) (lf 30791801541) (lf 30791801541)) (lf 28625485)) (node (node (lf 21649239689) (lf 11565298372632) (lf 21649239689) (lf 21649239689)) (node (lf 10699422554935312) (lf 28366159920) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 62758543) (lf 11428946791444) (lf 62758543) (lf 62758543)) (lf 64868023))) (node (node (node (lf 37556871) (lf 217375) (lf 37556871) (lf 37556871)) (node (lf 5299825684777029154) (lf 7049266491058216) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 48065193) (lf 16246165788732) (lf 48065193) (lf 48065193)) (node (lf 113363) (lf 16793095694398) (lf 113363) (lf 113363))) (node (node (lf 10607664651) (lf 210255) (lf 10607664651) (lf 10607664651)) (node (lf 6556273527833738) (lf 24460705846) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8740697631) (lf 6696456399899656) (lf 8740697631) (lf 8740697631)) (node (lf 62245573) (lf 6274935689863210) (lf 62245573) (lf 62245573))) (node (node (lf 76309) (lf 42778688) (lf 76309) (lf 76309)) (node (lf 8468059687) (lf 14522663326732) (lf 8468059687) (lf 8468059687)) (node (lf 102985) (lf 6907838048785420) (lf 102985) (lf 102985)) (lf 62772943)) (node (node (lf 7616011) (lf 21239446556) (lf 7616011) (lf 7616011)) (node (lf 7933291059) (lf 14523474927652) (lf 7933291059) (lf 7933291059)) (node (lf 124627) (lf 6203876797598740) (lf 124627) (lf 124627)) (lf 65918651))) (node (node (node (lf 4758337233296296964) (lf 207147) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8104935117636742) (lf 13766476992552) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471737907) (lf 16798746208360) (lf 8471737907) (lf 8471737907)) (node (lf 25475613) (lf 8315216164049956) (lf 25475613) (lf 25475613))) (node (node (lf 27829019279) (lf 213345) (lf 27829019279) (lf 27829019279)) (node (lf 8200149541) (lf 27413485632) (lf 8200149541) (lf 8200149541)) (node (lf 17062194719) (lf 8175024672367624) (lf 17062194719) (lf 17062194719)) (node (lf 64872167) (lf 6908392636441648) (lf 64872167) (lf 64872167))) (node (node (lf 28635900549) (lf 6133644954980368) (lf 28635900549) (lf 28635900549)) (node (lf 23802498703) (lf 15346760698894) (lf 23802498703) (lf 23802498703)) (node (lf 56988297) (lf 8316587332369420) (lf 56988297) (lf 56988297)) (lf 32005804208)) (node (node (lf 10069198377858070) (lf 24192247836) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8527424074368146) (lf 14525086070822) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600133718083732) (lf 8601224480872468) (lf 8600133718083732) (lf 8600133718083732)) (lf 33342017))))) (node (node (node (node (node (lf 5637) (lf 197891) (lf 5637) (lf 5637)) (node (lf 25677344399) (lf 24981304348) (lf 25677344399) (lf 25677344399)) (node (lf 15719492147) (lf 16247770634278) (lf 15719492147) (lf 15719492147)) (node (lf 36375) (lf 12941315307556) (lf 36375) (lf 36375))) (node (node (lf 27022135943) (lf 201009) (lf 27022135943) (lf 27022135943)) (node (lf 14103629349) (lf 7049267027929132) (lf 14103629349) (lf 14103629349)) (node (lf 8471209515) (lf 5850244757067784) (lf 8471209515) (lf 8471209515)) (node (lf 24418845) (lf 8174890991509540) (lf 24418845) (lf 24418845))) (node (node (lf 7258857692533894) (lf 197987) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14642600461) (lf 17070915889216) (lf 14642600461) (lf 14642600461)) (node (lf 25684700831) (lf 8316449356544008) (lf 25684700831) (lf 25684700831)) (node (lf 8671741968485542) (lf 8175717235849264) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14592727393412) (lf 11839102539792) (lf 14592727393412) (lf 14592727393412)) (node (lf 25681548967) (lf 14525079779342) (lf 25681548967) (lf 25681548967)) (node (lf 61710027) (lf 11015017736206) (lf 61710027) (lf 61710027)) (lf 65923827))) (node (node (node (lf 99987) (lf 208141) (lf 99987) (lf 99987)) (node (lf 84643) (lf 11840989452318) (lf 84643) (lf 84643)) (node (lf 32930883221) (lf 16383600024618) (lf 32930883221) (lf 32930883221)) (node (lf 8670640303869078) (lf 12942120613930) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 40704651) (lf 210235) (lf 40704651) (lf 40704651)) (node (lf 61166247) (lf 14042147094574) (lf 61166247) (lf 61166247)) (node (lf 8809174868251802) (lf 6624850704607240) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 58983) (lf 8600951750447140) (lf 58983) (lf 58983))) (node (node (lf 38084237) (lf 205711) (lf 38084237) (lf 38084237)) (node (lf 25413638821) (lf 15343269451784) (lf 25413638821) (lf 25413638821)) (node (lf 102083) (lf 12116139466764) (lf 102083) (lf 102083)) (node (lf 29153899) (lf 8317006091683900) (lf 29153899) (lf 29153899))) (node (node (lf 48049799) (lf 19352551440) (lf 48049799) (lf 48049799)) (node (lf 90673) (lf 14525081352212) (lf 90673) (lf 90673)) (node (lf 29715958413) (lf 6626088460504078) (lf 29715958413) (lf 29715958413)) (lf 17075377129652))) (node (node (node (lf 51712645) (lf 217369) (lf 51712645) (lf 51712645)) (node (lf 24338844293) (lf 14177451678750) (lf 24338844293) (lf 24338844293)) (node (lf 10915272581729302) (lf 15349991373874) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 47691) (lf 13080633310258) (lf 47691) (lf 47691))) (node (node (lf 23257750155) (lf 204101) (lf 23257750155) (lf 23257750155)) (node (lf 5372024291182269986) (lf 7472854959427636) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 16017965) (lf 6203737748031496) (lf 16017965) (lf 16017965)) (node (lf 30726757) (lf 6697972254930982) (lf 30726757) (lf 30726757))) (node (node (lf 46482065) (lf 219517) (lf 46482065) (lf 46482065)) (node (lf 89647) (lf 15971274248200) (lf 89647) (lf 89647)) (node (lf 8036632260609156) (lf 8596275604768780) (lf 8036632260609156) (lf 8036632260609156)) (lf 31871310509)) (node (node (lf 40184457) (lf 12802240574488) (lf 40184457) (lf 40184457)) (node (lf 23802501777) (lf 28369829950) (lf 23802501777) (lf 23802501777)) (node (lf 106129) (lf 13078214245396) (lf 106129) (lf 106129)) (lf 65400565))) (node (node (node (lf 43851399) (lf 204069) (lf 43851399) (lf 43851399)) (node (lf 23532490375) (lf 12804388058152) (lf 23532490375) (lf 23532490375)) (node (lf 65367705) (lf 15350799829054) (lf 65367705) (lf 65367705)) (node (lf 114331) (lf 6203878945082404) (lf 114331) (lf 114331))) (node (node (lf 10611334663) (lf 212309) (lf 10611334663) (lf 10611334663)) (node (lf 88621) (lf 17067426218042) (lf 88621) (lf 88621)) (node (lf 8740691487) (lf 6204150064894984) (lf 8740691487) (lf 8740691487)) (node (lf 8601235784829092) (lf 8315629286219818) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 11422413333) (lf 33079331) (lf 11422413333) (lf 11422413333)) (node (lf 14910510607) (lf 15349712975884) (lf 14910510607) (lf 14910510607)) (node (lf 11547632701048840) (lf 8174887770284044) (lf 11547632701048840) (lf 11547632701048840)) (lf 16455422287022)) (node (node (lf 49102491) (lf 12392604915740) (lf 49102491) (lf 49102491)) (node (lf 5516420955041973266) (lf 15349987703844) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128138514200037396) (lf 6274932737073172) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 55869)))) (node (node (node (node (lf 34323) (lf 208131) (lf 34323) (lf 34323)) (node (lf 7824008820894862) (lf 27669331996) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8201194005) (lf 15348110221354) (lf 8201194005) (lf 8201194005)) (node (lf 111303) (lf 16239850215460) (lf 111303) (lf 111303))) (node (node (lf 7047339141565572) (lf 197939) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6587435529) (lf 23118512172) (lf 6587435529) (lf 6587435529)) (node (lf 25685227179) (lf 8172413332232200) (lf 25685227179) (lf 25685227179)) (node (lf 114271) (lf 8175028430464036) (lf 114271) (lf 114271))) (node (node (lf 7259959083209862) (lf 201065) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14645746189) (lf 33319088192) (lf 14645746189) (lf 14645746189)) (node (lf 25684438190) (lf 8386955540200456) (lf 25684438190) (lf 25684438190)) (node (lf 12673603213496360) (lf 8316592164207664) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 14430743) (lf 11976533105680) (lf 14430743) (lf 14430743)) (node (lf 32128196267) (lf 15972886433806) (lf 32128196267) (lf 32128196267)) (node (lf 14649952781) (lf 11703823127566) (lf 14649952781) (lf 14649952781)) (lf 125557))) (node (node (node (lf 5509637) (lf 213265) (lf 5509637) (lf 5509637)) (node (lf 84517) (lf 11978428406814) (lf 84517) (lf 84517)) (node (lf 47532693) (lf 14523746509872) (lf 47532693) (lf 47532693)) (node (lf 23374361) (lf 16240655521834) (lf 23374361) (lf 23374361))) (node (node (lf 53302923) (lf 197951) (lf 53302923) (lf 53302923)) (node (lf 31319216805) (lf 23386947630) (lf 31319216805) (lf 31319216805)) (node (lf 17070651) (lf 8595175556261896) (lf 17070651) (lf 17070651)) (node (lf 124645) (lf 6626366559638566) (lf 124645) (lf 124645))) (node (node (lf 23798817423) (lf 214387) (lf 23798817423) (lf 23798817423)) (node (lf 31859237549) (lf 29972566024) (lf 31859237549) (lf 31859237549)) (node (lf 13578312261) (lf 13490529011724) (lf 13578312261) (lf 13578312261)) (node (lf 62248619) (lf 8600954971672636) (lf 62248619) (lf 62248619))) (node (node (lf 9857674860046344) (lf 13763247902736) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8737021457) (lf 15972888006676) (lf 8737021457) (lf 8737021457)) (node (lf 11759152057324614) (lf 8386131711779854) (lf 11759152057324614) (lf 11759152057324614)) (lf 126583))) (node (node (node (lf 43330181) (lf 215325) (lf 43330181) (lf 43330181)) (node (lf 8033879178167428) (lf 6345166727175208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 64843443) (lf 16247773780018) (lf 64843443) (lf 64843443)) (node (lf 42571) (lf 13494292351036) (lf 42571) (lf 42571))) (node (node (lf 11839114384516) (lf 211273) (lf 11839114384516) (lf 11839114384516)) (node (lf 25144679083) (lf 7260786921075766) (lf 25144679083) (lf 25144679083)) (node (lf 25416264365) (lf 8174062599686152) (lf 25416264365) (lf 25416264365)) (node (lf 30722597) (lf 8386822127777830) (lf 30722597) (lf 30722597))) (node (node (lf 4938833749578622995) (lf 215423) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 14911036971) (lf 16797518587912) (lf 14911036971) (lf 14911036971)) (node (lf 20745735) (lf 6907563170876428) (lf 20745735) (lf 20745735)) (lf 16317982808236)) (node (node (lf 29167530633) (lf 7472851201331224) (lf 29167530633) (lf 29167530633)) (node (lf 46489233) (lf 31730778220) (lf 46489233) (lf 46489233)) (node (lf 103057) (lf 16376749153300) (lf 103057) (lf 103057)) (lf 65393369))) (node (node (node (lf 70153) (lf 200999) (lf 70153) (lf 70153)) (node (lf 24607805063) (lf 13766462832680) (lf 24607805063) (lf 24607805063)) (node (lf 65360537) (lf 16797532743742) (lf 65360537) (lf 65360537)) (node (lf 128715) (lf 8174203796737060) (lf 128715) (lf 128715))) (node (node (lf 23526186635) (lf 221525) (lf 23526186635) (lf 23526186635)) (node (lf 14642600491) (lf 14045636759616) (lf 14642600491) (lf 14642600491)) (node (lf 8471211551) (lf 8174474916549640) (lf 8471211551) (lf 8471211551)) (node (lf 31252071) (lf 8175716430542890) (lf 31252071) (lf 31252071))) (node (node (lf 4974933052512019460) (lf 10464704606224) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 14914706959) (lf 15972885909516) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 8386131443344396) (lf 31325523593) (lf 31325523593)) (lf 122601)) (node (node (lf 9996488740972556) (lf 23370685468) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25146254995) (lf 16383598451748) (lf 25146254995) (lf 25146254995)) (node (lf 29718055573) (lf 8597101312237588) (lf 29718055573) (lf 29718055573)) (lf 17076903487)))) (node (node (node (node (lf 75397) (lf 204041) (lf 75397) (lf 75397)) (node (lf 42286232) (lf 14595394670620) (lf 42286232) (lf 42286232)) (node (lf 10844766129637396) (lf 14525355555882) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126675) (lf 12116950016038) (lf 126675) (lf 126675))) (node (node (lf 7048439728771716) (lf 212277) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 23800925861) (lf 6556823522405422) (lf 23800925861) (lf 23800925861)) (node (lf 25684698795) (lf 6202225919532040) (lf 25684698795) (lf 25684698795)) (node (lf 48671) (lf 8175715625236516) (lf 48671) (lf 48671))) (node (node (lf 6581132809) (lf 199021) (lf 6581132809) (lf 6581132809)) (node (lf 23801976461) (lf 14595397822536) (lf 23801976461) (lf 23801976461)) (node (lf 8740698673) (lf 6624438924614668) (lf 8740698673) (lf 8740698673)) (node (lf 61198025) (lf 8600953361059888) (lf 61198025) (lf 61198025))) (node (node (lf 40185491) (lf 12388858357776) (lf 40185491) (lf 40185491)) (node (lf 32123997839) (lf 28361959444) (lf 32123997839) (lf 32123997839)) (node (lf 11688645605230604) (lf 13078212672526) (lf 11688645605230604) (lf 11688645605230604)) (lf 30714421))) (node (node (node (lf 9705989) (lf 220433) (lf 9705989) (lf 9705989)) (node (lf 5263726381306497570) (lf 7260508821941278) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 32932981413) (lf 15349990849584) (lf 32932981413) (lf 32932981413)) (node (lf 31765017) (lf 12942925920304) (lf 31765017) (lf 31765017))) (node (node (lf 10342373899) (lf 213313) (lf 10342373899) (lf 10342373899)) (node (lf 46486153) (lf 12805998670900) (lf 46486153) (lf 46486153)) (node (lf 16021037) (lf 12116138418184) (lf 16021037) (lf 16021037)) (node (lf 124651) (lf 6697147621204006) (lf 124651) (lf 124651))) (node (node (lf 23794621065) (lf 203659) (lf 23794621065) (lf 23794621065)) (node (lf 31855037069) (lf 14522662278152) (lf 31855037069) (lf 31855037069)) (node (lf 28642218693) (lf 16789063919628) (lf 28642218693) (lf 28642218693)) (lf 61707947)) (node (node (lf 19253271209992) (lf 20417886232) (lf 19253271209992) (lf 19253271209992)) (node (lf 8737018385) (lf 29974151206) (lf 8737018385) (lf 8737018385)) (node (lf 62758603) (lf 8386818906552334) (lf 62758603) (lf 62758603)) (lf 65400551))) (node (node (node (lf 3936775) (lf 210207) (lf 3936775) (lf 3936775)) (node (lf 7394316839) (lf 7259960408300584) (lf 7394316839) (lf 7394316839)) (node (lf 64843431) (lf 15350799304764) (lf 64843431) (lf 64843431)) (node (lf 63003) (lf 16792827258940) (lf 63003) (lf 63003))) (node (node (lf 14041895736452) (lf 211277) (lf 14041895736452) (lf 14041895736452)) (node (lf 31590275755) (lf 24460689462) (lf 31590275755) (lf 31590275755)) (node (lf 97855) (lf 6203875186985992) (lf 97855) (lf 97855)) (node (lf 61196997) (lf 8600952018882598) (lf 61196997) (lf 61196997))) (node (node (lf 47001235) (lf 42778652) (lf 47001235) (lf 47001235)) (node (lf 8468585999) (lf 14521858017292) (lf 8468585999) (lf 8468585999)) (node (lf 60661447) (lf 6274519346467852) (lf 60661447) (lf 60661447)) (lf 12886153764588590)) (node (node (lf 79387) (lf 20434173976) (lf 79387) (lf 79387)) (node (lf 46486161) (lf 15346766466084) (lf 46486161) (lf 46486161)) (node (lf 42515) (lf 6907426805663764) (lf 42515) (lf 42515)) (lf 63035))) (node (node (node (lf 9808654857) (lf 197931) (lf 9808654857) (lf 9808654857)) (node (lf 6415535501558918) (lf 22581641256) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33333792920) (lf 16797534316612) (lf 33333792920) (lf 33333792920)) (node (lf 25475669) (lf 6626366291203108) (lf 25475669) (lf 25475669))) (node (node (lf 27821153927) (lf 215387) (lf 27821153927) (lf 27821153927)) (node (lf 8199099917) (lf 14595931543616) (lf 8199099917) (lf 8199099917)) (node (lf 17062196767) (lf 8174887233413128) (lf 17062196767) (lf 17062196767)) (node (lf 64869095) (lf 8389846321647658) (lf 64869095) (lf 64869095))) (node (node (lf 28628560531) (lf 6132957760207888) (lf 28628560531) (lf 28628560531)) (node (lf 23802500751) (lf 15344344770574) (lf 23802500751) (lf 23802500751)) (node (lf 29178038921) (lf 8316449893414924) (lf 29178038921) (lf 29178038921)) (lf 62247601)) (node (node (lf 5119330265992800268) (lf 24175994908) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 6556824359486610) (lf 15347303863334) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 7755433910044820) (lf 8386819711858708) (lf 7755433910044820) (lf 7755433910044820)) (lf 65089)))) (node (node (node (node (lf 99975) (lf 199949) (lf 99975) (lf 99975)) (node (lf 18979) (lf 6555859302240286) (lf 18979) (lf 18979)) (node (lf 64318131) (lf 15971283161130) (lf 64318131) (lf 64318131)) (node (lf 114327) (lf 16377557605414) (lf 114327) (lf 114327))) (node (node (lf 11279883) (lf 213303) (lf 11279883) (lf 11279883)) (node (lf 46486183) (lf 7260785847333934) (lf 46486183) (lf 46486183)) (node (lf 8809175004832938) (lf 5850794512885768) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 52837) (lf 8175853064191012) (lf 52837) (lf 52837))) (node (node (lf 18698144585736) (lf 209261) (lf 18698144585736) (lf 18698144585736)) (node (lf 31855040165) (lf 27681931342) (lf 31855040165) (lf 31855040165)) (node (lf 21998972991536) (lf 8172963624921100) (lf 21998972991536) (lf 21998972991536)) (node (lf 31332864681) (lf 8175856285416508) (lf 31332864681) (lf 31332864681))) (node (node (lf 41758355) (lf 12801166832656) (lf 41758355) (lf 41758355)) (node (lf 8385998717799566) (lf 14522665423892) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 53840525) (lf 6203738553337870) (lf 53840525) (lf 53840525)) (lf 33484557013))) (node (node (node (lf 18106885) (lf 206101) (lf 18106885) (lf 18106885)) (node (lf 24338846373) (lf 14589757521950) (lf 24338846373) (lf 24338846373)) (node (lf 93751) (lf 16247773255728) (lf 93751) (lf 93751)) (node (lf 65385161) (lf 16241460828208) (lf 65385161) (lf 65385161))) (node (node (lf 10346576397) (lf 222127) (lf 10346576397) (lf 10346576397)) (node (lf 8174891678910600) (lf 24184389684) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8740166173) (lf 16239307053064) (lf 8740166173) (lf 8740166173)) (node (lf 28627557) (lf 8385997494050854) (lf 28627557) (lf 28627557))) (node (node (lf 46473869) (lf 211325) (lf 46473869) (lf 46473869)) (node (lf 8315629705185420) (lf 12937537026056) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 28642216581) (lf 6625950753114124) (lf 28642216581) (lf 28642216581)) (lf 28613165)) (node (node (lf 42283671) (lf 11565306236952) (lf 42283671) (lf 42283671)) (node (lf 10700453750265872) (lf 29976772656) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 27836386959) (lf 11703824700436) (lf 27836386959) (lf 27836386959)) (lf 17075645566134))) (node (node (node (lf 39654023) (lf 218399) (lf 39654023) (lf 39654023)) (node (lf 5299825134215644166) (lf 7190003980462120) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 48065177) (lf 16247776401468) (lf 48065177) (lf 48065177)) (node (lf 113355) (lf 15969267273796) (lf 113355) (lf 113355))) (node (node (lf 10607664647) (lf 213327) (lf 10607664647) (lf 10607664647)) (node (lf 8245948290520738) (lf 13768878751802) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17062723131) (lf 6907562634005512) (lf 17062723131) (lf 17062723131)) (node (lf 62245541) (lf 6626779413372970) (lf 62245541) (lf 62245541))) (node (node (lf 11415071251) (lf 25200192) (lf 11415071251) (lf 11415071251)) (node (lf 6319525391) (lf 15347297047564) (lf 6319525391) (lf 6319525391)) (node (lf 14112033289) (lf 8315212942824460) (lf 14112033289) (lf 14112033289)) (lf 62772911)) (node (node (lf 15481371) (lf 12392068042780) (lf 15481371) (lf 15481371)) (node (lf 15449482771) (lf 15348108648484) (lf 15449482771) (lf 15449482771)) (node (lf 108179) (lf 6274245542300692) (lf 108179) (lf 108179)) (lf 33752208570))) (node (node (node (lf 4758337233298133510) (lf 208171) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8104935922943110) (lf 7473128226723880) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471737899) (lf 16798749354088) (lf 8471737899) (lf 8471737899)) (node (lf 24422989) (lf 6274934884556836) (lf 24422989) (lf 24422989))) (node (node (lf 23529856651) (lf 215393) (lf 23529856651) (lf 23529856651)) (node (lf 6588484109) (lf 14596199980096) (lf 6588484109) (lf 6588484109)) (node (lf 17062190623) (lf 8597237140579336) (lf 17062190623) (lf 17062190623)) (node (lf 62770887) (lf 8175030041076784) (lf 62770887) (lf 62770887))) (node (node (lf 12389946041476) (lf 6555857423192080) (lf 12389946041476) (lf 12389946041476)) (node (lf 32124526247) (lf 14522663851022) (lf 32124526247) (lf 32124526247)) (node (lf 61182601) (lf 8387368393934860) (lf 61182601) (lf 61182601)) (lf 124531)) (node (node (lf 10069198377856014) (lf 12806265531420) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8527424342803602) (lf 15349719791654) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45639) (lf 11429486808100) (lf 45639) (lf 45639)) (lf 62049))))) (node (node (node (node (node (lf 9733) (lf 203659) (lf 9733) (lf 9733)) (node (lf 7821947101064334) (lf 14593515615260) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 7126927893) (lf 16385209588774) (lf 7126927893) (lf 7126927893)) (node (lf 6165082517612825622) (lf 13078754262052) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 20573393541) (lf 203057) (lf 20573393541) (lf 20573393541)) (node (lf 6587436553) (lf 7471891813004332) (lf 6587436553) (lf 6587436553)) (node (lf 5660817894048293914) (lf 6202088480577544) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47645) (lf 8315628480913444) (lf 47645) (lf 47645))) (node (node (lf 7259957204161670) (lf 202083) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8199096845) (lf 28487231552) (lf 8199096845) (lf 8199096845)) (node (lf 25684696735) (lf 8386818101245960) (lf 25684696735) (lf 25684696735)) (node (lf 119401) (lf 8316454725253168) (lf 119401) (lf 119401))) (node (node (lf 14592728181380) (lf 11839110404112) (lf 14592728181380) (lf 14592728181380)) (node (lf 23533014671) (lf 15349713500174) (lf 23533014671) (lf 23533014671)) (node (lf 8247326714725514) (lf 6624851509913614) (lf 8247326714725514) (lf 8247326714725514)) (lf 64349875))) (node (node (node (lf 6836920372497540) (lf 197903) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 85667) (lf 6415534129699870) (lf 85667) (lf 85667)) (node (lf 49638053) (lf 16385210637354) (lf 49638053) (lf 49638053)) (node (lf 25473621) (lf 13079559568426) (lf 25473621) (lf 25473621))) (node (node (lf 44898955) (lf 212283) (lf 44898955) (lf 44898955)) (node (lf 31317118601) (lf 14179586572334) (lf 31317118601) (lf 31317118601)) (node (lf 96829) (lf 6695219449309192) (lf 96829) (lf 96829)) (node (lf 6381115388755739682) (lf 8601226628356132) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 21647138441) (lf 207215) (lf 21647138441) (lf 21647138441)) (node (lf 23801973389) (lf 15343537888264) (lf 23801973389) (lf 23801973389)) (node (lf 104131) (lf 12253578421260) (lf 104131) (lf 104131)) (node (lf 28628523) (lf 8387374836385852) (lf 28628523) (lf 28628523))) (node (node (lf 6414433838244998) (lf 17061789073424) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8737021485) (lf 15349715073044) (lf 8737021485) (lf 8737021485)) (node (lf 31863442061) (lf 6626363338413070) (lf 31863442061) (lf 31863442061)) (lf 17075377121460))) (node (node (node (lf 39131781) (lf 218393) (lf 39131781) (lf 39131781)) (node (lf 30783396517) (lf 21239480350) (lf 30783396517) (lf 30783396517)) (node (lf 50163379) (lf 15350796683314) (lf 50163379) (lf 50163379)) (node (lf 63069) (lf 15966851354674) (lf 63069) (lf 63069))) (node (node (lf 23257750149) (lf 206149) (lf 23257750149) (lf 23257750149)) (node (lf 5372023466279846922) (lf 7473129837336628) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 16017949) (lf 6274106492733448) (lf 16017949) (lf 16017949)) (node (lf 28625477) (lf 6909078489036838) (lf 28625477) (lf 28625477))) (node (node (lf 6203464102779016) (lf 210303) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 6589011495) (lf 15972884860936) (lf 6589011495) (lf 6589011495)) (node (lf 8036632797480068) (lf 6203875723856908) (lf 8036632797480068) (lf 8036632797480068)) (lf 62245581)) (node (node (lf 29165431433) (lf 14588952215576) (lf 29165431433) (lf 29165431433)) (node (lf 46489261) (lf 29980442686) (lf 46489261) (lf 46489261)) (node (lf 105161) (lf 13490531108884) (lf 105161) (lf 105161)) (lf 65400553))) (node (node (node (lf 52240007) (lf 207141) (lf 52240007) (lf 52240007)) (node (lf 31050257063) (lf 7260785042027560) (lf 31050257063) (lf 31050257063)) (node (lf 47534745) (lf 15972899016766) (lf 47534745) (lf 47534745)) (node (lf 108235) (lf 6274247689784356) (lf 108235) (lf 108235))) (node (node (lf 10615537167) (lf 214357) (lf 10615537167) (lf 10615537167)) (node (lf 6588487205) (lf 24997560378) (lf 6588487205) (lf 6588487205)) (node (lf 17062723119) (lf 6626362533106696) (lf 17062723119) (lf 17062723119)) (node (lf 118375) (lf 8175029235770410) (lf 118375) (lf 118375))) (node (node (lf 7121152517) (lf 42794080) (lf 7121152517) (lf 7121152517)) (node (lf 8468057615) (lf 14525347691532) (lf 8468057615) (lf 8468057615)) (node (lf 31325523653) (lf 8315625259687948) (lf 31325523653) (lf 31325523653)) (lf 62773993)) (node (node (lf 49100435) (lf 12530044393500) (lf 49100435) (lf 49100435)) (node (lf 5516420955310408722) (lf 15971281588260) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 6128983214411523092) (lf 6626776460582932) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 30726717)))) (node (node (node (node (lf 4650039322884967428) (lf 209815) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7824008685366414) (lf 28476211228) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 15719492133) (lf 14523744937002) (lf 15719492133) (lf 15719492133)) (node (lf 126681) (lf 16377289169956) (lf 126681) (lf 126681))) (node (node (lf 7048438653193348) (lf 199987) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14105727525) (lf 7191378906877996) (lf 14105727525) (lf 14105727525)) (node (lf 25416263339) (lf 8594625800443912) (lf 25416263339) (lf 25416263339)) (node (lf 49759) (lf 8315765919867940) (lf 49759) (lf 49759))) (node (node (lf 74257) (lf 202089) (lf 74257) (lf 74257)) (node (lf 5406433919755634700) (lf 7473132521691208) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 25684438174) (lf 8600947992350728) (lf 25684438174) (lf 25684438174)) (node (lf 12674634408824872) (lf 8176266991667248) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 14429715) (lf 11976541494288) (lf 14429715) (lf 14429715)) (node (lf 32123999887) (lf 16247764342798) (lf 32123999887) (lf 32123999887)) (node (lf 11688645605233732) (lf 12116139991054) (lf 11688645605233732) (lf 11688645605233732)) (lf 31779413))) (node (node (node (lf 9703941) (lf 215313) (lf 9703941) (lf 9703941)) (node (lf 7125357093) (lf 6556683935967262) (lf 7125357093) (lf 7125357093)) (node (lf 64318117) (lf 15348380230704) (lf 64318117) (lf 64318117)) (node (lf 25473609) (lf 16378094476330) (lf 25473609) (lf 25473609))) (node (node (lf 7118946179815563) (lf 205119) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 44386953) (lf 17065815621678) (lf 44386953) (lf 44386953)) (node (lf 8202775069) (lf 11291504691208) (lf 8202775069) (lf 8202775069)) (node (lf 120551) (lf 8174478943081510) (lf 120551) (lf 120551))) (node (node (lf 42279567) (lf 199029) (lf 42279567) (lf 42279567)) (node (lf 31856089741) (lf 14521856968712) (lf 31856089741) (lf 31856089741)) (node (lf 5840188786643076100) (lf 15964430192652) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65920747) (lf 8390123615475772) (lf 65920747) (lf 65920747))) (node (node (lf 19253271211028) (lf 14587881629712) (lf 19253271211028) (lf 19253271211028)) (node (lf 8737020457) (lf 16247765915668) (lf 8737020457) (lf 8737020457)) (node (lf 11758050531118094) (lf 6909075267811342) (lf 11758050531118094) (lf 11758050531118094)) (lf 31254071))) (node (node (node (lf 51718789) (lf 217373) (lf 51718789) (lf 51718789)) (node (lf 8034428933981316) (lf 6415535471877160) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 50163367) (lf 16385212734514) (lf 50163367) (lf 50163367)) (node (lf 42523) (lf 15968193531964) (lf 42523) (lf 42523))) (node (node (lf 14038137640068) (lf 213321) (lf 14038137640068) (lf 14038137640068)) (node (lf 23533541003) (lf 12806283359286) (lf 23533541003) (lf 23533541003)) (node (lf 49640628) (lf 8385168833792008) (lf 49640628) (lf 49640628)) (node (lf 26511909) (lf 8597928361883686) (lf 26511909) (lf 26511909))) (node (node (lf 39660179) (lf 217471) (lf 39660179) (lf 39660179)) (node (lf 8468586023) (lf 15343538936844) (lf 8468586023) (lf 8468586023)) (node (lf 5876288089845695494) (lf 8174200575511564) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 122479)) (node (node (lf 56967833) (lf 13764321644568) (lf 56967833) (lf 56967833)) (node (lf 23801975441) (lf 31733923948) (lf 23801975441) (lf 23801975441)) (node (lf 27702431888) (lf 16789066016788) (lf 27702431888) (lf 27702431888)) (lf 17144231350488))) (node (node (node (lf 5509489161) (lf 202023) (lf 5509489161) (lf 5509489161)) (node (lf 31052357287) (lf 14178781265960) (lf 31052357287) (lf 31052357287)) (node (lf 24474898584) (lf 15972900589636) (lf 24474898584) (lf 24474898584)) (node (lf 104091) (lf 8385310030842916) (lf 104091) (lf 104091))) (node (node (lf 27821153931) (lf 210263) (lf 27821153931) (lf 27821153931)) (node (lf 8199099941) (lf 14595394670656) (lf 8199099941) (lf 8199099941)) (node (lf 17062196791) (lf 8385581150655496) (lf 17062196791) (lf 17062196791)) (node (lf 29150791) (lf 8316453919946794) (lf 29150791) (lf 29150791))) (node (node (lf 4974933053048890372) (lf 7469551592681488) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5444222897855679502) (lf 16247763818508) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 61182661) (lf 6697968765270028) (lf 61182661) (lf 61182661)) (lf 62771889)) (node (node (lf 9998687764228108) (lf 13767268129820) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 32664021683) (lf 16385209064484) (lf 32664021683) (lf 32664021683)) (node (lf 32941386389) (lf 8315763772384276) (lf 32941386389) (lf 32941386389)) (lf 6885977045520137278)))) (node (node (node (node (lf 83589) (lf 206089) (lf 83589) (lf 83589)) (node (lf 42286224) (lf 33079324) (lf 42286224) (lf 42286224)) (node (lf 49638067) (lf 15349989276714) (lf 49638067) (lf 49638067)) (node (lf 108183) (lf 12254388970534) (lf 108183) (lf 108183))) (node (node (lf 71179) (lf 219445) (lf 71179) (lf 71179)) (node (lf 44388005) (lf 12530315455534) (lf 44388005) (lf 44388005)) (node (lf 25684694683) (lf 6624438387743752) (lf 25684694683) (lf 25684694683)) (node (lf 114383) (lf 8316453114640420) (lf 114383) (lf 114383))) (node (node (lf 6581131785) (lf 200045) (lf 6581131785) (lf 6581131785)) (node (lf 31856089771) (lf 26876624968) (lf 31856089771) (lf 31856089771)) (node (lf 17071677) (lf 11015017211916) (lf 17071677) (lf 17071677)) (node (lf 33481412297) (lf 8389847395389490) (lf 33481412297) (lf 33481412297))) (node (node (lf 41759383) (lf 6556819495873552) (lf 41759383) (lf 41759383)) (node (lf 32128196239) (lf 29972572180) (lf 32128196239) (lf 32128196239)) (node (lf 62233291) (lf 16376747580430) (lf 62233291) (lf 62233291)) (lf 6705586425683814452))) (node (node (node (lf 18094597) (lf 210195) (lf 18094597) (lf 18094597)) (node (lf 5263725831013024772) (lf 12528184224798) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 32932981397) (lf 14526162438192) (lf 32932981397) (lf 32932981397)) (node (lf 56994505) (lf 13080364874800) (lf 56994505) (lf 56994505))) (node (node (lf 3896777221) (lf 215361) (lf 3896777221) (lf 3896777221)) (node (lf 61170345) (lf 7190417907938356) (lf 61170345) (lf 61170345)) (node (lf 16021021) (lf 12253577372680) (lf 16021021) (lf 16021021)) (node (lf 120483) (lf 6908253855309862) (lf 120483) (lf 120483))) (node (node (lf 38083209) (lf 215971) (lf 38083209) (lf 38083209)) (node (lf 31859235469) (lf 15347295998984) (lf 31859235469) (lf 31859235469)) (node (lf 30791799493) (lf 5851894561392652) (lf 30791799493) (lf 30791799493)) (lf 8812479994762410)) (node (node (lf 20574972553) (lf 10878095211544) (lf 20574972553) (lf 20574972553)) (node (lf 5478632320136138768) (lf 28364587050) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 62758599) (lf 8601361114520590) (lf 62758599) (lf 62758599)) (lf 65400503))) (node (node (node (lf 10228231) (lf 213279) (lf 10228231) (lf 10228231)) (node (lf 7394315783) (lf 11979762719784) (lf 7394315783) (lf 7394315783)) (node (lf 25683650215) (lf 15971287879740) (lf 25683650215) (lf 25683650215)) (node (lf 6237280849675981850) (lf 13494560786494) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 14041896524420) (lf 212301) (lf 14041896524420) (lf 14041896524420)) (node (lf 31586604683) (lf 14180672904246) (lf 31586604683) (lf 31586604683)) (node (lf 8740697655) (lf 6274243931687944) (lf 8740697655) (lf 8740697655)) (node (lf 61196965) (lf 8601226896791590) (lf 61196965) (lf 61196965))) (node (node (lf 47003283) (lf 12528168758302) (lf 47003283) (lf 47003283)) (node (lf 14914708015) (lf 15346491738124) (lf 14914708015) (lf 14914708015)) (node (lf 60657287) (lf 6626363069977612) (lf 60657287) (lf 60657287)) (lf 12886153764576302)) (node (node (lf 8141339) (lf 11840967949340) (lf 8141339) (lf 8141339)) (node (lf 12186746441872) (lf 14522669618212) (lf 12186746441872) (lf 12186746441872)) (node (lf 109267) (lf 8174064210298900) (lf 109267) (lf 109267)) (lf 33355323))) (node (node (node (lf 4757210232804084740) (lf 199979) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8104935923207842) (lf 7472853348814888) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 33333268632) (lf 16248993536104) (lf 33333268632) (lf 33333268632)) (node (lf 25475661) (lf 6907841270010916) (lf 25475661) (lf 25475661))) (node (node (lf 23529857679) (lf 207763) (lf 23529857679) (lf 23529857679)) (node (lf 14645746219) (lf 27405621312) (lf 14645746219) (lf 14645746219)) (node (lf 8470158879) (lf 8385993467518984) (lf 8470158879) (lf 8470158879)) (node (lf 61198023) (lf 8600952555753514) (lf 61198023) (lf 61198023))) (node (node (lf 28628560517) (lf 6414432739015696) (lf 28628560517) (lf 28628560517)) (node (lf 32124526251) (lf 29972569102) (lf 32124526251) (lf 32124526251)) (node (lf 31325522569) (lf 8386818638116876) (lf 31325522569) (lf 31325522569)) (lf 121521)) (node (node (lf 9998691925764108) (lf 14042952394780) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8527424343074466) (lf 15348109172774) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8600134121530516) (lf 8597925945964564) (lf 8600134121530516) (lf 8600134121530516)) (lf 33354337)))) (node (node (node (node (lf 75403) (lf 203021) (lf 75403) (lf 75403)) (node (lf 20003) (lf 11566095290398) (lf 20003) (lf 20003)) (node (lf 25414690453) (lf 15972893773866) (lf 25414690453) (lf 25414690453)) (node (lf 126663) (lf 16789874468902) (lf 126663) (lf 126663))) (node (node (lf 11286027) (lf 214327) (lf 11286027) (lf 11286027)) (node (lf 23800925833) (lf 12805201753134) (lf 23800925833) (lf 23800925833)) (node (lf 8809175004832922) (lf 5991532002289672) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 54885) (lf 8387371615160356) (lf 54885) (lf 54885))) (node (node (lf 19499129481) (lf 197999) (lf 19499129481) (lf 19499129481)) (node (lf 25412589197) (lf 28487237716) (lf 25412589197) (lf 25412589197)) (node (lf 35395) (lf 11291505739788) (lf 35395) (lf 35395)) (node (lf 65393353) (lf 8316593774820412) (lf 65393353) (lf 65393353))) (node (node (lf 48049811) (lf 12801183085584) (lf 48049811) (lf 48049811)) (node (lf 8386960926004366) (lf 15347299144724) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 62241485) (lf 6625951021549582) (lf 62241485) (lf 62241485)) (lf 33484556981))) (node (node (node (lf 37032581) (lf 211225) (lf 37032581) (lf 37032581)) (node (lf 23264053893) (lf 21231599646) (lf 23264053893) (lf 23264053893)) (node (lf 8470160935) (lf 16385212210224) (lf 8470160935) (lf 8470160935)) (node (lf 56988313) (lf 16378899782704) (lf 56988313) (lf 56988313))) (node (node (lf 4829408839209325572) (lf 198981) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 87595) (lf 17066620911668) (lf 87595) (lf 87595)) (node (lf 17070637) (lf 16789062871048) (lf 17070637) (lf 17070637)) (node (lf 30724709) (lf 8175028698899494) (lf 30724709) (lf 30724709))) (node (node (lf 23798817417) (lf 212349) (lf 23798817417) (lf 23798817417)) (node (lf 8316454742348940) (lf 14525078206472) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8036632798268098) (lf 8174063136557068) (lf 8036632798268098) (lf 8036632798268098)) (lf 12814616116631596)) (node (node (lf 40185481) (lf 11977606847512) (lf 40185481) (lf 40185481)) (node (lf 10700453750263824) (lf 28366684210) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 8389164117101710) (lf 12116141563924) (lf 8389164117101710) (lf 8389164117101710)) (lf 127609))) (node (node (node (lf 43848327) (lf 198949) (lf 43848327) (lf 43848327)) (node (lf 5299825683971458054) (lf 7471478959269928) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 65367733) (lf 16385215355964) (lf 65367733) (lf 65367733)) (node (lf 128733) (lf 16248977021032) (lf 128733) (lf 128733))) (node (node (lf 6316368399) (lf 215375) (lf 6316368399) (lf 6316368399)) (node (lf 8245123388097674) (lf 14181197185082) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8740695599) (lf 8174200038640648) (lf 8740695599) (lf 8740695599)) (node (lf 64342725) (lf 6697148158074922) (lf 64342725) (lf 64342725))) (node (node (lf 7121152531) (lf 51167296) (lf 7121152531) (lf 7121152531)) (node (lf 14910510631) (lf 15348102357004) (lf 14910510631) (lf 14910510631)) (node (lf 11547632701049924) (lf 8596687921632268) (lf 11547632701049924) (lf 11547632701049924)) (lf 62770895)) (node (node (lf 15482395) (lf 22565376028) (lf 15482395) (lf 15482395)) (node (lf 5514450355327091730) (lf 15348377084964) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109141) (lf 6907564244618260) (lf 109141) (lf 109141)) (lf 63085))) (node (node (node (lf 4758337233298133508) (lf 219437) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 86569) (lf 17065010315304) (lf 86569) (lf 86569)) (node (lf 8471737883) (lf 16386969361516) (lf 8471737883) (lf 8471737883)) (node (lf 47701) (lf 6626778608066596) (lf 47701) (lf 47701))) (node (node (lf 23529856647) (lf 217441) (lf 23529856647) (lf 23529856647)) (node (lf 14642600485) (lf 27674057792) (lf 14642600485) (lf 14642600485)) (node (lf 5733016363415919646) (lf 6697968228399112) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 62770855) (lf 8597242509288496) (lf 62770855) (lf 62770855))) (node (node (lf 14588969297028) (lf 7470651104317456) (lf 14588969297028) (lf 14588969297028)) (node (lf 25682075279) (lf 15347297571854) (lf 25682075279) (lf 25682075279)) (node (lf 8177644761352328) (lf 8598474628040716) (lf 8177644761352328) (lf 8177644761352328)) (lf 30729779)) (node (node (lf 21650812559) (lf 24444431388) (lf 21650812559) (lf 21650812559)) (node (lf 92725) (lf 15349988228134) (lf 92725) (lf 92725)) (node (lf 61017) (lf 11704364717092) (lf 61017) (lf 61017)) (lf 62017))))) (node (node (node (node (node (lf 5639) (lf 206083) (lf 5639) (lf 5639)) (node (lf 7824008820896918) (lf 24989692956) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 15717393957) (lf 16797526452262) (lf 15717393957) (lf 15717393957)) (node (lf 111315) (lf 13491071125540) (lf 111315) (lf 111315))) (node (node (lf 27022135941) (lf 207153) (lf 27022135941) (lf 27022135941)) (node (lf 14105727527) (lf 12804941181996) (lf 14105727527) (lf 14105727527)) (node (lf 5660817894048289818) (lf 6272457225279496) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58043085) (lf 8385997225615396) (lf 58043085) (lf 58043085))) (node (node (lf 7259959083474570) (lf 207203) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14645746213) (lf 33317503040) (lf 14645746213) (lf 14645746213)) (node (lf 25683648159) (lf 8597924335351816) (lf 25683648159) (lf 25683648159)) (node (lf 12674634408839240) (lf 8386823469955120) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 77335) (lf 6415532250651664) (lf 77335) (lf 77335)) (node (lf 32123999911) (lf 15349981936654) (lf 32123999911) (lf 32123999911)) (node (lf 105037) (lf 11291506264078) (lf 105037) (lf 105037)) (lf 64874163))) (node (node (node (lf 68101) (lf 206095) (lf 68101) (lf 68101)) (node (lf 87715) (lf 6556271619103774) (lf 87715) (lf 87715)) (node (lf 49638037) (lf 16795916888106) (lf 49638037) (lf 49638037)) (node (lf 23374409) (lf 13491876431914) (lf 23374409) (lf 23374409))) (node (node (lf 44899979) (lf 219451) (lf 44899979) (lf 44899979)) (node (lf 46486181) (lf 23379083310) (lf 46486181) (lf 46486181)) (node (lf 8740173357) (lf 6906325683415048) (lf 8740173357) (lf 8740173357)) (node (lf 118501) (lf 6204154091426854) (lf 118501) (lf 118501))) (node (node (lf 23794622089) (lf 209263) (lf 23794622089) (lf 23794622089)) (node (lf 31856089765) (lf 15344343197704) (lf 31856089765) (lf 31856089765)) (node (lf 100933) (lf 12940773193740) (lf 100933) (lf 100933)) (node (lf 29152811) (lf 8319479992864828) (lf 29152811) (lf 29152811))) (node (node (lf 78361) (lf 19360415760) (lf 78361) (lf 78361)) (node (lf 8737021481) (lf 15349983509524) (lf 8737021481) (lf 8737021481)) (node (lf 8318657665534092) (lf 6626775655276558) (lf 8318657665534092) (lf 8318657665534092)) (lf 16868812368052))) (node (node (node (lf 43326085) (lf 211229) (lf 43326085) (lf 43326085)) (node (lf 6345029317903492) (lf 11842315376680) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 48064167) (lf 15971285258290) (lf 48064167) (lf 48064167)) (node (lf 47643) (lf 16791485081650) (lf 47643) (lf 47643))) (node (node (lf 27560059533) (lf 209221) (lf 27560059533) (lf 27560059533)) (node (lf 5372024290913567754) (lf 24192270388) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 16013853) (lf 6625950216243208) (lf 16013853) (lf 16013853)) (node (lf 28625445) (lf 8175715893671974) (lf 28625445) (lf 28625445))) (node (node (lf 75283) (lf 211867) (lf 75283) (lf 75283)) (node (lf 8468586027) (lf 16247762769928) (lf 8468586027) (lf 8468586027)) (node (lf 101959) (lf 6274244468558860) (lf 101959) (lf 101959)) (lf 62245549)) (node (node (lf 56963733) (lf 20426293272) (lf 56963733) (lf 56963733)) (node (lf 23802499729) (lf 29982015556) (lf 23802499729) (lf 23802499729)) (node (lf 53842577) (lf 15964432289812) (lf 53842577) (lf 53842577)) (lf 65399529))) (node (node (node (lf 43855495) (lf 208165) (lf 43855495) (lf 43855495)) (node (lf 24606232199) (lf 12804396446760) (lf 24606232199) (lf 24606232199)) (node (lf 65366697) (lf 16247776925758) (lf 65366697) (lf 65366697)) (node (lf 128723) (lf 6626091413294116) (lf 128723) (lf 128723))) (node (node (lf 4865508142411944966) (lf 217429) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8200149547) (lf 14181209775162) (lf 8200149547) (lf 8200149547)) (node (lf 17062723103) (lf 6696731277808648) (lf 17062723103) (lf 17062723103)) (node (lf 29151847) (lf 6697972791801898) (lf 29151847) (lf 29151847))) (node (node (lf 11422415381) (lf 33079363) (lf 11422415381) (lf 11422415381)) (node (lf 14914706983) (lf 15349981412364) (lf 14914706983) (lf 14914706983)) (node (lf 61182663) (lf 8597100238495756) (lf 61182663) (lf 61182663)) (lf 122605)) (node (node (lf 49100427) (lf 14591636559900) (lf 49100427) (lf 49100427)) (node (lf 25146780339) (lf 15972892200996) (lf 25146780339) (lf 25146780339)) (node (lf 6128983214008076308) (lf 6908251439390740) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 13378460767533116)))) (node (node (node (node (lf 69253) (lf 198921) (lf 69253) (lf 69253)) (node (lf 21650813585) (lf 25198620) (lf 21650813585) (lf 21650813585)) (node (lf 15717386773) (lf 14525087119402) (lf 15717386773) (lf 15717386773)) (node (lf 111255) (lf 16789606033444) (lf 111255) (lf 111255))) (node (node (lf 7048439726935172) (lf 202035) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14103628297) (lf 7472853885685804) (lf 14103628297) (lf 14103628297)) (node (lf 25416263323) (lf 11014210853896) (lf 25416263323) (lf 25416263323)) (node (lf 48719) (lf 6697971986495524) (lf 48719) (lf 48719))) (node (node (lf 2285640201) (lf 207209) (lf 2285640201) (lf 2285640201)) (node (lf 23801976485) (lf 14045642004552) (lf 23801976485) (lf 23801976485)) (node (lf 25684434078) (lf 11014211902476) (lf 25684434078) (lf 25684434078)) (node (lf 12674634408300584) (lf 8598479459878960) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 14433815) (lf 11976549358608) (lf 14433815) (lf 14433815)) (node (lf 25681546895) (lf 16385203297294) (lf 25681546895) (lf 25681546895)) (node (lf 11687544079550476) (lf 12253578945550) (lf 11687544079550476) (lf 11687544079550476)) (lf 31779381))) (node (node (node (lf 18092549) (lf 216337) (lf 18092549) (lf 18092549)) (node (lf 13569905189) (lf 6556821374921758) (lf 13569905189) (lf 13569905189)) (node (lf 64318101) (lf 14525088692272) (lf 64318101) (lf 64318101)) (node (lf 25473561) (lf 16790411339818) (lf 25473561) (lf 25473561))) (node (node (lf 72205) (lf 209815) (lf 72205) (lf 72205)) (node (lf 61166245) (lf 23386964014) (lf 61166245) (lf 61166245)) (node (lf 16021045) (lf 11428943645704) (lf 16021045) (lf 16021045)) (node (lf 124647) (lf 8596691411293222) (lf 124647) (lf 124647))) (node (node (lf 46473871) (lf 205173) (lf 46473871) (lf 46473871)) (node (lf 25412586125) (lf 15346490689544) (lf 25412586125) (lf 25412586125)) (node (lf 5840189336398889988) (lf 16239308101644) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62772939) (lf 8601373194116200) (lf 62772939) (lf 62772939))) (node (node (lf 9857674860046344) (lf 17061789089808) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 6588486161) (lf 28363014180) (lf 6588486161) (lf 6588486161)) (node (lf 11759152057324558) (lf 8175712672446478) (lf 11759152057324558) (lf 11759152057324558)) (lf 33353271))) (node (node (node (lf 51726981) (lf 218397) (lf 51726981) (lf 51726981)) (node (lf 8034429470852228) (lf 6556272961281064) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 64847543) (lf 15349993995324) (lf 64847543) (lf 64847543)) (node (lf 63051) (lf 16243071440956) (lf 63051) (lf 63051))) (node (node (lf 7189451020506244) (lf 214345) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31587130027) (lf 14180660314166) (lf 31587130027) (lf 31587130027)) (node (lf 49640620) (lf 8596275067897864) (lf 49640620) (lf 49640620)) (node (lf 62247653) (lf 8175853332626470) (lf 62247653) (lf 62247653))) (node (node (lf 40708755) (lf 219519) (lf 40708755) (lf 40708755)) (node (lf 6589009423) (lf 15344344246284) (lf 6589009423) (lf 6589009423)) (node (lf 60658375) (lf 8596413043723276) (lf 60658375) (lf 60658375)) (lf 17074802255)) (node (node (lf 56963721) (lf 7473126079240216) (lf 56963721) (lf 56963721)) (node (lf 46488233) (lf 32002359406) (lf 46488233) (lf 46488233)) (node (lf 43603) (lf 5851895635134484) (lf 43603) (lf 43603)) (lf 65147))) (node (node (node (lf 9804456457) (lf 207143) (lf 9804456457) (lf 9804456457)) (node (lf 31050256007) (lf 22573776936) (lf 31050256007) (lf 31050256007)) (node (lf 33333799080) (lf 16247778498628) (lf 33333799080) (lf 33333799080)) (node (lf 128667) (lf 8596416264948772) (lf 128667) (lf 128667))) (node (node (lf 21378702983) (lf 217431) (lf 21378702983) (lf 21378702983)) (node (lf 6051088909) (lf 26868748352) (lf 6051088909) (lf 6051088909)) (node (lf 8471207455) (lf 6626774849970184) (lf 8471207455) (lf 8471207455)) (node (lf 29150759) (lf 8386822664648746) (lf 29150759) (lf 29150759))) (node (node (lf 4974933053049678340) (lf 10464712994832) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 23802500775) (lf 16385202773004) (lf 23802500775) (lf 23802500775)) (node (lf 52791945) (lf 6909074999375884) (lf 52791945) (lf 52791945)) (lf 122545)) (node (node (lf 9998691925767188) (lf 23379074076) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 32664022707) (lf 16797525927972) (lf 32664022707) (lf 32664022707)) (node (lf 32939281045) (lf 6697969839011860) (lf 32939281045) (lf 32939281045)) (lf 65145)))) (node (node (node (node (lf 71303) (lf 208137) (lf 71303) (lf 71303)) (node (lf 21650550928) (lf 6133646834028574) (lf 21650550928) (lf 21650550928)) (node (lf 47539877) (lf 14526160865322) (lf 47539877) (lf 47539877)) (node (lf 114375) (lf 12941583743014) (lf 114375) (lf 114375))) (node (node (lf 3938827) (lf 220469) (lf 3938827) (lf 3938827)) (node (lf 22726658697) (lf 12530331708462) (lf 22726658697) (lf 22726658697)) (node (lf 33738815147) (lf 6694807132445704) (lf 33738815147) (lf 33738815147)) (node (lf 114335) (lf 8386821859342372) (lf 114335) (lf 114335))) (node (node (lf 18698144586764) (lf 203117) (lf 18698144586764) (lf 18698144586764)) (node (lf 25412589221) (lf 14595934693452) (lf 25412589221) (lf 25412589221)) (node (lf 17071665) (lf 5850795049756684) (lf 17071665) (lf 17071665)) (node (lf 31333388969) (lf 8600953629495346) (lf 31333388969) (lf 31333388969))) (node (node (lf 40185479) (lf 12526288923664) (lf 40185479) (lf 40185479)) (node (lf 6697148857535630) (lf 15346493835284) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 53843597) (lf 5851894829828110) (lf 53843597) (lf 53843597)) (lf 33484564181))) (node (node (node (lf 9710085) (lf 198933) (lf 9710085) (lf 9710085)) (node (lf 5263726380768838660) (lf 12803045880862) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 32930876053) (lf 15350796159024) (lf 32930876053) (lf 32930876053)) (node (lf 65385173) (lf 13492681738288) (lf 65385173) (lf 65385173))) (node (node (lf 6047408653) (lf 217409) (lf 6047408653) (lf 6047408653)) (node (lf 31319216777) (lf 14042952400948) (lf 31319216777) (lf 31319216777)) (node (lf 8740170269) (lf 12940772145160) (lf 8740170269) (lf 8740170269)) (node (lf 8530729332999330) (lf 8174891259944998) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23798817421) (lf 199555) (lf 23798817421) (lf 23798817421)) (node (lf 6626779844921484) (lf 15348101308424) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 28641168005) (lf 5992632050796556) (lf 28641168005) (lf 28641168005)) (lf 121453)) (node (node (lf 40185493) (lf 7470652178059288) (lf 40185493) (lf 40185493)) (node (lf 10700453750265896) (lf 29975199786) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 54365839) (lf 11291507836948) (lf 54365839) (lf 54365839)) (lf 64874167))) (node (node (node (lf 10231303) (lf 215327) (lf 10231303) (lf 10231303)) (node (lf 5298136284355380230) (lf 11979770584104) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8668436843023510) (lf 15972898492476) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114397) (lf 15968461967422) (lf 114397) (lf 114397))) (node (node (lf 73231) (lf 216397) (lf 73231) (lf 73231)) (node (lf 31590276779) (lf 14592981903414) (lf 31590276779) (lf 31590276779)) (node (lf 8740697647) (lf 6626087655197704) (lf 8740697647) (lf 8740697647)) (node (lf 64346853) (lf 8601364335746086) (lf 64346853) (lf 64346853))) (node (node (lf 7400970914441363) (lf 25198627) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 14911036943) (lf 15346760174604) (lf 14911036943) (lf 14911036943)) (node (lf 8106588688450694) (lf 6696731814679564) (lf 8106588688450694) (lf 8106588688450694)) (lf 12886153763527726)) (node (node (lf 7616019) (lf 21223193628) (lf 7616019) (lf 7616019)) (node (lf 91699) (lf 15347303339044) (lf 91699) (lf 91699)) (node (lf 108227) (lf 8314801699702804) (lf 108227) (lf 108227)) (lf 65922747))) (node (node (node (lf 4758337232222555140) (lf 203051) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8104385361822854) (lf 13766469128232) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 95803) (lf 16386432490600) (lf 95803) (lf 95803)) (node (lf 49757) (lf 8174478674646052) (lf 49757) (lf 49757))) (node (node (lf 27824824975) (lf 211297) (lf 27824824975) (lf 27824824975)) (node (lf 14641550861) (lf 17069842143296) (lf 14641550861) (lf 14641550861)) (node (lf 17062194735) (lf 6626912288924680) (lf 17062194735) (lf 17062194735)) (node (lf 61197991) (lf 6626917657633840) (lf 61197991) (lf 61197991))) (node (node (lf 28635902613) (lf 10877037722640) (lf 28635902613) (lf 28635902613)) (node (lf 25682075303) (lf 15346492262414) (lf 25682075303) (lf 25682075303)) (node (lf 61190857) (lf 8597924872222732) (lf 61190857) (lf 61190857)) (lf 119473)) (node (node (lf 81439) (lf 24184383516) (lf 81439) (lf 81439)) (node (lf 8527149196461202) (lf 15348377609254) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8599858840176788) (lf 8598475701782548) (lf 8599858840176788) (lf 8599858840176788)) (lf 33354305)))) (node (node (node (node (lf 83595) (lf 204045) (lf 83595) (lf 83595)) (node (lf 22051) (lf 11566111543326) (lf 22051) (lf 22051)) (node (lf 32932981427) (lf 16246161070122) (lf 32932981427) (lf 32932981427)) (node (lf 102039) (lf 12117486886954) (lf 102039) (lf 102039))) (node (node (lf 19682827) (lf 219447) (lf 19682827) (lf 19682827)) (node (lf 31319216807) (lf 12805209617454) (lf 31319216807) (lf 31319216807)) (node (lf 8809175004828826) (lf 6202638236395528) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 58981) (lf 8319476771639332) (lf 58981) (lf 58981))) (node (node (lf 21647138445) (lf 203119) (lf 21647138445) (lf 21647138445)) (node (lf 31859235499) (lf 33319088224) (lf 31859235499) (lf 31859235499)) (node (lf 36419) (lf 11428944694284) (lf 36419) (lf 36419)) (node (lf 65393321) (lf 8386962519522364) (lf 65393321) (lf 65393321))) (node (node (lf 41758343) (lf 14038120562704) (lf 41758343) (lf 41758343)) (node (lf 8386960926002318) (lf 14523470733332) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 58038925) (lf 8385169639098382) (lf 58038925) (lf 58038925)) (lf 33484548789))) (node (node (node (lf 39129733) (lf 213273) (lf 39129733) (lf 39129733)) (node (lf 30781297317) (lf 17063668121630) (lf 30781297317) (lf 30781297317)) (node (lf 15988452903) (lf 16797529073712) (lf 15988452903) (lf 15988452903)) (node (lf 65385113) (lf 16791216646192) (lf 65385113) (lf 65385113))) (node (node (lf 4830535838627795972) (lf 200005) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6320051723) (lf 24192254004) (lf 6320051723) (lf 6320051723)) (node (lf 17070621) (lf 5851894024521736) (lf 17070621) (lf 17070621)) (node (lf 27576901) (lf 8386134933005350) (lf 27576901) (lf 27576901))) (node (node (lf 42279561) (lf 213919) (lf 42279561) (lf 42279561)) (node (lf 8316454338906252) (lf 15349711927304) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 7473132551373956) (lf 8314800625960972) (lf 7473132551373956) (lf 7473132551373956)) (lf 62248653)) (node (node (lf 21649238665) (lf 12389923711000) (lf 21649238665) (lf 21649238665)) (node (lf 10700453749739536) (lf 29977296946) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 106189) (lf 12253580518420) (lf 106189) (lf 106189)) (lf 31779433))) (node (node (node (lf 52236935) (lf 199973) (lf 52236935) (lf 52236935)) (node (lf 5299825684776764422) (lf 6556822717099048) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 48059033) (lf 16795921606716) (lf 48059033) (lf 48059033)) (node (lf 113307) (lf 16799269709932) (lf 113307) (lf 113307))) (node (node (lf 10611335695) (lf 216399) (lf 10611335695) (lf 10611335695)) (node (lf 8245948021818506) (lf 14593515618362) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8740695583) (lf 8314937528044552) (lf 8740695583) (lf 8740695583)) (node (lf 64342693) (lf 6908254392180778) (lf 64342693) (lf 64342693))) (node (node (lf 7121154581) (lf 42794048) (lf 7121154581) (lf 7121154581)) (node (lf 8468059663) (lf 15348370793484) (lf 8468059663) (lf 8468059663)) (node (lf 11546531175368712) (lf 6626775386841100) (lf 11546531175368712) (lf 11546531175368712)) (lf 62770863)) (node (node (lf 41760403) (lf 22573764636) (lf 41760403) (lf 41760403)) (node (lf 5516420955310679586) (lf 14525085546532) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15725791765) (lf 8174201649253396) (lf 15725791765) (lf 15725791765)) (lf 60013))) (node (node (node (lf 20573393543) (lf 216367) (lf 20573393543) (lf 20573393543)) (node (lf 6587436581) (lf 22581657640) (lf 6587436581) (lf 6587436581)) (node (lf 16525326907) (lf 16799286225004) (lf 16525326907) (lf 16525326907)) (node (lf 24422941) (lf 6697147352768548) (lf 24422941) (lf 24422941))) (node (node (lf 27829026447) (lf 220075) (lf 27829026447) (lf 27829026447)) (node (lf 8200149517) (lf 27681922112) (lf 8200149517) (lf 8200149517)) (node (lf 5733016363414871070) (lf 6909074462504968) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 64868007) (lf 6697973597108272) (lf 64868007) (lf 64868007))) (node (node (lf 14592728181394) (lf 11564224630800) (lf 14592728181394) (lf 14592728181394)) (node (lf 32128197295) (lf 15348102881294) (lf 32128197295) (lf 32128197295)) (node (lf 20748875) (lf 8319473550413836) (lf 20748875) (lf 20748875)) (lf 6669628066400871474)) (node (node (lf 25677872791) (lf 24452819996) (lf 25677872791) (lf 25677872791)) (node (lf 8201201189) (lf 15350793537574) (lf 8201201189) (lf 8201201189)) (node (lf 45591) (lf 12116681580580) (lf 45591) (lf 45591)) (lf 49729))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b5fcb2ea9fc9829ca922b060a31d389ba28d609f3d98e223e65d773118f9a38e8aad6d0dd4e6d086c675d609b3588049825c1ea10c605f315a05d4a6c4a622150ff4a6925243f609334282be8159fda0d6608f34b83420f18419822c3b625682be0f743db05c83d921cc88e21c60872b48c45802cd2e8024c673428c663c6a025820c84e23a607f2dc820d81ec10a03f8049452d27e45260772e78a522f0607301e819d44cd28e44c606f2a491db4a391da302606b4a691bf49491bd819c0de0d8606330e8af9817c2c20d649371ec8935816cbb233860570af898a0f7605336a8491813cc5a34c513b49a9139812d1f6420d26a42060473c99ff5807cf663d88d6d429e01e429604302282f600e81a580fcd1a34c50772ea907580ec6c67834beb2ea8d0e2fa4be32ea8be9299ca662f8603771e9c3e1ae9c2580ccbaa2f8602f0ed89520f7602b0f79fdb424907d049c3aa0c49fda0fc4123048801e0494f333cc8f3a35b60270b09fef2e79fed524cda23d3548f5239491808c7ce24e601f4a391ed0f0c3c207484097fdcc562e79ff5450d176450601b47f9171805cb9e31583120b1835a41e907e4a3927e42991c60fc8c8e2f2601339585b94a2d28e4a2600f16b8d6d802ca060d09e81801c4da22b548f3ff948d800c3ba3e98d260c787b2275890a452927e42a83f149ed27e49e4ac72b1919b471927e46651cb49a91c97ffc8522685ffb49e927e4a45ff72f2835a7fcd1c649f907d7fbcbca7fad1ca49a90960f75fe72ea8f363968d6d7f8d1fe42d509349f90917f7c3aa7a19fdb0f79fd7429928e4235fd30ca9e817f3cc5e34c446b01d84697f2cd0e2998be5434c0ee434926e4075fc73808dfe3115f9735e8f7e38440477e08f0a0118d6d7d3c44a3809f4d7d2c44a7d288a63118e027e55f4b11284ea2378f667d25fc335a8d5a02e84ed7efc08a0695fbb1678d6d422d1fe4225fb728b876d7ecd11642e50eb43a927244187752b2cda62b28e417ebd0be49c91061dc5fab10d89061789efd7e9c2420655fa3395814a19085bd7c5df1642f5f631b88e5616d41ab1149f61068c1a200881a97b7ce567b75f9f39386c604d858914fc6f237b853e7c6549b02b86b610d949a12d8d3635084667e19f99526c43643490d649b927242e90ea1198d3a7e6549752694961f3949d7e6c1361ad85897e5c0d213b5f7f0539f7d7e4cd4239e5f8f28e8b162985f8b17189a17e1d0e642e5f8311488363c287ed462d1ea4625f7f1b985b97dedf0a42e5f7702282f57dccfd23a95f6f3798d6d7daca3a2ef8a5d7d6c69204d9f597d9c4523568d6613d80321fd5e6f3939e6d7d8c02e00e84f635787f5206c436365881a1195f5f04b822205e5f5b10d85ca1605f5731a8c457d4ce8235b5f4f03484f17d2ce023115eab0269ea9486d26648643cf0f383ca012503749c90357d1d0ee40299d9401d0060065f431aa876d7cfca261db5f3b499922d1dedef61de4a8b2908b4a2a25f3728e8d922ef8a617ccc44602588621275f2f2129f1d445d26e4455f2b0328c457c9ca422a25f230348c45497d186491925d7c7c446023865e1235237392843e04c8b1648d5f1b03184ed7c5d2724415f1313984ea00b8d5a1705f0f36f8446216849148dd9ea162501b40692357c2d26e4345f0704c8b1667a858d7c0c4460278dc212650db2c3922639e500b40290d97bfce4a1615efb1db9ef7434926e4405ef328c876d7bbc13217485817bad0d67b9d27243a5ecf14984461b79ee21258d4e3549ecd7b8c01e00884ee35685b97b7c6de16d525b3ca911649b9259454c2921ee49930f48132179899216090e64545edb43990317b5ca420278dc22a05ed3290809e3708a8541dcc6e2fb50134049075439d26e439511b49c91197b3c4ee00b85b9410d1ea4105ecb49991817b1cf0a1fc5ec3111809e37084957afd22e430d2664305ebb363806e11c5a170a88f0a24687f1482d00a4828d4967ace7a439926e48959db10f80ae1ad84b5084d28e429420f083802e08459cf02a8dd212d592f64b99ce67886c267a59cf1a5868e685592f67199da1aa99cd649d92666899c61a699cd649d92666c868e66959271ac868a67859236499922673869264b59231a9868e648592767899261af99c5667c14e39585c1665cdfa3948ec5468d252468595714384fe665586f61b9956202999d61bc81220399312b8c14a18981952b2cae22b28c4561ad86e61a8c455b2d6ca5b38c457adc9427accfb23eb8d6d7abc3c20125eab2908bde36e8a89396ce5e3968ce1387d27e4714e1b3878d36386415b0f081597a9d1ca49a90957a8d09249f91f17a7cafe2c75e9b703854e71b5e9768e854e6915e9316587821ce529f39885c1337d0b647f929d24dc3b6256890924cc93633789317a3c3360ef84197a2c72613d5e8734983aa79d5e830f1840d79fc9aa79ec7b22205e7726f9e730c783f179bc43e1b088f61615e6b0a887ed799c43611a5e630228199) (ReplayFast.packedGroup 6 0xd64bc72948bc5811ccfa81161df1908365876c59624f61d71698d6d874d1d244a5ee77b99105873c3b6342896a0f861cb687991e08a9b19871c2be0d661c342483e10c2d09e45342ff0c280260bf60470c5a04586fc0220456123313a121058c1720588a5a006d18e00661bb023819586dc14a16e61b302ea10986bcdbe3d061ab0388231869cce680f43f727a81ba0fd61a336d8e37023849d38bce2e38d8d6d867ce5235b619b0369fcd41ad06a4628a59865c0da812619346390cd863cdb22a05e730ea9e7182ec3aa0fc4bc32918c452c9cbc282e8b25862cd5e3d161873c18f45860c142065617f0ea83dd85ecf622fb61773068c420e84a7f0248a7d7d8ca927d841e7079804985cc41a85bc1f607e80493f6c0c63f6616b429a03d859c7de2fb61633709f25856e15a2f2615f2f1a15b387a15747ca03d854c9d60ee9fd12b1ca5233d8ac62f1614f0248a81067c142067614b33e82c63c98bc9335ccd62d3614702c8115850c11684fc0320bd613b30291a22b061370f1841984cc03a0bd612f40190b984aca922d661270218a7d0d1cb02338433b0d18339848ca522f18b1a82ed1ae4734abb33d8a522ae8bc5815ca4e2c2604f0cd8049809cab67264f5310283c62854f4b3d48d563d260177999f161df5ff30cd82ad7fbcdfa13d5fe74309e657e6dfb21f05f8f3698a810d5dff20d55f730278dc21275f632bf8b557c4ccf27e75f0780c9eff0268a817bbc3168175ee3420a05d7b7d08247d9f9d7aec11e7a2c07e0218b09685c346673c0be311595729ca0310cec33a012528f3cb9fe549fcd8a7c14d2733f9fed049cd26049527333fa025264c43e264526f3d7a0b949acd268055267342a055011c45201152573739f7148dc5ee48d4d1b346a04d11acd9a11a52531129edd493c44e7c452471139f6148ec43a7e6522b3629f8d488c50a655520f20e9a15454c442454520714499cd47fc43e7bb51eb10f9efd479c44e7b8517710d9eb912bc43a12b4fdb1129e891f2c4421f247c311087c11efc4421ef47c711087c51eec4421ee44b710e84b512fc43a12f44b310e84b1162c43e162458310f8581163c43e163458710f8585164c43e1644a5b28e8a59297ca3a2974a6328e8a61119c436119447310d84712d6cd1e2d64bcb2e78bc92f0cb9e2f04bcf2e78bcd0fdcd260fd4d233488fd92d8cd1e2d84b573478b552d7cd1e2d7446f10d846d118c436118512f45d912d418d1fe418509f47f909d408d266408517f49c917d42fd27242f51e349c922946bd25246b505f494905d3bfd26a3bf51ab49f91a9449d27e44950174a390150a5d28e0a551474a39145457d15e49351df4579221463d15e4634a9b47a8a99413d1ea413502b47a9029456d24645650734919071352d26e352500749b9005464d26e48e515749b9155412d26e4124eff4958efd352d206352506b4838d4932ad1e632a50174788ca9302d1de3024a9b4648a990a5d06a0a5401b4058019847cdd212ec43a12e5fd30c783f334983f17e7cc5e80f489320d8f0a0a988921fb4a6731a8d0e2995f7f0ca840d79dcd2679d5f3734b9fd17c6c0727cd5ec710f9f9d667c44e7df529f1129f193c4c44e6674bf31149ec529ec44e4a7449f111849d126c4461264a432908a792a1ca422a14bef2ec8f110abcbb60ab44931118491125c446125448f111848d13cc44a13c44f711284f516cc44e16c44ef11284ed13ac44a13a44e711284e52f9cbaa2fc4b0b2ea8be52abcbaa2fb4a4b2928b0929fca4229f4a832908a81291ca462ab45c311385c116dc44e16d45bf11385bd16ec44e16e4b7b34a8b791fcc4521fc47f711487f51fbc4521fb47e711487e51fac4521fa5e6b1149e69105cd2e105440b34b84097a0cd2e7a0440f34b840d104cd2e104608f281a08d7e8c44e7e8453f112853d7b3c61e7b35e8f34b9e8d846c3260e8441b34b8419845ca9e311611300c8301812c3167f3cc5e34683628129fcd843c3c2012610b01e8111841c27e048610345290a90f0cd2e0f05f3b2b58c45460ce7a7ce918183fcd0a0ed896a0f751c7471927e41f8351545cf2683f55134749285466d5123f895152aed19a2ae60ff342898a7fb60fb80a835183dc5ae3a560f334983120fc602f33f82c280b6053111a05183bcad2048519f49a919d806e04a0d450b742da01a28d60d38348a35428d176428511f499911d83ad0964208351839df4e31160e31d484a67094bc72e78bc5837c1720f860db33fa0d70b09ff5834d09245960cf46c90510f6cd060f65fef0b39fed832c2ce0f7500f00691ea40360c70c48359830c0da0d860bf0ac83dd79ccd2627c9e71804cd2627a9e71474d1fe474506745d9065416d08241651b34a391b10d9c44e80443530d98bfe0d460bb27b929982dd1324584c8b3298c8a0f760b3420916934cccf23468afe82a9052417928e49491b247e8b5a2fd8d3182bcbfe2fe8885314cb9e31482ce3c88cfe2f24a672ea8a6582ac172)) (q (ReplayFast.packedGroup 6 0x1ac953952bc6861618582350800e04d84b65bf87265fa52f310d8c2e30c8c36304846a118881a61a806e61f8b4a7aa9741090e30a17187fa34a8d2e090878a63790ba439a35e4bc86c279b9ec6527970a1e6820d527cd2e52794ae279942d8d7c5c68da9e6e5ad865a61058df10d85c611a8462119805a01b8d823658d8e8db975a19696d2591969e8d596e1531d4c650d89ce534575b5a3975a63f98de8d5cbde3695de38d497f5090e30a4c087fa778a35e09096b619698424bccfc66084243171824206b949a1af92f21bda35619696ad8d5e35639298054bcc7a21e792f1090cd2a34ba3663b4867e5c682421c0820d8dbd8ea19696d58dad8b619696c58d9c5c639b8e4a8d986861bd87028d5636734a8d2e1e8820e8d8cfc65c2635f1718d2a34b96de61298ee62e865a36088f663e846639290ba43985861a186be5c7a35b090820d778e30a17187fa3b696de61298ba19688f663e8e4a363846642e90e61619de21af980a14f971d8d5e3565c6970a5bc8d8e23d9de27e184658d5c136526858a60190ee36390c2119633b34b8a2e8ce52f352992f18d4cdde12d55378bb8a1d549cd2e549531334a8d2e513953606f93118c2d3028c296a98d3ca1a5f1634b05082058d1cd2e8d0c42a5d8630b34ba30a5d8633f34b84265d8633b5d897c6286a33722d84258cccab28cbcb0e2e6632b34a8e6237e8ec5378cd2a3988de23b1523f34a8d2e3778ea648f9192402910212d877202880ae08682065bb632709c93318c8ca1e5b2631f34b887628854bf27c94bd8c6cd2e8c5c3921095303212930221696e23f096c58bbccc6330a2ed869cc4a869631320b89418bbc7ce25054a734a8d2e50b81be52954cb34a8d2e50d81be53253038c3a2ed4bfd3023f892fd8c3cd2e8c2c27210a630712da303385a2ff47790e18bec0b208162f734b84251bfcc2e30c8c3634b8c125ae96de5b286fe28762ef5a88666197a2ed8bccdfa4a762ef5e0979a2168fca5e862eb39387fa1718d2e8ad8132086858a10a90ee430a2e28b9c84a5d862e301984618b7df8616262db34b821a10a979d8b4cd2a34ba2d18b5c68634a8d2e1a386a6612971e8b4c14e03182158b3d86660586c261e62cb31d8c7e047436b0daa1fd8b1c14e1c285b98b0c05a799599f395862a66762bf7af8e798aecdce8ac62b704ca2a58accd82889a2af0199e658aacade7b562a739386961dc9ee61625ef702b9ef57e4c71a16e5ef7374869e1dc9ef612d4d3734d9f9140bd18e40b5ea73c287ed369caea36980862a143db2f29ea60f64b273138b258a8cd9e36b8f99429cbf6301a03e42983f18a7cc7204282ea0e8629b6af9cfa1849e098a5c0863698aea2a05cc718c808e06959a700a803e0655987661851a143852265f5987661851e14199a5661dcc66616293744860a6b3628f398a1b58a2e28a7499ae217d9e058a2e28a6b185f269e628b18285fe74159ab8a2851e14199a98a2dd7a14099f18a1c07e0475c8b7009c2a1419c8989ee28689e9aaa1789a7589ec5ee89e62876b99d2a1779dd98a0e282179860a73c62836ad85da69f5de31ac85856bcc5061439cf96abe2826ab9de21799af16abc5ea1859aad8a0de3a77385ee6b6627f36d8495856cc4a8564d272568d2508dc17208d4f2336f8491314cf22314627b1849ce5870e1c242a627741f90920f56157424a155314cc520b3a273475912e209626f1789b91731c512731626b154848d899c4fe5234fdb36d8491323c08a0c143eb37e8fd90f5c3d632383e9898c0920508199897d21e385625b8958b99006c01a29762572dc8ef1894c0962f9624f025809e2c2624b26383e1325cc962d562473c2a24336b8f4588fe0322f8809a0bd623b165867188ddfc613d5fcb31a9fc988cc69e70d622f02280922c25eaf7938ab679144133678575078dff210584120cf9ead075c1d60788049878c08e878622b0508209889ce16888d1de43360030f18411205cc1e30f8af91ffc8161ff880a2009c05205db7e7208816700495f257a0017fcc3be0cd840d05ac3be7fc416305a8161805cd82805621f38580ee886d02a4875fe71df8d8e7f99109885c07a06662132bf8b5d6fac2ce6fa5ff70b19ff5883c59624c604f0cfa04d874c17268a606f347a06d84ecd1e2a4a139835d1a2302604733f83168355fe30b1a04544fdfe244f4b2733d8a522c947ff6e087fe6db5ff733e9ff5208cbca874882154ed53a3fa953d880e202884a20e76d860a6a8621317285f617c9aa9883c5da1779abd880e20273e9a721799ce1880e20269b85fe739620b17285fa17c9dd9881c5da1789e09880c5d21739a7587fc29a0d26113007a11187ecdbe127552787d952627d89e2517552751289e654961f727489da27c944d274c9ea27489ee51c41172e2811587cc09a7c961ef0379fcd2bbccf62f24acf2bb8ace3114deb37a8de631161eb3398bc9879cc4a3158c4e4e661e336da1e1450d14247561e3199849d0d6c316) (ReplayFast.packedGroup 6 0x34b84c250d813a190814a2d29016532876e345820e081871202c9682289967d345c7fa8c282421309436171813a1908b4a40594ca1db8d2e345859652f95965738a2654dd5365e0559759f8a2657354bf56594be7de8819573cd2e54e8706286976656ac8b610b553b34b978a54d968152fce9a1d18d2e1288dde12c873e21d8a19345c5c68c2824213087fa50d813a1908b4a4058d2e52f94ca345959620690ba7c292f254e481b10d846a1188466206806e360932b3639329565d8b65c28d8e4bc9f7a119553b5ba95370e4842d345c5c609087fa8c284c250d813a1908b4a40594be34b8d161db87725bc97f628994a652b97f952fcd2e592967e1db877228994a65a094af22c8a21345c5c68c2824213087fa50d813a1908b4a405876e1dca30a09084c204e86422d2901634585425294d175c28a2634550171a186a21ab9016519e3625c6501734a8d2e083a2d208e96612d2cb4a1a186a21ab86aa345cd2e34596f25c38ddb2268a21345cd2a34b820e08fa2d25d94b4b1fe85c6052943653287fa016846242e9f0a34a8d2e1db87720898a325c2820e081870a0289de12bacd2a345413b1fea30a09084c250d87464c085c619c8aea42e90ca7c290e6464918a2d2813a4058dd9469ce4e16250170358c2e3048d3b3b88af904ec5c634e80763668e6e50d90162ac94ae04e50171718ddb51987720868d2a2d08b99345c7720868b9904fc23a8be413b34e8ab22978a5a2e78cf651994be3939ec6161858a04f813a3458b2246991b24058faa3aa8ea63768b5952fd66a2bd983934ecd3a39398312d2caea1fe80922d28db22a08ab252b94bd2bac7fa1188aea11954bf5198db20248b4a2a094be39390ba439858a04a819a532c21a1dc54bf2b6983952bcd82373a22611954873738e15519cd2a34b86861a586a21ab94335f996fa34fc0c6050821534ecd2a34b983262986967b1858a79b971204a800e631a3525ff80c61c782152bacd963608d9a34f8d3a35c87fa0138006002805a01b94321a5858a43b911e2ba98a65d498e6211988a24087c52bacb4a2a08aea7aa98f68a596952bad64e2ba975550dc436171910a44090c2439846a1188466001805a01b8d7234e8d823658d8e4ca864250c8696162543360c973a6148b4a2f7a1f14cad75a63a44c3090a30a17184c14bdc4624ca8465130d6c61fe84c24bd533b1a186a21ab96ae8b49699130d32a11890be4418a321db8686130532b36596e236096d636696d2016806e591a3565a744c334a8d2e1db84c21df52f75b187fa34a8d2e11990be4418a321db877e1a184c31ab821a0839699090c4c2090862a18996c63f196d94bcc0ae1b4a3514aac7a20834243130878a090465b19686fa1bb96f1196d70e1bc97f9090c4c20908efe5b3989e1968fd73f198cd3bfcd2e54d8a21130c2428c2930217187fa34a8d2e5ae986261984c219c98164bc90ba7c290e63a78ece61e9ec65bf814208580c602897ea1aea3513a7ce9e61e87221ca97ea52696fd3a7c6863939ec616296fe003871e1efe3525fa44c309098665aea30a17187fa1909876363846642e9f0a13086861c487061c596fe5fa987a02ba351130c7fa61d8d8e11990ba445986634b8a22287887623b892661691521ef97423be885e61f42433318cc2269824224f893a16587ce1308e9e3bf89f627195a53bfce9e34b946a27294613a7cd2e27b89ea26e9481130cd2e1308e9e51589c25144e9f27c84d726f9555130cd2e54b944a2739529090e30a1fe8242130862663790ba7c284d623f86861b786e65ab969a32ac0ae12b48ff23f8caa3a7953e27195c93a7ccaa23f89ce27d953132ac8fe34b94725138b53272946d23fcd2e23f8b5227889b65144b5323f8d2e51589ae52048ff27989b223ec9de55544d734b89d2135a1f651587f7275953d135c8761e084d650d44c3090a30a17187fa5ae98621909876363846642e9f0a52b84c25fa84c621e985a20d94bd135cd2e27689d623f44c71a184b212b8dde02b987a1c696fd130d86217187fa1909876363846642e9f0a52b8686433901a464843634a8d2e1c3870a61e96fe13184d613087f623e8b5252189da5194b5334a89e627595a923ecb5223e89e627581be8c9977523ed64261885c634b88fa51a88ff26a948123ec8fe23c88fa3918d1634b89da3f58e9e4aa8d4a39e8d023f28efe32a47f734b87f63f494711fdd77609c87f606f932a27c93391fdcd2a57389f256544d713587f653292f609c97751fdd86223c888e61644d73918d2e13c94363728ea627689e650c44c761d986200c84d6131943623c985a1fd8f0a52fcfca61f543734b943652f94d152bc14a1708a7a3568d6661e94ae5faa2d25bf86d6527953a00c84ce1fd952661688f254f553b22c84f552bcd2a34b8dde1b384b602880ae08596fd090e30a4c085c61fe8d2a09096ba618867260588f64bc90ba4339f0a43991de79b987a3b28e5261c8d8252b99963b197ea3728e12))) (q (q (ReplayFast.packedGroup 6 0x34b87721a186aa28798cd090c5c634b863e090846661287721a186aa2879829119c77234a8d2e1a18a1e665982a1a697e5090cd2e4ce423f1fe85c604ea2e242f910608f82421a39fb5090c15e115874615e867604c85c68b890be44182428a98d2a63487721a1868a66597f9090cd2e54d423f04e81321fe85c68b890be44190ba4399f0a2658d2e2878a1a1a188768ba858a35084b21dc821a8b6842a1c8976504ec5c61fe8d2e8c2813a265824208f865219a863a11990ba7c290e612b8caa130968e61098ce04f8a1e5c6949a7b198061c898f932ad81632a9865130c5c619a846642f9106433901a42e90e618e8d161308e4a162813604a8d8e1dc8e7a0868b0e066801e01e959659244c334b943112bc7fa11990be4418d2e12b84c24ca94331dc933b086842a5db532b1fe846642e90e64ca813e5a39faa20a96714cad33a5c69faa20a9701119c43611a8462119806e3608d964ca533b54e9f5a392890620a9895130d66e61d981604f8d8e39296fe1199f8654e44af345966e605813e1af96fd08fc5c659194325ae92f642f910612b96b6130933a08f96dd130c5c634b84c112bd6ba1718c2e30c8c3634b8c1212b559734a8d2e04a800608184620869fad50cc5c634a8d2e18898de19596b642e96da4398e4a34f953a5a6943202c824e162812a081553b1af81361624d3f1d185c630b8c3230d8d2e3049595090c13a265a30a17187fa30b8c3230d8d2e304805a11890ba439824234f96ba18896b654e95975b286fe2879ec61be969954ecd3e04e82425ae86565b686225ada30a171953a1af94325a6553b1fe805a11890ba4399faa20a96bd50ccd2a34b86861ac86c208396ae5b7879a8bc4d3f09087fa8c285c6016846242e90e67c2813a2658d2a34b865219a863a61d981632a986650c86be1a186b25bf8d3e5fa54331fe805a11890ba4399faa20a985932acd2e3a78a1d090c7fa8c285c6016846242f910642e9f0a04e899634b824232a866a345943254e8a1e1dc8d2a34b821a089842a5ba81421ca871e081979e5d980a28d4553b34b877254dc21a10a978950cc7fa016846242f910642e90e650c8d2e086842a5e6976e7ea882a5df5467171943328b8769345cd2a34b86862878d161a386a61a694314c0cd2e27289c626b9471345c68634a8d2e60a86921a2970e34f97f932ac5c630b8c3230d8d2e30496b612bc4ae1dc86861a3a32112bcd2e12b42431718d2e18e82425b7933a130c77212bc21a10a96a1090c23e32a96d61dc8de2089871a5a6423f34b86868ca8a1e5ab869a5b3413b4c082421d1813a08f86823b396dd08fd3028c2824204e84c21fe85c6016846242e9f0a43990be441823e34a8d2e19084ae1a18d1608682260839465345c5c6090813a13087fa8c2805a11890ba7c290be4419302439823e12b8686035874634a8d2e3458e628ca8ec63788dca15d877e50d94be28888765328a325fd54cb02a84b952fca32627543734b89ca271943d345c5c6090813a13087fa8c2805a11890ba7c290be4419302439823e12b868662e877e34b8a265e798d22d2e33628844af1dc8d2a34b821a08984ae083871a1c498ba7cf98d112bdef25c2423f1d18436171867219b823e2d28d163b38d2e62e980a02a84ae12d8876350858623b88f628698d1345cd2a34b8d1605080c6081821608687261c7876a62e8a266344d1734b8ece62e94365c74b4b34a98226128eca60e92065f999961c8872660a96fa28982261da423f34a8d2e1a18d16050821608380c608f97661a2976d130c13a09087468c293021fe84c219c8b4a19b4d171a18d2a345999652f96fa1a296f152fc6921a797e5345d84a1a4971d2d2cece61298ba5a48b4a171813e5c7949a602807a34b8d1663b8d8211990ba43994377d688ee24088f662698d222a8a19345c0ba152881b2bd811904fcd2a34b814204f44c304e82428c285c61fe84c219096de5918eca5b58d8211990ba7c2881a32accaa5ab870e8ca4cab34a8d2e37484b602880ae5a6814e1c68215206cd2a34b868666596ae1a7969a0538ca9130c13a09087468c2930217187fa1a0814a20690ba42f9f0a4459106130868634594365a490165c7869e1a9980a6348d2e37654371a1814a34a8d2e8ca9436598869e592820e08f965550dc68629e8e6234a8ec6372a32a4059436529cfc6601543723b86861fe869e1a6970e24997028c784ba00487b9405cd2a34b8ca9345c68634a8d2e62e967e8ca97f61a7970a32ac0b2085481b119881a36398b5130c5c653284c12d2c2625e744c3171876e17187fa34a8d2e1308b4a32a98b662e989e3638e628ca8ec628884665fd8dca21d90ba7c284b132acd2e34a820e17187fa20690ba54e9f0a2878a22169887632aa32a3b18dca22c877212c94a65bc4cab34b95aa5e74b4b13085c61fe8d2e1658b4a20690ba573953a7c2871228687165c7887632a4b4b62e871662744c334b8a2654d967d04ec2428c285c61fe8d2a) (ReplayFast.packedGroup 6 0x3c4cd2e2878f125e286a65ba476b002813a0578caa19b964e09085c61fe8d2e590876a1688466287978959cd672130c4c21aa87bd130c4c261956735c798d21a99879593c24232a800a04e815e17187fa1a1878219b859a1da964334b959723284251dacd2a34b97625dda2e242f91061da821a08a95968be9641591d49e5e24aeb2ba82422ba964658488ce3f7960d591caea3f888ce3fd9615573d482533cfe251e4aeb0028cc63308aea52794ce50f893a1e894d254ecd2e54e945f27389c226d945d54ecd2e54e959a26c946954ecd2e26a89be51c553700294d352f9865533caea531cd2e8cd549f34b842950fccc63308d2e2868a2216589412bac00a5e0904a25f8ae9412c00a5e08d2e22c8a2a28c978a5dd87822884cab0028cc63308d2e32a904a20b894224e861e1658a2222d84264f0d78228c97754aad7825dd8a265e2523f00d8d6d412c4760904cab11d8242002847632a904a34b8aea254910f8cd9781412ccaa11d823e0028d2e286989e2548ae932ac47620ed4ce3fc94d108fcd2e5318d2e04a943a27994e504acd2e04a400b212800904ac9b226d943d002c00a04a899604e8d2e08f97b620e97c6287872a1a187125f6a2ea5eb483b04a8996002823e5eda33a265812a002823e5ed883a1a1813a0908caa5eba2ea5f6872622c97a620a97ba241887a5644cab1a185c634b863e166870a1c697d25e997da3918dde1db923e442900a12c89d727c89da51b483b8ce84661a386aa1a697ae5f6a32a5e9446734b953251489e6555423f34a8d2e08f97c6119820e1e682424c0949d119cd2e1e1a34108fcd2e1be8a1d002c12a212800a5d88d2e0a18429002c13a04a884a5bb812e26585c61fe8d2e5ed823e5658466000800a018972e8ce886a20e876a5f797ba44291023be911e41287c21f181ce21d89d68d34aeb3f993c1131cfe653f42435398fe2537423f08f812a34b965e8c5976108fc12a265813a1718242087823e40a910e21297b6119a33a1da446734b86861a98a1e5f1424304a884a5bb423f035812a04e815e34b80a608780ea0d384260a2976211d92fd04ac13a05785c61fe8456019a2e2432902a04a84c608f824219d8e6e1198caa5bf424308f84c604a87fa171813a8b890ca40a90420198d2a34b824204c87a210a96ea029821e03ba33205f42431718d2a5be812e029821e05f80ee2c38ab21e88b9908fc4c604a87fa171813a8b890ba4399f0a34a8d2e08f865654d82425f987a208386861c0871661242431718d2a34b81324aa86861c0858a3928e4e63e423f13187fa171813a8b890be4418456265815e19d8aea08f824154dcd2a34b86f24aa4aeb34b977616ac25a10a44c704a87fa171813a8b890ca40a90ba4129f0a0198456265862216a8aea131987a1c597ea32a96fe519c70a8b44cab34b80a608780ea0d384265dd471702aa351131cd2e13198661c58a1d131caea0358caa1c6870e5bf97ea04b80a608781ce13189f226f932b27595c932ad49e378a32a15d4aeb34a8d2e1a18a1e61989d21ef987a3988ec68ca8dca53297e91efc6861b586ce5bfa2d25fa45ab04a87fa171813a8b890be441899634b822a519868628786861df930213098d229e8de28ca814e63297fa7bd970d130c6861ab86a25c3a2d25fe412b1fe85c604ea2e242f910611589960578d2a34b8caa39b932a54d84c219d87be16a812a04b8aea54e87712bacd2e1a18a1e4058a7a5c386aa5c747bf42f91061ef96422ba94665739681590cd2e086842a59555cf1a186aa29e9691519d0be44185c61dc4aeb1718d2e28786861dc47bf34b814e166964a5658a1e2ba968116ac13a057845632a8e6e01987fa171a2e24329042265932a54d867613090be4418d2e1ef814e1668a1e5738b0e2c595965908aea6318ade16a4aeb1a9946516ac99634b859a28785c62ba86a6631a29616a564305397128a58ade16a559734b9595573cd2e05f9597086822210a96e91efc7fa8b890ca410806634a8d2e1ef817e54ec21a088842a8be96e91efc7fa8b890be4418b162c387be2ac8af62b798da8aea2b26388dd229e870e5ff47bf34a8d2e2ba8b9a1a1821a0948a1e29e877e4c0970e1ab98d1130c13a01987fa171a2e2432904232a89964ca953642e9f0a34a8c2e30c8c36304966e60587be1308b0e2c5986a2b78b9a09f977516acd2a00885aa1668a823538ec63bc44c334b84c205f47bf04a800e04b96fe40586861c6870a1ef987954dc62259a8d165db532b39b85c68b890ba43984560578d2e15e8e4a04c8676162858e1a18a1e4ca930250cc9de27894814cac6865a0932a5c3949a1b197fa634853a02e933b37e84ed4cacd2a34b824e0834cab1198caa61d968e5e68d1734b827a10a4cab1198d2e195966e8c59775130c21a10a9775119c7fa171813a8b890be4418456265815e34b874608f824219d846608684af10a9799119d0be44185c611998fa1dc8d2e1a18a1e8ca98ce1a69805119c5c6)) (q (ReplayFast.packedGroup 6 0x40593025ae866a61d8fbe40596ba18e981619a987621297b604a800a17187fa493987e1c7872221a96fe61e974245d9ec54c0c9de212899634b8a1a0029432512930145dd0ee4309175512c00a13f90162658d2e286889a5ab8fbe19a980550cc9de405884a5aa866a5f48fbe277884a2658d2e28693020025017212899634b8a1a00290164c0c89a4935017212899634b8a1a21d85c61fe884e20a889a22d84264c097b65d0985a0198d96405530300285c61fe97620198d9613f84725fb973242e8efa0a491161f0524f21497de61f84fe60352373629235454cefa0a487c1277c9de21297c5277c12a1a1800a13e85c61fe884e20a88525d39886635806e3be8292365847242e90e644587c221d89de619851a13f851663297fa5a0904b37b8a1f02e84f1277c5c630b8c3230d8c121888652195982a5b298ce04c89d3392858904ac12a265800a17187fa212884e20a885254d8d2e28789d221d89de5f198d65d39886365806e405cefa0a49f9a11c49df34b87ba27789f6278946d277cd2e52089de57249d334b8a1e40589d254987ba569501713e97c6635974e6218d9601b8efa0a4847242e91161f084a65fe862a139924e63480c660a86c65c34eff148965d378e2f65dd4cab28a97891fdd7665d8850259546a734b87ba32a9432119462b37e84e9135c82e24e412b04a862a135970a6188efe62787f61a98de13f5c0c613947f70028cc6330989e1a987f624e893e168882e51990164c446a71a6868e5fd9466608412b00284fa3f586a63bf812a4c09152412929e37b8dfa094943628984661aaa2d550dd68214898c9454d43660a94be1a2915150dca261a68465412ccc6330893e5f9904a5fe530304a86a60029466053901650d9311412c8f632accaa1eed3021ee4cab34b846651b87bf27d95c904ac62a1a98efe6198d2a4128a2a45487be04a98151efc62a00294361ef8caa61e4eff18a800a34b8a1e3bf85a2519901650d93174c497ea59b85025ed53134c484fe142965d4c4d66214597a51a9c62a13586a63bf8d2e288862a13596fe002889a5bc943613f96ed3f5c62a1358d2a34b820e1a98a2256a96e9337d34e3f893451a9d6fe5c38a261a984661a696728ca96f1119cd2e555846644694491a9d70e3318cc25be893e1a3846518ac4d634b8d2a1e8820e52796e9135cfd633784d662786a63318cc218a893e1e88d2a34b9312255945255281be4c54fd733784d662786a634a862a60a86c61ad98d25fe99963f5462b18a989d272ce4639e462b18a8fd5135ccde1358d2e51589ca27889f627b946e4469461515cd2e51594824c089ba4469469515cd2a27181ca57f44d73378d2e5a3911a5129456135952d512d52a51489c2512552b27389f254a568f11987bb34b87ba54f89ce51347bb34b89b226d94551a9ccde3318cc25a4893e1a987ba5a398651eeccde5a486a63318cc224f87ba5a3cde21fdcd2e54994561fd952d1eeccde002989e1ee97fa13f97c6216968d1eeccde5a4982a627800a171969e6349ec643b911e1ee968f3f098d51eec4fa1fe885a5f1885e20d851a145974e621968e0a4890221d87b95a7d89e0028d2a32a99966338fca21698d51a9d69e1a9869260a569f61986be605569333781ae002943632a967254dd1523ff94a73f9955d378c8ba4468de2619986228a8465446ccc6330a021378cde25558fde5544de328b94bd337c00a34b8a222878efe21d88ee1f3889a50d8cde37894a654d911a5fa980a28c86ae454511b446869e28c91535538fe2555511b02b87fa616987a1da86d2377885e12f9742435911a45455375f0986213f97f5529cefe34b8a2250d88b628787ce23b887617187fa18a942e5a4885e109953662d98825d291767ec9151337caea18a8cde5a4850652998ad5a5c0ba13b56935f08fc65f4568f13a84e637b80ba5a2564f02e84e5591d7823f097a154dcfc65e6543718d9435529cfc663a549737b84ed50bd42e6308fbe62d543750d98b63ef885a6305437216942f3f18fc263f504b3f198751dac76a6184f1362b8fc263d4cdf52997f532accaa19c8de28ca8ae932acd2a3b299962bacaea32a97a6146980132ac50e13f97cd2bad7b661c85065fa476b3f0987d130c2221df424302980ed04eccde348412b1aca2ce66597e9002c00a04e815e32a824204a876a1e0866e130859622c95391dac12a0028cc6330876a269a1da08f476b04a8caa17187fa1308786527978a5d886fa1b886ee5ba976e5269765130c12a2ba8caa002813a0578d2e19b8596130888a28644c354d824104ac2422ba8caa002813a05787fa130866e3c4876a5348d2e50d812a50b89be525476b59087693c4cd2e2498a1d1dad04a09044c3090800a1308efe1da879a52790491daccc6330800a24f823e1e89645130c4c21e8949d130c62a002979a3f19781090c2421e7964e0908aea32a800a04e815e1a0866e1da96425dd8f121f389265e284c21a686a65e797660fa96e9) (ReplayFast.packedGroup 6 0x345893e24e946620c8e9e5a897625e0972a5e2860a4aa4e9f20c800a34b95aa52796420958e9e49196ba618974254692ab0f493a9491ca264c496c6546948d3a7cc2e30c8c3630496ca5f197fa619951a8994d171968e9d1c4c65a04a8cc6330884a20b893a1c48d163a7c9de5e2949e09594d11c4cd2e5c396ea8cd89dd196c12a1fe8d2e196884a20b885621687125a696ea5c297025b9972210980620f482923be834e22d82d2286906e23b91161f14713196882e2128cc63308d2e3458a2228687122504d17212885a34b88b61099645196c12a34a8d2e3a7865a5d896ee09586fa083465b04a8e9e269800a34b92aa5a696ea345964a491878e52385021968dda5bc478f34b88b22328a221e3842d491c60a18485de5c2971a5be891649152ab04a8e9e34a8d2e1be820e09592aa5a84e9f00287fa34b954a3a796a25a696ba5aa95925a38a2228692f61a187121ca88ee42e96b65b790e639385853a7c00a552960e019932a5dd96fe56a966e3a784fa51285025fa871e5a4c89a531cdee13a4e9f00287fa34b948e11888b242e8a227c290e61c48e9e605532b0028d2e4ca96ea5319596523566b3be87c5531c51a14584fe5c5964a53196f14cac9a659a85165a3932a1da96555a3cd2e56a95924c4871e288566b019800a1fe8d2e523846222c90ba2888a1a7c290e61a187121ca871e23b91fe5db97e661295aa1c59669583cd2e5d896ee5ed95922888a1a1a187121ca871e23b97ae5f697a647f90ee40295aa59793121c555ab34b8392092842d564c00a34b889a22c88b6523842e0929311552d59254695aa5bb97b618185d25f4954a5eb55ab18485f617798765bf954a60555935a696ba5aa85f217e85ca5b196da5ad954b395871224585b554ed51a5ae96c617c96a9546d51a5ed85fe5f0552717d948d04ad4fa04a551b17d860a61854fb34b94cf10988d244354c7226904952fcff253e54773ff84c550dcdaa1588082125504b15290494c1d306184860a62d53cb40a90c94c1d7c218597d104ad6a204a92aa4c153ab4ea89be4f252ab30c8c1250d947621288525d886125e692aa443547725e978150dcd2e4c2978228a978a1e58a224f0c8ba443530b1fe8d2e212884e20a88525d8972a5df97a20198d9611c82923be90ba44587c21f1887623b89aa51d53075a887fa34b977628c8a2e5e0978a212884e20a88525d8972a5df97a201985f636584720a48efa42e91161f087c621d88ee286523f174a2b504ad6a204a923e5dd910e30c8c122148eee3e652ab3b98f9948fc22248f85f68b9523f002930a3fc930504ac12a5e78ede4f04cab22c89dd04ad7825a8800a04a860a17f85e65d897765db854e32a412b5e096a20028cae30493c204a854e7b0978e215885a5ca8be25e883d22ef93cd3c4cb16546412b5e0800a1fe976204a976e32a84fa8b890ba7c292f214d976532ac7aa1b88ca904ad76201987fa3318cc234b857a7b190ee430a2e211c8d823658d8e5e497a25e68ee64aa977620d89a64ca8942286400b04a878a002459b167859a358923e13c4eff3bf968a14597cd3bfc51a3bf4c6737e84f11dac4fa5d884fe1469766412979112bcb8a06640375858fe2583400b00d84ae5918f121da8c660028d2e216943622e8f8e28698ca14697c550dc85a00d8f121da8c660028d2e50d88b651dca1a5e2543713e88e64cad32a22697894cad76613f97613c4d77600dc76a3198d2e00d932a61940371da8c6604a800a13e8cc230c8d2e3c4844a8bd88b60e48a1a50d968237b851613c97c600d80c6122882e2168bee35b859e3ad8739515c3821094f131da8c6634b8f124cad4c62864f1300297fa142a31a5a047d74b08fe24ae476b33084ae331812a16589421f584528bb800a13e882e19b86728c3876a3c497764ca943359585165d8532b04f93293c4c4fa2ba8f1250c9449358cd621378049512d7b659b851e61c54338cf851614696893c4c07a02e811213c8186826476b3318cc212b812a165894220d882e20c866e19ca30e8bb800a13e8c3630483a204f876a4ca8f1214697c23f097dd4caceca45d8736493cdee13c517702e80b21cd510f3fe8ffe3f9963d319c4ae04a8cc633089a687689a612b8d2e2778c6622d84264aa4c672778d2e31994ce2778c662798fe25704c6712b8d2e50895ca25a910d12bc12a26584ae1e2917649389de2528cae304884e21488ba22d8be24c0932a50895ca582939258583b6319530334b93ae51d93024da532b279940656f93864c0c2c25ca524f53189dd45dc9de34ba33628b9775405c1be5ba49df34b953a27789d634fd32a52049df54e8d2e51895a61bfc9e6564462330c8c3620a88ad12bc99604a86861fe8d2e2778a1a21d9016188864619486561e186fa1bb84ae34fa34636386fe214985134fcd2e10a8d3e5d844af34b84ad34fcd9634b842a5db86ff1718e4a1bf806604ca2de11c46ff1d18d3e1bf96ae5a690ee37780ae40284bd405c9de)))) (q (q (q (ReplayFast.packedGroup 6 0x85f42972e9829528fca3e2a644d736e84d532ac53a378436b02d8369322c14a7314c37020a26930bcc56852446b10d8469304c06a48a4bdf114920d2d5cc4a339a15d2d2cbaa7d54a8b2a48b5528ac3c6102495b2bfa12924ac552125478f661878e4889cd614599b9232c45689e860e8a0483b24a8ce120dcb96044478f66199e6741850275b476b0ed84651becc6e2c246e725683b60f746a725b82ce33f9fdd196db7e2039b6d16dd09249e8c8a3f345b33a68e0a3bc44d72f78a85119cc5649c41cb0538e627e44043010800a04a919a0728d2e119842a1da4467010800a04a919a072953a09c876910ec09236c8a89072cd2e07295964ea423f3af8eb635b41cb002885a08f81ca125423f304800a7b08cae2158b0a216812a466804234b808e08f8426234843a119974a6308bbe6294467002812a46684663f8898e5084467002812a466898e507443b58296023fa960508fd7765e085fe5a841cb36d942d010c0421e5800a01081ca1b8823e04a919a527976e5e085e6119423f01084fa07286fa1b886ee1fe878e15388c9072c23e01086861fe81ca13e8536153856a15997fa5f198ca5a0843a0168d824c241cb3ba823e002812a466989e01098ce072860e20e92f65f144675db85ea176846508fc12a34a85b257f8d2e520823e01085b64d3949e13545b71e5804116cc23e01085b62698cc633085b21a989de24e8d2e04a947a32b8c1220c88362f8865a2348fea51f465b34b86591a9c9a604a8c3230d8d2e32b8c1222b88b620c88362f8865b109930116cc9a6010812a279865a44695c222e85b1196c9f22698d2a3318cc2277959e24f86ea1b987964cb81be3f4971d16dc6f61b78fd261244d740586e65db44675d896a222c979908fc0423318cc2269857a24f8caa04a800a30c8c3646689de08f846622b88ba20b84d61d085b64c497c204f85de5b145b717685ea17997d25aa8ee604f9245135ccc633089a615e893e13588f657295c216ccfea57144d75fd97c228a85063b298ad119c00a04a919a0108cc633089a615e893e32a86f61bc846613588f662e87963f48d2a34b948257f81be4d344d734a8d2e51b95ba06f87964cd44675c285da17a85e65bb971a22c9699010ccc6330804211989a624f86a5119c0420028cc63308c2e30c8c3630484662d2893e60a989e17985da5b297c61538839119c12a0029199072d6ce135989d010cb4a00281ca010a28e4ca812a5e2979e5ba86d61194043072800a04a919a2d28cc633085b224e87da16d8e5616e80423b48ee64aa8e561138c2e30c9ece36d8e0635b45b7002812a466882e4c145b3002812a46686a616d96ce6278e56135c61663341cb527826e002812a4668b4a1e981ca1359ece4c19252395911a16e802e13941cb34a8d2e09587a6536943a53994a207289f65c344d7002812a4668b4a3318cc213e87aa09b827a4c584d616c85b600886594c5d3063b992452d2cd2e2d293164f053074c196c65aa860e5b653c304a800a46692aa4eac85a591532b34a8d2e8d65317002931609d87a94c5cd2e52b5207052a1dd28aca2a60885e262d4a2b176860e61047f739a8d6d1dad7765e085f25d8453f10e920504ac12a233910d04ad47628a876a04a800a14f826609b87f54c4d67e5f085025fd453f51d8a2a1da853e00287aa4bd949e5d997621418eee5e4530b4819f7a11b52f73318cc2212882e4bd47f75d996561fd85121ee97914bdc93a1b88941491d2465e997ce144965d491d24659885065a25247140851e6004a2b51d812a1da800a14f92461ea826609b8a2a5d89656147979237b93c213a52473318cc21bb86de24f882a2514de3099a1b1253c0ba044476b51d910e2348de244388ba234894e28aa2f61da94313bfcefe5124e9f35685b928ac53e04a800a3318cc2212808e20b849624e8942354814a1c185b9253c12a002910e51d894e1ee9316234812a38e826a048494f30c8c123e6885a2ba46238888e1114fcd2e14f8621232d7825ba97665db97621769499188c62253e978920ec83a6339fa260a85da5f188b3023a27d20ec5ea183982a5f1814a16f808e196cd52125462328a883a196812a0028d2e6278622277875a61888b65e0826e10b483b20e88b25e2483b196812a34b88b2627883a232842e09b94d120ec00a523894e20e48b327788b208f4d1705285b11eecdaa1c4c08e125465b002899d14fd3c2286412b04a8d2e14f94ce5ba462334b87b914fc712196800a34b8d1622c88b614f8e9e18887bb1ee944626c950d1eec9ce26d9441188c00a196871234588b222d853e3a7823e1ee8d2e1d6924618884264aad6a25d8860a5e0524751986f260596ba17797b53a7ccc6330911a1f38622519894514fcc2e30c8c3634b8c125e296ca5f195aa10b9682095853e549986514fc51e1458502632986614f97f9345d4fa345882a1c4865a3318cc25a897625e2930a277861217d89465e6999e5dd4d171c4865a0028cc63308d2e) (ReplayFast.packedGroup 6 0x4b6d2da4e5525f2ef9f6a4978f295e1cc1e22891215dcc276068555b2028812707525b5e297863114acb2399c9223c890671141033bb8101240c6462128491239c8f22409c49163c132392858d040d85a5569b7a7098aca496977237b8daa39084f204088e55dccdaa37b925a39097765dc88a22b3525b37b97765dc8f7a3e38f9671f912221d888e22e9c627c088120a48efa71b87c23648bbe4964acb7098dee5dd97726de985a5569bfe01b8aca3e38f9671f8d96207912221d888e22e9c620a487c244590ba11c8fc217189a271951237d384f20338c452b2db7a6ff9c2637b985a5568aca13c987e2394acb37b97765dc8876228888e2b29c6271b912271f8da2567588b3fd9611448cd9a0a4880a01b8bbe1f09122445918a42e9f1a29784722ac8e763908d9e71d587f0408e423688d9e61f585b5568c1a3108f8a62288a661683a2239588b3bb9c25621debe11c555b15a85467095553554955a3fe954d554cffe3fd95513d4cf5228858836209c7a88c9b29620d8821ab86d270958836c686a26c4587f71f8fbe71d587700b8022046587371984fe70b4f7700b80220444de789ea28218585ea69b489f2bd889e3e28de615c8e423558f75616c8a641242d70a482d51f0cefa1f05853365881e01b846d4f2c05e4f280ed162c4b60038589612cc62819584333a9f9d60ec0b288a51c70b191c630b41df0cb841e0778409461c2d64618a610b4c2920b458332a78af9211c84679a582b00c803a08258233c99be9605df4e13c8dee2be580f3c98d254f2d3ca11a580b53484ea37b8efd601df021268daa2be502f05385c103dcd7e2ad80f640b8a59600c5827ba84b15ffd47e19e848d5fec0825fbcdaa12657eb2ed8baa0c157e72cc8679543cf0a1fa4d033408172855a1cd21bc86e54357df35f853e296917e435579b08a996d5bad79a5ba46db12986d93d1cf4e1be8f455f6c0620f481795f4c85a51257cf212848d5eec51a8ab57af2c5812e05f57a702b869e12d579f02e852e047579b5e6979e17c85f66b9579f5e69aca182a2995e6c60e18485fa6af56eb5e696ea69c86168a656eb18096e95e6dd0a69f85fe74a578f7f18bc15e0c78a08f8ef15d6c2be0495757833a0a95d4c29e0bd574f2ea8bb23d3574b3e38da25528e415ccc89a5cc57430148d762c5973b2ad8a595ccc71e14a84e55cbc0c20328c460e3a11231b88e1349c3b63494e6739985b95c8c2c2049571f3f895a55c6cffe3f896095c5cfe23ff95e15c4c76686a56173ff961548acf3631b995526cc9b248a4c4b312a1e92f1cf6e85948ab3138bc503ec23a03e410331e810106ac8aa1c1892606a9f66170570f8279d75166c44a16643db33f83d916dcd0a16d57030c5a09149fc43e49f56ff2cc8ef15becb0239a56f33c28f4d5bbc67a51f866d5bac60669d52fb4be80de53a56e736b8f4d29ce1fa29c849d5b8cbb62ec87ed585cfe258556df31b8be95b6c0e681256d730788ad08cc75208c518741c91855b4c4da1cc4b0b29d8b095b3caa638156cb45f92152b0c0e22b056c733aa03d5afcd6e7aca05947ed1fa82956bb3a687355adc78688e56af2a98c455aaca02801569f0b08bc95a6cdb27c94feb5378fea539568f1789c455a2c0960c144d74cd8289026c09a1354a873708a85438d15e43854472809445595c786595564382f8be126cc9ce26c47cf1f396411c5c50a1c551fb46891f95a0ce921e886812afca922af566f03184f14cad32a012529b0c789ea4a65663840890d597c0b20125657165866d592cb3629f4be734181760f84a7329c8be5591c16e0f85643280960d080c0c6080560f265a20d16bcd6e39f8b0216b8e692dacb6a31155c716586751bfc9f21bf55bb3dca115290cdb229055ab27389be56c50d314f80aa434559f2b38e41565cb720a255930239449552cd4e862552b7f184f14dbcb8208152db4db80e24b65527027a161416d05a08c551b215950f0258499079c09607954fb0508201536c2a21fc54d313984ea0339fc52d2cade7a28a812a8caa22d245bf39585bd533c446113866d52bc47619b549b2b69f8d20cc2a220c87ed51fcdb612654773c18fb5041caa20418af951ac0b2044471336f864a1c4545f36e80927c941e736d849d076c1da079544b36f8499511c5961ce5443165873128fca3e89754332a78e0550bcdb287c540302e81194f0c932223873126cc9be26c959948ad45e48a94714eac01e00882013c7dd0a2e99dc53c6cf1e3c695714cdc18606280494cacc720b9a1194c5e2722bb53136b38bbe68c530b0c982ad4c0de027848bbe6f2522b26c922903ec0b201e811903dc0f600080f94bde06a88441030cb81020e852ab282a00149cca0a7a0525326d89aa50052470d08a0e1054bc733d8bc548ac9aa26d9469488c50e7bd520f3c99ff5446cd0683750170c5a1c52b1cc4e2b14abb3138ab9358c44a35849d727089d53b2c9f654a4de3339a1592e9c5ca88143f70c783f52a6ccf2)) (q (ReplayFast.packedGroup 6 0x10f80a2171857e1ad86ba03c8296385921645f8a5a2c3819e7bc826a691419f1549a3a6c3807a099819d0a5c5c66569966640991e08bc08e7e440f33628a3a02a874248492164879f0a352900645f902a5328ba25ce8a5e03c80ee0c587b63d68b1231582b608b905241791b20a58b5e3248a3e30247433628e150b5c10217585ea0288e6e7e39c6615382d50e7cdd22ad8d8a8c0853d0b5ce6e0289f8e697808e04085ea1759c6636285c612387ba1c487fa7269ca60e79b8201c882e7208efa0b58ab23df925d0b5cf7e3be80722ef8d8a1d08f2a2ad926265b901209982d60d381211d0c0723628a86497918a351921e383439f171808e36141030288e6e1719bfa0409a5e711860270f854e2d1410329c9c4e36281020289bfa39b85c62129ef6454855a153855e6589c767148742540839e3b65153717884a3628ab21239f1e124801e00980960209a423538d5636a9b766588b167148bbe2a1917a7c291165609c5e52d851270884f221d888e4549c4152dd4b629994b90e7d2166dd808e0e74a8701c9f6929cc0a26fe809e1718dc21279ec2153884a70f860271141030289bfa29c854e040439f45f8a85040ca720289bfa39b85c60409c5215587ba0e741030289bfa1718102561c096361c856123410304099620289bfa1719ec27138ab629c8e6e6dd8b466979a422c5974245e9f0a5f380262128f221249c5e3558bbe36195832049c421fb88762239c2202a8dd214484b9361d5865608d0e79b4b4702387121239c5e2128fca7114a730289bfa39b85c671d9c3e54086020239c465f385c60289bfa39b9c76540808e70f86027119ee27178d86040996229c9f322188daa3709c52713976e2a1c05e2ad8a5e5ce8bba2c3830600e9fbd29cc5c60289bfa39b9c76540808e70f860271181026589b761d09c4e7b58a862d1884a29c474317180a26fe8e6e71d95020239c3e1809c467b89c5e36187425dbd18a4878ed9435cdaa38d4edb13e852a1579c227148dd22ad8e151d0c05617180a26fe8e6e71d95020239c3e1809c467b89c5e3619f6a2ad855e71441030289bfa0409c3e1809c4615687412b5c23a860474317180825f341030289bfa171808239b8c3615481020e7c84a69741030999cbd028ce6e171979617e8d8e17886125db9c3e6909852658807a09985661ea86862278102046812203e80a202f80ba0e1839e3119c227d9806e1d09c561418dd212d99964358f7a42f846e1fe880a237889671047433b68741040c07a70f82661718102065489f02d837a04441032ac9c3e159826617187aa1a1976e5e5802e0508f762e09b160de83860e781027159fa2708952a7f188a663a8c45040ceda2b5810231184a21d0c89e1d05fa31418dd202ba3057e6c02e0655f8b01e9cbf61d8195614c5c639b968e17e85e27e69fa27d99ffe72f881e61490ba4459f8a20a9c4259a9fa723b899d7e2ce6e7e2968d59ac29259a5fa31718e6e7e8968d7e6df9a7e8c84e2685f9b14785020409c517e4c1427e95ef71718f2236f8e367bd854e71d5ef71539501697def66939a4217a9a5d7e3dbfa70585ea7015cbf71785e272f57975da85e25e55f6789b9b75715dc521789cb95a3dc56183968d715dc561769c9d7d6cdd2665492b02089297d5c0868634c3b30e8f997d2cf9a3da9f473d887ed4e7cb162ef939d7cfc54e7b05ef77bd9c561799c9d7bdc61617b9c457bcdeea70f9a461779bfe1799c66171884a2685eeb17181a17b8c86687e5c7771d860617b9c3d71ddc561749c75540da4669785d669054bf52f95017afcd9a2979e8b8648469731dcc622a5e6f027a251491c1ea4915de310c842a0caa13546ee04e3114b632a48b6146dd1b646e8e1e44e9d7782b8bc9735cfe23ff957d731d1c246c9f6171fc3120eaa09171bc2b2712569f33f969d718c2be83a83d50f6c2c231583d9712cf3e5b75beb282a1356dfc02e0665b2b3a88d216c4c3c60ca841e1035acf0ca841e28a5a3383483e1679c16e89251731819a05397ce5e2925063418917166edee2425599f2cda26121bcdbe21b573b35f9739162cdde39386ba162523b7c290e66768d4248e599712da2fe38457572bf97562d646db1d486d9661e20219b9199655c52272641470518199516c972255945963fc32a10258fb054820963bda4608799650cbc32e673560713c837a7f1557b17b9ce13c6cf1a5818f2655e58eb2b480be29158e73828f99320c31640582be25b907a41f91da4248c9a32083dd638ca2e72458df2e494992e9d8de8828ba676d58df73e9d2a1759ce5155c55681458db33fa0c9635c54649358d30e6837631149031538901633c64630d58c753488a27d258c336386128ab535b01f83054d0d35a4d0490b3e9896a0ed8909629c34635b589b03484ed4d6cffe4d6589715e867542dd0b67f4587f3a28d6d616c3424e5c40e825841941aca3a41a53537d192394bec70a37b929d1fdcbae2ec8cca33387f54b6d2da4be80e60369351) (ReplayFast.packedGroup 6 0x17a9abd694c61617b9db5179daca77185e67825a4369085f618185d273c5a436909a7e1729ab5690c5d617e9a6d4a6cdae5d34fdf3de8fde4a64257100825610a5a3f313a07500dd10e00d4b7734a8c222dd8ce124bd5ee3fd95e920ec92e20e5a1f6ba9d2e1849e593dbcf6e7db53134c49ac1297cab6297564705082462dc80c6591578731097855f7c05e5f740f701780f5667ccea86558e301d9ebd5eeca32638579f17d97b949fc5ee49f4a633668a6104dc5d604d42b71c882b559ac81259a443f222843d5a7c2466674d93315969d2a1cd922a15693020979d498c5465a44e67020926122cc66622c41570558e6548acd0e48a59db1c2929e356a2c55c3c7d65c3416328e81614f0ca024f0597733da12149fce4a49f568306396815aacf725aa46ff27386fd218c86202582f5298c07629859630e48575657dfd6446591f0339f21560ccf256059030ea99e50fcc2b20c783f163fc07a8604bc73eb8bc55bad6ea1a08591633ca2e7d0588b1c9a2f104dc69204d89d120fc83e24782aa2fc4b0b3438b09614c5fa16457fb363a2c15f3caae34453f34fb8fe24fc57975e59c361a59c215e5c6a21a29c595e3dde2800413b27c8f5e04e9e715dce00a5dbc25a82354471e294455d6cc762be573b34386f94b0cffe4b054b752d85915c8c1ea63f568f1e8859108cc1c208c56471c98209239dc922399c85379cc5a35248cb16488ca379563f08a923d560e16a82e47d756087d54b0cfe24b056170b099ba83f55833ff8fe64b455030eaa02a83154cb31c8aad158c5625fe54b75a39f8d52accce3308c45528cc5a8294eaf395a2c5258c9625914eab55789ae5744d433aa8d423ab549b039a0f94a6d29a585963d4a6cffa6224f2b1918f2949cce8e7d4526f35e8ab62a1526315697d10d5cc4e0d588a9497c222640520b5f48f99461ca928358abd45fc866512515365d8fbe65e513f663850a73350ef0c59e790bbc2ee71250d70ca841e49c506b0ca9271416cd0605c83aa8709e75404c4020834a9b7c8978d119c3aa11943f30ea8a9a7f583f12e8ccfa2e848473c288453d6ccba39a4f2b2198f213b6c31649b4e371a58d21383e00e1ce4dc301fa141361c1427984d4b33c83aa85aa011351c05e5ce4c0b2e48e952e8cc4e2f24b5f7589b4e1ad9db52d1c72218a4b130afa1d12b5cc5e4054ac70c5a0c129ccd0a26297590fdd29a44f83f528fc0e60b08ac51fac0da83e47cb33f97211eddeee7f6a02d164c5924664743037905a61245933ff8fe6548457f0298ab603ba21a386443f244882a1fa401710f859243b911e48280161f2453b5288ffe52a4103735957503ccb3652640a303c810217b85d617a80a239b85c614e9f8e7259f3e719453b14e857e6959e967b0457f2128e367c78dc27a6453b6ff9a3a70384bf09d8b3606842d731188a654a428f3738e164849f0a1ae853d03cc10217b85d602885c60b580f20a3884a12f9a464359c7112fc84a15385567c79a590a3dbfe3bb9c11090cbbe362829239d918503cc2d604085ee17580a217180f22ac8ab60a3884a0909f1e1238082640424315382410a3dbfe68e995a09d85667e2419f31ca03103cc2d604085ee17580a206780f26ff9f2e69140f306782d60a39f2e04082d6067828e03c868636285ee3928e6e171884a7bd848e6339a66025990268a8a8645e9f0a464853e68f86ee1bd9a524959a6103cc5ee17180f27cb884a12398ce124801e6408d4e13b9a3e0e7c5120e740f315f85ee39285d610f85c67cb87aa12f9a3e37486b61ae9a1e0939902017851203c44bf12f9a5214e9a1e1b18ede698453b2268fd512fc6b21b086be68f9a628bc9a1d0a3c10217b80a21719a3a0a397710adc89a18a428f028810217b9a3a0a39bf63628b0e0ad86861bb86f67029c1a12f8a5a01780726569b6e0e18ca912fce4a0a5c29645e42b704080a217b9a3a09d85c606787a90a5d192495428f04085ee39285d610f80a237482b60a3995a14482960e799da15f86ba03c428f0ad8dd2028810217b9a3a0678e0a0b58d8a39285c6099807a1ea86861ed9b0e06881962c38f760a383866db428f02b81361288a3a10f906a2968ef645e9f0a40199da12f828e0a49c8a21d882a1fb42b7028810217b9a3a06785c6013805e01c995a6db826606583863dd419f04080a2067805e0ad853a159995914ec54e0adc5d66ff82431569965067c10217580a20678dd21d0854e028819e37482b5067c10217580a2090819e14e87436ff852a709453b15380a2090819e0adc5366fd424313e8296362810217b80a217199da14e9216487917e40a8a5a2c382420ad80a603b821a1d085260689a391d0c1a268f424313e810217580a26ff9c267bc852e0868242659453b13e87410adc2b6657852665642b714e85526fd4297362a301067c4fa067839e04085ee17580a217182960ad855268e9b0e1edc07a099a1810adc5c66ff9a466c680822b5419f13e8d8a04085ee39285d6))) (q (q (ReplayFast.packedGroup 6 0x11f889a60d97e21488d7621380aa374a302847406f2ec8bb61fc981a60780125ea8baa11896b2023827a200880601b973611c984d09ec4625ac855259980125ea808e6078056604847e60d852209e846d11fc55e5fb427b599805660480125eaa1e260f860260d884e155950611f974e09e45572ea8c223038afa2cd9525154c0125eaa1e260f981e00497aa3998279118c05600497aa0578462599808215697fd118c15e2ec8bb61fc981a607805600497aa11897e2154852a15580965bb9585155c0125ea852a015981260785fe05797360f493c64ed96ee148801e4939835154c0125ea852a01b44630148056604822a607815e2ec8bb61fc981a00497aa2ea8462200880601b9736613809611cc302235a1ad118c056604850a00497aa2ea846211c95265f99f7111cd8363748056604850a02a982e2ad80ee407976a7c29a6111bd83603580125ea8c223039f0260b8afa2ad94b1118c0125ea8baa36a84621579492546982e52e9c36613446301580125ea84462ec8bae2ea95267b49f727c08e2e3a18679090c056604850a02a80125ea8baa84790de40a80ee2ac8ab67b4982d015c0125ea854e00497aa01586463348cce2ec8bb6090882e1fc837f1fb888a24f424300497aa015864e60f86466078242216827b3f2984d090c0125ea8056191981e606806e3338cd2250864e60f864a5ac8cca32c9f0260b8b4e2c5956a55b8cb23329f022d389524fa406f00497aa20088065cd886e613405700497aa0159f0e004854e5ea405700497aa6138056153801256197a9015c0125ea8cd23338baa5cd854e7b0982e2ef805660d8daa1ee855624096b220b981e25083d250289664f340575cd80125ea854e7b0982e2ef806e59980562ea8c223038e0a2ad8afa547827a0d3837e5ac808e22c848e60f87fa20b8242606437f2ea951e3328cb2057837e5868eea2d3437f05d942509ecc22303806e3828afa5998baa4b682865da406f00497aa02085525f4984e09e892a30d8db6212806d09ec0125ea808215497d26138646193806f6078fca60f4013004837e5cd40135da870201b964660d8d822cc8392004856609e81222ac846e5f88506374a226118446f2cc827a0e4856611b8cd230a878a593842e2268419004cb320e487025bd8012613806e591983611b84566048472146807a098846242e9f0a20a97e22a1c542253482b37497a51c0c012613806e59198362cc846e115882a5da83921c09812146846243391de11c807a597a1461128ab20b697e11c0cb320e4845611b882a02c964660d85c61598f760489c222ac96b22a187021bc98465f885068ae4a872e0820920ac24e08e847319b929a19d42df0219699004d35a11b85c601b964660d8d82207847243391de004982e0b797e2591983637485067e542df2cc808615080ba36781110b6cd821419c3d004c46e171806e5919836360881e11c90ca46290c641c90ba7c28b321158bb22ea8bb62ef9f1a2a193422ac82de13e856615098125f88dd25e996f6614a14601e96b205c82da0048292847981a21d87ee20a866d614cb321508566591845665897690b7cb0e2ea934204898760d382de05ca2165ac564b21494910dfcb3201f837d591d35a2cc85722bd8d9e048535b5da827e2cc4f430a0826a19d4b332cc98123bb98362cc98123d08ede6114f43599805a360851e11890ce4778dce3d04b3359987465918b3260d8ed659987465918b3260d98464d6822659296f5591d666016851611890ca40a874611b84566c596f659186766148ece592564759985160168462432902a6c596f659198363b5964b60d96665929845591c5160168462432902a6c596f643391de360964570fcdd2385585311b85c611596b219d8ece8ae98452ccc46e115884e2cc8675591ce163748dce5f89646611564b016851611890be44190ba7c2846e171871663397e2609871e498535b016851611890be44190ba7c2846e17187165f8854637b87721a186ae4a796f51c5c6a21c54b332ea8ab22ad982e2cc8a413d0cbb22ea8e163849f962ad8f7a613982e36e8f41118c46e1719e661188d9636087fa613949260d484f2ea9649176cbaa2ed884e4d640373f7803511bc46e1768fbe3ba983d5f7cab65f745db1768eea11b529b2149299176d84e16485da7ff981d59aca0a25154932ec8baa5244d9f0e4976911bd81270f846e61388524a6985260f446f604859217d85fa5ac983e11b84fa14684fe14598365f896661128dee41296965978d9e226873911bd66a11b5c372ef973559ac7fa2079a6e5cd446f70d8d9670f846e42e9116268882a213981a5cd9fa659a5c3f60785f21645a635e984b669896f5367cbb22eb8d9e8675c372ea8076019982e10e96b1708c07a09a8111592cab22ad964a60b5b17029822603b5a7f19d859169bc08a5fa5a631008686284437f0df9769597c07a2eb8bb6050965d0dfcbaa2ed837e0be45db18385da60f5a531739ae5179c5e66949aa2) (ReplayFast.packedGroup 5 0x7c7a0527c0951a00796b2198982e2d3973660f8b162ef94f6562850a20497e2606888e635418300497aa018884a59980566048cca2ea8cb20a48daa592855e11f984e7c7a0527c0951a01396b2171866260b8b4e5cd822a60f8b162ef939e7c6958a46382be41181810a4c0125ea806259980566049836148812e5ac81e6171866260f8d7609e982e2ad97422c5918a48c921e34d8e1509ec0125ea8baa090d5262e29ed1079d83604b80125ea806221296663088c0e7dc982e2be8ab609e929a079984e090973509ed82e5ac80566048cca32c983e2d386063c4424359980125ea80622129f7260b8ab601598121488baa2ef926e53a951e45e852a7c295da5f8874a14f412f0159812599852200497aa018884a023865e2139f1e69b849e7b89f7214a973635c984e60b97e249b8dd201bd6ca385406300497aa01b8856018806e60780125ea8cd23338baa5cd812e25e895620b885a250984e3f2983e199843a5428bbe60b412f5cd806201b981e015981200497aa3348cce2ea812e11d919a180896660f843a60b882e21689426138bbe56f412f60780125ea806222c8fc660f4063015981260796b217f806e00497aa018801e1218082120948e4669666148850a28998365f89826226924d018cbaa2ed82420be981e5ac97360f48cd201b80125ea8cce2ea882e2168942613827a60b9ed22b78baa00497aa607973633496b20f4806e20b981a3338942216984e09e982e5498b0e7b48efa0a484420188242015981217f87fa111966608a818240e903244787c61f088f221d982604b82d25da412f01598125ac966608a96f6029812e4018b8e4a842d32eb8bb610084220758a1109ecbbe50289565064243015981260796b217f806e1fe80125ea8cd23338c2a303834e090973601883d220b885a22d981a250984e0a482d23be906e41c911640f90261f19f5e23c96f66098d9e59983a208a84025f68a12003871e03a850a5f8424300497aa215806f2ed8bb23338cd201b837e250406f60780566048bb22ed87f2606806e6098a2623c8242154966600497aa023847e60d855621395b5090cbb600497aa2ea968a5ac981e2ec8bb61fc981a01b982623c97360f488024f8406f2ec8bb61fc981a607805660480125ea806e21d827a5ac85fe22697e2090808202596665cd850a0f488024f1847a4ed42435ac805660480125ea97fe11f855a60d966608a8052090427b154966600497aa878983e02388760159812)) (q (ReplayFast.packedGroup 2 0x2ef983e2d38b1653d958a14388125f8981a22387ed04bc0125ea806221280125ea80f6018855a7c740f7018805660480125ea8baa59981820d3829260d81e6148812e19896b260f822a03d824260b40f72c580f50a4c0125ea8062212966601598123328baa32c8daa592855e11f984e) (ReplayFast.packedGroup 1 0x497aa01880f6015884a158405700497aa03d808201880566048cca2ec8baa2ed8cb260d827a60b812e5ac8e6661385da212855a5cd947e))))) (ReplayFast.packedGroup 0 0x60c48a164412f121859103dc66216440637b6817d015c6964694013))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,58550957),(4,55399466),(5,276136600306751655651071498),(6,242182508035591543275916292),(13,248),(16,58554549),(17,8636282449259699),(21,10492577332614666),(24,5388982192421737476),(27,11442150190387240),(38,32935873173),(40,22859012653),(60,31324445316),(61,31859231276),(62,13766481484425),(64,47218740),(65,8177644760814215),(69,7223261002009732),(72,13766483845257),(73,1659510221278818836),(74,58550849),(75,24336730668),(77,20493046666767),(78,4476813809827357),(79,29968112265),(81,14039614823044),(85,27291900075),(86,7118946850904203),(88,472901975265379155712518),(90,23932512403),(96,30783392300),(103,16797136160921),(104,27425579149),(106,25682597543),(114,32123213455),(117,3500961728144154244),(118,3735817411837107844),(119,10947106513543),(120,3501489495608204420),(128,6133578140294794),(131,14179607584911),(132,211743),(139,12186476158605),(140,9575584365814280),(141,9575447057932808),(143,8531072653024930),(149,25682068111),(163,1025689331325168799241),(165,11442563045424686),(171,12252775786643),(173,32128192679),(181,2051487104606995819654),(182,24753123380773),(183,16315023723145),(187,17139791915673),(191,28501422229),(194,161565),(203,4439367835569164935),(206,6838365632402564),(209,4511883240118262426),(212,37587527688),(213,1533938089839831048),(214,19253279076884),(217,16309915047562),(218,12528190827145),(231,3842321375841801),(240,11016496292491),(243,6838640511356036),(245,19524392069132),(246,2092666194026312209),(250,32125832847),(252,2687562530680487453),(253,4155541796699665),(258,11016497343630),(259,13078217176214),(260,4277481785309874312),(261,13078217174158),(262,13078081645710),(270,31865277069),(271,32530856627),(281,4087236379032089),(282,20075359784997),(287,31320001156),(291,12392635386500),(292,15692245061797),(293,15691170269828),(294,15692244011652),(295,15692245060228),(299,13831979209860),(300,10351222040580135),(301,10351220965264902),(302,10351222039006726),(303,26487380109),(304,5478632319866641933),(305,22573777448),(309,469895953078795663832584326),(313,12530342776454),(314,15829952975015),(315,15828877659782),(316,15829951401606),(317,15829952974470),(334,23397948456),(335,20217631100425),(344,31320001161),(351,1108698586738673324548),(352,10488934797694474),(353,10492234943715371),(354,5378642594998538279),(355,10492441101620749),(356,88108),(358,586198478063903916389377156),(362,42286223),(363,605607921810061620528635554),(364,31721578089),(365,14679869131602452),(366,16103756617354),(367,16311525660298),(368,16105367754378),(374,28369562249),(377,4258024827672092717),(392,10317281478887464),(394,16448428265639),(406,3212344186721561108),(425,2995145789423133),(438,2787442124183145030158),(441,9998691797842452),(446,17140733544596),(447,12806283623967),(452,16860072462989),(453,20218437193225),(464,2571761058587150),(474,4087236386372121),(478,10383794401464336),(483,8174891275718697),(493,2995146326817305),(494,16034767653517),(495,6548699725979167),(498,2994940296313369),(499,12875151531693),(501,195),(505,12806297577106),(506,849632535856824985617),(507,16654588274322),(509,4295746193206367394),(511,6626916073285685),(517,15969947823752),(518,8209522932124804),(520,1071571583011992658964),(522,10351427526348303),(524,32528492181),(525,7083624099024004),(526,4006951489216804523),(527,32932980379),(529,32931145365),(536,13010166950546),(539,32927468181),(540,4402140498267818132),(548,64317079),(551,11565176787588),(554,23376050819604),(556,31853726349),(562,8316454204688524),(569,3429362633680124987),(574,6130748004005407),(575,29979401279),(578,21586252686365),(586,15691842407049),(587,33339512896),(588,13081982624938),(589,5660817893913029149),(595,5922471102452356),(598,22962928652814),(599,7933291039),(600,5119330199421596689),(612,591396732940963293709),(620,12806291751487),(626,12814753958238252),(628,10492439491008010),(629,12803062398519),(631,29979405375),(647,15829951401609),(650,12872058743950),(655,1876493417822042649),(656,16315023724741),(657,15833181032070),(658,16108059989642),(662,11406618723912196),(663,5840366359381545476),(664,22276404709925),(665,32805067465),(668,4267729238553),(670,16448965138058),(671,14595962014349),(672,15695473642116),(673,11496591528580),(674,22967089927241),(678,2272956331818542517910),(680,8670639898832007),(683,16796599290004),(686,3665026206698516),(687,11546531981461512),(688,5912387942937547281),(689,9857678891561489),(690,6697972817491507),(691,8671397023421078),(693,9858297369999897),(696,12186336434820),(698,8178122433841193),(699,11970669802986004),(706,14872049166469),(708,1478410587986780762641),(713,4088820294521356),(721,16449638322343),(722,4115038294070364809),(724,3356245989398175262),(725,13041436692),(726,22962927864846),(727,1737170469836129591343),(728,22967089926670),(730,4439966383031819926),(733,8811239142405263),(734,16383071587470),(744,23380213666324),(745,4258024827678390317),(752,1163827537165161588665478),(753,32812922551),(754,11970670340647444),(755,11970670339852308),(759,16861685962389),(760,16797136956052),(761,9997661137811994),(762,16796599294612),(763,17212950832818),(764,16861283575442),(770,16317982791825),(772,22279762250253),(779,45656336921),(781,12393307523721),(782,17143959761095),(786,23380216818196),(788,4263158245247005),(793,16448426692230),(800,558107829684531526646297),(802,27425327757),(803,14592727393421),(805,22967090978374),(810,12185801661065),(821,8847524772546700),(823,37781520),(832,3418941756815889),(837,12805221734029),(838,47270115401),(840,13449173917031486),(841,4087445900257821),(844,1750181518664540686),(845,25028546304044),(846,8353566621796488),(847,6555167814090295),(848,25168269057070),(849,22279223282185),(850,3418938800881181),(856,8139638313653380),(865,14038809517709),(868,23380213643801),(873,31328406153),(880,7049264363806857),(886,25681284766),(888,15594727956),(889,3417908008730141),(890,8213862748890262),(899,300158026447919965649783047310),(902,24755145314344),(903,213845),(909,3525620247299856031275),(918,8425243860378778),(919,16451657373322),(921,64309897),(935,15897598187146),(938,6556267334107711),(939,16309646347919),(946,12530331975199),(950,10915890115400217),(959,8178122433302569),(966,17070931634752),(967,2180108711771348426797),(968,16860476166309),(970,16861685436581),(972,4494221511301360290),(976,8315423142519433),(977,4422057950488651924),(978,33350330548),(980,6732745409637518),(982,8390129952855210),(987,4457805617201508002),(1013,12530342776463),(1014,16310720352421),(1015,121),(1018,22580330536),(1026,203559),(1027,7298155903778819076),(1028,7261129466519695),(1029,9857678894709273),(1030,208749),(1032,203529),(1035,16105367754383),(1037,201485),(1040,207629),(1042,31320526473),(1043,207631),(1046,1389399799974607377),(1047,217873),(1048,164625),(1049,221969),(1050,12874072276633),(1053,17143954770068),(1056,215833),(1058,219929),(1060,213789),(1063,219933),(1064,221981),(1065,3419215830203930),(1069,1173121464749014554),(1071,201509),(1072,203557),(1076,969752721797568008708),(1077,12874072011409),(1078,13665638520768556),(1080,188199),(1081,199467),(1082,10524531889821712),(1083,5588619562386745881),(1087,196399),(1091,127041),(1094,9997661133616145),(1096,2273100658525699920039),(1097,213813),(1099,222005),(1100,211767),(1102,215863),(1103,1736990112672209195556),(1104,174903),(1105,211771),(1106,213819),(1108,16799269720072),(1109,199487),(1110,204607),(1111,208751),(1116,2180107296821870860808),(1117,8385998717784711),(1119,16861683075716),(1120,11442425605167148),(1121,558107830107708484234248),(1124,199535),(1126,45121580),(1127,215881),(1128,217929),(1130,213837),(1131,217933),(1132,211791),(1133,3091922545385173437460),(1134,595841864647958121852769412),(1135,217935),(1137,11422413320),(1138,215893),(1140,219989),(1142,7444104811786046486),(1143,208745),(1144,201581),(1145,6133923488812677),(1146,10492441102145579),(1150,12427242004845064),(1151,10488935200871949),(1153,31855302285),(1154,4494256556348623492),(1155,11422413334),(1158,203625),(1160,3697732239499279),(1162,33480354509),(1165,7499696068109),(1166,13689750181400079),(1167,3908838338076685),(1169,12599194369681),(1171,16036109831814),(1172,12515685463580),(1173,12885122301066798),(1174,4439155489703537726),(1175,2887238926039522824),(1176,31322889383),(1177,19523452548121),(1178,4087236653235737),(1180,8530935482505890),(1182,213885),(1183,7499699213837),(1186,211839),(1187,603204246493442935081223322),(1190,32945579709),(1191,15828877659791),(1194,12874072276622),(1200,99937),(1212,20218434833935),(1213,26334344288782),(1214,16034633436815),(1215,22586347536),(1216,2254040225876890908720),(1217,8318861532272685),(1218,12252776573075),(1220,2254039801739206746124),(1221,1071499419315082643476),(1226,1007656318998974965025924),(1229,3500891359399975558),(1230,16447352950406),(1232,28491950096),(1236,1913118077396995599),(1243,7082935832089734),(1253,6697077986373782),(1258,11978433175173),(1264,4294054382359633578),(1266,665327331016819347974),(1276,47212572),(1280,7048441742037636),(1291,16315023723157),(1292,8671741968487078),(1293,31317904009),(1295,7859265676600493),(1296,4294124750164023974),(1297,8386755707099790),(1298,16860475116164),(1301,42286229),(1302,6556683937806878),(1303,16864779537037),(1305,29975465615),(1306,5921439236297348),(1309,33752995002),(1311,16310719302276),(1313,12674015933009960),(1317,16035036089990),(1318,849867392365554577940),(1319,58540688),(1320,11547633910583816),(1321,23379083822),(1322,17281662946454),(1323,3393087409022915212),(1325,8316454204688544),(1327,17065010299432),(1329,16036111405223),(1330,16796192158356),(1331,12942929381004),(1332,4006810749039628455),(1334,16655125145237),(1342,6132957785692806),(1344,1660425014953128468),(1347,16861284100275),(1348,195413),(1349,6058736368154),(1350,30645766805),(1353,28507736741),(1354,2051487103507484191878),(1357,89134),(1358,7859057902819373),(1362,33350340276),(1364,65100846),(1366,8596278272615957),(1374,1626381703966952278029),(1376,3418939736209942),(1377,23129574037),(1380,16860475116173),(1381,4312736524929407112),(1383,1173420042735694469746838),(1386,12519846739487),(1390,4169151857939541654),(1393,4257989643979802764),(1395,41451550),(1409,1050361396995831907029638),(1411,6697905579187885),(1413,5849081983510),(1423,3908838338075145),(1424,1343406554694117875530266),(1427,12530342776457),(1429,3393298446534386316),(1431,14521590422153),(1432,5174429134292276250),(1434,4510191360550715034),(1435,15829951401615),(1436,4295286040600321071),(1440,14112771098769),(1443,46473772),(1444,13766353039497),(1445,15828877659785),(1447,51715725),(1450,8140465103265430),(1451,4439684908055109270),(1453,4258025584266135697),(1454,6204498256665711),(1455,566865534806481813436712090),(1457,47270113357),(1458,185157),(1459,8671741968490150),(1460,4295567516517883562),(1461,8670293209736358),(1462,3419216096809497),(1463,17143954774676),(1464,28367743155),(1465,16868814727348),(1466,16243075664012),(1468,16866929109171),(1470,8812479994763946),(1471,16386427816624),(1472,3100011436192793),(1475,1178142607094646497160326),(1476,9575174464872974),(1477,52478536),(1478,55624276),(1479,24453087286),(1480,6168281612890769),(1483,2272956118784661593735),(1484,13147877744262),(1486,17139791923348),(1488,11407241090701833),(1490,16867597052072),(1491,32943220404),(1492,12390349482628),(1493,1425851495713350158),(1494,8776878598490248),(1499,12875146280593),(1500,25146769041),(1504,2236315609435543001762),(1505,8107689534115479),(1507,13081841049742),(1509,8385585190298159),(1510,3392345773231579661),(1511,10281065629633037),(1515,2473829706062095981060),(1518,13081975489073),(1523,8600202838640788),(1524,32927468164),(1527,3699591022661129),(1530,28367202948),(1531,16035841395332),(1534,10281332988987913),(1535,1737242738814795192452),(1536,482217311229871455751690),(1537,1995876232958808756356),(1538,523249332865300922278940713),(1539,6058737953309),(1541,1995876162727504056454),(1544,4402138080173124125),(1546,14179604701327),(1548,8178677567555720),(1550,7259957204163209),(1552,47270107673),(1554,19251257945105),(1558,6697629890983064),(1562,2272847611142675662896),(1563,4401293662086260232),(1564,3392910798193971749),(1567,4367839246761165986),(1568,8385997507206191),(1569,12849174750972420),(1570,32122162831),(1573,8315629703600171),(1574,15832234676391),(1577,310071218169265385156247110810),(1584,20080727443981),(1585,4006810748771192999),(1587,10703685445507112),(1588,8670639495398041),(1589,31320526470),(1590,9998210895723034),(1591,31324447364),(1592,2960444330364965),(1593,17144231342185),(1594,30924181129),(1595,3176173276195987983),(1598,7261954095783558),(1599,11839114910345),(1600,9998689913027089),(1607,8670640303853191),(1608,3428939867694849544),(1609,3428939870916075016),(1611,4294123993434185224),(1621,4185966119334728201),(1623,10103214249882641),(1629,3805763695317524),(1633,6626779440683072),(1637,1108699751950153960966),(1639,3418182885061137),(1641,23128252557),(1642,4185614698131509797),(1646,19596466991638),(1651,4439367835568378503),(1654,11842745355919),(1657,9998689912501265),(1658,10527631930857516),(1669,4439367835577029255),(1671,2199420568770440624173),(1676,849723348854443881484),(1679,11970670339856969),(1680,8315216172442157),(1684,2180107440857894114828),(1687,8316453933619245),(1691,28367202957),(1695,8315629300946988),(1707,4258096021049998381),(1715,12871922950798),(1724,3392910653373043239),(1732,13081841054353),(1733,4758337853920645636),(1738,6885977045511994415),(1744,2198339071678865235494),(1759,14038137638532),(1786,12874072009870),(1810,17139791915668),(1816,2114708356470792),(1819,17139791915541),(1823,6054435633689),(1841,3876132708717076),(1845,47235636),(1885,1608465942420143176698900),(1945,10280714513697284),(1946,16654588274325),(1948,19670830431773),(1951,5588619768545176086),(1952,13081841319574),(1953,19662508932637),(1954,22343102517285),(1955,25543124622),(1956,4294124750029279886),(1959,11687544348772364),(1960,181021),(1961,16860746704530),(1962,32936921749),(1963,2180902050222632630281),(1964,8847113526539938),(1965,1088250721305268557792410),(1966,2033040466223837549190),(1968,26486067365),(1969,20493313791503),(1970,203589),(1971,23801450149),(1973,27432946341),(1975,37740656665),(1977,156459),(1978,27418237485),(1979,19252876425753),(1982,10383794401466408),(1983,15695473642133),(1984,26488164517),(1985,2254617815286635663509),(1986,199463),(1987,32928518309),(1988,47270083097),(1989,156453),(1993,15696548432516),(1994,4439367835568381575),(1995,25411275405),(1997,13081841319577),(1998,2273154701721233337481),(2001,8777906835777170),(2002,4494186187607598738),(2003,26757124263),(2005,16313948932745),(2006,2165429058339360262),(2008,22967089928777),(2013,12389946041485),(2014,151333),(2015,13078217176217),(2016,32931145362),(2017,153381),(2018,7048716754164361),(2022,11839114382980),(2023,47270115353),(2025,49633339),(2030,2236207379967984883362),(2032,16172475043465),(2033,8142874722520726),(2034,28642218644),(2035,6678143839240),(2039,1659615777616837140),(2040,11422951961),(2041,1006502200585045155844),(2042,12004201134830612),(2043,16448428265094),(2044,25543392915),(2046,196477),(2048,13081841319566),(2050,25146769567),(2053,969608712437626052612),(2054,47385421832),(2055,8777913827689634),(2057,4185966121084811273),(2060,16797136956100),(2061,4293630999377502255),(2062,2198555448270330287631),(2064,7190004537305741),(2065,7982882241049),(2067,6836922120737924),(2068,16035842445477),(2069,15147331823685),(2071,19252869607958),(2072,8706511868364936),(2075,7444104398663094806),(2076,7189451020506249),(2078,3500503712831706249),(2079,16447350317199),(2080,17067841499285),(2081,4439367835581754505),(2082,9998691797842457),(2083,25146769038),(2084,3099870775226902),(2087,33484295896),(2088,11263473901919785),(2090,9575447057932814),(2091,21314999447078),(2092,164633),(2093,164663),(2097,19253272785428),(2100,19593791305776),(2102,7982875423254),(2104,3176385745946169873),(2105,2272956331815312903830),(2107,13697764368521),(2108,19662099985433),(2109,4277448527501416619),(2110,1659437721558722568),(2111,38133316116),(2113,13766486208649),(2114,5921439235773062),(2115,917636171855085879757956),(2116,14592728181383),(2117,4439684908055106198),(2121,14595962014345),(2122,22962927866382),(2123,5280543270716836868),(2124,12389946037892),(2125,13081841052814),(2126,1090234499664212929544),(2127,12389946035844),(2129,7047339143139972),(2131,15695473642125),(2132,38401764895),(2139,3500961729889246852),(2140,917894696594268122326148),(2141,16995225774216),(2142,17213353486002),(2144,11839114910340),(2145,17281938999476),(2150,3419211793968145),(2152,16310720350861),(2153,92324437),(2157,16103756617357),(2158,11841933744778),(2159,7047339142091398),(2162,3176173414194881038),(2163,38133316108),(2164,2887520679655385105),(2165,2236207379969595496098),(2168,31856872077),(2169,26883437141),(2171,3419216088935441),(2175,6414433838246534),(2176,6626779440683053),(2178,8316453904472613),(2180,22967089928718),(2181,14038137640073),(2182,185097),(2183,496791068624948602080260),(2184,185125),(2186,7259957204163206),(2187,15147331820165),(2189,2051487103508289498246),(2191,4403268670215762066),(2192,17075377134260),(2193,17075375794355),(2195,15147331832453),(2197,16248989376655),(2198,4259574868225368207),(2205,19318233638924),(2209,7048439730082438),(2210,4185967232828887085),(2212,2253679091003568709677),(2215,7505286945907333),(2216,17144229513944),(2218,27432143497),(2219,10280714513697293),(2223,10316525698324524),(2226,8775843361131652),(2238,7258857692533897),(2244,4510227164203403930),(2251,27701354573),(2258,7258857692535430)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28395,get4 s28395 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28395 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e789a1075c7d607541634438fe6254816223188d23ff86a525dcf663d89271254c9523f993c525bc996165a31259549530588fe631582c233f89520eaa0c641f909225f83dd254cffe522488b222959a26b952d222c9ba26a953d1edd5b257489aa25446e71849a4d116c79e16441631ed81624838ffe3f98cfe56395d20b38f2634986e62ff8bfa423913279f8bcd058c7b6231896e1ed920e3f98ffe0ca8d2e25f958e4d892c656c8162557906a43b81fa235897e56392c656c816255782ce31f8bba53f87662228c4e58a8e3a53f83920e0845a1e2993e5cf9bd2144952a6ec445b53f958e25f89a25489be26f29072651845a1bc8f221449b9d222cf260b38cfe5458bca32991d6472912e428928220989760f58fce115878a1658889058cf260b38cfe26e8161483c8d21ed496f1ed90d66c489a623588d23f9920e4f3896e0b38cfe3ff8f2653f955e129938a828520f3ff958d447cfe63ff96312e8d5b253f84a655749530ed9a3108dc0e208d47db254911d1edc7da1ed8fe63ff93a656395d2315980d1edc7da3f987b63ff8ba11edcfe64f187b63ff95d11f6c7da4f8a08e19ba0091f6c7da3f993c60c58ffe483958d1f6c8ba4f887da3f993c60b08c56233835b25f8ffe557835a53f47db22e87da4f8cfe64f347db28293e24d78d2e3f987d63108c2a30793c60b0a0467bb8f1641f88ce8278f9a424978638c93e625d878a583944211487da08f53e73ff93614f8cfe634b935e28281ea1e587d64ef8f1622e93c681193cf3ff95b14f1cffe4e953bf3108c2a30788ce8278f9a5e18e321cb873e113823e7ac8f111d6d5221d694fd45ee08e2dd8c4507bc1ee6b34bcf23195b12e8c8ba56c46a7563948a1a995b1058c75628d917a45983ae4e290924498e1e16d84aa0f588262e88bce36381611e0c78252b53b73119fc6626497725d8616164539f07f90ed413ca0e61641cf41381cd4e2d16245991323879d754dfdfea22a535f0f18a0a4e5535b07092db28d906282a4abb2a48ab94a8cffe4d7526f0438575487c5ba008849547ade8e1fb51a76e09c962ef9ca5463db4e80e9db51b6c1c21b64b2f2cb8b3e338518b19c959219e45cf19c85cd177c5de69f435b0d6a0b282846571958591334c57a1cc440b334840945ee0d2636515f0c483aa0b08cfe66e83dd447e0d21b9511739299ea47a50ef0ca9be925dc9761644b072c18e69437c01e6df50d3679859123cce6e23c49630ed896139fce7e61f50cb1d390b5431ce923bc4c238078c45185c16e0f5460f5798ffe58b460b182860e749861669e460f18386126b8460b6bf9d3e1829e4d2ddc0ca3088ce22dd98f920ade8a298448312090c51f1c82a1f19365431d56625a93e541ccfe6563982258e506f3f99429400d04640f91c640050474e48fe24e3503f5c69601400d3f2558937e811957117fc5fe52f4fef38f80353facfea53845ff4008fee53f45f317f903e17c85f66bb503f8a49e1117fdd3274485fe6a1503b2079df940cc77a14f41a7007802e0694f7f02a8dd28874d7b35e8f7e1c0502b77786ae6d2457f017857d3c7c7167554ba714c8dee59b4603409873117adc0671185ca71945cf1648ba63c785ea173860273c45eb74285ea7384f1f2e9a20a1838f1d179c5e61644c3b3058c3933dccf668f50271f5823d407d01e143850a645501f64185226a650076429a8a1449ac5179c5e6401901e1749a51407d00677685fe6ad500718086061759aa93fcc69e755430700c801e0c141e385b81e1177da421778ff218495793fcda721789aa137acdea3904be72f99ea25b14fcb01f82f53ddc3ba598a1512d5c0821234acb2948b55242c59616448f70c48c5e56048e72398aca24288f67104f131f68bed3becd0e31ba0313a1d95e79c4e2f3fe94dd367d3be3ff93b9332ccca131c4c65374ccb3f88ffe53945df6909d0a77185de6b24cb30d08a0e85c4c0f3098e5a8074baf1c680b22dc825208248432109449082c14e0824b8f31d88da2148f992cccd821479e652b7d5d65878ff25884a2701490d1284cc6e311494317582261a481367b9877124fda0e3ef9a05242caca7204903860801e88a48f30579895222c15e39b8675213c01e84f47eb0af87e9208c2ce208466321b866112cc4b266b482b0b382be4e24807008a131200c1de84347f35ff99851f1c2c650647c300981191d2ccf2346472331b82fd1c0c0ae374869e665430b83f830a24244b312c9d8d1ade07a0e8466f0968431199cdf629146637c08dbe3d1464f02597ed18fc6b61b19d9518bc66e8808591104cdb610445ab19c8ba616445574058bfa43b45530b19bdd14bd9de1449e0512cc51e733448325f89564f84473282a17111bcd8e6218e79118c40216a42431a88241110cade849442318f85910f4c3d214685165a143d359685225f2437f14388290adc52a0ad42fb18b85910b4c222488429337e872213d427b14b9695090cdde12c41e7393805637390f64578ea5) (ReplayFast.packedGroup 6 0x56c958e0c79e8634290ae7f7913a0ac88822ab96de85da2aa55641671ec8fe623581664f889be0c78b965c58c5a560416725f86860ea8c6e56a95b24b4958e4b192ce4b290b67a1895e342875a42a90b25749fde424927a46f89360ac82ca0ae83e20578b9658a896e3e68f163cb978239b92723a48b863f38dca58c96363278fa20599f6284a8ea6071900e492496f1e58c6e3e38aae7c08ee257149633f9801a1d8812a1ec882a3ff897e1e583aa31b95aa56c92d256392ca42d9e862578d0a42a95d27f7909246a927a0ac83e2235815e1d689623d889765719f022ab8f363e09781258c5964b292d21e58c6e2ea837624d8b9258c89623c58f2e3e390265e08e6e49c825a3f387363279fc62c68cae81549631e58c6e3e68aae7c08ee219d493731b8f3638c8f99222ce6a5be8cb67c18be1212d026383482b00682111edcc6e3e647b30d882122308ffe3f9897e0ea958e4e994fe0af8d0a83e80e641f43630848ffe56a8fe65638a724e942133ff876504ac8ba2348ffe00684261d8812a31b8baa1d995aa0848a2223394d270c8fe62e84213006876225f87664f89e86084916256a8f3e2338a3642b913a42090aa424831e0ea842631b8d0a3f99fde0f8888a4e994fe1d682b20578be232e896e28697ba2129c0a13f851682b83611d9cfe6522476305886d91d5c48a19d46db3f98bf11a9c70e3b1435b60a9e8d043c3c634b810d006cfe6006430b3a886d9006cffe00686a60d687b62f395d23e98d0a0ed93624b292d225f8c6e21d89aa1d8958e1ec89360c2914e45282b24279166446896228d963254887561d9922a3a48bea55794fe3cb8e3e5e047b700686a634295d20ed835a4d8897e4e987b656c88ba56387ea32047b7574887626a87622f2958d1d8cd0a25f8c5658c88ce05c94fe1d987b51d0dc6e58c46a70588ffe58e41c3420984a2e29625043cf6a45e401b25f835a0068a9a10ca00a4f840cb2ea922a3439eb2629401b058835a3ff801901cc1c234c401b0328bf2043874206b801a55789ba4d887564b6401b06b936205c92ce4b18d064e796362bf86a623594fe1d9a0aa5d590562a5909246a911a0f58b222c783b20eb8e7201c80191d0c10e4d8978e43b89a6557874258a8b824d8955e1d5935a58d47431d588d653f8236418a0a1043d36205c887610c93a60c5874206b810e557875626e92d9043d2ca4b48c6e4d781fe07d8c3e310a04e8cb8e3a29b8f9a2be8f3e04388d91d0d36231b978e28a92aa2698c42557875628d916645a909242083d661282be58a958e38e8f3e3e646a72a497560d1c76623594fd032cffe03242ef0b982ea85b40cb21d8bf231b8baa0f18d2e4b492ca58c936248a8d0e2df83461a9832a0bb88d631194fe7d3876206b80ca5c38f2e198882a5578b768289eb245b8a9e1d0482b34b83c62ea92d24b2922a343834623594fe31b832a3118b7e41a882a0e09fc920aca8e58d8d0a58a8a465c48e2241490560e491b2424878e2d6878a32890d11d8d36253f87662df96365e390ee269955e28d81c245b8b8a1d0d05e5c496291a9cbf258c8b7e58d936221d84324e983161a981ae1d08bfa557958e1d589ba28d9162459916a46c909242092664058ca22fd8b591d0c1ae4e992d24b296323438c6e282935e07da04e29da24e1d88b8a1d096291d8ca2e1d8876672a882a70246a72df96364aa8bfa55787560709b1a6c886a623643473d9a01e7ac83452ffca6e2ab4a9b23193e1155cf6a31b8baa155488b32f83a6590435b3f983591f6cbea2159681155c8ae23098c50d6cb920588bf23ff835a25f8d0a574855610788d2266958e23193e222287b25c89c820ef87e5155d5d24f18bfe563a08a0af908e4259132420855656c8a9a3aa955e1f6874e320c8c253f455726a85552ffd3c625f88ba3cf93e2233831631b8b9653f962a2ff8c6203982b20d88aae4218a4e4688abe443435b3ff83592b5cad642091f67c4435b0f18c6e2ea8d2e4b492ca25f97720d6832a235841e4359b120778ba25348d250d6cf2256393c60af963225f92ca4b493e241c955e26e8c8253f8ba20d6a0a282da0ad320d58e31b8c823c58c9241fcb9658a4c931e98e3e0af8c62405907a41f91b216d8e6e3bc8e9a2e19f6258d4c8338f958e2e58f9a58a8f5631897023248c822a4910f2e1963541cc1ea28287964d78c422368c6e38f8f9a3cb8f3608f9e921cea0f63bc4f2331b88ba4f88f3e23493c63ff831623388ba4b494fe25f8f225578ba226ea0a2458916a44c908282b88860d88f560398f9a38e96293c8cd2e07a8a0a1e593be4d74bf35c696392a6c34234b8f6a31b8baa07a8a0e4139e8e32fa23e2e18bf222b8b962a64d270f0a29e70b804a24482e64c24a6b29a8aad315c97e7128f3e0bb88ce0ac8a664f18ffe2ffd5d253f962a0ed8d0a5264bfb22e9c4a3cf82ee23393e20ac8a664f18ffe58a8c620d64bcb1ec82be0c2488b285888a72449af33f937d254ce9216446a7)) (q (ReplayFast.packedGroup 6 0x6819d92360828d48cd2326d84fe75c58fe658a52336ce85e26d24623360851e188876148ad9ca7b199292a3ca8e2a880e65c593552a3c0e203697162a3520f231970a5c194d146fd9ca68286c664a51bb7499a021409d8d284cbaa28451ab79099fe1449d8925bc96e70b519346a919276586b277751ab7739e3e1ae9d85468c0fa2e09839464c6ce1b09d552decb7a5d68b99460d0c629486d945ecaa62e6517374b86d26ce516f6a4861273348cb6ba86d2689467f19f88c918fc63e7659d561b19b4518fd16e18f86ba6d9516f77786d26d2516b74885e2774516773385e275551630238c8a068819a76d85c60508e4a4d49b4d2cbcb2e06651571099c65453c50267749632589abd44fc80a6f2512f5ba839709a85750dcc3960dc8c45447c02e008811d444d3d63ff93dd443d10e13f850e749510f733851a7634c831118c81438d31e3f89319434dc9a70b92226c850cb56895767f8960142dcffe4c94df33ff92dd0cfcc763fc809e0cf4aa34b88fe24b7433f31d98320208ff1041ce621c6820a42d8ec60cf810634b8df22a89525431d00e294903d421d08679050b71c6a07d42cd5fa423cfe257f50876d69222762507f5ba8b9a895855a3e090733378ffe059506f34b91b93fcd7d282749df277989d28ecdf23b145bb00b85b927fca3a27f46931a49b4a1a29b451a4c6923fc506364a8692672505f6ce9b522029b09296ca5a6c846a73988dfa1a9494f020894d198c85a1984feb3e38c913ebd11e3eb45ff17f8fe9220cdde220505b023809e2d340c308180c27ca40ef01480ed415daea1a89a91080c14e0805053234812140ac8d200d500f5c595dd375cdd63fecffe41b4faf57c8fe257a4fa76449a062c599fd3e0cf82644822264a45e719e85e53e8d1726444f83089822a6894f7308a9a090cbc11a0488c7e0cb4f2367285d66814dd75078fe25084d8f148850a76340c30308205350d7d2305cfbe7664b1b3058f99100c40210b4a972c68a960378fe253c4b1b4dc8fe24dd4a6362f98a22ef9745162d9ca68299ae1a2876e442910240290e61624a5b089996d28ecffa4a849ff4d28ff64d1443737b8f962c6431b37b879a22988ba56741376729a0604d992906fd02a1a586926d941b77759a0279389426d741b37758696794407713e92fa3828b0e10d85166819a0a59d992a3918d8e39e86ae34c922648b92324068b3667e91564649eca44499fe3f48a2e2988a3a01d8d423a9877629681b606c81be3758c4e40389fe0c6a139098c26270142d702e807a09a82d53c4cf1266385227494f1314685166804eb344f851613f99ad366d8ce76142db366807629696ca0b645fb66385fa6814eab4bc9f7a11a4e730e4a105383c0f215299fe11a90be44198ce67e8d331c19261327dd8a3279d85349cd8e8af97f92f2cab62f242031c28201341dcce75885fa7644c9f11a9f166334c933ef9e11323c6ea3988c8d01bc06e3514c8f189a1b515bc56e37b86de5a54c8336f90252ccc0b22cc481b0e1a285152c0ba1528819315c68a12d4c2b37e8e622dc8ec52fed1823514bf70e484312b6cada7b54bf3146868a2f3cd8237482da48492167c290be12d80027994bcb0178d7e6c5a21a5214ba32298c450b5c89e0468ad22bc82d5206c07a09a88192ddc2468964b3309481192c8cdb28534b1b3e291212c2d5a255384a65374b0756a961227c95a12a5c0da2a54afb02c807a88a8b828514a9b01e9469270ca9a494941227093f52a6d40650889da4fe4a9703794ed2a3d2de038939929dcd767d640a30289c9d1b9dc9e1b99c0529cc1766b94a6f0a88c8d28dc01a28d4a5f171801a0689aee28dc16e05d933d26fd79a69349bb03780da53549ab4d380da539497f65b8dc26e0496f72886ba71143bf1469c050cdc3360ef93951f4c78a43142e30b887d205a4963677821e6d344730f18471220c4b64388ea521ae29e4ca44ab17185ca1749c068689a4d0c8c4aa0c88885194c652164482b35d89c91eccd7e297479b30a97851d8c05a2cc475b3eb8f111d5c23a63f474303197311adcd825e740f302480f10a3c5120a346773429901183e1ca63b822649745af7f2886a299423f7ac823e16b45a77f18601135c78a51042f30bc8b090d8c78a571401b00680350d1c16a07142cb3ac85a62c142bb34a8f725ab421388ba24e19d41c70ca841e0f086b5058cf5e3ea9132451928a221890e0588d21070ce8e1d54163128857a5ae412b1e684d5006c01a04a81623ff88ba1d9816623188c234283aa25f8fe656393a61fa94fd058c12a00681623ff82120d8897e56a93e205983aa3f9834642d41673f99361058c01a04a8162234897e3f982120598ffe4e995b256a9362342905a1d08125059d3423ff95ae4e8831e7a1905a42b81c2183412b006812a05988c61ec41673f9816620a83aa25f81c63ff95aa56c94fe432955d071c01a04a88d61ec41673f9801a1d8812a1ec896220a81663e18ffe25f8f5631b95aa) (ReplayFast.packedGroup 6 0x719409317e99dd01bc06e764800a1e78592024854e45b4093002879e1e9856a01b9d8e068822e2b8809201e8b8a76299ae095cab63f9422f002879e164806e764854e459406f00287a601b40af192a1b901bc00a1e4879e01b822e02b828e072825654d428f1539b626b9879e16487921599a0608790e23b788c902bc00a1e7822e01b80ae153828d0b6c88267e428f072859213e9a1e159828d02bc06e002856a153879e164879213e860a3b7927a02b937e232938908bc06e002854e19f415764485ee672406f002879e164879215a84fa0688b0e01b8d160558c8e0528ae286e809201e8b3e2df890254d82da08b9a050b6d3be45c900e1b982da6d746e71b286d278f98ba20e422f1b99a0264a86d235d80ae4e2406f002879e164856a25b822e01b496f3b7800a1e785921e4856a13e854e48c456b15a8009095d35a0959c9d24ac26e72748eb11a99fd227da4e0879b21220c25665b46e74d88c8e682428f1d580aa0a386e64984757663861264440b702d99cd1b8c69e7be837d1a4c6922d746cf0209449121c692711848677346777829d626779e0602a8a75187de0a6779e06780852f35d8ab60178f7d12ccff638b448789590110e7defa14f405b7589d92341805a733400b0028cc90a3ce463f486ce220405b0169fe5098cf8a3e5889e7ce832d02fc52e143850a680400b19d800a02f827e70b40bf0a3800a7589d9219d99ae3ac8d8e1b88daa546828e375801a02f9a920989d9a0e79f023c694ca23a439f7589d921818592375801a1218b9263784b1098cdaa70b97f65fc885a23a83760e68b9637a40bf764808e350400b19d828e0e7861e143800a09f9c99002c39e0988e660208daa50d8562546800a00d8e3a3e58f8a234811e02d80be2848c463698a621b647474c2a079098c28e19d839e18784fe09896e9187c27e719439f19d828e1878746375801a0e7850a24f97d2027808e2e48fa624b439f3759e0a324801a5f4809e0238b92780839e6af467719d875666b8bf670b47570a386767589d9236380361b8cf8e30546771b8828e00d874619d850e1d59e4e3998fbe795467719d87451d5c56238e90511d1c746143850a6808f8e24f474778299de1448fea78146eb10c996d1b8c28e1b89d627338eb22fd98711b8c28e18786e21878bf670146e313f86772fd9c65187ceb24539cf903bc0aa03b461b634843115eccba33544b3762839f2c5892d0a3c39e15e828e1d18cca375801a12c845618785927b0875633787aa05b86861b886ea6b99a921869aea6b68e4643e8dde3f48ea6427924219d915a87389f912cccca12c892a33244b33bb828212c492b3bb937118fc32a106439f0a3839e1e88b92164879624a8ede097863d24ad112006954639d8a711d5cb921e885923758fae05d9a923bb828246a439f1d5839e1e28ede25b95351d5c39e1e295363b7863d0e7c7aa0a3867e7b086864b8859219f839e24a8c3636f87563758a362978fbe6b9439f1ea85921a1867e7b092f2375801a337816e6b999120e78eee4e8471310a9a5d0a3c2760a3814a189a1ba065807a3bb84b2332428f0a3864a16493560a3864a123c08e1c481a212387577b080363be88d256186da10c91a501bc1a22c3875686084b24d8809201b428f3b7828d4dcc4b22fd93710a3d3760a3532b529954d0a3c28e3bb95364ca8cc94ddc26e1e894b50a3c78a1e586861648eee0688b8a2cd916a7e2828d497c26601e9401082c0c6082500f5fc97be62898aa0b6cab60b64fe73f9900d48cd2324dd925e18f80ae4df938901bd376497916a4df8dd22ad806d308ce3231f8c21178dd2e1789ddd4efde4a76286d26d6535b7969d921b39e3948bd2da7949b5e1b59e35489d22648b90e6430922a4d69ce6775851e11a535b4d6876274b93a77b19b394d6de527b19b5d48ad22a682428f4dd925e4d6828e2ad9a054d6c39e4d6998d45ad16a79153a37939dd617b9ae14e6da266d19b5e46e9b394b2d2ca70b538b5548f7a7d6537f35d8d8274a53774949e4d4dcdc0670b850672653636639a064d6c5e2672535709b80a11afc6d61af9ddd4d2ddd61b09e354cfde5277586c66d7532b12c91a218f53277739d1e1789e394c6daea6aa86c6689503f13a84e6353801e1254ff36ba9a921ae9aa909ec08209e80ba8b28ff125bd192095896d1b6c6da40f52f37919ade17b9dd146ad1aa3e985127938b166b852e37559d926a4923676252df31f88d94b6d2d21479a0a64a86d667e52d374b9b3a1b59d1d4b3daea69d92a26444a972a38a964bf52cb69391ba70152c74b292c61419d2e1b39d1d4b2de521b39e354b1d2c61b39d2e46e9ae94b1dd1e46e9ad94a8cdce18851bb3748d82384a2228ab44b346e84b149edb6268986126ce52676b7861274852637479e3a1849ad93a7c4e613a802e3a748cb23291721849e5a1b49b611b9c2561b9525f4599d91494dd261789dd53d3e09e2348f4d46ed1ba1418512663428f7969e4e74a9dda))) (q (q (ReplayFast.packedGroup 6 0x289dda3bb9e4e796810606582822e5825e6819b622ad86c6550801a4f6419700280ae19f85261ea81070289dda7968e4e164800a02b867e3bb9e4e6b981321a187961bb86f21c481066ab9b620fb9a0649580a608781ce49240a33b780a1055e2ca48240a305587a21648286028415706581563bb800a02b867e149878a09e929e3f580360cf88c62a5427b00d95364c6800a375801a337889e08784320e6920d065c15600280ae19f85261e2819609e8035065c1561e285c63bb800a02b867e1499a0264482da3f5819623186e9065c19655442db682922a46f90f6438901a444817220a41573bb859202b800a19f85267b092f24e881060558ab61ea87121bb86f234b82da1e68416106843232f8cda2d380362319f4e2de42db00d833e3f94107149894e40a8b5502bc0ae24a800a14d81050a5c432727410702b81063b7878a1929d2a17198b262d800a7968eee7938dce0a39a0632a925e06dd69659383322bc9fc5041c0ee002810637e86f613b852606d410702b8eee0028106149848d06dc0ae3bb800a04186f606d410779381a22c3859279684be2e2916a04181b714d87a9041ddda39386861e486ee49793260419a0502bcede02b419767281b668240af00285363bb827600281961bc81424688fd602b82960728cca0b69e521479d2d0b6c89a4d2851e73986c2747429700286f26729a0a54d81b71b082d9065ceee09d800a065864a1e281b632a964e09bc8c600d41b700285c606d826e4378b0e2cd8b8a0a5834e7949dde7928d76392922639e434f39184621b19b5e0d39b39118dce6775834f1478d250a5d0e214e9112038801a550426f17181b613984ee37281ca09b9e520a39d2d09bc5c609b9b5e6ce828f188851e12c426f1af86c62269dcd072d0e214e911255480da00688c64de41b746f9535065ceee09d800a16481a212f87aa2c38b8a1a186ee497848e49485e245a93264d88e46041c29635140ef0079f9901bc6c254d405b09b996d003cbae3bc400b0168f7a0039d9201b9d62375801a00284fa04185e65ba9a92181828e76380ee130877e6d1822a66b9c2e2eb84623669d9503bcd7603b4107065810503bd10a441921a4788e1a3848ab203b8d35016c06e002805a06d855a5ba41b70168197002828e09a855a159405b0039d9201b9d62375801a00284fa66b805a15d9d8e0419a9208a86061df910a7b2974276289fe2e48b967b5410701b800a0168576023800e7649d8e35d99ae75884fa0419d561758e4a2509b4605082465a7819a7628b0e2fe41073228b9202a405b01b800a016819503bcb0e2c59ed6762405b00399ae01b9d62375801a00284fa1579cce0168d060899b4670b84623b580f23279d9503acf8225840ab052863286e405323588c2233843208b84b5003c06e375800a13e800e17996ea0418b960148f7a38f8ef22e49ed6156821a006861e14b85fa09681ca171877e442921a7b2902202a80ee7ab80ea7908dd235d8e1103ad74272640ab68099fe3748d7e384405301b800e5ba800a156800a0418b96086806e00396ea11585e6375801a13e81b63bc8b922e18e627b5861e14b85fa072871a17184761df910a4029eca408867602a805203a834e238887612e8dca3b146770069a063e999fe30495ee314956d17ec52e00685fa421877e01a910a441902240d867603b8ab679397ae6d7467768082d264a45fb3e8860605d9e4e6d89e461a797dd14bdae26b9991214b9add17bd0561de99121c59ae9041c06e00396ea002855a041448700693464b593420b08de10e7c8d610c4107375801a00281062e2803623588c2233843212d90463f980de65b410706d806e002800e1798ef25ba8dd613e839e11d848600d88d6230907e2e08c7612d81063e044b700693464c892d62b5932d121d6ea6af84862358432719448767780527819e0a35d8dd600684fa1218ab23df817224b4487375801a7b5892e05c861d0e7c01a16481ca28d9a266af9ae26448f821a7903106dc06e003800a065c55e5ba400f01b8dd6006800a13e800e0868b9612185c6063819618c9ed612d8b7609a869218781b60e7922264a44b7065855e002449f23a998d121c00e065808e0a3826a2e48246322849d065c00e01b800a0a3912d003c06e00284fa0a3856606585c618c855a0238dd6006800e17b81425a7819a2c385fa12d86861a6868a12144b702a876e442910640291e214f84b634d9e4d17ede0a76d9e067808d763928bf917bc08e00386920e79e0a6d39db678185ee35d923a39290d90e7c39e06d45ef78291623749e05065c28e159808e0028196860814a156849f01b8692164800a13e856a02a80363de88ce19d849e06d8d727d6456b3c899dd159c06e375801a00285aa15d814a035a2162fd8b8a2cd8b3e00d88d623088ce37086fa1b69c964008bbe25f400f6779a06672868a1db910a440910640290e647881362748142003819a12d8b0e34d454f77b913e73e428f3fb800908bca5a) (ReplayFast.packedGroup 6 0x4ddd6276d86ba78340ef4439d626bc9e0502aceea00240070018055028c47e00798d5024c54e1ab905d021c9be719407706f918d016cf1273e99de1479e05014dcfa6779e0204193c9002c086016800a01d80522e186a6024405302880860168076375800a02a8c2a00d854201440ab021805a0248009028c0860168076002870e024c52a16a40870028076622805a37e8dd60068086179870e1a996962e180a9021c00a01d8dfa021870e1a984ee2df8b86437408700280760168dfa16a808e0248b8602884ea3b18d520218499028c05a03b80922e585aa2e49ed60028076622826a09c821a375801a1a18cca3f9813615a80a104dd956041de022ad9e05024c05a16a800a01d988a37e8dd600681065a584ee437809254d90626774107023800a01d988a37e810636f803604d80ba253814723184f104dc0360168dd60068cde332800a08b843223488c631f9f4e6018fe6038893d041c076023800a622805a375801a112849a40980422ec8cde00d88d20b5843208b40ef3b58075021c8ba00d4077016800a3bc8dee01d96ea14c8daa1f580862e58b923908ada332810603b9496531801e22e97ed03bc00a01696ea14c8dee36a8e423f980ee3eb410714c8dee36a8e4241288c65a440ef002844a37b805a17996ea14c870636a8dd60068fa6039904631f80ee165859e8078d6e2ec88c6277912103bcdaa14c8496814801e22d924d021c00a01685e65ba85324be8dd6006808602ac0ea337408714c8af6020940101dc05a0028ef2151805a3bc80ee01d82462e5800a1528dee375801a3908cca02194c62318fe654d904603999de68286ae64a4087002805a3bc80ee37b80762e58e4233280862e48c8a09c854a02a92462319156701851665b40ab021800a1c1844a0168ef2375801a03b8dee01d8b963908cca2e48c8a1f58e0a7d3924e007803203381a616696b61678bb23d889de3088a123f98fae4118a3e1b64077002805a3bc85460168ef203b80860028dd6006807602480aa437949503bce3200d40ab021800a0168dd60068ef201d92fa1f5854a37b844a02481a2437859e4938f6e35b8bb2337822e10c842a0cc8d2e2b388c639040932e28cca02b8cdd01dc0aa052854a67780926639a0a59e967e3838076437819a493808a34c888e65199fa67b880a3f4957e21c8da20c64087002805a3bc854a37b8dd600685aa14c808e1ee8daa5fb85c6021821a2e582463908cca3f988d241180e66779062028d9de43a8135021c05a3bc800a16a853202397ee1528dee11280a2681808603b8ba64a7871e1f5a16e0b8833503bc05a7828dd60069b620898cdd028c05a3bc85aa00285321528dee375801a02894964a790de3378b8a54d8cca3f980e246f40a30168ef200285aa14c808e5fb80421128dee36a87f6028831a2e940a30168ef200285aa14c87ba171808e15280f2375801a1ce80a2337822e10a8a0e49390de2e28cca02bc0e23f940a31f5868611299de04d9a0a67f90f64398d8a406910227287762c3822e437819a051842a493803a32c405b0168536002405b3b7800a0289ece0169d2a1b780ee08687a267691e60739b6202b9e4e0a08b962e49a062a0851e0659e4502bc00a02886de03b87a23a7805a15b80ae68140ef0169e5a00280a27b39d2a62c98b61b787aa1718eee7938dce0a39a0603b80ba5a59fc23808dfe021834208793b60088af217081220dca009021c42a727405b3b7805a1e880a200286de02180d604181aa080929e519814e3568e0237f85c2281a00a0f18432634888e333893906ac0d604180a21e88eee0029ece1b781ca332889a48b410702887a23bb800a7b386de7d38fd613984ea0338d4e3578dfe54d8036332922e06a8f5250f84320e68a123d34087028805a1e8800a1b780ee02182024a78d5a40ba00a09b8431021c05a1e880a21898eee03b85c60029ece1b780865a584ee644998e59f9a0a680801e03480ce04190ce406882a24f8b0e3e9803636e9f263da8a11021c05a1e880a218980ee171800a7b386de35684e206d821e008804e021807e170a08e10a9c067289a4e7258e462c5846e22387fd087c26e04441b701687a20288eee03b800a7b386de6809536332889a4b64107028800a7b386de630889a4b6953503bc00a02886de7d38fd659384e613a967e682967a64a80ce37f95361b599fa1868f51016c00a0289ece1b799da16491e63a781ce016810608682762e58b9203b927a1828a8206d9265073cd4e35485ba13b41b72ad8ade2c59a76147819717f8f7a15f410700280a21b787a903bdece03b82760a0875503bdece1b78ae24c1875602e9696046811231e833256e97be18496c1016c0a200286de3a7949601680af00d8cca3758e3a231801a3f980e6411405b00280a215b85927b3875601680ed028cede04187a21e280a200280ae19f98b262d85260659a0609e8fd600d88c60a5419702e894e02081b604641073b7859202b800a19f85267b092f2)) (q (ReplayFast.packedGroup 6 0x234974e0294167002802e03a80ba01d805208787d60a58cca073812283b8c760598f6a22e88a28a88f9a5d38c45059c02e014807603a80ba0488b8a3eb811201f8c7613c816682741cf62b986214697c1059cf162368f3e1b68432375801a12190460b0a1d103ac076087800a03a88b2024407700b854201d41573a381a1051d1823f9407701480760e7822d03ac0ea01dd072014c1460028ed2014807609981563b9920622c9536332825e05941571e58147002805201d88b2087826a024c05a33240770028eea055800a00b80520518b920b581ce00b800a024903e3f6807622e95510b5c156002802e01481463b88b962e487d61128e8e3a0803654d8cca3eb8fe68078076024805a5a5964e09f9f56380889a228967228491827254147014802e00282d6164821e2e48b9600d8cca09e862e8a2805a395870602e827e3a58d4e05182d909ecdb63f684963a588ba09e42db44785be80083be45542870a199110b5c0520028cca3b882d6016827e72683be71942d7002802e01481561f580363b8844a25d86361ce889a0b580ba04d42d7014802e7d3800a3a487d600d8fae3b88b967b58e8e546844a25d8cca0a282da35782d62168662236974e32b98d10b5cfe600da09e31b86da46082d50b6c00a3a49ed63a3951a3f9802e112803625d8fae332927213c80be00786da46097d20b5d302790852267f41cf18b8e560738e9509ec01e35684f1097d33e14791bd059dd2e6ce86c673940a702e8c7e5814093395863636d921d014c02e14d802e0028b922e5805202482722c880a63958e9636b80363eb8fe672588ce235918231ba0422ab40a7164852a17a40930148592055802e2e4852a002a202395809236c8e95024c02e14a8592151a28a15084fa02480a60cc8591029dabe68999122f29ae9024c31a6b74053055802e1518b962e4854214a84fa086800a17180921908b2201d816601440930028e8e0558b962e487d60298a827bf8a42009803600b852a002854611288ce23588c225d80be49c87ee1329536375801a411810202482be6f940a700d815600b85421f5828a2e58b920868fae02982230068ff9072de4a7489e424a899fd029c00a3f9802e112897614a85c6150854613e81ca08890c629480be02992723768e0234b83fe28440a7072805e029910a4b4877e09d98e1088ce9211284ca49c80363eb897602f90c5072dade7489e420729e01059d10a44090c2439816611a9e4a6d69ec6774416774b93a673940a7017910a014c7726d399de0298051017d0c27b2849e0598762748805e1ec41cb019a01502cc0b24a941b72358425065cb0651e4167749846a79041573b38009052ccde42d8df228b855103bc576332402f0028ece00b40bf31b8f2e3e640b300692b100bc00a02c8e5600b8db618d8c0a02f80aa02c800a00b863636d8e563a580362d088d6156803623388c2375843209e40bf02a821e00b80b2002863636d849602080be332402f087800a02c80ee3a28e9216480aa2e48b8a2df8b422ca8b3a54e815606585761f58e56113803680788d600b836616f883a1cfa2fa0f196be4d78c3e381402f00ba1bd03bc21e00280aa03b819615d814a17181660868b9609f82527d590d27589cfa7839b4e3aa9e01059c00a0528e8e02c864217180aa087819615d80d603b8e5611380363de88c22358fae1f5897606d8d6e2ec82d610b81ca0978166088939a05384020b68b8207f9f5654d92c67658c9e73342db15d8b9a63a926e31d906d059ccde0b88cea05941cb03b9abe6a49a766b890560728d8254d8ab21c08b9a07f93990b5cf7a03b82d5097c0ee7589cfa46e9e05052c0aa087819615d80ee00280b239585923a58dae052825e094a28a17c82da0cccfae05d8dd50c6de0217d9d21052c0b202a821e06585762fd81490b8ccde2a893e20c59fce059414b05285926938a3637542db6af9a9235e9a250b5d2ca72641cb03b9abe6a49a766b890562f341b73818ad245e414b052a071055d7be61785f65b04137020815502cc1b604d80aa00d800a0b5825202c87d602081ca15682970208db611184968b2897648241cb38f8e3a046413704d85c600281b600d821e02a80be33288ce87888d623082d60b68296086825a375801a0729c650b6c73246495350b5c6921cd953504dc00a06d803608780aa02f8cca233a1e223588c2164813654d87361cc829609681ea45584aa71142971008283375827b02184b502fc0be0a09d61072c28209e81c90a0c0be0a0428f3dc9ae90a1c5d2672428336399ad09ec77e162910a402827a7659dde794868a14f427b48f8f1d09dc106677421f3b8800904dc1363fc85d208741cb6af85ee6a441b706580aa18b81b60728e3e0e5425f09a8411087dd561a89ddd072c1b602a862e09186921cd955106fd36e85141b706d80aa18b819654d80361a48e3e15d88d62be41b702a862e1cd8142065800a00d8e3e15d8b4288541ab2c68e05065ccca02a800a3b880ed) (ReplayFast.packedGroup 6 0x58035017d5a200693fd005c8d2375802e252801a342938e22e95a20178cde005947a0ea8b063a181a209d8125005c01a0178cde00b88ba568938e04d95c2099816e2658d2e10c801a4e395a20c592ba4ac894a2338cca1d780165808baa31b81624d78a0a4aa8c4201681fe08782f22e641632c294d21ea9c2504dc94a04d8f163cf876a1b641370ed8316342801a00b894a2338cca036961683e96020ac8c6e7128aae57a8a4e4468172425909a42091ae6129e9e08095dd017c01a00b938e22e95a20c58f5e3428f9e252805e51e83aa2c1a0f2068813a04990aa42b96023a682b2424913a71283e223395ea33281763b6859209988864ca89961e88f761288a1a334405f214802e006938e22e805e57092ba4ac88ce33281364d78a0a07a87963078c428278f9a1d68e32212413700695a23d78f9e4ca89ee3b6913a4a58d223a881f1017cd2e006802e4e388ba56883163e7894a23b83b6276899e1e8823a2338cca58596022ea8c6e04d81ea058919641e805d04dd5a227688ee3d7894a4ca8a162c294d23b69d6644d913a452929638d813508ec8ee26783b63428f9e2528f163cf88661b682c236491c247591ca45190a24a081360f988f23f3405f2e595de31880e608e835e31b82b22ab8a4e2af81f100bc0362348ffe00d8fe24e4942200b828e252805e3c58f3e1199609017c2823f8894a00b828e5089392265919a31783aa33b805e540960a0ac96de2f995f10a3d3b2006948100bd02a3ff80363f882824e4828e10ca00a56983165088996466934e33b894a0a5960a23394e6667a1ee00b95f10a5d34e05b80150a0cffe3f895ca00d88d208880367e98fe24e48c5e508828e4d38d0257c8e9210c894a0a088ce26a91522e281210a3c22200d8fe24e48cee22e95a62338cca5b682872e58fe50a0cf163cf876a58240eb26d80e909ec76651e4267099801a466899657042770ac960271295e9099d40e26593d1097d9be3ef99c108ed5de580941e2e482c20d595e9087ce3a2e3420b3cf87b5080cb8257e41f32e195f9079cc6a2ff41e331a8a69072e08e47a41b347391d646b90a22c78ca20f941a327c87c9059cfce5448c2d052c3ba501405326c805104fca9234783163d7901641e91b232591d904dcfaa24341070ea946d03ac9e6278945102ad55a723881e70040930398355021d96671c851e6ff40530148d3e56940531bf8051017d3924579481016dff20784053275946100bc5ae57840170b0a276817400b02a802e014805e005800a3f5805a09491a218b803608288c62e08121016d29e37f80c6525813600d400b005802e014805e1c2800a18b803608e8a9a231823a2a6844a597813e029400b00b80520178016002808251f80c600d87d60a588ba2e9401700b805201780c60059496024800a00b8052068805e03180165258fd64a7988a54d8036332833e3f9874222e992e7c080ea0414017002801601788b23328ee20164017021803622e8166021802e014805e622870a18b84da00d8f6a1f5871e33288761a1844a0028fda51f9f021718e9249c80963eb8ef622388c606c80be1b6814a76d9dfe6af9e0e7819dee780813239389063738a56005414b072814906cc03638e8f8e3e58fe62a38aae46099fd059c08600d88ba01481f2021802e017870a18b84da00d8f6a1f58cca031844a0028fda49c888e22881e638e8f8e3e58a4652a8bed021c00a014802e1c2862e1c78686017988a031966e4938036332833e07980862348a8e6779a0a05981b1021c00a00b805201780c6493870a18b8db659b8cca37f8036079833e7d388da3f68c7e3a4a09e2e6974e34a98d20219071079c0361c2862e1c78686622825a2e4827a1719c9a719852206c9a09072c28e06c822a1489ae106cda0264499ca67e81323f481e5053ccea5b640eb14881b1017c03600b854238f8f7a03a802e01480c6002852a23388d623083ea13d8d4e3568e0237f805e053920653e8b4288a8d2e3a58b821718b2207282020878a1210195363f9a02664b421f38f8f7a07381c9080cd2e0fe8a12073c1463eb414f00b80520fa80c613d8dfe380800a18b820a0808eae5198b7e2e085c63eb81ce0538a41073cfe63de81ca460814f28483fa0a0405f002802e01484fa03a8e3e14a88c20fa80c613d8dfe3808d5a3538f7a0868b922e582460968b863a5862e171946605395363eb82160178a422848406375801a7269c664b3877e44290c21ad9d2e1aa9d1d017cfe608681ca294805e375910a006877e09d41a318d8ead059c28667740eb00b854200d80ea00b84ca014871e1c9870a002854614a88d618b8b42068800a2d08fae1f580520508f7a00b80c611285c625d927202f86da10e81ca2948fe631d8b822058f9a0818f1610c840e37583a600684860f6904503ac02e014870a14a824618b405302a805101dc8a22e8405300d821e014802e002807603a80ba1f5829633281ce08ba10a059422f02e88c631f84f2353a09e)))) (q (q (q (ReplayFast.packedGroup 6 0x31e81f6292849e3578ebe18085ee7f1862733396e2251461f187801a423461f0889415186c222507461708895f9184db062029b1d182d75e5c9880a5de46075d8972a202977d17edcde6e7881273245f73578f4517cd86e66245eb226873510dc01617a843517bc54e11084225b484b117ac01673545e32bf997639b8365175d5c2006940d174d0ca4e345cb7859d721ac9dc5171c5c6507895650345bb26385b9171c01a25a95c1071cc7e07145c312e8a1116fc26600bc02e37545bb25e896650145b33c995f516bcbb660a8b6e14945931719f0d102c40a164402b00a85910d8c36216445ab17199a50a0c28216445a31f48591167d44616444d71358591070c1c2164459b5718591084c212164412b04a859109dc27616444c31308591165d18a16441a717181a5162cf4216444b312c859112ac4aa164457f510859115bc7ce1644497125859111ec47a164456b1918591159c66a164455f1978591156c63a16441930648591124c5c612445533a08591153c78a164454b1e1859114fce8e16442671718265061c186164418b062859114dc5a2164418f063859108cc2321644533215885a2ab4477319847514bcef209a8c661e3452b213a285102c7d610242331f582310d1c7d60d140db1f580d9016c7d601645271f5906d136c7d621a41c71f581c504ac7d604a423f1f5823d0bbc7d60bb44c31f58975032c7d603244bf1f58e7d12ec7d680741771f5817511cc7d611c44b31f59271076c7d607644ab1f59781127c7d65af44971f593350cec7d60ce43cf1f583cd123c7d63cc448b1f5928d121c7d67ac44831f59eb511fc7d635b404b1f58049100c402736869e6cf44774938ef111bc7d60e1874503ac0ea23e94810fede8e8239ea5056c7d6311906e0fe8159119cdae5bc44637fc891205a41372ad8135110c4420d580b1110cffe02c443b3ba867d10dd57600693ed106dcf674488126e8435f6c6835e71a4417105944e54f89ce54c441710589c61ef44172d49471104d1b22a241d7075828901dc0d201d440b113a1d5100c40273086c66cb44031b486ba6cc42bb35682ba29243ef343819d0f6cf2e2f1403f00f83d90cccc727c0a24e512819d00fc03e4b989ee0cc43db4cc92ee27a931d066cc76068403f27c833100ac03e00a844611394ce0668e9219c423704c9801021c08608d995a1489c11030d6e208183da03043e75b8873a1cb8dfa31991220f6c0327d143bf342898a1fa43bb13a94c65348d4e3d9974e3e6439f3c388310dcc4ea1398d5e00c87ed0d7c6ca70943334c389f64ba42c35939809093cb363714237021851a145997108cc68219e848a7ee41e300c87c101cc01a0d58071036c32a107880101cc036036832a34b801a31f83720b092c27358fe2262800a099824e4d3807243b835e0bb8baa08c8fe638e81a202f92725e08f36078423300683720b080da01c939e42392c23f8824e4d3835e43b82ee06b9cd6262800a099878a1d291ee46c895a2d88fae3a6833101ccfe2006824e4d3953601c8236423407354d8fe2006824e4d380da08c8fe62e28fae0e7807108ccfe2006824e4d39536036874a480906608c8395093c01a0dc9cd63f892c20b080da33c841e23588c66b39b1207b90d60938b9233295a606b89a642395365c68fae12982ce3c98afe31291b64708b5a44c8c0630088850d7c01a0b080da4e7908e43b81fa06b8a0a7358c7e5c688c60b3a1a637891ee47c8f1646c9092235a09e0d784f216484d63a68b628848fe60e9cb8a3eb42370e98b7e3eb80da1d2920241982360e543a72e08fe50e7c7520e5c8d6332424f23583c6077832a0f08a2a7cd8b968a7886a03e804a0e1824e05a891224987f108cc0e208c437323480d90d9dcc616c8ab905bc16e43f812108dc75208d430b34b8fd610294d1068cf6684540db03681a20c28432036a00a0b0435f26086150cccc6e2fa973a3e396fd068ccf200690467b78c5e3f881a10c2c01a0369046317830a33c8fe27b781a10c2d77203682c308e800a2628481068c01a55f901656941233d789ee6ca40db0c281a203640df0068331036c03600684324118cde0378fae610817247c8e1e0488d925c68f3e2339a6633290de84280da65e41230058fc200240df006904633784323a480de5c68f3e2338a6626e812245440df33c82c20378b8a3f940df037a01a34641a300d834e0c2801a0d7971a22e88ce33281a23eb8b963f9814e5c741a331b8f3e068435f0b08b923eb8aca0a143573f892bd0d3c01a411433325a93850c6c24a10c430b006919a005802d0bcc4a627b9d650b8c62a5318ef10b6c50646e42d714386e10b2c54610d42971728bf10a3cb4a11042833ec82c909dc0161e040bf3d880bd099c016268423b0058999087c01669b40430058041043c34204342033548889068c0161f6417730c8c0d05bc9ee0c24163407900504dc51228941271f5a16d00bc98e002401700b8126005801a50a4127005802e5844017) (ReplayFast.packedGroup 6 0x3b39e290b7c44213082dd0c0c0320078bd23d28c7e0c040eb4a681c63b8816a01684220058442332841603a80d203384d212c8f0231181233e48bd23d240eb108805a0718ee2105929a03a8c1a31088a688d40eb108805a0718ee2105816a3328f1639b801612880ea376889a0a484f655288d604844a3332929a3c5853e154805a39b8016110947686184863e488d62308dfa88d812287f40eb10880ea0a7c152251823903ac42201681c63b8841605a8cca4a6945672b80ea251829e00d8f9223588c20d2a235105cd2e3308cc6376894623f98c90aade1e2039df1071cee2016842219581c675b9dc23b39e221ae9535071c4220719d5a3b39da21a5827d071c422071827f0169535071c68a1a88ece77941bf15d81bd05ac416005816a5b98f0600d827e3c58952016842239b823a0f189462698a063758436252801a01c8d0a3eb86da584805e0b38f9e0598fce41192764a188d644c91d22c2a0ae2bb416b00d827e05a8d2e105929a14f895215484423cb84b20aa832a07185c206691790aac03611084163cb84b2388805a3c5827e13082aa1558e6e048c94a375822254d80723429046584805e3e78f5e27b83163f3927644c928a221812212896ce57e455739b894a3ae8dd6088953601c8d0a584805e57e8f9e0489ffa3f342ef5c795a10aacd2e00583421558a0608e427f00d8ee2105929a01680f619585ea109842a31f88c6235827e2e582aa0bb45eb0168ee217b85ea28845ef3b3865603d842201684163b8929a17b953607f8c7e23188d633282c25e59c6917bc2223b895ce016953627a89f656985eb23181ff25480f6159865610d8dd60888fae4118b120af9b6e6de9b8e68a806607f459f1849b0d105c0361678415169c42a02a459f31f823a11084c282784c5161c7521d38cdd105c442130823a131895239b841682744c714f84b21218bed105c4362528c7631b8dd63eb86da0888fe60b389ae4118ca605940eb105822203a441b106849f1279bc62039bd5127c80a40e442f10b973d10fc4364e391c6580440f2248f0a20f843e1034473223837110bc80a615439b0e480a90bbc53a1318d9e006943a5308de653540ab02a82ed0dad7ce33842ef1969b990b7cf0289042ab0b0878d059c4362528f2633e816508bcd2a2da405b254805903bc01624782aa1f9405b08b80ee3b88ece10880f6159865610d82de01680863eb8dd608890462c482be6dd9a2a6de923e6e5405b01684250b7c22e3b88ece10880f619584420b7839a0bb825a08e859e1cd803613088d63e68cca7d3929a3bf98d10bbc2de01684290b7c22e3b880f61958086332828f2358035094c5ea1ce422f03b8ee23b3853e016842203d8566195844210d80363eb822237584c208b84264118b120af9b7668a9b7a6db9b966e3851a48f422f00d8ee23b3801631f88d62318f9a332929a08b8cae2ba828e17d8a1d08bc37a2358c7e08b8c461cd8b6e63a8a9e0948b9903bc05a03b82de0e18fae375822201682de159865610982ee10b9a450b7cee23b380f6195844200d8f7a13082de1099c726599bfe4a89c790b7c0363b888d63328efe1e3838e0db88c63e6929a83941bf1e38cc9044c07e206838620d40ef3b88ece0168422195801611082de10a80ee45d81be1cd811213284b200d88d602f82fd044c07e0e1811106fc0163b38422195805a0b7842a03b91760e1807e20181bd03bc0161108ee203d865602180ee00d8cca23584ca0bf80be12c40ef02180ed0b7c53e2e59efe08682de08e88ee3b8805a1a1842203d856619582ee11c8426096836911cc0861dc910a44090c2439846a71391fe695436b15986560e082890bbcb963b38422195917609487360e185428a142df0058ece08e805a1a1842203d856619582ee01f91765fa84720868b962e1825209f859e1cd836a68e853e0b78ece10880f61109c0e5d89c1a6fe923e00d81ce13e84c231b822e5c38bda7ae447310a9a3a3eb8222375842f05c8cdd0b7defe2b982de2f5828d0bbcee23b3853e10880f6159865610b8b967bf82ed10bc42a6569c1a6fe9a3a021963d0bbc23a23b8ee23b3842203d85660868b9609582ee439910208887750bbd1fe1618e4e6a042576609cee0959ce907fc51a80541f722688d907ac25a10b41e731b8c7e0bf415b094878d054c3c608e405b08e805a282842219581523b38739054c1ea07f8b99016c60231a8baa08e83c62828d2e1088656005844201690ee0ca82ee07d8cba251815a1f787e2054415b14f85a612c415311084727a981e5016c53e1548c6a2ea823a0f18a0a34b842215980161109396413833630f8c42054849e32e89467a985ee079815a01645ef31a82f62f5807e34e449f0f18d2e110849e3898ebe17b8e05180c23a0f18a0a34b8442344855214f81f641381521278d5e18041532e08a0a29281522e5978d180c53e1088656005844212c860217bc4ca23641f72e0853e15483c62828d2e1088656005844243b832a)) (q (ReplayFast.packedGroup 6 0x31b883e4a68ee2254805a03d865621182a25368bda01f8d2e07283420438ce207482b901fc8c200588c633284260bd807e021406f02e828e110803613080d210980163b8803601b81fd034c0ba3b88e6e1108dd6006807200d961213088d61ed8f9e41181661b640bb02e8016110823a3b8800201680f61958036130803e2318472802a08e0c681bd02ec016016800211c80ba3b880f61958b96332878e39c86563b880f6005805a00084723b38cca02e80c7056988254d40bb000805a1088656005842a3b384723329536161a035015cc720679efe2f8403f4b78f99004c0022448239001c9223ed400300f8002016842203d80120018d2e3308cc6376894623f97c5004c05600f800205a842203d85661108bb200485da59696a612c822a37e8dee5f583d248f400700d805600f800205a8952016842203d801602e9eaa0488f8e00198c623588c20348dfa60c80c609540d311084b213d80be84440c754d8fe61a59d4274e8ab666640bb00f816a016801602e81e663140bb0058442130803e05a854603a406f1ed82fd015cece19580f6016816a000803e1089ce274380565ed97b2005953600d86c61b088d62309b3673f80c6288840613d87227f140575ed97b200598c60e381f601b9cfd00fc03e00080f60159c1208e844200d84c23888f8e131405705a838208e816a14f842200584420bf8432109821a05480ba0158c3e0ff89461218ece3b88e0502ec4421308035015c42234b803e000816a03d85661958016034803614f855211085c201584b23cb84c5015ce2237d9d0669e9cee01d923e750403f110803e02e84c22318056109823a0d080d328188ad015c03e02e801611088c6382816a03d865623080562ba878e176807e08e82fe201852a31b83da0ce81a212c405700f800210880f61598656015823902ec03e382816a03d865602e838622f878e17f40bb00f8e0a000816a10880f6159865682084fa15d823a015945610c824a823405723b88766fe9bfe6fd9a3a374868a08d403f382816a03d8656005803e23788e20e1857500fc01605a8e0a01581e600f4057005865603d816a015807713e878e0e188d9015c00210d894a05a82b23c5882644a908a03d8656332857623580d60888352411403f11084c2639400303d80ba382865601581be0168076071800209b84e5000c1c605a80760e383820db8056044800202e8566195844203180d2183803e22984e252a8bee12c403f016865600588de13a830a3de8dca288803e4bf862214699e1071c28e01dc05600080ba05a805a159801610d81c6090803613e8d823de88c213d8dca1888e1248590be8ab8075090c53e154844203480ce84484d213384b2238a17a33085c1071c00202e8e0a05a8016110a08213081c61eda111071c01605aa08207d8f7a01580ba0168422195933a13b8dca188992e09f4057044816a01f83862a1816a0e1807e04480ba108856610d8016071851a0aa880e3b3805637482426b59aa639382964d48ab28519a21090cdd21468d821ad82da0b490ba4338f7a7c291de2388e1621d8ab2090a1466d5405775f9d520159a8d0aac0ba071816a044800214f895210885660058ece0aa9d5e6a79dae015c13201586b50aac51a0e1807e36082aa11aa2ae6be9aba7bf8ab20a542ab37490ba4339f0a477837e3848e163de8ab2238a14621d82426da4113044800202e8e0a05a853e254865610d8b967bf82aa254844200d81ce13087b5071c00202e8e0a05a8952195844210d80363eb84c21ed8f9a50b8c7605182a9044c0ba146800202e8e0a05a8016110803633284c203ac7b60b04077646880e643400715098c5000c00203a816a2549eaa02e8d821598656001811243391de00d855201686563de8e123728dce01d987a34a8ec5001c00203a816a2549eaa02e8d82108856600581c60c08dca5528dfa3de8e12484921643990be8ab9e666ac80066bd4303000801605a805a11084b200d8f2e0c084ee13a88c6844430305a80160b0c8d60bf40577e18055071cfde03a846a43391de02e8d8200d84423848dca12c8e1a2ac89523cb81cd01dc0164a6805a01d88d60b0407713b84ea0c08075000c03605a80f602e8e0a19581c615d838615984222549eaa03a800236082c1000cd8248492167c290be11aa2ae79981126a59ab20008dd231542c33de80161108e1237284b23cb82fd071c0ea332411311aa2ae6b040eb00582de05a929a02e8e0a016842203d865613e80ea1e38aea04883862369a1604440eb14684fa04898c60b08cc2331889a25188fe61940bb05a805a108865600581c63b880ea13e80ba4a6841604898c502ec4fa10d80160e2880e624988e77d98c6145838e02e99f10e2c4fa00598f278998f614598c6686838a02ec07e02ea2ca82040eb0718ee20168422159865610d80ea128880e77a9e266c08ece797923e1a5822a14e854268644a303a8ee210885661959e2e6b49df67728d96019813279990ba4398056) (ReplayFast.packedGroup 6 0x5c90722e581ce3c99bed050d312050850e68b41f700580821268d52000856a3bc82fa7c09f2e2df8b8a28e8b321a19b7a6dc81f60b59b05081c266000856a3bc88d600583321b68dd60be9f027cb845608ea1765d68fe60818fae2df8b9215e8b4e10a8cda30c8c26396966a28e420731384360b3894a3c99315014c20601441b310d894a0b38a5206c88a9081c9c2006807201f961227685d504ec13a70241ff10f80e657741f77149cba696923672d41eb6fd9c2a2039c39049c1265d8413b6e1881e72c4107106813a17e850e04141df5d997925d882da5a8413b127851a13f8139066db9249f9b8905ad96a656815b2039979016c9f2016414b0f1832a110841e07783c26c484da244846d050dad268d88126c0413b6ef9d7a2049da5049d7a2203977d048c1220499e322029bf1049c81e2039bd9048dd4a6eb881274641077519baa2049d1503dd36601c938d008c0ba2c2807200840b702d83b604140b705293ad027c10e85d408f17c986e67d881e65040234fe84a64f540131108f923e18f8e3bca2561c687260088122235801217781be05082468518ad28be965e14940133e38ef21ca871a1c9802204888d611080120cd8125004cf163e381020088ef21ca871a1c9812223088d636f8ebe3ad80f63208f2e1b681ea004800a24c88e6066805249a8169004cdbe23588c23e380123bc40233e38ef21c9871a1ca8eb63a6a2563af81ae3e18f16007802204e845636f8e660278c8202380f63cb85e61b6826611e80b6056832a20582063f98b923eb8cf647091b2884861e18540b7252810223688ae02d834287982062e48fae4c582c6079c222411415b3e38ef21c9871a1caa2563e488d6231812200780220099f8204e8592399886e32085960e88f06096829e081413b177807a06f4123332944a17781be056814212b80f9022d72e2f0400f00b8139001c02e00d823a099800e0008006166400f2178dbe546809600388d628283360bd400700d823a0998f8e3e1885e048821e022855e00181e623583860db8cca01d8efe83941e72179f76236829a4d7800d001c4422318a020bf880600197523cb8f360ce96aa01241d300b8ef23e382521cd854623741ab111844e17340c703181a9072c01617440b720580b681888ad067c8ba040402f153819e00b41c7261810106dcc7606d40c70319d9e1409a11031c51e03141b73e6943212341ab74d9cd21449991068ccb63d640bb02e94dd067c266153419b25c936a4e0895e4e141773988e52173416b516946d059ce623bc41536999a3a2039a4904ac43a18b410304a810104ed0263bc412b0068ffe4fb411b3d981a9029c8c6029411738a833d044c5520a0410f225839d03dc4523c2847d03acd1e46140d715c8261029c54202940d3290952629f96e9031c50666c40bb01c93b902dcc1a5b5407f56880724fe406f2d98e5d016c03600684360ea894a79c90aa42498da01682b208e8f5e42b913a0c782be00080162218d0a3e78fe20f8813a4e396020578e9a31f88d62c2854e0d88ef27c08e3a5d28aad016c3aa2528d0a0f740477219c0a2029b85003c8c2005800e36f974e00081b611688d63e38ef2004847a0be8f1610d8a22375822254d80b64118c6e0af805a6de80466dd405b31b8dbe005844221897522f681760164047005868a1a39b865e29c32218884e0a6a235004cf1611090263cb80b5003c8d61168f8e06d8f1600088c23e48f863bc801200c803a009805a0038eb63af823a242807e15d829201b804624d80b710d801608886da41187c637890c901bc23a0f28f16110843618189460ab8dd60888cba0c39046122a0da1b6400f11680023bc84367fb857601f800e29e891a245806e167407f69f858a045a21501bc436375822254d90460d7869e0af9b71016cbb6009803a00c801611082a20bf97520a68f2e3cd822e08e90260858f527fb804a37d8c4649697665dd869a54d404b121840a25140131168f8e0008ef23e18f9223088d606d80161109ea6004857637e804a0bf884e3cb8f3612a84f5012cf8e11681b623588c23e48f860008ef20059ea6004857610d8606182991e10d88c20059ea623581b61168f8e0008ef23e48f8600485760fa859e1828606110894a0d2a23604a870e375822269f84b6411815e0af9c620899b79004c4360058fca181860a02d834a3118ad208b8665001c00200584420bf88062138bde0a88bda0848049000c016000806e891801201681b6016800201b8016001a2463b888d607f405b000806e005807e7a982a60098032110853e8918f0a12c84664a68ee2154805a03d86560dc8cca2ba878e170819a236811a37d8392031407f0048006005800201ba2463b888c610981fd004c006000806e3c28016110801289184b211982de4a68ee201680f61958d2e005844231b8f0a08e81ca01f9ea600e80260a984621499fc62a9982a09281bd01fe00a231866d001c552000806e3c280161108012891800612c8466))) (q (q (ReplayFast.packedGroup 6 0x410817e05e8062004800e2e18b96074828a3cb8666051837661a4063006813243a8581012c23a23b8c7e00584420018346086803e3e388c6235804a01a9f2e7c08dbe1248f2a45f82fa00784e63328a220588082018808a1a29535022d536649868e1489d9d018ca22000822254d82ee17284a60189d69020ca2201b822201d9dba76c887a0bb4077143850a675406f6689d5a1489d4d01ac04a00f8f8e23188d609980025a382e206f405766a880a6ef851e64d404b08e8016110800600f88d61b3810a03f83ce4c2846e099800212585365a385dd001c266000803e00188d621b8f8e2318016332968e0b8807500fc39600f808a01b806a0e08386099800210d804a7078fbe705404b140815a65a403f0e5808a020803e01b806a08e82662318c7e11084368278e3238e8dd61218fe685e804a41c842a038812607a838659482c9012c44211f840a3f98486000968e69f815e0638fae34281b21b680560808cbe4098a22012408b020803e01b806a099800208e88c6235843602280aa0e4808e0e5809e0258dee13a854a09c8599027c436142968e106409717e8096207880a76040976f0880e6ed408b1698435020c03e01b806a099800208e88c62358c7e11084360f1808204883468278e323328dd60889072121807201fa17a584804a11f8fba282811254d816e57e408308e803e0ac808205281ee099800237582221b68e3a5a38b9201c8fe63eb836657e40830e0823a41c906a34b8c7e00588c623583ba00f82660008cca38e8386020403f01b806a09988c6235801600f8f6602590723328dd6027808a0e083862e28fae05c84360218652054408b23588c601a806e005803e3d9809610d85a6099800210d806e01a812202788c600588d600f82223758cca3d9809641c823a01c807e2e0961257e8fba05b953643b802e59b8089027c8c600588d600f8cca01a806e3d9809641c84363f980e2027839a023409f2318016235803e01a806e3d9809641c8cca3f980e210d83820e18169025c266000823a332968e0228a1e13a836209c8085022c4360058076041406f01a8266000823a23188d631f8016246806e00f9f4a3d9803213c808a0258cca5a3852e69f4097099800241c81e2027842a33281be00b8081022c8d6231801601b803e3d98c7e7d2803213c810e3d58c3208e891224680ee01a826600084362e5907233282220229f7e0bb813a06595ce3f883f65558362135802e3b0a34a0f9408b10a8bf606f8b8200b835901bceee01b40830888fe600880e2097406f08e891a01a82660009a7e03c826608e891a01a800269f8e3a31fa09e244801623196e2235844201b90763bea0320b982ea79a8cae3d882ca0db838633282220bb808236181da02240831cb953664884a63b59b42145840101bc26608e891a01a800269f806e2c3818e064823a24490720058266246806a0009a7e29b8e3a23196e203b88ee23584363328dd63f986da03882ce02080fa18f842a5ca80d5020d93264e993e654994a117868e445406f005826608e891a01a800269f8a6e38e8c7e82788c6235806e13c8a1e03390de09c83a101bc4363328dd61b681ce0b39bce6ee84fe6e9406b09988d631f84360059f0215a80823328dd6827806e41c8b962e4809601a85621938aae1b681ce0b39bce653850a6ee406b08e808200588d67c08266000806e41c8b9223196e224880ee15a8c7e01a409723188d631f8016025406f31f808282788c6235801601b809702884f200c9f4901bc21a01b88c608e808224482220bb842a099856a2358cca00582fa31fa0e254d857e3b0872e3b5803e7d28c3200e80c101bc23a0208912099856a2358cca0059f020868c7e827822237588c65b8832a7cda13601c807e59b961201b953616182f101bc23a2448dd6342a13634b87ae0998436252857e3b081fa3b5970e30e810e2fd975a2ab8fe61b68c4e3c9882101ac03e7d28ef230c810e00e806e0da406301a81321638b160184083005844231fa09e09982fa15a88d67c09f2e000823a2318cca375809632e8cbe85e8946029803e3bc82b60208d123eb90760b982ea0e08386058817241c80da0758a21020c26615a80023bc82b60888dd633282fa0059f027cb823a23b84360fb8b922df8b8a1b68cde3f982ce038808228e8a0a1ca842a1838386050819a6dd408333280163548eb6546849a54d8082161993d029c44236a847e3b581a1025c0161108c7e0888dd6827826615a800208e88d610d83321b682ce0258daa5fb8e3a1218fe685e847e04480a63eb836642c40a72c09059025c8d600583321108c7e0888cca82782660be856a7c09f2e115800208e88c600f8c3a3bc80a654680960c183820e18d5260183ce13c8fe605881f63eb8b922df857a3378a3a251872a18341f71b68c4e10d8dd60b3822225285e205c931641c959616c40a7099856a2318016235803e30c8c2630e843637583321b682ce0888cca7c09f2e081839202981f63eb8142) (ReplayFast.packedGroup 6 0x7b58531000cb0e2ac803601985be15b800624288ee00687fa00b86860028bba2c9804a057827600081c2009803e0178cca04b80222348ece01b81e604780e60c5809226499d1006c04e3eb803638f8cca38e8fe638280660028dd60888d0a00685c602091f6467803a423805a2e19071016c00a171803638e8fe63758072015808247d919e08880b6316808a42988ba014403b3f9800a52880e640a80dd006c0363888e3216f806600b890a004844600e84863ad855239a8cda20b8019013c03638f8cca38e8fe63888e3238285be019802e00289520168b7e013801600f818e41c8dd608880e201a85c600e8d6608f406b1d2908e31691f9013c5be00d8e3e3328e3a3f98066002890a23481e622e800637585c633c96d900ec44636a8e22008402b5738006288808e6c94013005801e00e802a004806900ace8a0554013019801e00a801223484ba00884323888ebe01b804d01ac066007803a005807625490de23484323b8804f2338cca842808500ac5aa00a402312384ba008403b007801609c826a3b8803601988ce01a401301f803a0138d5a00780162d082461cd8552069800a00d801213c407f005801e3598d6a356807e154403b013803a3598d5a35a801601d84b1023c9ea3b29555022ce0a38f8ac2332408331696c501fc4be7ba407b234806501dc5ba002406f2aa84de38140670408063002898a37540271548025017c4c200984b9000c00204a40270008025016c00206a404f0008175012c002034402b0008029011c00208c403f00085e500ec0024f0401f000862d006c002120401700085cd004c8ce071400b00280030008035001d3e20bb40030888012006801e005800610c823a8028002236401f004801e00cc072375401f08e800600480f6006894a507800202e8b9657780e610d82be342801e83e8352326907a00c976e568403331896120c58f5e81b81f1007c006005a00a236401b00180120888dd601c80162528436006960233f801e02e800603d8b9607f401f02e807203d843233787ea23683b600c401b0888012375807200188c2072401300680062528011006cdd6006800610d800200e80560078cde2e58fe63189c7d00ec0060d34003000822200e4003000822200f4003099800238f845a3bc8e9a230800610d84322e58b8637582223f9807203d807e318961204f95f900fc8c200e807e099800238f845a3bc84fa00180f610d8e9a099800202f8442252823a37580720af96124ab92b63d78d0a3e7803e3c58f3612a954e27b8d224a49296424912616d913a0f583de209832201998c20ec83ae84b403f0f18d2e3a680be31b84423e6a09e31080ca7a08a2a57a89a606b8b7234892f657e403b2308266001843601582ee4118dd60ea83120169612317a09100ce00a175402705985e5008c75a11f401f0888cca375805641183aa0ef40130888dd601586da4579045001c8c600f88d600580067a98026512950e0c9891a2118c7e0048266000801e16283a1007c266000968e09c9a7d004c03e3e38266000803e00580067a9803223580120dc802e11d4013099800200f88d600580065438cca7a98026512803a24689225b8883e00486522ba8021004c01210a826600f88d600580067a980265128f7a077803e0058006004842a3e19ea60c996e231f88d621183a20098049004c03e001883e2358c7e005844234b801200788c65439ea65b8892224689120fe803a00982660008f86008802e16b40232cb9a7d007c00600f841e103401321080262319f81001c01600f802236f88d6124800245f86ce3ca9f2e001801e10a907218380124ea401f00f802236f801623584925d3917e00780021b38f2a7cb80063e38f862318c7e34b832a54a8c463bc90723328dd608b866605881720e94023013826600080220d88239008c0460088266231861a017827a088805a584404700880062318436252842a37595360888a220bb805627a83f2011405708895cd008cc7e00588c62358d2e0ee832a0138266000800600f8f8e10d823a23b90723328dd654d822201c807e00896123e789ee05b95fa0188916015806e0e18b7e3eb817268b9a6a2029a8d01bc3a22e0809a3f980e264199b666f927e668405710d83820e480562e080ae65f40637cd8392031404f00f8f8e099865201880063e188d610d804e01ac086332404f31f83860de807a181804d018c23a001842a099949e0e483761568652000803e3e38f8623188d631f8ef20188c467d381bd018c3c600586262d181bd013c60a012e0860cb400700f8f8e3e188c62358c7e001823a012804e099844210d80021528cca166818a061806a01883d210b97b101ac0fe0f3846d018c78e3bf9f4e4488c460c98d61013c686086803e3e388c623580167cb9f0236f84923ca86ce45f82fa007804e332806a058806201b80766719dc204d9dbd01ad17e007801636f84920008f2a11d4063000868623b821a00f8f8e3e18c7e0058442058813216090f2)) (q (ReplayFast.packedGroup 4 0x5b6400300d800a01985be006800201e81e6317800e28c88ce22e8cca00183160048fae1688e9a3b0908e2e48b8a41c8fe62b1a19a41e8c86104401300d806622e80062338cca000807a01381e5003c03601988ba0048002005801a16f8036019802e3de800600e802612e820a1b6801e3578ebe046800e16881b63c58e6e2908fae0738fe62c9885a7869d6a0b69d01007c00200680360198016004800600e85be00984ba08286da3398b9e0888316317802e12388ce3e68cca31d8fe6039a1ee41c8b922e181ce012908e0079d6a21f80e900ec002005801a16f8036019802e3538d560608f3a14f88ce011824e06f8cca3eb826a6679071005cffe0d54013000801a16f8036019802e112803a001803e24280120058fae00980221328cca013d99e41c8b960538fe500fc03600e8052007403b22e8065007c002375807223d8055000c00a17180b200685be00d806600b890a15b80123eb80023f98c76005802623488ce00884ba0458ebe01ba09e08281b60078b96842945e605402735985520034017060853e0054013242806600b85a22548eb63af80160608021000cb0e2ac803616f890a00481ce1b680b20028fc63f082220004013019802e31b8012) (ReplayFast.packedGroup 3 0x222019803637588ba0198036233800254d800e58480060028fc201980121b68036332801623481e5005cd924508ed9004c04200380b200080360028baa31b8f3e22e8dd608885c6233a09e2c294d23f1898e3f09daa14f8552008400f0038fe6000953600d8dd60888072015801641c801206e806204088ba00a8b8208340170a1800f316800e0798032015800254d80363758d4a2318005004cdd601c8429003cc5a000953600d800e3328dd608880725738d4a2308005003c03600380060049f9e47d819e42080e60d482be375401333c8dd5003ccee)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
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
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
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
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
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
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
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
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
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
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  intro h16 h62 h64 h78 h92 h96 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28395 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z758,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z758,Z758⟩,⟨Z1313,(zp false [18,51] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z176,(zb 23 0 (by decide)),Z176,Z176⟩,⟨Z992,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z992,Z992⟩,⟨Z1471,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1471,Z1471⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [17,23,33] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨Z347,(zb 47 5 (by decide)),Z347,Z347⟩,⟨Z1110,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1110,Z1110⟩,⟨Z1609,(zp false [3,29,51] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z509,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z509,Z509⟩,⟨Z1184,(zp false [6,24] [46] 0 1 (by decide)),Z1184,Z1184⟩,⟨bk109.1.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 5 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,21,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1342,(zp false [20,53] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 26 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u92 Z1023 92),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1517,(zp false [3,9,24] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z382,(zb 54 3 (by decide)),Z382,Z382⟩,⟨Z1131,(zp false [23] [40,46] 0 1 (by decide)),Z1131,Z1131⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2678,(zp false [29,33,51] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1200,(zp false [9,23] [46] 0 1 (by decide)),Z1200,Z1200⟩,⟨(R u104 Z1985 104),(zp false [6,18,23] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 11 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z923,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z923,Z923⟩,⟨(R Z1383 u28 28),(zp false [24,29] [46] 0 1 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨Z273,(zb 33 2 (by decide)),Z273,Z273⟩,⟨Z1063,(zp true [25,35,37] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1536,(zp false [3,17,20] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.2.1.2.1,(zp false [18,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u104 Z398 104),(zb 61 2 (by decide)),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1147,(zp false [3,30] [46] 0 1 (by decide)),Z1147,Z1147⟩,⟨Z1780,(zp false [5,17,54] [] 0 0 (by decide)),Z1780,Z1780⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨(R u92 Z603 92),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1228,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1228,Z1228⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z967,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z967,Z967⟩,⟨(R u92 Z1448 92),(zp false [29,57] [46] 0 1 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z310,(zb 41 0 (by decide)),Z310,Z310⟩,⟨Z1094,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1094,Z1094⟩,⟨Z1579,(zp false [3,18,57] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z472,(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),Z472,Z472⟩,⟨Z1163,(zp false [5,29] [40] 1 0 (by decide)),Z1163,Z1163⟩,⟨(R Z1862 u40 40),(zp false [5,23,33] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1278,(zp false [17,29] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨Z2176,(zp false [9,18,57] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z774,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),Z774,Z774⟩,⟨Z1317,(zp false [20,23] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z188,(zb 23 5 (by decide)),Z188,Z188⟩,⟨Z999,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z999,Z999⟩,⟨Z1493,(zp false [3,5,29] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [17,23,57] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z351,(zb 51 0 (by decide)),Z351,Z351⟩,⟨Z1114,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112) u127 127),Z1114,Z1114⟩,⟨(R Z1619 u96 96),(zp false [3,30,51] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2650 u56 56),(zp false [23,29,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,22,28] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1188,(zp false [6,33] [46] 0 1 (by decide)),Z1188,Z1188⟩,⟨Z1949,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 7 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1346 92),(zp false [20,57] [46] 0 1 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 29 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1027,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨Z1522,(zp false [3,9,53] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u104 Z386 104),(m.conC 9 (by decide)),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1135,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1135,Z1135⟩,⟨Z1742,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.2.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,35,41] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1207,(zp false [9,33] [46] 0 1 (by decide)),Z1207,Z1207⟩,⟨Z2012,(zp false [6,24,29] [] 0 0 (by decide)),Z2012,Z2012⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z931,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z931,Z931⟩,⟨(R u92 Z1389 92),(zp false [24,51] [46] 0 1 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨Z292,(zb 34 4 (by decide)),Z292,Z292⟩,⟨Z1068,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨Z1540,(zp false [3,17,30] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1151,(zp false [3,54] [46] 0 1 (by decide)),Z1151,Z1151⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨(R u92 Z608 92),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u120 Z1234 120),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z972,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z972,Z972⟩,⟨(R u92 Z1455 92),(zp false [30,54] [46] 0 1 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z328,(zb 41 4 (by decide)),Z328,Z328⟩,⟨Z1098,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1098,Z1098⟩,⟨Z1583,(zp false [3,20,33] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z480,(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),Z480,Z480⟩,⟨Z1167,(zp false [5,33] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨(R u104 Z1870 104),(zp false [5,24,51] [] 0 0 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨Z688,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z688,Z688⟩,⟨Z1283,(zp false [17,53] [46] 0 1 (by decide)),Z1283,Z1283⟩,⟨Z2197,(zp false [9,23,51] [] 0 0 (by decide)),Z2197,Z2197⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96) u127 127),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1330 u28 28),(zp false [20,29] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z192,(zb 24 4 (by decide)),Z192,Z192⟩,⟨Z1008,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1008,Z1008⟩,⟨Z1499,(zp false [3,6,20] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z356,(zb 51 5 (by decide)),Z356,Z356⟩,⟨Z1123,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1123,Z1123⟩,⟨(R (R Z1623 u96 96) u127 127),(zp false [5,6,24] [] 0 0 (by decide)),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u120 Z2659 120),(zp false [23,51,54] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1192,(zp false [6,57] [46] 0 1 (by decide)),Z1192,Z1192⟩,⟨(R Z1967 u40 40),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 7 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z904,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z904,Z904⟩,⟨Z1350,(zp false [23,29] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z249,(zb 31 0 (by decide)),Z249,Z249⟩,⟨Z1031,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1031,Z1031⟩,⟨Z1527,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1527,Z1527⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z390,(zb 57 4 (by decide)),Z390,Z390⟩,⟨Z1139,(zp false [3,18] [46] 0 1 (by decide)),Z1139,Z1139⟩,⟨Z1756,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1215,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1215,Z1215⟩,⟨(R Z2021 u40 40),(zp false [6,29,53] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨Z88,(zb 13 5 (by decide)),Z88,Z88⟩,⟨Z936,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨(R u92 Z1394 92),(zp false [29,33] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 35 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1076,Z1076⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp false [3,18,20] [] 0 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1155,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1155,Z1155⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z613,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z613,Z613⟩,⟨(R u120 Z1243 120),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,17,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨⟨Z160,(zb 18 5 (by decide)),Z160,Z160⟩,⟨Z982,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨(R (R u92 Z1462 92) u96 96),(zp false [33,54] [46] 0 1 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u109 Z2328 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z332,(zb 44 0 (by decide)),Z332,Z332⟩,⟨Z1102,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Z1102,Z1102⟩,⟨Z1587,(zp false [3,23,30] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z488,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z488,Z488⟩,⟨Z1176,(zp false [5,57] [46] 0 1 (by decide)),Z1176,Z1176⟩,⟨Z1877,(zp false [5,29,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120)⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1299,(zp false [18,20] [40] 1 0 (by decide)),Z1299,Z1299⟩,⟨Z2202,(zp false [9,29,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(zp true [14,19,26] [] 0 0 (by decide)),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1336 92),(zp false [20,33] [46] 0 1 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1019,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1019,Z1019⟩,⟨Z1513,(zp false [3,9,17] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(zb 53 4 (by decide)),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1127,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1127,Z1127⟩,⟨(R u64 Z1640 64),(zp false [5,9,23] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2665 120),(zp false [24,53,57] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1196,(zp false [9,18] [46] 0 1 (by decide)),Z1196,Z1196⟩,⟨(R u104 Z1981 104),(zp false [6,17,20] [] 0 0 (by decide)),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 9 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z908,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z908,Z908⟩,⟨Z1358,(zp false [23,51] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z262,(zb 31 4 (by decide)),Z262,Z262⟩,⟨(R u92 Z1035 92),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u62 Z1532 62),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨Z2522,(zp false [18,23,53] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u104 Z394 104),(m.conC 1 (by decide)),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1143,(zp false [3,24] [46] 0 1 (by decide)),Z1143,Z1143⟩,⟨Z1774,(zp false [5,17,23] [] 0 0 (by decide)),Z1774,Z1774⟩,(R u62 (zu 53 0 [49,61,37] (by decide)) 62)⟩,⟨⟨Z596,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z596,Z596⟩,⟨(R Z1224 u56 56),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u104 Z2032 104),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z958,(zp true [19,25,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u92 Z1441 92),(zp false [29,53] [40] 1 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z304,(zb 38 0 (by decide)),Z304,Z304⟩,⟨Z1089,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1089,Z1089⟩,⟨Z1575,(zp false [3,18,30] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z459,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),Z459,Z459⟩,⟨Z1159,(zp false [5,20] [40] 1 0 (by decide)),Z1159,Z1159⟩,⟨Z1837,(zp false [5,20,33] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1255,(zp false [17,23] [40] 1 0 (by decide)),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z165,(zb 20 4 (by decide)),Z165,Z165⟩,⟨Z986,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z986,Z986⟩,⟨Z1467,(zp false [51,57] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z336,(zb 47 1 (by decide)),Z336,Z336⟩,⟨Z1106,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),Z1106,Z1106⟩,⟨Z1591,(zp false [3,24,51] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,24,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z505,(zp true [7,19,22] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1180,(zp false [6,18] [46] 0 1 (by decide)),Z1180,Z1180⟩,⟨(R u104 Z1881 104),(zp false [5,30,53] [] 0 0 (by decide)),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1305,(zp false [18,29] [40] 1 0 (by decide)),Z1305,Z1305⟩,⟨Z2206,(zp false [9,53,57] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 0 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z767,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z767,Z767⟩,⟨Z1314,(zp false [18,53] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z177,(zb 23 1 (by decide)),Z177,Z177⟩,⟨Z993,(zp true [21,25,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1477,(zp false [3,5,18] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z348,(zb 48 0 (by decide)),Z348,Z348⟩,⟨Z1111,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1111,Z1111⟩,⟨Z1610,(zp false [3,29,53] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2626,(zp false [23,29,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1185,(zp false [6,29] [40] 1 0 (by decide)),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 5 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1343,(zp false [20,54] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 28 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1024 92),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1518,(zp false [3,9,29] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u104 Z383 104),(m.conC 3 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1132,(zp false [3,5] [46] 0 1 (by decide)),Z1132,Z1132⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1201,(zp false [9,29] [40] 1 0 (by decide)),Z1201,Z1201⟩,⟨Z1987,(zp false [6,18,29] [] 0 0 (by decide)),Z1987,Z1987⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 11 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z926,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z926,Z926⟩,⟨(R Z1385 u28 28),(zp false [24,30] [46] 0 1 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z276,(zb 33 3 (by decide)),Z276,Z276⟩,⟨Z1064,(zp true [25,35,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u62 Z1537 62),(zp false [3,17,23] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk49.1.2.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u104 Z399 104),(zb 61 4 (by decide)),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1148,(zp false [3,51] [40] 1 0 (by decide)),Z1148,Z1148⟩,⟨Z1781,(zp false [5,17,57] [] 0 0 (by decide)),Z1781,Z1781⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨(R u92 Z605 92),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1230,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1230,Z1230⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u92 (zu 59 1 [58,57,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z968,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z968,Z968⟩,⟨(R u92 Z1449 92),(zp false [30,33] [46] 0 1 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk109.2.1.1.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z318,(zb 41 1 (by decide)),Z318,Z318⟩,⟨Z1095,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1580,(zp false [3,20,23] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨Z2574,(zp false [20,23,53] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z475,(R (R (zp true [47,62] [16] 0 0 (by decide)) u112 112) u127 127),Z475,Z475⟩,⟨Z1164,(zp false [5,29] [46] 0 1 (by decide)),Z1164,Z1164⟩,⟨(R Z1863 u40 40),(zp false [5,23,51] [] 0 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1279,(zp false [17,30] [46] 0 1 (by decide)),Z1279,Z1279⟩,⟨Z2177,(zp false [9,23,24] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 0 5 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z775,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z775,Z775⟩,⟨Z1324,(zp false [20,23] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z189,(zb 24 0 (by decide)),Z189,Z189⟩,⟨Z1001,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1001,Z1001⟩,⟨Z1494,(zp false [3,5,51] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨Z2382,(zp false [17,24,51] [] 0 0 (by decide)),Z2382,Z2382⟩⟩,⟨⟨Z352,(zb 51 1 (by decide)),Z352,Z352⟩,⟨Z1115,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u127 127),Z1115,Z1115⟩,⟨(R (R Z1620 u96 96) u127 127),(zp false [3,30,54] [] 0 0 (by decide)),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R Z2651 u56 56),(zp false [23,30,53] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1189,(zp false [6,51] [46] 0 1 (by decide)),Z1189,Z1189⟩,⟨Z1962,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 7 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z883,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z883,Z883⟩,⟨(R u92 Z1347 92),(zp false [23,24] [40] 1 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 30 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1028,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1028,Z1028⟩,⟨(R u62 Z1523 62),(zp false [3,9,57] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z387,(zb 56 2 (by decide)),Z387,Z387⟩,⟨Z1136,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1136,Z1136⟩,⟨Z1748,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1748,Z1748⟩,⟨bk113.2.2.1.1.1,(zp false [29,51,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1209,(zp false [9,51] [46] 0 1 (by decide)),Z1209,Z1209⟩,⟨(R Z2017 u40 40),(zp false [6,24,54] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 13 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z932,(zp true [19,22,25] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u92 Z1390 92),(zp false [24,53] [46] 0 1 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 35 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1070,(zp true [26,28,38] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1550,(zp false [3,17,51] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z429,(zb 62 2 (by decide)),Z429,Z429⟩,⟨Z1152,(zp false [3,57] [46] 0 1 (by decide)),Z1152,Z1152⟩,⟨bk43.1.1.2.2.2.1,(zp false [5,18,33] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z609,(zp true [11,35,41] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u120 Z1237 120),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩⟩,⟨⟨⟨Z141,(zb 18 1 (by decide)),Z141,Z141⟩,⟨Z979,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z979,Z979⟩,⟨(R u92 Z1459 92),(zp false [30,57] [46] 0 1 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 41 5 (by decide)),Z329,Z329⟩,⟨Z1099,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1584,(zp false [3,20,51] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z483,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z483,Z483⟩,⟨Z1168,(zp false [5,51] [46] 0 1 (by decide)),Z1168,Z1168⟩,⟨Z1873,(zp false [5,24,54] [] 0 0 (by decide)),Z1873,Z1873⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120)⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1286,(zp false [17,54] [40] 1 0 (by decide)),Z1286,Z1286⟩,⟨Z2199,(zp false [9,23,57] [] 0 0 (by decide)),Z2199,Z2199⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R Z1333 u28 28),(zp false [20,30] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(zb 25 1 (by decide)),Z193,Z193⟩,⟨Z1016,(zp true [22,26,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1503,(zp false [3,6,23] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z359,(zb 53 0 (by decide)),Z359,Z359⟩,⟨Z1124,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1124,Z1124⟩,⟨Z1627,(zp false [5,6,29] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u120 Z2660 120),(zp false [23,51,57] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1193,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1193,Z1193⟩,⟨(R Z1969 u40 40),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 7 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z905,(zp true [14,26,38] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1351,(zp false [23,30] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z256,(zb 31 1 (by decide)),Z256,Z256⟩,⟨(R u92 Z1032 92),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u62 Z1528 62),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk113.1.2.1.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z391,(m.conC 2 (by decide)),Z391,Z391⟩,⟨Z1140,(zp false [3,20] [40] 1 0 (by decide)),Z1140,Z1140⟩,⟨Z1768,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1218,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1218,Z1218⟩,⟨(R u104 Z2025 104),(zp false [6,29,54] [] 0 0 (by decide)),(R u104 Z2025 104),(R u104 Z2025 104)⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 14 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z941,(zp true [19,22,38] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u92 Z1395 92),(zp false [29,33] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 37 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1077,Z1077⟩,⟨Z1572,(zp false [3,18,23] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,51,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1156,(zp false [5,17] [40] 1 0 (by decide)),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z618,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z618,Z618⟩,⟨(R u120 Z1246 120),(zp false [17,18] [46] 0 1 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [9,17,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨⟨Z161,(zb 20 0 (by decide)),Z161,Z161⟩,⟨Z983,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z983,Z983⟩,⟨(R (R u92 Z1464 92) u96 96),(zp false [33,57] [46] 0 1 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z333,(zb 44 2 (by decide)),Z333,Z333⟩,⟨Z1103,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨Z1588,(zp false [3,23,51] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z489,(zp true [7,14,22] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1177,(zp false [6,9] [46] 0 1 (by decide)),Z1177,Z1177⟩,⟨Z1878,(zp false [5,29,53] [] 0 0 (by decide)),Z1878,Z1878⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨Z696,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z696,Z696⟩,⟨Z1301,(zp false [18,20] [46] 0 1 (by decide)),Z1301,Z1301⟩,⟨Z2203,(zp false [9,29,54] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 5 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,19,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1337 92),(zp false [20,51] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u92 Z1020 92),(zp true [22,28,38] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1514,(zp false [3,9,18] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zb 53 5 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1128,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1128,Z1128⟩,⟨(R (R Z1646 u16 16) u28 28),(zp false [5,9,51] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2670,(zp false [29,30,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1197,(zp false [9,20] [40] 1 0 (by decide)),Z1197,Z1197⟩,⟨(R u104 Z1982 104),(zp false [6,17,23] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 9 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z920,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z920,Z920⟩,⟨Z1360,(zp false [23,53] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z267,(m.conC 11 (by decide)),Z267,Z267⟩,⟨Z1038,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1038,Z1038⟩,⟨Z1533,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1533,Z1533⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,23,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u104 Z395 104),(zb 61 0 (by decide)),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1144,(zp false [3,29] [40] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1775,(zp false [5,17,29] [] 0 0 (by decide)),Z1775,Z1775⟩,(R u62 (zu 53 0 [61,37,21] (by decide)) 62)⟩,⟨⟨(R u92 Z597 92),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1225 u56 56),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2035,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2035,Z2035⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 14 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z959,(zp true [19,25,37] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u92 Z1442 92),(zp false [29,53] [46] 0 1 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z307,(zb 38 1 (by decide)),Z307,Z307⟩,⟨Z1090,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1090,Z1090⟩,⟨Z1576,(zp false [3,18,33] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z463,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),Z463,Z463⟩,⟨Z1160,(zp false [5,20] [46] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z1853,(zp false [5,20,53] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1270,(zp false [17,23] [46] 0 1 (by decide)),Z1270,Z1270⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126) u127 127)⟩⟩,⟨⟨⟨Z166,(zb 20 5 (by decide)),Z166,Z166⟩,⟨Z988,(zp true [19,37,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1468,(zp false [51,57] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 47 2 (by decide)),Z340,Z340⟩,⟨Z1107,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨Z1592,(zp false [3,24,57] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.1.2.1,(zp false [23,24,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,19,28] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1181,(zp false [6,20] [40] 1 0 (by decide)),Z1181,Z1181⟩,⟨(R u104 Z1882 104),(zp false [5,33,54] [] 0 0 (by decide)),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1306,(zp false [18,29] [46] 0 1 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z772,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1315,(zp false [18,54] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,(zb 23 2 (by decide)),Z178,Z178⟩,⟨Z995,(zp true [21,28,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1489,(zp false [3,5,23] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [17,23,53] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩⟩,⟨⟨Z349,(zb 48 2 (by decide)),Z349,Z349⟩,⟨Z1112,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1112,Z1112⟩,⟨Z1612,(zp false [3,29,54] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨Z2628,(zp false [23,29,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1186,(zp false [6,29] [46] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z1939,(zp false [6,9,29] [] 0 0 (by decide)),Z1939,Z1939⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 6 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,22,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u92 Z1344 92),(zp false [20,54] [46] 0 1 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 28 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1025,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1519,(zp false [3,9,30] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u49 Z2505 49),(zp false [17,53,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z384,(zb 54 4 (by decide)),Z384,Z384⟩,⟨Z1133,(zp false [3,6] [46] 0 1 (by decide)),Z1133,Z1133⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z559,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z559,Z559⟩,⟨Z1203,(zp false [9,29] [46] 0 1 (by decide)),Z1203,Z1203⟩,⟨Z1988,(zp false [6,20,29] [] 0 0 (by decide)),Z1988,Z1988⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 11 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z927,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z927,Z927⟩,⟨(R u92 Z1387 92),(zp false [24,33] [46] 0 1 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z285,(zb 33 4 (by decide)),Z285,Z285⟩,⟨Z1065,(zp true [25,37,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u62 Z1538 62),(zp false [3,17,24] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z400,(zb 62 0 (by decide)),Z400,Z400⟩,⟨Z1149,(zp false [3,51] [46] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z1782,(zp false [5,18,23] [] 0 0 (by decide)),Z1782,Z1782⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z606,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z606,Z606⟩,⟨(R u120 Z1231 120),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z969,(zp true [19,28,38] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R u92 Z1453 92),(zp false [30,51] [46] 0 1 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z320,(zb 41 2 (by decide)),Z320,Z320⟩,⟨Z1096,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1096,Z1096⟩,⟨Z1581,(zp false [3,20,29] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨Z2575,(zp false [20,24,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z476,(R (R (zp true [47,62] [16] 1 0 (by decide)) u112 112) u127 127),Z476,Z476⟩,⟨Z1165,(zp false [5,30] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨Z1866,(zp false [5,23,53] [] 0 0 (by decide)),Z1866,Z1866⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1280,(zp false [17,51] [40] 1 0 (by decide)),Z1280,Z1280⟩,⟨Z2178,(zp false [9,23,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z776,Z776⟩,⟨Z1325,(zp false [20,24] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z190,(zb 24 1 (by decide)),Z190,Z190⟩,⟨Z1002,(zp true [21,35,37] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1497,(zp false [3,5,57] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z353,(zb 51 2 (by decide)),Z353,Z353⟩,⟨Z1116,(zp true [35,37,41] [] 0 0 (by decide)),Z1116,Z1116⟩,⟨(R (R Z1621 u96 96) u127 127),(zp false [3,51,57] [] 0 0 (by decide)),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R Z2653 u56 56),(zp false [23,33,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1190,(zp false [6,53] [46] 0 1 (by decide)),Z1190,Z1190⟩,⟨(R Z1964 u40 40),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 7 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z894,(zp true [14,25,28] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u92 Z1348 92),(zp false [23,24] [46] 0 1 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 30 3 (by decide)),Z244,Z244⟩,⟨(R u92 Z1029 92),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1525,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1525,Z1525⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u104 Z388 104),(zb 57 0 (by decide)),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1137,(zp false [3,17] [40] 1 0 (by decide)),Z1137,Z1137⟩,⟨Z1754,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk113.2.2.2.1.1,(zp false [29,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1212,(zp false [9,53] [46] 0 1 (by decide)),Z1212,Z1212⟩,⟨(R Z2018 u40 40),(zp false [6,29,33] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,bk43.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 13 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z933,(zp true [19,22,26] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R u92 Z1391 92),(zp false [24,54] [46] 0 1 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 35 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1071,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1071,Z1071⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(zp false [3,17,54] [] 0 0 (by decide)),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1153,(zp false [5,6] [46] 0 1 (by decide)),Z1153,Z1153⟩,⟨Z1807,(zp false [5,18,51] [] 0 0 (by decide)),Z1807,Z1807⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u92 Z610 92),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1239,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1239,Z1239⟩,⟨(R (R u104 Z2097 104) u112 112),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z158,(zb 18 2 (by decide)),Z158,Z158⟩,⟨Z980,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z980,Z980⟩,⟨(R (R u92 Z1460 92) u96 96),(zp false [33,51] [46] 0 1 (by decide)),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z330,(zb 42 0 (by decide)),Z330,Z330⟩,⟨Z1100,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨Z1585,(zp false [3,20,54] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.2.1.1.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z484,(zp true [7,11,41] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1173,(zp false [5,53] [46] 0 1 (by decide)),Z1173,Z1173⟩,⟨(R u104 Z1875 104),(zp false [5,29,30] [] 0 0 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1287,(zp false [17,54] [46] 0 1 (by decide)),Z1287,Z1287⟩,⟨Z2200,(zp false [9,24,53] [] 0 0 (by decide)),Z2200,Z2200⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 3 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1334 92),(zp false [20,30] [46] 0 1 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 25 4 (by decide)),Z194,Z194⟩,⟨(R u92 Z1017 92),(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1506,(zp false [3,6,29] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z365,(zb 53 1 (by decide)),Z365,Z365⟩,⟨Z1125,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1125,Z1125⟩,⟨(R u64 Z1629 64),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2662,(zp false [24,51,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,26,28] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1194,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1194,Z1194⟩,⟨(R u104 Z1972 104),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 8 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z906,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z906,Z906⟩,⟨Z1352,(zp false [23,33] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z258,(zb 31 2 (by decide)),Z258,Z258⟩,⟨(R u92 Z1033 92),(zp true [25,28,37] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u62 Z1529 62),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u104 Z392 104),(m.conC 8 (by decide)),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1141,(zp false [3,20] [46] 0 1 (by decide)),Z1141,Z1141⟩,⟨Z1771,(zp false [5,17,18] [] 0 0 (by decide)),Z1771,Z1771⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z593,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z593,Z593⟩,⟨Z1222,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1222,Z1222⟩,⟨(R u104 Z2028 104),(zp false [6,54,57] [] 0 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 14 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z953,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z953,Z953⟩,⟨Z1397,(zp false [29,51] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨(R u45 Z2312 45),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z299 u78 78),(zb 37 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1078,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1078,Z1078⟩,⟨Z1573,(zp false [3,18,24] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,26] [32] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1157,(zp false [5,17] [46] 0 1 (by decide)),Z1157,Z1157⟩,⟨bk107.1.2.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1248 u96 96),(zp false [17,20] [40] 1 0 (by decide)),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,17,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z162,(zb 20 1 (by decide)),Z162,Z162⟩,⟨Z984,(zp true [19,35,41] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R (R u92 Z1465 92) u96 96),(zp false [51,53] [46] 0 1 (by decide)),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨bk45.2.2.1.1.1,(zp false [17,20,33] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z334,(m.conC 4 (by decide)),Z334,Z334⟩,⟨Z1104,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1104,Z1104⟩,⟨Z1589,(zp false [3,23,54] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z500,(zp true [7,14,26] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1178,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1178,Z1178⟩,⟨Z1879,(zp false [5,29,54] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u120 (R u104 (zu 55 1 [53,39,23] (by decide)) 104) 120)⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1302,(zp false [18,23] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨Z2204,(zp false [9,29,57] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 5 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1339,(zp false [20,51] [46] 0 1 (by decide)),Z1339,Z1339⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 26 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1021,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1021,Z1021⟩,⟨Z1515,(zp false [3,9,20] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk49.1.1.1.2.1,(zp false [17,33,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z380,(zb 54 0 (by decide)),Z380,Z380⟩,⟨Z1129,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1129,Z1129⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2671 120),(zp false [29,30,53] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1198,(zp false [9,20] [46] 0 1 (by decide)),Z1198,Z1198⟩,⟨(R u104 Z1983 104),(zp false [6,17,29] [] 0 0 (by decide)),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 11 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z921,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z921,Z921⟩,⟨Z1371,(zp false [23,54] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z268,(zb 33 0 (by decide)),Z268,Z268⟩,⟨Z1042,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨(R u62 Z1534 62),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk49.1.2.2.1.1,(zp false [18,24,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z396,(zb 61 1 (by decide)),Z396,Z396⟩,⟨Z1145,(zp false [3,29] [40] 1 0 (by decide)),Z1145,Z1145⟩,⟨Z1778,(zp false [5,17,51] [] 0 0 (by decide)),Z1778,Z1778⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R u92 Z599 92),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1226 u56 56),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2048,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z960,(zp true [19,25,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u92 Z1443 92),(zp false [29,54] [46] 0 1 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z308,(zb 38 2 (by decide)),Z308,Z308⟩,⟨Z1091,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1091,Z1091⟩,⟨Z1577,(zp false [3,18,51] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.2.1.1.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z465,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z465,Z465⟩,⟨Z1161,(zp false [5,23] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨(R Z1858 u40 40),(zp false [5,20,57] [] 0 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1275,(zp false [17,24] [46] 0 1 (by decide)),Z1275,Z1275⟩,⟨Z2155,(zp false [9,18,33] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u64 (R u62 (zu 61 0 [60,63,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z167,(zb 21 4 (by decide)),Z167,Z167⟩,⟨Z989,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨Z1469,(zp false [53,54] [46] 0 1 (by decide)),Z1469,Z1469⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [17,23,29] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩⟩,⟨⟨Z343,(zb 47 3 (by decide)),Z343,Z343⟩,⟨Z1108,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1108,Z1108⟩,⟨Z1596,(zp false [3,29,30] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,41] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1182,(zp false [6,20] [46] 0 1 (by decide)),Z1182,Z1182⟩,⟨Z1887,(zp false [5,33,57] [] 0 0 (by decide)),Z1887,Z1887⟩,bk49.2.2.2.1.1⟩,⟨⟨Z755,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z755,Z755⟩,⟨Z1307,(zp false [18,30] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 0 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z773,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z773,Z773⟩,⟨Z1316,(zp false [18,57] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z183,(zb 23 4 (by decide)),Z183,Z183⟩,⟨Z996,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z996,Z996⟩,⟨Z1490,(zp false [3,5,24] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.2.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 48 4 (by decide)),Z350,Z350⟩,⟨Z1113,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1113,Z1113⟩,⟨Z1615,(zp false [3,29,57] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R Z2649 u56 56),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z512,(zp true [7,22,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1187,(zp false [6,30] [46] 0 1 (by decide)),Z1187,Z1187⟩,⟨Z1943,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,bk113.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z35,(zb 6 4 (by decide)),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,22,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u92 Z1345 92),(zp false [20,57] [40] 1 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 28 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1026 92),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1521,(zp false [3,9,33] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk113.1.1.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z385,(zb 54 5 (by decide)),Z385,Z385⟩,⟨Z1134,(zp false [3,9] [46] 0 1 (by decide)),Z1134,Z1134⟩,⟨Z1731,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk49.2.2.1.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z565,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z565,Z565⟩,⟨Z1206,(zp false [9,30] [46] 0 1 (by decide)),Z1206,Z1206⟩,⟨Z1994,(zp false [6,23,29] [] 0 0 (by decide)),Z1994,Z1994⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 13 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z930,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z930,Z930⟩,⟨(R u92 Z1388 92),(zp false [24,51] [40] 1 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z289,(zb 33 5 (by decide)),Z289,Z289⟩,⟨Z1067,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1067,Z1067⟩,⟨(R u62 Z1539 62),(zp false [3,17,29] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z406,(m.conC 6 (by decide)),Z406,Z406⟩,⟨Z1150,(zp false [3,53] [46] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1784,(zp false [5,18,24] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1233,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1233,Z1233⟩,⟨(R u104 Z2088 104),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z970,(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),Z970,Z970⟩,⟨(R u92 Z1454 92),(zp false [30,53] [46] 0 1 (by decide)),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨bk109.1.2.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z321,(zb 41 3 (by decide)),Z321,Z321⟩,⟨Z1097,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1097,Z1097⟩,⟨Z1582,(zp false [3,20,30] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z478,(R (R (zp true [47,62] [32] 0 0 (by decide)) u112 112) u127 127),Z478,Z478⟩,⟨Z1166,(zp false [5,30] [46] 0 1 (by decide)),Z1166,Z1166⟩,⟨(R u104 Z1869 104),(zp false [5,23,57] [] 0 0 (by decide)),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1281,(zp false [17,51] [46] 0 1 (by decide)),Z1281,Z1281⟩,⟨Z2180,(zp false [9,23,33] [] 0 0 (by decide)),Z2180,Z2180⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z808,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),Z808,Z808⟩,⟨Z1327,(zp false [20,29] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z191,(zb 24 2 (by decide)),Z191,Z191⟩,⟨Z1005,(zp true [21,35,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1498,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1498,Z1498⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z354,(zb 51 4 (by decide)),Z354,Z354⟩,⟨Z1122,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1122,Z1122⟩,⟨(R (R Z1622 u96 96) u127 127),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R Z2654 u56 56),(zp false [23,33,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1191,(zp false [6,54] [46] 0 1 (by decide)),Z1191,Z1191⟩,⟨(R Z1965 u40 40),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 7 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z898,(zp true [14,26,28] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R u92 Z1349 92),(zp false [23,29] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z247,(m.conC 5 (by decide)),Z247,Z247⟩,⟨(R u92 Z1030 92),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u62 Z1526 62),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk113.1.1.2.2.1,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u104 Z389 104),(zb 57 3 (by decide)),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1138,(zp false [3,17] [46] 0 1 (by decide)),Z1138,Z1138⟩,⟨Z1755,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk113.2.2.1.2.2.2,(zp false [51,54,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1213,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1213,Z1213⟩,⟨(R Z2020 u40 40),(zp false [6,29,51] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 13 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z934,(zp true [19,22,28] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u92 Z1393 92),(zp false [29,30] [46] 0 1 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z296,(zb 35 2 (by decide)),Z296,Z296⟩,⟨Z1072,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1072,Z1072⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp false [3,17,57] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.2.1.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 62 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1154,(zp false [5,9] [46] 0 1 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,18,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [11,37,41] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u120 Z1240 120),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,17,18] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨⟨Z159,(zb 18 4 (by decide)),Z159,Z159⟩,⟨Z981,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z981,Z981⟩,⟨(R (R u92 Z1461 92) u96 96),(zp false [33,53] [46] 0 1 (by decide)),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z331,(zb 42 3 (by decide)),Z331,Z331⟩,⟨Z1101,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1101,Z1101⟩,⟨Z1586,(zp false [3,23,29] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z485,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z485,Z485⟩,⟨Z1175,(zp false [5,54] [46] 0 1 (by decide)),Z1175,Z1175⟩,⟨(R u104 Z1876 104),(zp false [5,29,33] [] 0 0 (by decide)),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (R u104 (zu 55 1 [54,39,23] (by decide)) 104) 120)⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1293,(zp false [17,57] [46] 0 1 (by decide)),Z1293,Z1293⟩,⟨Z2201,(zp false [9,29,30] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z828 u96 96) u112 112),(zp true [14,19,22] [] 0 0 (by decide)),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u92 Z1335 92),(zp false [20,33] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 25 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1018,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1018,Z1018⟩,⟨Z1507,(zp false [3,6,30] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zb 53 2 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1126,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨(R u64 Z1634 64),(zp false [5,9,18] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2664,(zp false [24,51,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1195,(zp false [9,17] [46] 0 1 (by decide)),Z1195,Z1195⟩,⟨(R u104 Z1973 104),(zp false [6,17,18] [] 0 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 9 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z907,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z907,Z907⟩,⟨Z1353,(zp false [23,33] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 31 3 (by decide)),Z261,Z261⟩,⟨Z1034,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1034,Z1034⟩,⟨Z1531,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1531,Z1531⟩,⟨(R u113 Z2521 113),(zp false [18,23,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z393,(m.conC 0 (by decide)),Z393,Z393⟩,⟨Z1142,(zp false [3,23] [46] 0 1 (by decide)),Z1142,Z1142⟩,⟨Z1772,(zp false [5,17,20] [] 0 0 (by decide)),Z1772,Z1772⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R u92 Z594 92),(zp true [11,19,41] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1223 u56 56),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u104 Z2029 104),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 14 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z957,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z957,Z957⟩,⟨Z1412,(zp false [29,51] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 37 3 (by decide)),Z300,Z300⟩,⟨Z1083,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1083,Z1083⟩,⟨Z1574,(zp false [3,18,29] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z455,(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),Z455,Z455⟩,⟨Z1158,(zp false [5,18] [46] 0 1 (by decide)),Z1158,Z1158⟩,⟨Z1833,(zp false [5,20,30] [] 0 0 (by decide)),Z1833,Z1833⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1254,(zp false [17,20] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z164,(zb 20 2 (by decide)),Z164,Z164⟩,⟨Z985,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z985,Z985⟩,⟨Z1466,(zp false [51,54] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [17,20,51] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩⟩,⟨⟨Z335,(zb 47 0 (by decide)),Z335,Z335⟩,⟨Z1105,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1105,Z1105⟩,⟨Z1590,(zp false [3,24,29] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z501,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z501,Z501⟩,⟨Z1179,(zp false [6,17] [46] 0 1 (by decide)),Z1179,Z1179⟩,⟨(R u104 Z1880 104),(zp false [5,29,57] [] 0 0 (by decide)),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 (R u104 (zu 55 1 [51,39,23] (by decide)) 104) 120)⟩,⟨⟨Z724,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z724,Z724⟩,⟨Z1304,(zp false [18,24] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨Z2205,(zp false [9,33,57] [] 0 0 (by decide)),Z2205,Z2205⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 5 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1340,(zp false [20,53] [40] 1 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 26 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1022,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1022,Z1022⟩,⟨Z1516,(zp false [3,9,23] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z381,(zb 54 2 (by decide)),Z381,Z381⟩,⟨Z1130,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),Z1130,Z1130⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u120 Z2672 120),(zp false [29,30,54] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1199,(zp false [9,23] [40] 1 0 (by decide)),Z1199,Z1199⟩,⟨(R u104 Z1984 104),(zp false [6,17,54] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 11 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z922,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z922,Z922⟩,⟨Z1378,(zp false [23,57] [46] 0 1 (by decide)),Z1378,Z1378⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z270,(zb 33 1 (by decide)),Z270,Z270⟩,⟨Z1045,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1045,Z1045⟩,⟨(R u62 Z1535 62),(zp false [3,17,18] [] 0 0 (by decide)),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,24,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u104 Z397 104),(m.conC 7 (by decide)),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1146,(zp false [3,29] [46] 0 1 (by decide)),Z1146,Z1146⟩,⟨Z1779,(zp false [5,17,53] [] 0 0 (by decide)),Z1779,Z1779⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨Z602,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z602,Z602⟩,⟨(R Z1227 u56 56),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z962,(zp true [19,26,28] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u92 Z1447 92),(zp false [29,57] [40] 1 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z309,(zb 38 3 (by decide)),Z309,Z309⟩,⟨Z1093,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1578,(zp false [3,18,53] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z471,(R (R (zp true [31,62] [16] 1 0 (by decide)) u96 96) u127 127),Z471,Z471⟩,⟨Z1162,(zp false [5,24] [46] 0 1 (by decide)),Z1162,Z1162⟩,⟨(R Z1859 u40 40),(zp false [5,23,29] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1276,(zp false [17,29] [40] 1 0 (by decide)),Z1276,Z1276⟩,⟨Z2175,(zp false [9,18,51] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z172,(zb 22 3 (by decide)),Z172,Z172⟩,⟨Z990,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z990,Z990⟩,⟨Z1470,(zp false [53,57] [46] 0 1 (by decide)),Z1470,Z1470⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z346,(m.conC 10 (by decide)),Z346,Z346⟩,⟨Z1109,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),Z1109,Z1109⟩,⟨Z1597,(zp false [3,29,33] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1183,(zp false [6,23] [46] 0 1 (by decide)),Z1183,Z1183⟩,⟨bk45.1.1.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨Z756,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z756,Z756⟩,⟨Z1312,(zp false [18,33] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
