import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24806 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207221) (lf 3589) (lf 3589)) (node (lf 8245948021818506) (lf 33344778336) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14112033289) (lf 8739492632498230) (lf 14112033289) (lf 14112033289)) (node (lf 62245549) (lf 6909074999375884) (lf 62245549) (lf 62245549))) (node (node (lf 11565309168772) (lf 28496930844) (lf 11565309168772) (lf 11565309168772)) (node (lf 5444222897855681574) (lf 14589757504540) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 6128983214411523140) (lf 15972884860936) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400551) (lf 6697971986495524) (lf 65400551) (lf 65400551))) (node (node (lf 14433815) (lf 28505319488) (lf 14433815) (lf 14433815)) (node (lf 16792832002196) (lf 7893140329486366) (lf 16792832002196) (lf 16792832002196)) (node (lf 108235) (lf 14523476500522) (lf 108235) (lf 108235)) (lf 197903)) (node (node (lf 10280714513697314) (lf 44073000) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740697631) (lf 7471616935095340) (lf 8740697631) (lf 8740697631)) (node (lf 64346853) (lf 7330462296989704) (lf 64346853) (lf 64346853)) (lf 222127))) (node (node (node (lf 99975) (lf 99868) (lf 99975) (lf 99975)) (node (lf 8200149517) (lf 8737289582694424) (lf 8200149517) (lf 8200149517)) (node (lf 8177095005538440) (lf 7472855764734010) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288293551) (lf 6697144399978510) (lf 34288293551) (lf 34288293551))) (node (node (lf 53302923) (lf 15419376713758) (lf 53302923) (lf 53302923)) (node (lf 32128196267) (lf 23370685468) (lf 32128196267) (lf 32128196267)) (node (lf 111303) (lf 15972885909516) (lf 111303) (lf 111303)) (node (lf 128635) (lf 6697972254930982) (lf 128635) (lf 128635))) (node (node (lf 42283657) (lf 15421668114516) (lf 42283657) (lf 42283657)) (node (lf 127671) (lf 8949633572697118) (lf 127671) (lf 127671)) (node (lf 49759) (lf 15349722413104) (lf 49759) (lf 49759)) (lf 210207)) (node (node (lf 6415535501558918) (lf 30109909036) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062194719) (lf 7472853885685804) (lf 17062194719) (lf 17062194719)) (node (lf 64869095) (lf 8317823746088968) (lf 64869095) (lf 64869095)) (lf 213327))) (node (node (node (lf 18106885) (lf 54101582) (lf 18106885) (lf 18106885)) (node (lf 23801973389) (lf 12527362665496) (lf 23801973389) (lf 23801973389)) (node (lf 106063) (lf 34124372032) (lf 106063) (lf 106063)) (node (lf 16386971771056) (lf 16239850215460) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 9502945590383622) (lf 23396646958) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 10700453750265896) (lf 14593515615260) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 31765077) (lf 29972572180) (lf 31765077) (lf 31765077)) (node (lf 33618507964) (lf 7331291494119466) (lf 33618507964) (lf 33618507964))) (node (node (lf 9998687764228108) (lf 28494047256) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16524801579) (lf 7049403930012712) (lf 16524801579) (lf 16524801579)) (node (lf 58981) (lf 6624300948789256) (lf 58981) (lf 58981)) (lf 208167)) (node (node (lf 23800925861) (lf 34139077686) (lf 23800925861) (lf 23800925861)) (node (lf 17480430476446) (lf 6556823522405422) (lf 17480430476446) (lf 17480430476446)) (node (lf 61198025) (lf 12253578421260) (lf 61198025) (lf 61198025)) (lf 221531))) (node (node (node (lf 18632199) (lf 26212335640) (lf 18632199) (lf 18632199)) (node (lf 8468586023) (lf 7895063669542936) (lf 8468586023) (lf 8468586023)) (node (lf 13040392777) (lf 28364553770) (lf 13040392777) (lf 13040392777)) (node (lf 64349909) (lf 16243071440956) (lf 64349909) (lf 64349909))) (node (node (lf 76309) (lf 17479217511478) (lf 76309) (lf 76309)) (node (lf 63796915) (lf 17070110579740) (lf 63796915) (lf 63796915)) (node (lf 56988313) (lf 14522669618212) (lf 56988313) (lf 56988313)) (node (lf 33342017) (lf 8316593774820412) (lf 33342017) (lf 33342017))) (node (node (lf 30107057304) (lf 66649116) (lf 30107057304) (lf 30107057304)) (node (lf 8809174868251802) (lf 17477328732200) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124611) (lf 5992768952880136) (lf 124611) (lf 124611)) (lf 205107)) (node (node (lf 61166217) (lf 28506630216) (lf 61166217) (lf 61166217)) (node (lf 5840189336935760900) (lf 8741140826210350) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65919723) (lf 6626088192068620) (lf 65919723) (lf 65919723)) (lf 204137)))) (node (node (node (node (lf 9735) (lf 215971) (lf 9735) (lf 9735)) (node (lf 8200149547) (lf 12802238986264) (lf 8200149547) (lf 8200149547)) (node (lf 5912387943877872648) (lf 17479207786550) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17074789935) (lf 8386818638116876) (lf 17074789935) (lf 17074789935))) (node (node (lf 13766483841668) (lf 33328787484) (lf 13766483841668) (lf 13766483841668)) (node (lf 23802500751) (lf 22565376028) (lf 23802500751) (lf 23802500751)) (node (lf 8600134121530564) (lf 29972568076) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973415) (lf 8316453114640420) (lf 66973415) (lf 66973415))) (node (node (lf 41758343) (lf 33337176128) (lf 41758343) (lf 41758343)) (node (lf 10915272581735462) (lf 6556271619103774) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 104091) (lf 15349720840234) (lf 104091) (lf 104091)) (lf 206101)) (node (node (lf 45437605) (lf 28498241576) (lf 45437605) (lf 45437605)) (node (lf 17062723127) (lf 7049679344792620) (lf 17062723127) (lf 17062723127)) (node (lf 64342693) (lf 7331286930716680) (lf 64342693) (lf 64342693)) (lf 209223))) (node (node (node (lf 83603) (lf 45123116) (lf 83603) (lf 83603)) (node (lf 14645746213) (lf 6556133374842904) (lf 14645746213) (lf 14645746213)) (node (lf 20748875) (lf 8739905486232634) (lf 20748875) (lf 20748875)) (node (lf 62773993) (lf 8316450161850382) (lf 62773993) (lf 62773993))) (node (node (lf 10346576397) (lf 17476666063902) (lf 10346576397) (lf 10346576397)) (node (lf 32123997839) (lf 17065815596060) (lf 32123997839) (lf 32123997839)) (node (lf 126675) (lf 15344344770574) (lf 126675) (lf 126675)) (node (lf 128755) (lf 8316453383075878) (lf 128755) (lf 128755))) (node (node (lf 79387) (lf 17484854656096) (lf 79387) (lf 79387)) (node (lf 86681) (lf 17063668121630) (lf 86681) (lf 86681)) (node (lf 115423) (lf 16385212210224) (lf 115423) (lf 115423)) (lf 218399)) (node (node (lf 8104935922943110) (lf 28499814446) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275686071) (lf 15416273442860) (lf 34275686071) (lf 34275686071)) (node (lf 64868007) (lf 8389841758244872) (lf 64868007) (lf 64868007)) (lf 211285))) (node (node (node (lf 51712645) (lf 58820192) (lf 51712645) (lf 51712645)) (node (lf 31855037069) (lf 8949357889481752) (lf 31855037069) (lf 31855037069)) (node (lf 6020685853350202382) (lf 17483234322496) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 124531) (lf 12254925841450) (lf 124531) (lf 124531))) (node (node (lf 23529856647) (lf 17065826906158) (lf 23529856647) (lf 23529856647)) (node (lf 20899323729960) (lf 26862452764) (lf 20899323729960) (lf 20899323729960)) (node (lf 25473561) (lf 28364587050) (lf 25473561) (lf 25473561)) (node (lf 130687) (lf 8175853869497386) (lf 130687) (lf 130687))) (node (node (lf 9998691925764108) (lf 44060700) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 5660817893911712794) (lf 12804388058152) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 6381115388755739682) (lf 5991119685426184) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204075)) (node (node (lf 23800925833) (lf 28502960186) (lf 23800925833) (lf 23800925833)) (node (lf 17070641) (lf 12805193364526) (lf 17070641) (lf 17070641)) (node (lf 65393353) (lf 16789063919628) (lf 65393353) (lf 65393353)) (lf 215393))) (node (node (node (lf 52236935) (lf 17068642594840) (lf 52236935) (lf 52236935)) (node (lf 14914708015) (lf 17062862821400) (lf 14914708015) (lf 14914708015)) (node (lf 59089615) (lf 15346490689544) (lf 59089615) (lf 59089615)) (node (lf 127733) (lf 8385310030842916) (lf 127733) (lf 127733))) (node (node (lf 9716662896174084) (lf 13768902611002) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 91797) (lf 17484844941340) (lf 91797) (lf 91797)) (node (lf 47643) (lf 15349719267364) (lf 47643) (lf 47643)) (node (lf 199939) (lf 8317006091683900) (lf 199939) (lf 199939))) (node (node (lf 18979) (lf 25005945886) (lf 18979) (lf 18979)) (node (lf 8202770973) (lf 17065010305064) (lf 8202770973) (lf 8202770973)) (node (lf 28627557) (lf 7329775102217224) (lf 28627557) (lf 28627557)) (lf 219447)) (node (node (lf 5370334616419582986) (lf 54041676) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036632260609156) (lf 7049680686969910) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62772939) (lf 6696731814679564) (lf 62772939) (lf 62772939)) (lf 200045)))) (node (node (node (node (lf 69253) (lf 213919) (lf 69253) (lf 69253)) (node (lf 6051088909) (lf 7892177451498520) (lf 6051088909) (lf 6051088909)) (node (lf 31327621829) (lf 8952248134058038) (lf 31327621829) (lf 31327621829)) (node (lf 62772943) (lf 8177086793555980) (lf 62772943) (lf 62772943))) (node (node (lf 11279883) (lf 13423424854046) (lf 11279883) (lf 11279883)) (node (lf 32124526247) (lf 17477328719900) (lf 32124526247) (lf 32124526247)) (node (lf 61017) (lf 14523468636172) (lf 61017) (lf 61017)) (node (lf 127609) (lf 8319476771639332) (lf 127609) (lf 127609))) (node (node (lf 19244814706696) (lf 15420057501768) (lf 19244814706696) (lf 19244814706696)) (node (lf 50163379) (lf 6556821374921758) (lf 50163379) (lf 50163379)) (node (lf 25475661) (lf 14527771484202) (lf 25475661) (lf 25475661)) (lf 218393)) (node (node (lf 7394316839) (lf 23398997036) (lf 7394316839) (lf 7394316839)) (node (lf 8471211567) (lf 7894104281216044) (lf 8471211567) (lf 8471211567)) (node (lf 29151847) (lf 6909211901459464) (lf 29151847) (lf 29151847)) (lf 216393))) (node (node (node (lf 3412485) (lf 51211318) (lf 3412485) (lf 3412485)) (node (lf 23801976485) (lf 7470927055968280) (lf 23801976485) (lf 23801976485)) (node (lf 10891856397) (lf 8953897938382906) (lf 10891856397) (lf 10891856397)) (node (lf 62771889) (lf 16789066016788) (lf 62771889) (lf 62771889))) (node (node (lf 37033092) (lf 13767023562796) (lf 37033092) (lf 37033092)) (node (lf 8386960926004366) (lf 13768341875740) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 114327) (lf 14522663851022) (lf 114327) (lf 114327)) (node (lf 66975467) (lf 8176265649489958) (lf 66975467) (lf 66975467))) (node (node (lf 15481371) (lf 22588444696) (lf 15481371) (lf 15481371)) (node (lf 33333792920) (lf 17063668127774) (lf 33333792920) (lf 33333792920)) (node (lf 115297) (lf 16247776401468) (lf 115297) (lf 115297)) (lf 202021)) (node (node (lf 14103629349) (lf 25012237366) (lf 14103629349) (lf 14103629349)) (node (lf 25683648159) (lf 7895478670761004) (lf 25683648159) (lf 25683648159)) (node (lf 16267907625) (lf 6694807669316620) (lf 16267907625) (lf 16267907625)) (lf 221525))) (node (node (node (lf 43330181) (lf 65111672) (lf 43330181) (lf 43330181)) (node (lf 8315629705185420) (lf 7260782894543896) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 7825252091006094) (lf 8953899817431112) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8813030826419378) (lf 16240655521834) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14179603649670) (lf 13425310200886) (lf 14179603649670) (lf 14179603649670)) (node (lf 23802239144) (lf 30089969692) (lf 23802239144) (lf 23802239144)) (node (lf 59093717) (lf 29979918396) (lf 59093717) (lf 59093717)) (node (lf 6885977045520137278) (lf 6909079831214128) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10069198377856014) (lf 48788508) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25684698795) (lf 7894103744345128) (lf 25684698795) (lf 25684698795)) (node (lf 117443) (lf 7328538151626760) (lf 117443) (lf 117443)) (lf 210223)) (node (node (lf 31317118601) (lf 52465728) (lf 31317118601) (lf 31317118601)) (node (lf 101059) (lf 23373840430) (lf 101059) (lf 101059)) (node (lf 8741766846058664) (lf 6696319497816076) (lf 8741766846058664) (lf 8741766846058664)) (lf 221537))) (node (node (node (lf 70153) (lf 24470383644) (lf 70153) (lf 70153)) (node (lf 14910510631) (lf 7895888303269912) (lf 14910510631) (lf 14910510631)) (node (lf 43603) (lf 15348101308424) (lf 43603) (lf 43603)) (node (lf 125653) (lf 8174478674646052) (lf 125653) (lf 125653))) (node (node (lf 14588969297028) (lf 15419384053818) (lf 14588969297028) (lf 14588969297028)) (node (lf 64317077) (lf 7892865451577374) (lf 64317077) (lf 64317077)) (node (lf 6237280849675981850) (lf 16247770109988) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 207763) (lf 8388199470112828) (lf 207763) (lf 207763))) (node (node (lf 84643) (lf 27690310686) (lf 84643) (lf 84643)) (node (lf 21723960596508) (lf 8953895522463784) (lf 21723960596508) (lf 21723960596508)) (node (lf 28625445) (lf 6626362533106696) (lf 28625445) (lf 28625445)) (lf 198973)) (node (node (lf 5372024291182003210) (lf 66649164) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54366919) (lf 8949636793922614) (lf 54366919) (lf 54366919)) (node (lf 8812479994762410) (lf 8385581687526412) (lf 8812479994762410) (lf 8812479994762410)) (lf 197999)))) (node (node (node (node (lf 99973) (lf 201089) (lf 99973) (lf 99973)) (node (lf 14641550861) (lf 7048439709847576) (lf 14641550861) (lf 14641550861)) (node (lf 29180138121) (lf 14593515618362) (lf 29180138121) (lf 29180138121)) (node (lf 62770863) (lf 6625951021549582) (lf 62770863) (lf 62770863))) (node (node (lf 53287563) (lf 13770109259806) (lf 53287563) (lf 53287563)) (node (lf 25681548967) (lf 17065547159580) (lf 25681548967) (lf 25681548967)) (node (lf 60951) (lf 15349712975884) (lf 60951) (lf 60951)) (node (lf 65399529) (lf 6626366559638566) (lf 65399529) (lf 65399529))) (node (node (lf 21649239689) (lf 30115938380) (lf 21649239689) (lf 21649239689)) (node (lf 64843431) (lf 8949358694788126) (lf 64843431) (lf 64843431)) (node (lf 24418845) (lf 16383600024618) (lf 24418845) (lf 24418845)) (lf 215325)) (node (node (lf 5299825683971458054) (lf 26888671276) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196783) (lf 23105404972) (lf 17062196783) (lf 17062196783)) (node (lf 29150791) (lf 7331836686534664) (lf 29150791) (lf 29150791)) (lf 215373))) (node (node (node (lf 9705989) (lf 34368) (lf 9705989) (lf 9705989)) (node (lf 31855040165) (lf 11977609993240) (lf 31855040165) (lf 31855040165)) (node (lf 5984022775292528652) (lf 15420031537216) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62235313) (lf 8175850916707348) (lf 62235313) (lf 62235313))) (node (node (lf 45161092) (lf 15416291016748) (lf 45161092) (lf 45161092)) (node (lf 6589012521) (lf 17479207775260) (lf 6589012521) (lf 6589012521)) (node (lf 8670640303869078) (lf 15349713500174) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64346813) (lf 7330466860392490) (lf 64346813) (lf 64346813))) (node (node (lf 49100427) (lf 39878680) (lf 49100427) (lf 49100427)) (node (lf 8202774059) (lf 8953894180286494) (lf 8202774059) (lf 8202774059)) (node (lf 15491736383648) (lf 16247776925758) (lf 15491736383648) (lf 15491736383648)) (lf 197927)) (node (node (lf 6587435529) (lf 27696602166) (lf 6587435529) (lf 6587435529)) (node (lf 13150432353438) (lf 8951422158153772) (lf 13150432353438) (lf 13150432353438)) (node (lf 6489412817325690920) (lf 6906326220285964) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 221527))) (node (node (node (lf 3936775) (lf 11841667356696) (lf 3936775) (lf 3936775)) (node (lf 89647) (lf 13764315349016) (lf 89647) (lf 89647)) (node (lf 107089) (lf 17488066179148) (lf 107089) (lf 107089)) (node (lf 25579378755668) (lf 13081975487548) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 75283) (lf 15417633194038) (lf 75283) (lf 75283)) (node (lf 10774259140674578) (lf 28476217372) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 59093705) (lf 31733923948) (lf 59093705) (lf 59093705)) (node (lf 17556546632894) (lf 8386823469955120) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 7824008820896910) (lf 54041628) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8809175004832938) (lf 14178781265960) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 118467) (lf 6625950216243208) (lf 118467) (lf 118467)) (lf 203057)) (node (node (lf 61166245) (lf 58769472) (lf 61166245) (lf 61166245)) (node (lf 11428729413) (lf 17478134038574) (lf 11428729413) (lf 11428729413)) (node (lf 29152843) (lf 8385169370662924) (lf 29152843) (lf 29152843)) (lf 207203))) (node (node (node (lf 9293627408781830) (lf 51150876) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 8468057615) (lf 8952244107526168) (lf 8468057615) (lf 8468057615)) (node (lf 108179) (lf 14311926571016) (lf 108179) (lf 108179)) (node (lf 33353319) (lf 7330466055086116) (lf 33353319) (lf 33353319))) (node (node (lf 6565383) (lf 17480968371258) (lf 6565383) (lf 6565383)) (node (lf 84629) (lf 6556134180149278) (lf 84629) (lf 84629)) (node (lf 128733) (lf 15348109172774) (lf 128733) (lf 128733)) (lf 198921)) (node (node (lf 84517) (lf 34132786206) (lf 84517) (lf 84517)) (node (lf 96941) (lf 7893279647489068) (lf 96941) (lf 96941)) (node (lf 62247653) (lf 8315212405953544) (lf 62247653) (lf 62247653)) (lf 213313)) (node (node (lf 31590276779) (lf 34145369166) (lf 31590276779) (lf 31590276779)) (node (lf 102985) (lf 14592978747446) (lf 102985) (lf 102985)) (node (lf 12814616116631596) (lf 8174887770284044) (lf 12814616116631596) (lf 12814616116631596)) (lf 209263))))) (node (node (node (node (node (lf 9733) (lf 203659) (lf 9733) (lf 9733)) (node (lf 8245948290253962) (lf 34150087776) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14114132489) (lf 8950598866604086) (lf 14114132489) (lf 14114132489)) (node (lf 121517) (lf 7331287467587596) (lf 121517) (lf 121517))) (node (node (lf 13764332424324) (lf 28505319452) (lf 13764332424324) (lf 13764332424324)) (node (lf 5444222897855681550) (lf 17063668104220) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6128138514200037396) (lf 15343538936844) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400503) (lf 6909078220601380) (lf 65400503) (lf 65400503))) (node (node (lf 41759383) (lf 30107549760) (lf 41759383) (lf 41759383)) (node (lf 93751) (lf 8737565265909790) (lf 93751) (lf 93751)) (node (lf 128723) (lf 15348110221354) (lf 128723) (lf 128723)) (lf 206095)) (node (node (lf 5263725831013024772) (lf 26887622696) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723131) (lf 7893829403307052) (lf 17062723131) (lf 17062723131)) (node (lf 62245573) (lf 7330599735944200) (lf 62245573) (lf 62245573)) (lf 202053))) (node (node (node (lf 75403) (lf 51199006) (lf 75403) (lf 75403)) (node (lf 14645748269) (lf 8948395816800280) (lf 14645748269) (lf 14645748269)) (node (lf 8177644761352328) (lf 14181197191226) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34288291503) (lf 6909075267811342) (lf 34288291503) (lf 34288291503))) (node (node (lf 72205) (lf 17063668106782) (lf 72205) (lf 72205)) (node (lf 32123999887) (lf 13767268129820) (lf 32123999887) (lf 32123999887)) (node (lf 126681) (lf 16247763818508) (lf 126681) (lf 126681)) (node (lf 33355371) (lf 6909078489036838) (lf 33355371) (lf 33355371))) (node (node (lf 29167530633) (lf 17483252431956) (lf 29167530633) (lf 29167530633)) (node (lf 48059033) (lf 21226356766) (lf 48059033) (lf 48059033)) (node (lf 48719) (lf 15349990849584) (lf 48719) (lf 48719)) (lf 213279)) (node (node (lf 8104935923207842) (lf 33331146796) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062190623) (lf 7895066353897516) (lf 17062190623) (lf 17062190623)) (node (lf 61198023) (lf 8388192490790920) (lf 61198023) (lf 61198023)) (lf 215375))) (node (node (node (lf 37032581) (lf 55658068) (lf 37032581) (lf 37032581)) (node (lf 31856089765) (lf 12527365811224) (lf 31856089765) (lf 31856089765)) (node (lf 14919441935) (lf 15420836846656) (lf 14919441935) (lf 14919441935)) (node (lf 32005791920) (lf 12116950016038) (lf 32005791920) (lf 32005791920))) (node (node (lf 9505144613639174) (lf 26218102830) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 10700453750265896) (lf 15418152481820) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 23374361) (lf 14522665423892) (lf 23374361) (lf 23374361)) (node (lf 33616410812) (lf 8175716430542890) (lf 33616410812) (lf 33616410812))) (node (node (lf 9998691925767188) (lf 33325903896) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8471209515) (lf 12529513294888) (lf 8471209515) (lf 8471209515)) (node (lf 54887) (lf 7327988395808776) (lf 54887) (lf 54887)) (lf 197931)) (node (node (lf 44388005) (lf 48791610) (lf 44388005) (lf 44388005)) (node (lf 8740698673) (lf 12530315455534) (lf 8740698673) (lf 8740698673)) (node (lf 61197993) (lf 12940773193740) (lf 61197993) (lf 61197993)) (lf 207763))) (node (node (node (lf 37556871) (lf 15415080173592) (lf 37556871) (lf 37556871)) (node (lf 6589009423) (lf 8739488605966360) (lf 6589009423) (lf 6589009423)) (node (lf 23102650358856) (lf 15343269451784) (lf 23102650358856) (lf 23102650358856)) (node (lf 125683) (lf 16380510395452) (lf 125683) (lf 125683))) (node (node (lf 11416121877) (lf 17480967322678) (lf 11416121877) (lf 11416121877)) (node (lf 8527424342803602) (lf 15421642156060) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 65385113) (lf 15347303339044) (lf 65385113) (lf 65385113)) (node (lf 31769153) (lf 8386962519522364) (lf 31769153) (lf 31769153))) (node (node (lf 58802846) (lf 22590017566) (lf 58802846) (lf 58802846)) (node (lf 96829) (lf 7895065817026600) (lf 96829) (lf 96829)) (node (lf 100003) (lf 6626087655197704) (lf 100003) (lf 100003)) (lf 210231)) (node (node (lf 8174891678910600) (lf 30117249096) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 15696547384002) (lf 8952247060316206) (lf 15696547384002) (lf 15696547384002)) (node (lf 62248651) (lf 7329775639088140) (lf 62248651) (lf 62248651)) (lf 207209)))) (node (node (node (node (lf 9739) (lf 221561) (lf 9739) (lf 9739)) (node (lf 6588487181) (lf 14588952197144) (lf 6588487181) (lf 6588487181)) (node (lf 31325523653) (lf 8739904949361718) (lf 31325523653) (lf 31325523653)) (node (lf 12886153764588590) (lf 8597924872222732) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 71179) (lf 33337176092) (lf 71179) (lf 71179)) (node (lf 32124526251) (lf 22568521756) (lf 32124526251) (lf 32124526251)) (node (lf 8600134121530516) (lf 15346491738124) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973367) (lf 8386821859342372) (lf 66973367) (lf 66973367))) (node (node (lf 48053911) (lf 34142485568) (lf 48053911) (lf 48053911)) (node (lf 10915272581735446) (lf 11978412153886) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 128667) (lf 14525355555882) (lf 128667) (lf 128667)) (lf 211225)) (node (node (lf 45435525) (lf 30108860456) (lf 45435525) (lf 45435525)) (node (lf 8740691487) (lf 12804928074796) (lf 8740691487) (lf 8740691487)) (node (lf 60132005) (lf 8175711867140104) (lf 60132005) (lf 60132005)) (lf 211273))) (node (node (node (lf 99987) (lf 51206188) (lf 99987) (lf 99987)) (node (lf 14641547789) (lf 11840167893016) (lf 14641547789) (lf 14641547789)) (node (lf 61710027) (lf 8740317803096122) (lf 61710027) (lf 61710027)) (node (lf 62773969) (lf 8386818906552334) (lf 62773969) (lf 62773969))) (node (node (lf 9432439138292740) (lf 17480961031198) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 32128196239) (lf 17478134029340) (lf 32128196239) (lf 32128196239)) (node (lf 108183) (lf 29972569102) (lf 108183) (lf 108183)) (node (lf 128747) (lf 8386822127777830) (lf 128747) (lf 128747))) (node (node (lf 8141339) (lf 17484863044704) (lf 8141339) (lf 8141339)) (node (lf 127657) (lf 17475986554910) (lf 127657) (lf 127657)) (node (lf 114383) (lf 15349993995324) (lf 114383) (lf 114383)) (lf 220447)) (node (node (lf 86569) (lf 30110433326) (lf 86569) (lf 86569)) (node (lf 25684696735) (lf 17065547175980) (lf 25684696735) (lf 25684696735)) (node (lf 60657319) (lf 5780013988191244) (lf 60657319) (lf 60657319)) (lf 212309))) (node (node (node (lf 39131781) (lf 65073187) (lf 39131781) (lf 39131781)) (node (lf 31859235469) (lf 12802240574488) (lf 31859235469) (lf 31859235469)) (node (lf 32132931215) (lf 17072526508096) (lf 32132931215) (lf 32132931215)) (node (lf 30729779) (lf 12942120613930) (lf 30729779) (lf 30729779))) (node (node (lf 27829026447) (lf 17068648362030) (lf 27829026447) (lf 27829026447)) (node (lf 46489261) (lf 19955740) (lf 46489261) (lf 46489261)) (node (lf 31765065) (lf 29975199786) (lf 31765065) (lf 31765065)) (node (lf 33355375) (lf 8316591358901290) (lf 33355375) (lf 33355375))) (node (node (lf 81439) (lf 45111324) (lf 81439) (lf 81439)) (node (lf 25685227179) (lf 7049678807921704) (lf 25685227179) (lf 25685227179)) (node (lf 118501) (lf 6624438387743752) (lf 118501) (lf 118501)) (lf 207147)) (node (node (lf 31319216807) (lf 30113579066) (lf 31319216807) (lf 31319216807)) (node (lf 21998972991536) (lf 7894104549651502) (lf 21998972991536) (lf 21998972991536)) (node (lf 65393321) (lf 5992632050796556) (lf 65393321) (lf 65393321)) (lf 217441))) (node (node (node (lf 43851399) (lf 17476664491032) (lf 43851399) (lf 43851399)) (node (lf 14911036943) (lf 17475181254680) (lf 14911036943) (lf 14911036943)) (node (lf 59089609) (lf 15346759126024) (lf 59089609) (lf 59089609)) (node (lf 65399509) (lf 6204153822991396) (lf 65399509) (lf 65399509))) (node (node (lf 55913107) (lf 25007265850) (lf 55913107) (lf 55913107)) (node (lf 125619) (lf 17488066179100) (lf 125619) (lf 125619)) (node (lf 63059) (lf 15349987703844) (lf 63059) (lf 63059)) (node (lf 201607) (lf 8387374836385852) (lf 201607) (lf 201607))) (node (node (lf 20003) (lf 41451550) (lf 20003) (lf 20003)) (node (lf 8740166173) (lf 7895890450753576) (lf 8740166173) (lf 8740166173)) (node (lf 30724709) (lf 8314937528044552) (lf 30724709) (lf 30724709)) (lf 210235)) (node (node (lf 5372024291182269986) (lf 55617612) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 15696546595972) (lf 12806270252086) (lf 15696546595972) (lf 15696546595972)) (node (lf 62772907) (lf 7330050516997132) (lf 62772907) (lf 62772907)) (lf 203117)))) (node (node (node (node (lf 71301) (lf 210303) (lf 71301) (lf 71301)) (node (lf 14641550885) (lf 8736602387921944) (lf 14641550885) (lf 14641550885)) (node (lf 31329718981) (lf 13768878751802) (lf 31329718981) (lf 31329718981)) (node (lf 62772911) (lf 8388193027661836) (lf 62772911) (lf 62772911))) (node (node (lf 37558923) (lf 11979107884062) (lf 37558923) (lf 37558923)) (node (lf 25682075279) (lf 12530044393500) (lf 25682075279) (lf 25682075279)) (node (lf 45591) (lf 15348102357004) (lf 45591) (lf 45591)) (node (lf 31779433) (lf 8389845516341284) (lf 31779433) (lf 31779433))) (node (node (lf 19253271211028) (lf 27700010060) (lf 19253271211028) (lf 19253271211028)) (node (lf 48064167) (lf 12528167971870) (lf 48064167) (lf 48064167)) (node (lf 25475613) (lf 15971283161130) (lf 25475613) (lf 25475613)) (lf 220441)) (node (node (lf 5298136284355380230) (lf 24472742956) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471211551) (lf 8738529217639468) (lf 8471211551) (lf 8471211551)) (node (lf 31248999) (lf 7331424369671176) (lf 31248999) (lf 31248999)) (lf 221513))) (node (node (node (lf 9703941) (lf 51213370) (lf 9703941) (lf 9703941)) (node (lf 23801976461) (lf 7893139524179992) (lf 23801976461) (lf 23801976461)) (node (lf 14651005453) (lf 26863505472) (lf 14651005453) (lf 14651005453)) (node (lf 62759601) (lf 6626776460582932) (lf 62759601) (lf 62759601))) (node (node (lf 23122482308) (lf 13770112929836) (lf 23122482308) (lf 23122482308)) (node (lf 8386960926002318) (lf 24447577116) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 126663) (lf 12113708605454) (lf 126663) (lf 126663)) (node (lf 66975419) (lf 8319477040074790) (lf 66975419) (lf 66975419))) (node (node (lf 15482395) (lf 23125317656) (lf 15482395) (lf 15482395)) (node (lf 95803) (lf 8739901728136222) (lf 95803) (lf 95803)) (node (lf 12391577405141072) (lf 16385215355964) (lf 12391577405141072) (lf 12391577405141072)) (lf 204069)) (node (node (lf 6587436553) (lf 47743030) (lf 6587436553) (lf 6587436553)) (node (lf 34275684015) (lf 8739903607184428) (lf 34275684015) (lf 34275684015)) (node (lf 12674634408839240) (lf 11015017211916) (lf 12674634408839240) (lf 12674634408839240)) (lf 210263))) (node (node (node (lf 51718789) (lf 66668158) (lf 51718789) (lf 51718789)) (node (lf 8316454742348940) (lf 7894101596861464) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8389164252632206) (lf 17482429013068) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 125557) (lf 16790411339818) (lf 125557) (lf 125557))) (node (node (lf 14179607584394) (lf 24470388790) (lf 14179607584394) (lf 14179607584394)) (node (lf 91699) (lf 33317486620) (lf 91699) (lf 91699)) (node (lf 56994505) (lf 29980442686) (lf 56994505) (lf 56994505)) (node (lf 17557085609182) (lf 7331292299425840) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 25677872783) (lf 32796) (lf 25677872783) (lf 25677872783)) (node (lf 25684694683) (lf 8949634914874408) (lf 25684694683) (lf 25684694683)) (node (lf 117411) (lf 11703821554696) (lf 117411) (lf 117411)) (lf 216367)) (node (node (lf 46486181) (lf 38976) (lf 46486181) (lf 46486181)) (node (lf 102083) (lf 14591905005614) (lf 102083) (lf 102083)) (node (lf 120427) (lf 7329638200133644) (lf 120427) (lf 120427)) (lf 197987))) (node (node (node (lf 9808654857) (lf 26220194844) (lf 9808654857) (lf 9808654857)) (node (lf 8468059663) (lf 8740313239693336) (lf 8468059663) (lf 8468059663)) (node (lf 109267) (lf 14525078206472) (lf 109267) (lf 109267)) (node (lf 126583) (lf 8315216164049956) (lf 126583) (lf 126583))) (node (node (lf 77335) (lf 17067437518906) (lf 77335) (lf 77335)) (node (lf 96933) (lf 8948396622106654) (lf 96933) (lf 96933)) (node (lf 114397) (lf 16385209064484) (lf 114397) (lf 114397)) (node (lf 208131) (lf 8319479992864828) (lf 208131) (lf 208131))) (node (node (lf 85667) (lf 28495620126) (lf 85667) (lf 85667)) (node (lf 49641133) (lf 6415536008748076) (lf 49641133) (lf 49641133)) (node (lf 30722629) (lf 6696731277808648) (lf 30722629) (lf 30722629)) (lf 203069)) (node (node (lf 25144679083) (lf 28508203086) (lf 25144679083) (lf 25144679083)) (node (lf 60658375) (lf 13768341880886) (lf 60658375) (lf 60658375)) (node (lf 121453) (lf 6274931663331340) (lf 121453) (lf 121453)) (lf 201071)))) (node (node (node (node (lf 71303) (lf 51195928) (lf 71303) (lf 71303)) (node (lf 8200149541) (lf 11565293129752) (lf 8200149541) (lf 8200149541)) (node (lf 31327621769) (lf 15418152484922) (lf 31327621769) (lf 31327621769)) (node (lf 66969295) (lf 6626088460504078) (lf 66969295) (lf 66969295))) (node (node (lf 44899979) (lf 26213914654) (lf 44899979) (lf 44899979)) (node (lf 23533014671) (lf 17477865592860) (lf 23533014671) (lf 23533014671)) (node (lf 6165082517612825622) (lf 14525347691532) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65399513) (lf 8174478943081510) (lf 65399513) (lf 65399513))) (node (node (lf 42283671) (lf 33328787532) (lf 42283671) (lf 42283671)) (node (lf 8668436843023510) (lf 12803045880862) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59095765) (lf 16385210637354) (lf 59095765) (lf 59095765)) (lf 217373)) (node (node (lf 5299825684776764422) (lf 45127724) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196767) (lf 14591636570156) (lf 17062196767) (lf 17062196767)) (node (lf 29150759) (lf 8176261622958088) (lf 29150759) (lf 29150759)) (lf 216397))) (node (node (node (lf 18094597) (lf 99904) (lf 18094597) (lf 18094597)) (node (lf 31859235499) (lf 7893276963134488) (lf 31859235499) (lf 31859235499)) (node (lf 5984585725245949964) (lf 27669338176) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 61186737) (lf 11704364717092) (lf 61186737) (lf 61186737))) (node (node (lf 73231) (lf 15419380383788) (lf 73231) (lf 73231)) (node (lf 8737021485) (lf 24981304348) (lf 8737021485) (lf 8737021485)) (node (lf 111193) (lf 15349981936654) (lf 111193) (lf 111193)) (node (lf 62241469) (lf 8174891796815914) (lf 62241469) (lf 62241469))) (node (node (lf 12803069781130) (lf 26883428376) (lf 12803069781130) (lf 12803069781130)) (node (lf 8202774043) (lf 11979754331176) (lf 8202774043) (lf 8202774043)) (node (lf 15491736379552) (lf 16385215880254) (lf 15491736379552) (lf 15491736379552)) (lf 200999)) (node (node (lf 14105727525) (lf 28501911606) (lf 14105727525) (lf 14105727525)) (node (lf 17480431529134) (lf 8741140557774892) (lf 17480431529134) (lf 17480431529134)) (node (lf 12674634408824872) (lf 11291505739788) (lf 12674634408824872) (lf 12674634408824872)) (lf 210267))) (node (node (node (lf 10228231) (lf 13423423281176) (lf 10228231) (lf 10228231)) (node (lf 6589011495) (lf 20421050392) (lf 6589011495) (lf 6589011495)) (node (lf 10892384841) (lf 8953900622737486) (lf 10892384841) (lf 10892384841)) (node (lf 25579782195284) (lf 13494292351036) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 6040083) (lf 15419383005238) (lf 6040083) (lf 6040083)) (node (lf 10774259677545490) (lf 30089975836) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 65389273) (lf 32002359406) (lf 65389273) (lf 65389273)) (node (lf 8989227831901374) (lf 8597929704060976) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 7824008685366414) (lf 55617564) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8809175004832922) (lf 14591099699240) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 124651) (lf 6907425195051016) (lf 124651) (lf 124651)) (lf 197939)) (node (node (lf 31317117577) (lf 65073216) (lf 31317117577) (lf 31317117577)) (node (lf 11428727301) (lf 15416541878318) (lf 11428727301) (lf 11428727301)) (node (lf 29152811) (lf 8596275604768780) (lf 29152811) (lf 29152811)) (lf 209251))) (node (node (node (lf 9293627408781828) (lf 26894700572) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 14914706983) (lf 8953893374980120) (lf 14914706983) (lf 14914706983)) (node (lf 109141) (lf 14527762571272) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 8174890991509540) (lf 33353271) (lf 33353271))) (node (node (lf 14430743) (lf 26894700608) (lf 14430743) (lf 14430743)) (node (lf 125605) (lf 11840973199390) (lf 125605) (lf 125605)) (node (lf 113307) (lf 15349719791654) (lf 113307) (lf 113307)) (lf 206089)) (node (node (lf 6050564613) (lf 23129511976) (lf 6050564613) (lf 6050564613)) (node (lf 97855) (lf 8737704583912492) (lf 97855) (lf 97855)) (node (lf 64344805) (lf 8385581150655496) (lf 64344805) (lf 64344805)) (lf 215361)) (node (node (lf 6556273527833738) (lf 30120394836) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 10890808901) (lf 15417615614006) (lf 10890808901) (lf 10890808901)) (node (lf 25028545517612) (lf 8315625259687948) (lf 25028545517612) (lf 25028545517612)) (lf 218023))))) (node (node (node (node (node (lf 34309) (lf 213369) (lf 34309) (lf 34309)) (node (lf 88621) (lf 34156379256) (lf 88621) (lf 88621)) (node (lf 5912387943877872708) (lf 15417615620150) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 122479) (lf 8175712404011020) (lf 122479) (lf 122479))) (node (node (lf 13766479907972) (lf 30107549724) (lf 13766479907972) (lf 13766479907972)) (node (lf 23802500775) (lf 11979749609500) (lf 23802500775) (lf 23802500775)) (node (lf 6128983214411523092) (lf 15344344246284) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973427) (lf 7331290688813092) (lf 66973427) (lf 66973427))) (node (node (lf 48050839) (lf 30115938368) (lf 48050839) (lf 48050839)) (node (lf 8470160935) (lf 8948671500015646) (lf 8470160935) (lf 8470160935)) (node (lf 108187) (lf 14523744937002) (lf 108187) (lf 108187)) (lf 198933)) (node (node (lf 10280713976038404) (lf 44079144) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740695599) (lf 8738254339730476) (lf 8740695599) (lf 8740695599)) (node (lf 62245541) (lf 6697968228399112) (lf 62245541) (lf 62245541)) (lf 204101))) (node (node (node (lf 83595) (lf 44123688) (lf 83595) (lf 83595)) (node (lf 14642600461) (lf 6133920906631192) (lf 14642600461) (lf 14642600461)) (node (lf 8177645701663880) (lf 17067426224186) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288279215) (lf 7331287736023054) (lf 34288279215) (lf 34288279215))) (node (node (lf 10342373899) (lf 17064349200414) (lf 10342373899) (lf 10342373899)) (node (lf 25681546895) (lf 23373831196) (lf 25681546895) (lf 25681546895)) (node (lf 111255) (lf 16385202773004) (lf 111255) (lf 111255)) (node (lf 33355323) (lf 7331290957248550) (lf 33355323) (lf 33355323))) (node (node (lf 56967833) (lf 17072537792608) (lf 56967833) (lf 56967833)) (node (lf 65367721) (lf 14589757521950) (lf 65367721) (lf 65367721)) (node (lf 65119) (lf 15972895346736) (lf 65119) (lf 65119)) (lf 215327)) (node (node (lf 8104385361822854) (lf 34136456236) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25684700847) (lf 8739491290320940) (lf 25684700847) (lf 25684700847)) (node (lf 61197991) (lf 8599298724896776) (lf 61197991) (lf 61197991)) (lf 216399))) (node (node (node (lf 39129733) (lf 55674452) (lf 39129733) (lf 39129733)) (node (lf 31856089741) (lf 7893826718952472) (lf 31856089741) (lf 31856089741)) (node (lf 6020685853485732934) (lf 15421642156096) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32004743344) (lf 12941583743014) (lf 32004743344) (lf 32004743344))) (node (node (lf 9505146761122822) (lf 15416559452206) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 20897309677608) (lf 17067426214940) (lf 20897309677608) (lf 20897309677608)) (node (lf 25473609) (lf 29973626916) (lf 25473609) (lf 25473609)) (node (lf 17212680288444) (lf 8316453919946794) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 9998691925767180) (lf 34131213336) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 5660817894048293914) (lf 7260510164118568) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 58983) (lf 5780013451320328) (lf 58983) (lf 58983)) (lf 199979)) (node (node (lf 31317118629) (lf 26892341306) (lf 31317118629) (lf 31317118629)) (node (lf 17071677) (lf 7893829671742510) (lf 17071677) (lf 17071677)) (node (lf 61197001) (lf 13490529011724) (lf 61197001) (lf 61197001)) (lf 211297))) (node (node (node (lf 39654023) (lf 15419375140888) (lf 39654023) (lf 39654023)) (node (lf 14911036967) (lf 8950594840072216) (lf 14911036967) (lf 14911036967)) (node (lf 23102650357832) (lf 15343537888264) (lf 23102650357832) (lf 23102650357832)) (node (lf 65399525) (lf 16792827258940) (lf 65399525) (lf 65399525))) (node (node (lf 9712814068605956) (lf 25007259706) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 96947) (lf 17070915889180) (lf 96947) (lf 96947)) (node (lf 47691) (lf 15348108648484) (lf 47691) (lf 47691)) (node (lf 51571114048) (lf 8598068753628220) (lf 51571114048) (lf 51571114048))) (node (node (lf 30107057304) (lf 23126890526) (lf 30107057304) (lf 30107057304)) (node (lf 8740173357) (lf 8950596987555880) (lf 8740173357) (lf 8740173357)) (node (lf 8530729332999330) (lf 6696456399899656) (lf 8530729332999330) (lf 8530729332999330)) (lf 213303)) (node (node (lf 87595) (lf 33338486856) (lf 87595) (lf 87595)) (node (lf 14595424355460) (lf 8953896327770158) (lf 14595424355460) (lf 14595424355460)) (node (lf 62248619) (lf 6204150601765900) (lf 62248619) (lf 62248619)) (lf 209257)))) (node (node (node (node (lf 34323) (lf 199555) (lf 34323) (lf 34323)) (node (lf 14642600491) (lf 6062590089247768) (lf 14642600491) (lf 14642600491)) (node (lf 31327621831) (lf 8951011183467574) (lf 31327621831) (lf 31327621831)) (node (lf 12885122300288046) (lf 7331424906542092) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 3938827) (lf 34142485532) (lf 3938827) (lf 3938827)) (node (lf 25682075303) (lf 15415736553500) (lf 25682075303) (lf 25682075303)) (node (lf 8600133718083732) (lf 14522663326732) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64868023) (lf 8597928093448228) (lf 64868023) (lf 64868023))) (node (node (lf 78361) (lf 26894702664) (lf 78361) (lf 78361)) (node (lf 10915271640894486) (lf 7893277768440862) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 8811378329097370) (lf 15349989276714) (lf 8811378329097370) (lf 8811378329097370)) (lf 213273)) (node (node (lf 8033879178167428) (lf 33330098216) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062723119) (lf 7260785578898476) (lf 17062723119) (lf 17062723119)) (node (lf 8601235784829092) (lf 8316449356544008) (lf 8601235784829092) (lf 8601235784829092)) (lf 213321))) (node (node (node (lf 6836920372497540) (lf 45696558) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14645746189) (lf 7048714587756568) (lf 14645746189) (lf 14645746189)) (node (lf 16108059722890) (lf 8741142436823098) (lf 16108059722890) (lf 16108059722890)) (node (lf 62773937) (lf 11703824700436) (lf 62773937) (lf 62773937))) (node (node (lf 4830535840238408708) (lf 15415754145832) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8386960926004390) (lf 12806265531420) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 114375) (lf 15346492262414) (lf 114375) (lf 114375)) (node (lf 128699) (lf 8175853332626470) (lf 128699) (lf 128699))) (node (node (lf 7616019) (lf 17488084270200) (lf 7616019) (lf 7616019)) (node (lf 127641) (lf 8739489411272734) (lf 127641) (lf 127641)) (node (lf 130783) (lf 15972898492476) (lf 130783) (lf 130783)) (lf 198949)) (node (node (lf 6587436581) (lf 33331671086) (lf 6587436581) (lf 6587436581)) (node (lf 34275686063) (lf 17477865609260) (lf 34275686063) (lf 34275686063)) (node (lf 8671741968485542) (lf 5991120222297100) (lf 8671741968485542) (lf 8671741968485542)) (lf 214357))) (node (node (node (lf 43326085) (lf 65095288) (lf 43326085) (lf 43326085)) (node (lf 6626779844921484) (lf 7049676660438040) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 32132404879) (lf 17481623705672) (lf 32132404879) (lf 32132404879)) (node (lf 64349875) (lf 13491876431914) (lf 64349875) (lf 64349875))) (node (node (lf 11978432910470) (lf 17478143769646) (lf 11978432910470) (lf 11978432910470)) (node (lf 46489257) (lf 27669331996) (lf 46489257) (lf 46489257)) (node (lf 23368217) (lf 29976772656) (lf 23368217) (lf 23368217)) (node (lf 33353327) (lf 8319477576945706) (lf 33353327) (lf 33353327))) (node (node (lf 10069198377858070) (lf 45636636) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25416263339) (lf 12804391203880) (lf 25416263339) (lf 25416263339)) (node (lf 120549) (lf 7328125834763272) (lf 120549) (lf 120549)) (lf 208171)) (node (node (lf 44387977) (lf 33334816826) (lf 44387977) (lf 44387977)) (node (lf 35395) (lf 8738529486074926) (lf 35395) (lf 35395)) (node (lf 61182633) (lf 6203738284902412) (lf 61182633) (lf 61182633)) (lf 218465))) (node (node (node (lf 43855495) (lf 17480959458328) (lf 43855495) (lf 43855495)) (node (lf 8468059687) (lf 7895475986406424) (lf 8468059687) (lf 8468059687)) (node (lf 30119664840) (lf 14522662278152) (lf 30119664840) (lf 30119664840)) (node (lf 64342741) (lf 6626366291203108) (lf 64342741) (lf 64342741))) (node (node (lf 55915157) (lf 14594750326842) (lf 55915157) (lf 55915157)) (node (lf 47008405) (lf 6555859302240286) (lf 47008405) (lf 47008405)) (node (lf 63051) (lf 15972892200996) (lf 63051) (lf 63051)) (node (lf 203659) (lf 8177093236006972) (lf 203659) (lf 203659))) (node (node (lf 22051) (lf 26885001246) (lf 22051) (lf 22051)) (node (lf 11122667829090332) (lf 8741140020903976) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 27576869) (lf 8385306272746504) (lf 27576869) (lf 27576869)) (lf 219451)) (node (node (lf 5372023466279846922) (lf 58769484) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20746823) (lf 7894105623393334) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 8174475453420556) (lf 65918635) (lf 65918635)) (lf 207213)))) (node (node (node (node (lf 75397) (lf 211867) (lf 75397) (lf 75397)) (node (lf 8199099917) (lf 8947708622027800) (lf 8199099917) (lf 8199099917)) (node (lf 31325522569) (lf 24984453178) (lf 31325522569) (lf 31325522569)) (node (lf 66969319) (lf 8319473550413836) (lf 66969319) (lf 66969319))) (node (node (lf 40704651) (lf 13425303909406) (lf 40704651) (lf 40704651)) (node (lf 32128197295) (lf 14591636559900) (lf 32128197295) (lf 32128197295)) (node (lf 42519) (lf 12938073896972) (lf 42519) (lf 42519)) (node (lf 13237654830239832) (lf 8390120394250276) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 19253271211016) (lf 28496930892) (lf 19253271211016) (lf 19253271211016)) (node (lf 50163367) (lf 7893827524258846) (lf 50163367) (lf 50163367)) (node (lf 24422989) (lf 16246161070122) (lf 24422989) (lf 24422989)) (lf 211229)) (node (node (lf 5299825684777029154) (lf 25009615916) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062196791) (lf 8949635451745324) (lf 17062196791) (lf 17062196791)) (node (lf 27577927) (lf 8175849306094600) (lf 27577927) (lf 27577927)) (lf 211277))) (node (node (node (lf 18092549) (lf 32803) (lf 18092549) (lf 18092549)) (node (lf 31856089771) (lf 8737564460603416) (lf 31856089771) (lf 31856089771)) (node (lf 14649952781) (lf 14183076237376) (lf 14649952781) (lf 14649952781)) (node (lf 62247633) (lf 6697969839011860) (lf 62247633) (lf 62247633))) (node (node (lf 45161098) (lf 14591657289772) (lf 45161098) (lf 45161098)) (node (lf 8386960790473870) (lf 14180660309020) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 102039) (lf 15348102881294) (lf 102039) (lf 102039)) (node (lf 65919677) (lf 8389845784776742) (lf 65919677) (lf 65919677))) (node (node (lf 41760403) (lf 23393754136) (lf 41760403) (lf 41760403)) (node (lf 8471737907) (lf 8741138678726686) (lf 8471737907) (lf 8471737907)) (node (lf 30255981217) (lf 15352410447934) (lf 30255981217) (lf 30255981217)) (lf 207141)) (node (node (lf 14105727527) (lf 26891292726) (lf 14105727527) (lf 14105727527)) (node (lf 34275683999) (lf 7895890987624492) (lf 34275683999) (lf 34275683999)) (node (lf 12674634408839208) (lf 6202638773266444) (lf 12674634408839208) (lf 12674634408839208)) (lf 214359))) (node (node (node (lf 51726981) (lf 66684542) (lf 51726981) (lf 51726981)) (node (lf 8316454338906252) (lf 8738526533284888) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8389164252630158) (lf 17072526508108) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25579782202468) (lf 12942925920304) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 14179607584390) (lf 26220199990) (lf 14179607584390) (lf 14179607584390)) (node (lf 7933290003) (lf 34124365852) (lf 7933290003) (lf 7933290003)) (node (lf 65385173) (lf 29982015556) (lf 65385173) (lf 65385173)) (node (lf 17557085600958) (lf 8175717235849264) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7821947101064334) (lf 52465692) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33738815147) (lf 13766462832680) (lf 33738815147) (lf 33738815147)) (node (lf 120551) (lf 12940772145160) (lf 120551) (lf 120551)) (lf 198961)) (node (node (lf 23800924809) (lf 54041664) (lf 23800924809) (lf 23800924809)) (node (lf 104131) (lf 15416541872174) (lf 104131) (lf 104131)) (node (lf 29153899) (lf 8174063136557068) (lf 29153899) (lf 29153899)) (lf 200035))) (node (node (node (lf 9291426234108932) (lf 26221245468) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14914706987) (lf 8951419473799192) (lf 14914706987) (lf 14914706987)) (node (lf 108227) (lf 15349711927304) (lf 108227) (lf 108227)) (node (lf 33354359) (lf 8385584908751908) (lf 33354359) (lf 33354359))) (node (node (lf 6565395) (lf 17068651507770) (lf 6565395) (lf 6565395)) (node (lf 96917) (lf 6133921711937566) (lf 96917) (lf 96917)) (node (lf 113363) (lf 14522670142502) (lf 113363) (lf 113363)) (node (lf 209815) (lf 8389848737566780) (lf 209815) (lf 209815))) (node (node (lf 87715) (lf 30106239006) (lf 87715) (lf 87715)) (node (lf 96955) (lf 6556273498151980) (lf 96955) (lf 96955)) (node (lf 30722597) (lf 7330049980126216) (lf 30722597) (lf 30722597)) (lf 209815)) (node (node (lf 31587130027) (lf 30118821966) (lf 31587130027) (lf 31587130027)) (node (lf 52792967) (lf 24447582262) (lf 52792967) (lf 52792967)) (node (lf 25028547102764) (lf 6626775386841100) (lf 25028547102764) (lf 25028547102764)) (lf 203119)))) (node (node (node (node (lf 75399) (lf 83484) (lf 75399) (lf 75399)) (node (lf 6588484109) (lf 7259545943953432) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701663940) (lf 17067426218042) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 66969263) (lf 6626363338413070) (lf 66969263) (lf 66969263))) (node (node (lf 53288587) (lf 14594742986782) (lf 53288587) (lf 53288587)) (node (lf 32123999911) (lf 12530312829980) (lf 32123999911) (lf 32123999911)) (node (lf 111315) (lf 15349981412364) (lf 111315) (lf 111315)) (node (lf 65393369) (lf 8315216432485414) (lf 65393369) (lf 65393369))) (node (node (lf 40185481) (lf 34142485580) (lf 40185481) (lf 40185481)) (node (lf 93865) (lf 7894102402167838) (lf 93865) (lf 93865)) (node (lf 115421) (lf 16795916888106) (lf 115421) (lf 115421)) (lf 218397)) (node (node (lf 31052357287) (lf 27693980716) (lf 31052357287) (lf 31052357287)) (node (lf 8470158879) (lf 15416273436716) (lf 8470158879) (lf 8470158879)) (node (lf 27037223) (lf 8387367857063944) (lf 27037223) (lf 27037223)) (lf 221517))) (node (node (node (lf 9710085) (lf 52528712) (lf 9710085) (lf 9710085)) (node (lf 31855040141) (lf 8737701899557912) (lf 31855040141) (lf 31855040141)) (node (lf 5984586550283113484) (lf 30089975872) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32005804240) (lf 12116681580580) (lf 32005804240) (lf 32005804240))) (node (node (lf 10611334663) (lf 17065558470700) (lf 10611334663) (lf 10611334663)) (node (lf 8737021481) (lf 13768878748700) (lf 8737021481) (lf 8737021481)) (node (lf 25473621) (lf 15972886433806) (lf 25473621) (lf 25473621)) (node (lf 33618516188) (lf 8315629286219818) (lf 33618516188) (lf 33618516188))) (node (node (lf 8194894349) (lf 39884824) (lf 8194894349) (lf 8194894349)) (node (lf 16524801587) (lf 7893279110618152) (lf 16524801587) (lf 16524801587)) (node (lf 52837) (lf 11013942417416) (lf 52837) (lf 52837)) (lf 202023)) (node (node (lf 14103628297) (lf 30112530486) (lf 14103628297) (lf 14103628297)) (node (lf 17480431529118) (lf 8952246791880748) (lf 17480431529118) (lf 17480431529118)) (node (lf 12674634408300584) (lf 11703822603276) (lf 12674634408300584) (lf 12674634408300584)) (lf 212315))) (node (node (node (lf 10231303) (lf 13425302336536) (lf 10231303) (lf 10231303)) (node (lf 6589011471) (lf 14588952215576) (lf 6589011471) (lf 6589011471)) (node (lf 13040393805) (lf 8741145926484052) (lf 13040393805) (lf 13040393805)) (node (lf 65399539) (lf 14318926078012) (lf 65399539) (lf 65399539))) (node (node (lf 13380115) (lf 17066900647990) (lf 13380115) (lf 13380115)) (node (lf 49114803) (lf 33317492764) (lf 49114803) (lf 49114803)) (node (lf 59093657) (lf 32807665780) (lf 59093657) (lf 59093657)) (node (lf 33354337) (lf 6909218880781372) (lf 33354337) (lf 33354337))) (node (node (lf 30241275545) (lf 58769436) (lf 30241275545) (lf 30241275545)) (node (lf 8809175004828826) (lf 15415736565800) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 120515) (lf 7329637663262728) (lf 120515) (lf 120515)) (lf 199987)) (node (node (lf 46486153) (lf 66649152) (lf 46486153) (lf 46486153)) (node (lf 5840188786643076100) (lf 17065815611438) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28087851) (lf 5992769489751052) (lf 28087851) (lf 28087851)) (lf 199017))) (node (node (node (lf 27022135941) (lf 42768412) (lf 27022135941) (lf 27022135941)) (node (lf 14910508559) (lf 11840967949340) (lf 14910508559) (lf 14910508559)) (node (lf 15727897109) (lf 14311929716744) (lf 15727897109) (lf 15727897109)) (node (lf 65400563) (lf 8315628480913444) (lf 65400563) (lf 65400563))) (node (node (lf 8138259) (lf 42768448) (lf 8138259) (lf 8138259)) (node (lf 125589) (lf 7048715393062942) (lf 125589) (lf 125589)) (node (lf 128735) (lf 15349988228134) (lf 128735) (lf 128735)) (lf 203021)) (node (node (lf 13567808037) (lf 23397948456) (lf 13567808037) (lf 13567808037)) (node (lf 8740697655) (lf 8948810818018348) (lf 8740697655) (lf 8740697655)) (node (lf 61196997) (lf 6626774849970184) (lf 61196997) (lf 61196997)) (lf 219457)) (node (node (lf 8245948290520738) (lf 33341632596) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132549) (lf 17479207780406) (lf 14114132549) (lf 14114132549)) (node (lf 121579) (lf 8597100238495756) (lf 121579) (lf 121579)) (lf 199029))))) (node (node (node (node (node (lf 5639) (lf 214393) (lf 5639) (lf 5639)) (node (lf 6588487205) (lf 11977602119704) (lf 6588487205) (lf 6588487205)) (node (lf 5911824443228325896) (lf 17066889353270) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 17074804303) (lf 8316449893414924) (lf 17074804303) (lf 17074804303))) (node (node (lf 13766483841670) (lf 30115938332) (lf 13766483841670) (lf 13766483841670)) (node (lf 25682075307) (lf 12804386476060) (lf 25682075307) (lf 25682075307)) (node (lf 32939281045) (lf 28361955340) (lf 32939281045) (lf 32939281045)) (node (lf 64874167) (lf 8175715625236516) (lf 64874167) (lf 64874167))) (node (node (lf 41758355) (lf 33328787520) (lf 41758355) (lf 41758355)) (node (lf 10911423350197270) (lf 6415534129699870) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 128715) (lf 14525087119402) (lf 128715) (lf 128715)) (lf 205077)) (node (node (lf 10280714512909316) (lf 27692932136) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740695583) (lf 8949360573836332) (lf 8740695583) (lf 8740695583)) (node (lf 64342725) (lf 6909074462504968) (lf 64342725) (lf 64342725)) (lf 206149))) (node (node (node (lf 99979) (lf 45172268) (lf 99979) (lf 99979)) (node (lf 8199096845) (lf 6415395885439000) (lf 8199096845) (lf 8199096845)) (node (lf 8177645701662856) (lf 17479744657466) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8953285932850350) (lf 8175712672446478) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 10342373893) (lf 17063668123166) (lf 10342373893) (lf 10342373893)) (node (lf 32128196263) (lf 15416541862940) (lf 32128196263) (lf 32128196263)) (node (lf 108231) (lf 16797519636492) (lf 108231) (lf 108231)) (node (lf 130811) (lf 8175715893671974) (lf 130811) (lf 130811))) (node (node (lf 7610840062175368) (lf 17072546181216) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 65367705) (lf 15414394388510) (lf 65367705) (lf 65367705)) (node (lf 48671) (lf 16247773255728) (lf 48671) (lf 48671)) (lf 217375)) (node (node (lf 8104935117636742) (lf 45645870) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25684700831) (lf 8950597524426796) (lf 25684700831) (lf 25684700831)) (node (lf 62770855) (lf 8319473013542920) (lf 62770855) (lf 62770855)) (lf 206161))) (node (node (node (lf 43324037) (lf 58803808) (lf 43324037) (lf 43324037)) (node (lf 31859235493) (lf 8738251655375896) (lf 31859235493) (lf 31859235493)) (node (lf 6020121941324106766) (lf 17070915889216) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31736307888) (lf 12117486886954) (lf 31736307888) (lf 31736307888))) (node (node (lf 23529856651) (lf 15419380908078) (lf 23529856651) (lf 23529856651)) (node (lf 20899323730988) (lf 17479744648220) (lf 20899323730988) (lf 20899323730988)) (node (lf 31769177) (lf 29974151206) (lf 31769177) (lf 31769177)) (node (lf 32811104444) (lf 8386822664648746) (lf 32811104444) (lf 32811104444))) (node (node (lf 5119330265992800268) (lf 41434140) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 5660817894048289818) (lf 7893828866436136) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58987) (lf 5850382196022280) (lf 58987) (lf 58987)) (lf 203051)) (node (node (lf 46486183) (lf 48797754) (lf 46486183) (lf 46486183)) (node (lf 17071665) (lf 8738254608165934) (lf 17071665) (lf 17071665)) (node (lf 61196969) (lf 16239308101644) (lf 61196969) (lf 61196969)) (lf 213345))) (node (node (node (lf 43848327) (lf 17064347627544) (lf 43848327) (lf 43848327)) (node (lf 8468585999) (lf 15413589088280) (lf 8468585999) (lf 8468585999)) (node (lf 54894281) (lf 29972566024) (lf 54894281) (lf 54894281)) (node (lf 65399509) (lf 6626091413294116) (lf 65399509) (lf 65399509))) (node (node (lf 9716662359303172) (lf 26221248570) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 91813) (lf 17072526508060) (lf 91813) (lf 91813)) (node (lf 63069) (lf 14525085546532) (lf 63069) (lf 63069)) (node (lf 199555) (lf 7331843665856572) (lf 199555) (lf 199555))) (node (node (lf 58802840) (lf 23395327006) (lf 58802840) (lf 58802840)) (node (lf 8740173341) (lf 15415736571944) (lf 8740173341) (lf 8740173341)) (node (lf 117349) (lf 6907562634005512) (lf 117349) (lf 117349)) (lf 214327)) (node (node (lf 7931189803) (lf 34143796296) (lf 7931189803) (lf 7931189803)) (node (lf 15694935983236) (lf 12806267106358) (lf 15694935983236) (lf 15694935983236)) (node (lf 65920747) (lf 6626363069977612) (lf 65920747) (lf 65920747)) (lf 199021)))) (node (node (node (node (lf 4650039322884967428) (lf 201607) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8199099941) (lf 10878095211544) (lf 8199099941) (lf 8199099941)) (node (lf 28104298121) (lf 8741141899952182) (lf 28104298121) (lf 28104298121)) (node (lf 66969323) (lf 8316587332369420) (lf 66969323) (lf 66969323))) (node (node (lf 11278859) (lf 11841668929566) (lf 11278859) (lf 11278859)) (node (lf 23802498703) (lf 17065010286620) (lf 23802498703) (lf 23802498703)) (node (lf 45639) (lf 15347297047564) (lf 45639) (lf 45639)) (node (lf 8953906156129462) (lf 8316590553594916) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 3361483273) (lf 14183106911304) (lf 3361483273) (lf 3361483273)) (node (lf 10915272581729302) (lf 8948808938970142) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25475669) (lf 14526160865322) (lf 25475669) (lf 25475669)) (lf 214297)) (node (node (lf 85543) (lf 34135407656) (lf 85543) (lf 85543)) (node (lf 17062723103) (lf 7471891813004332) (lf 17062723103) (lf 17062723103)) (node (lf 118375) (lf 8386818101245960) (lf 118375) (lf 118375)) (lf 214345))) (node (node (node (lf 68101) (lf 51207214) (lf 68101) (lf 68101)) (node (lf 5408123594653062156) (lf 7259820821862424) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 14651005509) (lf 8952248670928954) (lf 14651005509) (lf 14651005509)) (node (lf 62771921) (lf 12940775290900) (lf 62771921) (lf 62771921))) (node (node (lf 23122482308) (lf 15419379335208) (lf 23122482308) (lf 23122482308)) (node (lf 8385998717799566) (lf 24444431388) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 126687) (lf 15346760698894) (lf 126687) (lf 126687)) (node (lf 66975475) (lf 8316590822030374) (lf 66975475) (lf 66975475))) (node (node (lf 7616011) (lf 39860248) (lf 7616011) (lf 7616011)) (node (lf 65360537) (lf 15414394394654) (lf 65360537) (lf 65360537)) (node (lf 114335) (lf 16246165788732) (lf 114335) (lf 114335)) (lf 199973)) (node (node (lf 5513169417) (lf 34136980526) (lf 5513169417) (lf 5513169417)) (node (lf 34275686047) (lf 7473266202549292) (lf 34275686047) (lf 34275686047)) (node (lf 119401) (lf 6624438924614668) (lf 119401) (lf 119401)) (lf 217429))) (node (node (node (lf 51714693) (lf 65073219) (lf 51714693) (lf 51714693)) (node (lf 8316454742348964) (lf 12802243720216) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8389164252632262) (lf 8952250549977160) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874163) (lf 15965777612842) (lf 64874163) (lf 64874163))) (node (node (lf 14177456166022) (lf 17480965225518) (lf 14177456166022) (lf 14177456166022)) (node (lf 46488233) (lf 28476211228) (lf 46488233) (lf 46488233)) (node (lf 31765017) (lf 29977296946) (lf 31765017) (lf 31765017)) (node (lf 33349183) (lf 6697973597108272) (lf 33349183) (lf 33349183))) (node (node (lf 10069198377858062) (lf 47737884) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25416259227) (lf 7260785042027560) (lf 25416259227) (lf 25416259227)) (node (lf 124645) (lf 8172550771186696) (lf 124645) (lf 124645)) (lf 220461)) (node (node (lf 61166247) (lf 34140126266) (lf 61166247) (lf 61166247)) (node (lf 36419) (lf 8949635720180782) (lf 36419) (lf 36419)) (node (lf 33481396905) (lf 6625950753114124) (lf 33481396905) (lf 33481396905)) (lf 220075))) (node (node (node (lf 52252295) (lf 26213891100) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 8739900922829848) (lf 6319525391) (lf 6319525391)) (node (lf 108115) (lf 15347295998984) (lf 108115) (lf 108115)) (node (lf 125669) (lf 7330053738222628) (lf 125669) (lf 125669))) (node (node (lf 55913093) (lf 15418170064954) (lf 55913093) (lf 55913093)) (node (lf 64317093) (lf 11566095290398) (lf 64317093) (lf 64317093)) (node (lf 63003) (lf 16246159497252) (lf 63003) (lf 63003)) (node (lf 206083) (lf 8317830725410876) (lf 206083) (lf 206083))) (node (node (lf 26147) (lf 41457694) (lf 26147) (lf 26147)) (node (lf 21723960603692) (lf 8952246255009832) (lf 21723960603692) (lf 21723960603692)) (node (lf 28625477) (lf 6204150064894984) (lf 28625477) (lf 28625477)) (lf 220475)) (node (node (lf 5372024290913567754) (lf 65073228) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5876288089845695494) (lf 8738530559816758) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61707947) (lf 8315212942824460) (lf 61707947) (lf 61707947)) (lf 209261)))) (node (node (node (node (lf 83589) (lf 199041) (lf 83589) (lf 83589)) (node (lf 14645746219) (lf 11565289984024) (lf 14645746219) (lf 14645746219)) (node (lf 31329723081) (lf 14181197185082) (lf 31329723081) (lf 31329723081)) (node (lf 62770895) (lf 8390117173024780) (lf 62770895) (lf 62770895))) (node (node (lf 44898955) (lf 26213908510) (lf 44898955) (lf 44898955)) (node (lf 32124526223) (lf 15416273426460) (lf 32124526223) (lf 32124526223)) (node (lf 36375) (lf 14525079255052) (lf 36375) (lf 36375)) (node (lf 65400553) (lf 6204154091426854) (lf 65400553) (lf 65400553))) (node (node (lf 19253271209992) (lf 28505319500) (lf 19253271209992) (lf 19253271209992)) (node (lf 48058007) (lf 8738252460682270) (lf 48058007) (lf 48058007)) (node (lf 24422941) (lf 16247771682858) (lf 24422941) (lf 24422941)) (lf 212253)) (node (node (lf 5299825134215644166) (lf 45121580) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471207455) (lf 13766999703596) (lf 8471207455) (lf 8471207455)) (node (lf 27577895) (lf 8316586795498504) (lf 27577895) (lf 27577895)) (lf 212301))) (node (node (node (lf 5511685) (lf 83520) (lf 5511685) (lf 5511685)) (node (lf 23264578189) (lf 8948670694709272) (lf 23264578189) (lf 23264578189)) (node (lf 5984586550283113540) (lf 14595394670656) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62247601) (lf 8175713477752852) (lf 62247601) (lf 62247601))) (node (node (lf 23122482308) (lf 14594746656812) (lf 23122482308) (lf 23122482308)) (node (lf 90673) (lf 15417615608860) (lf 90673) (lf 90673)) (node (lf 126615) (lf 15348371317774) (lf 126615) (lf 126615)) (node (lf 64346845) (lf 6626779413372970) (lf 64346845) (lf 64346845))) (node (node (lf 49102491) (lf 25004373016) (lf 49102491) (lf 49102491)) (node (lf 8471737899) (lf 8952244912832542) (lf 8471737899) (lf 8471737899)) (node (lf 15491736383696) (lf 15972899016766) (lf 15491736383696) (lf 15491736383696)) (lf 208165)) (node (node (lf 14103629321) (lf 47749174) (lf 14103629321) (lf 14103629321)) (node (lf 34275679903) (lf 8740315924047916) (lf 34275679903) (lf 34275679903)) (node (lf 12673603213496360) (lf 6624851241478156) (lf 12673603213496360) (lf 12673603213496360)) (lf 217431))) (node (node (node (lf 69127) (lf 11222520970264) (lf 69127) (lf 69127)) (node (lf 8316454742345868) (lf 8949632767390744) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8389164117101710) (lf 17484844941388) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 13096848487663700) (lf 12943194355762) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 7259959083209862) (lf 14594749278262) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10774259678340642) (lf 14183076237340) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 56994457) (lf 31197053032) (lf 56994457) (lf 56994457)) (node (lf 17557083503806) (lf 8316454725253168) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 7824008820896918) (lf 38940) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 6697975103968410) (lf 22568534056) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 124647) (lf 14315161690120) (lf 124647) (lf 124647)) (lf 201009)) (node (node (lf 44386953) (lf 55617600) (lf 44386953) (lf 44386953)) (node (lf 100933) (lf 17065815605294) (lf 100933) (lf 100933)) (node (lf 28628523) (lf 8314800625960972) (lf 28628523) (lf 28628523)) (lf 202083))) (node (node (node (lf 9293627404848132) (lf 42762268) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14910510607) (lf 8741137873420312) (lf 14910510607) (lf 14910510607)) (node (lf 124627) (lf 15349980363784) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 6626778608066596) (lf 31780407) (lf 31780407))) (node (node (lf 8139287) (lf 17479754382394) (lf 8139287) (lf 8139287)) (node (lf 125629) (lf 6415396690745374) (lf 125629) (lf 125629)) (node (lf 113355) (lf 15347303863334) (lf 113355) (lf 113355)) (node (lf 222127) (lf 8390123615475772) (lf 222127) (lf 222127))) (node (node (lf 91811) (lf 33327476766) (lf 91811) (lf 91811)) (node (lf 49641133) (lf 7471067179277356) (lf 49641133) (lf 49641133)) (node (lf 26511909) (lf 8174474916549640) (lf 26511909) (lf 26511909)) (lf 211265)) (node (node (lf 31590275755) (lf 33340059726) (lf 31590275755) (lf 31590275755)) (node (lf 60661447) (lf 14180660314166) (lf 60661447) (lf 60661447)) (node (lf 12814616116631596) (lf 6908250365648908) (lf 12814616116631596) (lf 12814616116631596)) (lf 205711)))) (node (node (node (node (lf 83591) (lf 34332) (lf 83591) (lf 83591)) (node (lf 14642600485) (lf 7892864646271000) (lf 14642600485) (lf 14642600485)) (node (lf 7614145052117128) (lf 17479744651322) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62758575) (lf 6626775655276558) (lf 62758575) (lf 62758575))) (node (node (lf 44906123) (lf 15415081746462) (lf 44906123) (lf 44906123)) (node (lf 25681548943) (lf 12805191785500) (lf 25681548943) (lf 25681548943)) (node (lf 114393) (lf 15350786721804) (lf 114393) (lf 114393)) (node (lf 17144231350488) (lf 6626778876502054) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21649238665) (lf 17070121873486) (lf 21649238665) (lf 21649238665)) (node (lf 93849) (lf 8738527338591262) (lf 93849) (lf 93849)) (node (lf 113365) (lf 14525088692272) (lf 113365) (lf 113365)) (lf 220445)) (node (node (lf 31052353159) (lf 28499290156) (lf 31052353159) (lf 31052353159)) (node (lf 17062194735) (lf 7261747651579948) (lf 17062194735) (lf 17062194735)) (node (lf 62771943) (lf 8177086256685064) (lf 62771943) (lf 62771943)) (lf 210255))) (node (node (node (lf 18098693) (lf 99916) (lf 18098693) (lf 18098693)) (node (lf 25413638821) (lf 6556820569615384) (lf 25413638821) (lf 25413638821)) (node (lf 5984586550283110412) (lf 33317492800) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32005804208) (lf 12941315307556) (lf 32005804208) (lf 32005804208))) (node (node (lf 10615537167) (lf 17068647837740) (lf 10615537167) (lf 10615537167)) (node (lf 8737020457) (lf 24984450076) (lf 8737020457) (lf 8737020457)) (node (lf 23374409) (lf 16797520160782) (lf 23374409) (lf 23374409)) (node (lf 33618516156) (lf 6697972791801898) (lf 33618516156) (lf 33618516156))) (node (node (lf 9996488740972556) (lf 27688737816) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8202769947) (lf 8948810281147432) (lf 8202769947) (lf 8202769947)) (node (lf 54885) (lf 6202088480577544) (lf 54885) (lf 54885)) (lf 204071)) (node (node (lf 14105727497) (lf 33333768246) (lf 14105727497) (lf 14105727497)) (node (lf 17480431525022) (lf 8953896059334700) (lf 17480431525022) (lf 17480431525022)) (node (lf 65393383) (lf 12116139466764) (lf 65393383) (lf 65393383)) (lf 215387))) (node (node (node (lf 10235399) (lf 21917368344) (lf 10235399) (lf 10235399)) (node (lf 14911036971) (lf 7472851201331224) (lf 14911036971) (lf 14911036971)) (node (lf 13040393801) (lf 8953903038656608) (lf 13040393801) (lf 13040393801)) (node (lf 65399539) (lf 15968193531964) (lf 65399539) (lf 65399539))) (node (node (lf 13383187) (lf 17068650459190) (lf 13383187) (lf 13383187)) (node (lf 63794867) (lf 15420836846620) (lf 63794867) (lf 63794867)) (node (lf 65385161) (lf 15346766466084) (lf 65385161) (lf 65385161)) (node (lf 33354305) (lf 8175856285416508) (lf 33354305) (lf 33354305))) (node (node (lf 42286232) (lf 65073180) (lf 42286232) (lf 42286232)) (node (lf 8809037429298330) (lf 17065010298920) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 120483) (lf 8385168833792008) (lf 120483) (lf 120483)) (lf 202035)) (node (node (lf 61170345) (lf 52467784) (lf 61170345) (lf 61170345)) (node (lf 5840189336398889988) (lf 7895891256059950) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62773995) (lf 6203875723856908) (lf 62773995) (lf 62773995)) (lf 201065))) (node (node (node (lf 27022144137) (lf 51157020) (lf 27022144137) (lf 27022144137)) (node (lf 14914706959) (lf 21223193628) (lf 14914706959) (lf 14914706959)) (node (lf 15725791765) (lf 15352396292104) (lf 15725791765) (lf 15725791765)) (node (lf 66974455) (lf 8597103459721252) (lf 66974455) (lf 66974455))) (node (node (lf 8138247) (lf 51157056) (lf 8138247) (lf 8138247)) (node (lf 64322213) (lf 7470927861274654) (lf 64322213) (lf 64322213)) (node (lf 114331) (lf 15972892725286) (lf 114331) (lf 114331)) (lf 206093)) (node (node (lf 10276865685341188) (lf 24471694376) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740697647) (lf 7049404466883628) (lf 8740697647) (lf 8740697647)) (node (lf 61196965) (lf 6908249828777992) (lf 61196965) (lf 61196965)) (lf 220481)) (node (node (lf 8245123388097674) (lf 34146942036) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 10890807817) (lf 7895067696074806) (lf 10890807817) (lf 10890807817)) (node (lf 121573) (lf 6697968765270028) (lf 121573) (lf 121573)) (lf 205173))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ba86a21a69aae6c94dd70049aba102840e1009ae9373ce5e4078eae1614c1b0b4840e0f44bf71019ae91b8c53e100847a6c9840a11d9a866c4827a1e186e1177cc6e6cf448f7849b4101dc0de0d3401338483861739ad238483b26cf8b2e2fd80767919aea0b683566c196ea3a28e8e3758dda39d8ebe0ca832e795860a0049a9a6c985de2a38bb616d9b4619986721559b121239051177db067b296ea3a38dda3af8bf601d9e461778dce41445df6b48e120d58bf66ba82da01d9e460ec9b3e2cb96ea3a28dd639d832a1829b267959a9a0cb80ae3f985de1559b4630688823ad819d5badad238483b26cf8b2e2fd80767919aea7ae83565ba82da0f583d22a3800e005832e11f85b51b6c2da39c8e860cb800e0f645df17781162fd80767919aea0b69eba1b68e763758e8a0f496eb19c9ea91b6c1165ba86da2fd80767919ad26ba82da7ae8e120d5832a79586061829a9a6c9818e1559b462ed83da3a28e8e3758dda3f98ebe3058d921de8dcf1998dcd5badad25ba8e117b2c31238446db38483121b65ec735686bd123ce120ec80761238c8d7b0cbb66d146db6b48e121b696eb2cb83b26cf46db0458bf66ba82da7ae807679196ea19983d23a28dd639d9ad238483567959a9a04985f26a89eaa6a18bf66ba82da01d86da6c056eb2fd807679190532fd9aea01d9b0217985ce6c496ea6c14c8313485852fdcc822f58bf5320ce120ec80762fd8bca3204bf71799b122fd85ce6c1866a6c985f26a881ba384831219983b26cf83866b48b2e0b59eba0d582e20fe84027af853e045812e39d9a9a6a18dd602e905201b8dd3374801d2fdcbf61775aaf6c48fcf1e186dd3adc2a66ab4bf72fd8dcf38483866b482d617d85f26d29aa232581ba16d4bf738483560e19ad20ec9b3e2cb8eba3758e767af8eb63738fce3ee9eba01d9b020b89ec213184ca6a69b4604d8bd60ff847211b9b426a18ad22db87f22fd886a37f9b317b0ce120d58eb63738eaa7ae80761629b017afc2d612c832a0cb860a02e9b2614f9a997aec40a1799b1201d9b021049aea1109a8604b8d77026816d04acd7635a81297adc8f623f9e9e6cc5eb326989157aac5e66c44e131799b1217d9b4a384805e0269a8602a9b320289eaa6a85eaf4068eb57aac8fe2b9827a7aa9ea606e85dd7aacc961774def37b8e25384c5e617d8e1235f5ea732c81d27a0cde24004e1317c9aa21799b1217d9b4a0b88b0a0c684721739aea7a09b060b6867232581ba16d8e123af90063a35ea31539b2535fcd7e27c8d8d7a7c7a21f55e9b3c29e973fb8ffd7a4cbea1619e8a3f45e8f03583497a2d01e3ab5e870d0834600d8aaa1015e836ba80766c09e4612e9e820359a991b6c7921b65e836ba80766c082e212c9e4612f834a2d39b4537acdea3f75e7f4068e7179ece723738fce2fa5e630cb80ba6a65e5f3768e79796de626ba4bc72eb83d52f0cbc22f18a19384c40a01d8e126c04f0739c901a3aa4ee31e48585384cace0f59a862eb84926d04acf04784160f4407701d8acd0e0d01e3a243170e082e21428e120c68a962a68315384c022009834a2aa83fd13cc4da6ba84b213d84f279746db09e811e10a86da0f487c23b84dff1e880aa2c587cd378cde238447c34068e8511fce764078eb90c5c34a056c0360ff407701d9b322c584866d0847e6c484826a184626ba83162eb840a17c9aa205685df1739b05176cf8637f415b01b827a1e8811e0b6867206e83de3a18dce38281d223d87d501dc4826a184626ba811e1219b422eb82da11f9b121028ade21a80766c1867279683dd01dc0761e685da1779aa26d2827a23f815a1f08dfa4018f052b3c3a60b89e766cc8ace009805e02680a26a19aa217385f61799b066d29b120b781ba32588fe09e81d23828dce3ad85b6199867219a9aea6c9850e0fd4acf0e99e766cc82e20c685f217385f61798a9a2b39aa26c19b4a6c481ba23f82de3258cb23fe8dce3ad85b6199867219a9aea6c9850e0fe5e770b880aa2c5831979ccfd679bd0063985e6b2b8807a0c35e672f781421005e631a69b11797da9a6d181362f583fd796cbee3a1901a3f35e570b680ba137832d794d02a3905e4f2c18d7906ac93639290123da41a7069803606a5e4b02d8b2e0cb4a6b2948a6a3698a0e22756eb10486725ba4f233fd8f21791dad26c084b66ba48272959e21205c826205897164dd93664e8971213cb2e0cc484321389422105e431e8890e2c387d52dccad63498b7178fcbd22f38a1978ecf8e2ded0223d54b772de8a7a2dd5e373d6901238c5e3328982822999e2f38b90223e35e2b2148871789cd5a0f986ee1ae5e231f888a9787cd6636b5e1b2f58405785ca4e26781ee0a8822a1acce4240a8e151a7c69e04f84011abc6b228586ad784cbae2fa5e0f1548351782de0a56186ca54b5e0b1b386d65c85e07293825677f5e0309b82ad03fc0fe2115dff1c39dfb080829904ac12a04c8a1977dc2da13a866e0f55df30b48305) (ReplayFast.packedGroup 6 0x305401702f82ee0049aba1729b12005844e10784526a19aea6d0812e2f284cd005c0126ae85d66d28aea1749aa201e85ca6c480be0bb82d20c38e5a4068e723a184be005802a171860618886266c99ad200e9aea119812e13383f613c8bd61449b466a68b36011c0ba0cd403b136866e0f583d22a1800e0cd402b011802a058401712f80126ae82d21759b4a2ba85d26a8807a0c38e624018fd6396901a3a185ca6c480be6a181b200e9ad200583620fc403b02f82ee18985c600e8342148851a1429b466c98dce6ba40176a181b21749aa217284be0049aba0b485d66d28aea01e830e39890063f58e5a4068e7202f801607483322cb83f30fc9b3d0ccc2ee0049aba0b486e2101804604d85c66a6860602e83311b8c0126ae82d212c851279841d36a18e860049aba0b49aea04781d20f68bae2ed9b423169b45074daea00484b21389b461688c5a12a40176a181b21749aa21729b1209e84be0049aba0b485d66d28aea01e830e3998fee3838e624018fd6396901a3a18e7202f8ba600581d26ba83da12c84e26d18bbe12a85a1074cba60049aba2ba8bca2fa9b41005caba2a680126ae807a0bb82d2003801604781d26ba88f623f8bd66cc9b461f58b3600a833218185c506cc5d26a885ca6c4827a12f80126ae82d21759b4a2ba807a0c38e663fb8e0e02f82ee0d583be0e3863a6cf9ad2171802a01581b207488fe6cc88f62cb80126ae82d22ba807a0c38e5e4078fbe1f287f22dc44cf119840112fc0be1749aa21759b4a12f80126ae82d22ba807a0c38e624018fd60fc8d266cf44bf32480126ae82d22ba807a0c38e663fb8ffe32a43f30049aba2ba8c6231b96e902fc2ee0049aba0b498f663f9b0202f83560d683766b49b3e1898b4a0d3803600e80de03683f217185d21758a9e2ad8c9e6a89b4a375897201e8aea0c38d3a39a8ba23e187f22058f0e6cc848f1e688fe1ef43f36c080126ae80be0d69ad20d586260bb83766cf8b4a0d380d66a680420d184b20b4866617085d217285d66a89b126d2807a2ba848e10d9aea0c383f23968e622b2901a4018af23a18ee63769b41123c2d210381220f481173a39006398830d02fdb0202f811619984ce12c86e26ba848e37e80126ae8b4e2d29b466cf8ada12f46e36c080be04584ce12c80126ae85321a68b026c944cf19986260bb80126ae848e0d083520e78b4e6cf9b462b684be6ba869a1a89b126c984361348aad12fc0126ae82d210384be2ed83d63a390063988301123c6660049aba0359a9a1729b121238e5a397901a4078e863ab84ce6ba84ba0488c19133c0126ae84361a89b261338786160411702f86266c082ee0049aba0b486e204588fa2fd8dd63848c9a6d28aea17283026c48e5e4078eae3b84e1304582ee1898bf61019aea37586e217185ca00e9b120d4848e2c78b4e3969b464068bb63f88aae3059b2636487752fdc2ee2aa8ab60d4803a17148fb6c080be04586261b882ee2fd8e1200e80d61719a9a1728ab66c48dd61238e5a4068e8623e9aea14c8aae6c94bf76c080be04586261b882ee0049aba0b48aaa2d28dd66cf8bf61728ada6ba83026c48aae3969b26406854a3a19a9a23ec12223e4e136c080be18986e22fd9aea37ec6820049aba10386260bb848e396901a3a188fa0489a9a783854a6d19b26373cbb677d4bf76c080be18986e20049aba14c9b261728b036c484362abc48e1e18dcd045c6261b882ee0049aba00d804604585c617485ca2ab9aa26c4835201e84361238e5a398901a4018e8637e88fa6ba853604b9a9a6a1827a3f348fb0049aba10d82d20f68c1a2ed866e7a89b451b8c2ee12c86e200d80460d48aae17146e312c82ee1b8835200e80d61719a9a2ad84ba2fd46e312c8aaa2d384066d184be6ba40bf6c082ee6b480be12c84c679184ca1309a9a6d19b2604d8bd61a8840502fdb0202f901a396848e1a0c5ca6c4448f0049aba10d848e1759b4919fcb020049aba017808201e9b326a887a224387d5123c2d22ba830102fdad26c085a60bb80126ae82d239c8e8617485ca1759aa26c49b4a01e84360bf8e624018fd638486e26ba8eb61a0866e19f848e0049aba0b4807a0bf8e663fb8ffe2ba98fa63c9aae0f68a862a38bba0ca832e32a8cb202f8cee23e86162788eca4088f796abc0126ae8aea0b4800e047832e6a18a8a2cb8cb26cf88fe2bc9b320279eb5123c0126ae8aea6c0843612346e30049aba0b49b026c4843601e82fe39890063f58aea1b88bd62f296e91b8c0126ae82d26c09b1210d807a0bf8e624018ee637e9aae6a1827a3f39a9a04d840210186e212b5aaf0049aba0b49b0210d807a0bf8e663fb8ffe39890063f58aea04b8402101847a5ba85466a680ba0cb8a8a32c88fe058809e6cc56eb6d09b46414cbaa2fa4fcf0468155384c0126ae82d26c084366a8807a0bf8e624018ee66b486663ad8e126ba4eb73a18e720f583d22a1800e0cb4e1319986a23f39b25376c6660049aba0b48bc6)) (q (ReplayFast.packedGroup 6 0x3eb85b6001801a0c38a921098b2205c403b02f9aea0059b0600a9b4a32580126ae800a6c984b20b4860a16b8ec23fb8e7e3a4803a6a6852e6d18bb62cd809500ec12202e803a0f840bf0059b0600a9b4a32580126ae800a6c984b20b4851214285166a69ad26d1860a02e8b3616b847e0cd402b0049aba02f802a2b88ada05cc5de6d040472a082d201140bf0029b2612c80166c180126ae82d22a182f66b4860a0be9b46145852e02f9aea6a69b421a180ba0cd8e764078e8a0f481710bec0166c1800a6c98baa6d082fa19a81710bec4b20049aba0b482f66b48a860059b060029b261828bb66ba85126a680ba0cd8e764078eba2a385ad0bdc50a1489ec26ba402b0029b2612c80166c180126ae82d200a82f61829ad214285221479aea6d19a9a1a18b220489b3e0f88e8e31b90066d08e6210984950bdc2f66d185226b48b2e3189b3d0bdca8a0029b2612c80166c180126ae82d22cd9ad2142851e6ba9a9a1a181220f88e8e40180473af85ad00ac0466d080be00a9b4502fc00a6c984b20059b060049aba0b48516148852e6ba9ad26a682f618280ba3a39e5e0cd402b0119b420029b2612c80166c180126ae82d200a901e3a282f66ba85121429a9a6b480ba18280be0cd42f70b486861098bc500ac00a6c984b23f98029011c67e31b9b3e011817335c9b1102fce7a36790063fa8c15011c00a6c980166c180126ae82d2011841e6ba85121429a9a6b480ba182836221383f20c240470059b060049aba0029b2619a84b20b4830e396901a39c8e860f583526ba9ad2144860a0119a99025c33600383e1002c4b20049aba0b485c60259aea002840a103842610784220be9b026d09b126a1851a149852a6b49a9a6d181222ed8b3605c83e23a390063eb85ee0059b060049aba0b49b4a02f8c962a441730049aba0259aea00284266d0840e6c085c61469ad214a9b462cd8bb61499a9a04880ba1089a861079b120be82f610284b20059b060b48d726d28c9602f8a923ed8eea3a08de60cd85aa00740bf63d98fe1e69b3202780bd025c5c60049aba14385326c0835a6b4400b17180126ae82d200290063a381726c0835a6b4854e15286a1002c0166c180126ae82d23988fae23e8096146852a6b49b462ed8b360029b4a1258a6a6d0400b0b48c96002830d125c0126ae82d2125409723e8ebe39885c60049aba0b49b020d69ad2153854a6d19a9a1a68e9a3ba8fde02596e9125c5fa79a9aa1025c0166c180126ae82d263d98fe2ab9b4a325830e001807a01c85b66a89a8619c9b1212580952abc0126ae82d229ac67e0c348fb3af80166c180126ae82d22a08aea6d288fa6a881ba16d867217b9b1123ec0126ae8aea17e9b49171c0126ae82d21719ad21468532153854a6c09aea6d19a9a103869a3a3900639887d5171c0126ae88fa6ba8a6a6d084261714a9f0b48e6239e8306000832529aca9e29a9b112a7c8fa6ba80126ae841e1714a6b29a85c723e9aea0049aba1f584be3969a9a40685561719b4529ac8fa6ba80166c180126ae82d21039b02149852a6a69b462ed8b367958e7239d901a4078e5a3ea8d726d28aea325830a002c00a2a448fb0059b060049aba0ba850e1509b026d18b367af8e724068e5a1f5843a10d843e6a19b126d086961ef47d70049aba0b482fe0c0805e020807a2ba9b326a89e426d247bf2f2812e11e84011b8de8a39746df04f8a191b6c50e2f283f905cc52a7b080126ae82d212c85260f681226a6416b05a802605c435312c850a0f49ae9056cb4e2f5815a0d445c72ed85c51a8db466a6869b2ed84ee04883d9188c51e2d283967a344bf02e84de0b4869a0cb8a7a2a1830212f86211a6c2d239c8e76406901e3968e8a0c08a7e1884683250894629a462304884de0f645c71388b361b644f328d8915045c13604544cf28f8d810f4c0126ae841e0b48dce0f49b46048852e6a6412b2ea8bf100eca860cd401700e85ba005409702580bf04a816d00ec0160049aba00e9b4202f84521099e5902fc0126ae84ce01e80bd133c0126ae85d66d28aea00586660b4830e39890063b984ce6ba869a1a89b126c9878a1b744cf39890063f5803a6d080126ae85d66d28aea78444bf1f08e590f7c022066411f3e18f0d045c5120ff40bf1749aa100ec01619980be00e846a6ba848a6a1811e0049aba01c840a045403b00580be0bb80126ae98fe00e869a1a88bca6c49b260f783fe04b81366a19a9a1138c5a6d19e1e13f8d9e5be43df005869a6c486a202f850a14583de6b443f379f8e590f7db466c980126ae98fe31b859a6cf9e1e0d8878a06ccd9e5b0403b0049aba6ba803a107868100ec1b201780226ba801619980be0bb80126ae82d231b8c5a6cf9b460f78bb6396901a3a183d612c84e200e41b317281b10f7c0126ae83332b681d30b4830d06cc0be0059aea19981726a1811e0049aba01c9b1210781170b48c5a6d181b22ed81160f741b30049aba2b685dd00edad20e3834100acd9e) (ReplayFast.packedGroup 6 0x1d09df9409ca5a02f4fdf293873a77e4c931f88c91387ca3e5cd88e25cc8a260958a4e07b81c64098e1a38790224048e2e3d58f920a08906218830d1a8cfde4b28a3a6ab86a16aedb526af83626b64f3f40a8f3d6abcd5a1ba8cd236046a309b9a9a1a886626a8cd5a1ba8a7d3f5cca634a46a36a6874e198422f0ba86a1088c22e24982211cfc73e3f55a9b28e8ecb29482ba3b25a8729696e93f7c6ea3f758ff07d832257d861e3b18eed277c9de273828563ecdd63bd58f315e9321388c8e6388572f249892218755f715e870a1e555ef36f977957acdc6447cdc25df4fff3408b7e34f4fdf3ff8a5a5cb95f65808fde0b080be57d8d5a63c95ee57d92f6448911e2968d5a1d695ea15e8322371960633f8da663dca7a30a8d7e0d18c5a72158f35be8dc65814fdf448911e2968d5a371960633f89c63698a7a3f7572f4d0932e3718d5a1d793465beca5a33f8da95bacc3a36b5027089822a07081c603997365cb90072398a3e3389eb13ffd34a3fb932d388ccce3884fef37093413fac9863a14fe775488666f041db2398a3e0764fe33348d3d3f7cd7e3148d3d0c9ccd20c94fd70c8861d209c8ce2094ea73fd8ea53f3c6b20a64fb707182853ebca5e085826e0ad4fab28f8d893e6ca2e0718f6707b85dd3d6cd162a04f4b27c89f61ad4f0f2398ce2245467f297867d3b9c8e21ec89013b8c0860594ec740a8ec53b2c9ba29c4c433108eb93b0c7da3afd02a3d989353aecd0a3448ac93adca5223589b229b4e933c08efd3a2cff63d244cf33884cd3a1c1c60894e7f29483e139ec8e63388e2139ccbfe3378d79398ca5e1d79e01076c1da2454e572fe8d5635e43272398325388ca3e24544f323984f1384cf023954e0f2858d8137ed0123b34ddb3e48dd74048e1d373cd02327ccfa2b24c9b28e8d5a3604c9330d889d213ca420998a663e2902a07b872e21348fb23e8e41311cd623578ac9306c8ee3578ca12fdca5a359875e36d4bf323989152f1c20219a44973be84960a7491323989112e9cf9e3e64b7307b89860894b0309886ce0a14abf11f8e190d4c25607b83520a64abb1ac82251fac1ee19a4213296876e30e8db1044c2121fa8971043c10e00881112adcd4e2abca3a3604a9f3148d7d2a3cf023e84a8b3108c462b24a7b33f8a5a32e8cca3538a79163c1c6238858d2a1ccfe2a0ca5a3538da929fc5ba1ad4a7b3698a6b3078c2a2b248fb40a8f89213ce420a645df26188e217748173e687d73e78ef91a8cbca0ff468740a902519fc74e0859e0102fc75202f45ab29485a919cc7e2212466b29387020998299182d0223c645fb4048f59177c90a08985c73d5902238645af3d5902239145ab26d83e1163c90a3d6901238c8285161cb3e369458332e8cca2b244973e78e5111fd02238b43e328e8a710f4ce4240a8eed0d4c2860cdce4240a8e290cac206780432728f89aa245430f2648a650c1c0820c142f703b8e724068df105ccb562d4897102fcd6601dcd1636a40472b58d262da401b0b98b5601d40132af8aaa0338349001c01a6c080126ae800610f9b421039aea10d9b120ba843a6a186ea1ef403b04b816100acf9e388401704b815d002c78e16140070069b020029b261e3802a0069b020029b2612c80166c180126ae82d20019a9a00e9ad215485366d19aea2ed83d63a2901e3ab858d00ec60a0d685823ac90060118a9d001c01a6c0800a6c984b20059b060049aba0b480066b4860a0d680ba1608f060c9400700a801a6c0800a6c984b20059b060049aba0019b4614e9aea0488c1a3a2901e3ab8039001c2d2367858e3ac8eaa401901a3988ebe3f880be0c3800616d8a8e2a28c1502fca7a29f8c1500ec01a6c084b2163402b0029b260059b061a19aea00a853a6d18536006803a6c080126ae9a8610e80be0d583766cf8b4a05c9b422ea8ae212c82f60bec58e3ab901e3f48be90bdc00a6c9801a1e39b0105dcafa2058ba105cdb260059b061a19aea0ba866a6c4866663f8bca11d869e10080360d3862e0ad92ca1c0932d02fc01a6c0800a6c980166c186866ba802a00e9a860049aba01c843a19a9b120b480be0c18ae22b69b426cf84760e792f502fc01a6c0803a6a180126ae843a12c8e5e4078eae162409739890063f58be900ec01a0029b260059b061a19aea0ba86661ef802a14e8c8500ac00a6c980166c186866ba82ea199801a6c084b20049aba0b49ad2182835a00a9a9a1519b462cd832a39c901a396803a6a187be6d0843e1f5403b0049aba0d6843a1f5402b0069b020049aba6b4835a0059b060029b2618286866ba866612c82d205d80ba15983262f58e724068e5a1f582ea0049aba10e8dd604b9a85006c00a6c984b20059b060049aba0b4802a6d28c96006868619a9aea6c4851214285166a69ad26d180ba1828b360cd8e764078eba16c81ba17a9aa1006c0166c1802a6d28c960049aba2ba84b20b480be6ba803a6b4852214782f66d19a9a04883e23a390063988ebe))) (q (q (ReplayFast.packedGroup 6 0x29a4d8f35380752c6cbfa3ae4a8f2d08ba126bcbfe3378d8d084ccfe08449773d590223868221182c7da78a880e1828f2d213c2ba19f432b29482ba0ca481329381ee0a646b328b81c62c044973558d522b240bf4bd80be4cb89ae25d86b227189aa26f89b638b8812353894624f8da630d8c3a5be86f62898e2609886ce2a380761259342039933a5bb975e57f88be2134a8f1ac89ae25d89c626a932e26d92f602f89be38b8a262048d4e251893e3698e261b38c3630e8a8e2c6916a5b991612c6d2f625d89aa26f89c6353894624f8da630e8c3628986ce2a38f1e1eb8c1e30a82623a18f2624e911e34e85ca1798ca229a8bfe2c64f1f1b38a2624197425c096ee5d780e657d87da22f880e3bd8eff4048f1d241c8e20718b0278d89052a3ca42516944e512945e57d88be3bf8a8e299511f3a186ce30d8c3a3538d7e2ff8c523158c5a29a8ca2174916645b97425bb911e5d7516f1b381c64ce9c6e0df9c65459d45a512945e447c57a22f9da53c9cca6160916a16390b138bd7465c8976a5b99465204c812370977126bc6b238b8cfe26b8b923f84e8742d916e5b9916538bd32e26b8e2e4b24e532b2858233e8d3d38bcdc24d24e232ff911d26bc9ae394932e4bd86b219092664cc93364c9899a0398a3207d933a08a933e3868e2240881c238b8b01394c0be4ca47d739487d61e549af19686b1204cdc25ca46b34cb80be4bd86b224f89462048d4e36a8da61bd8c3a26b89c226992ca2898dc651a97265db96f61b381c615e8b02387ce861e549af4bd80be4cb86b22048d4e251893e3698c3630e8daa1bd89765df89ae38789a238982621b395ee1259342039933a3c9976d4d0d7425cf95fa28b81c629183513c9d33a57f96ee5d7817e7854497512945e506857a2918495389cc3651497125c7971a03981c61f6971608888b61ec8e262038f023c94e1f30e95ea782977609893426b6807658049af353894624f8da630d8c0a25d89ba26b97465dd976a5d88b6229187da5d488b621487b22228e1e202481320489b22f14e3f3c08e3d57ad7263719721204c81257a98f663c89a25dc8dbe51a974a5b9976d5dcd46e5d397725b9c0e64ceca2e07182222af8b01204c9ba2f146b34cb933a4bd932e20480be5b9977e5ce97465c89602519899a03981ee08a86b219a573b28e89215b9c8126af95ef35397394d0d4665bc97061bf8cee63f48134cb88124ced77e4b2ce424d0511f2fe8ac93c5d77e4cb4ecf30f8915390ca3a3ad4bc72f1911e5dd4bc737195ed204d3326af8a5a4cb80be4bd9aea28e8a6e6a688d24b293460958a4e22c8b622659b023398d165b988124c99dfe390902a3bb87961b39329204d32a4ce93261f68bc60808e42392902a4048f163b388120d9861d5b9cd4e1c396e56c0cd4e2968daa3698c3a18f87716bad32e5df93416b6ca4e30e8c365bc976215e849705f84956b4cd4e1db9a856afd32e4d1996736f934963dd72636f972963cd5ee5dd577f37193455cec076198573717b8d795bfcb5e34a4f9b17a8d81076c9ae0764077297876a01d4e1f3cf8f15245ca5e0659e211a8c8e224140bf1a882962458a3a38780be26d892102fce1e1a8891628e8a520a58d5a24889a25bf86ea3608ca63e680be1984f9b51b8f9a5dc56ff24586a20a58a3a387892224589a228e8e1e1a8932e35686ea3608ca636f946a3e6976d518ca2e177c1c61774e1f2458e1e515ca3a6ab4e8711f8ef1387d34624589ba28e8eb6387899626081da5d04e1f24589ba28e8a5229b8e1e24588d24d1891628e8eb61a8932e294825629382964bd934a4ce933202f96ea1f6932616898f24c881a677f8cee080817e65981a9387d32e36f9345125c4961e54a9f1b18285248ca520af8a71245c6a20958d5a2488e1e5158a9e51981ee5188e4240a8e1638a8e8625d89865da88e6333975228c8915518c2562939e060a697061c790265de4e873a182265da8fcf07083252a7d4562488a9e25e89925cd94612a7c92219092f61a8892238794560a582c23568cd23708fce5ce8a5a33f96fa3698a9e1d689aa5bb970245b916a5bf573b5dc973728f9aad3f3c6a23879456370825624892f633482960b08a4e35697362968cfe5be8da61bd875a2a789be3f39dfe0808e4240a8e163a190b242d944a5bfc6ea15e832263d4fcf29396fe51380e607b8fce08a4a9f3568cfe2968da634f86ea2a757370958a4e51b970e07b81c62ae9dfd515c65a2484e1f5ce89221a892f66ab8a3e5cd897a1968e1e51549234bd86a2095932e24897762938dbe5de8a5a5ba80be5bc97061c5832277f8cee08097673928dfa1874ddf0078f8637749236af8a261a8932e0958a4e35692f66b4977e29680be5c29dfe1c382023908e4a40a90123e28ece5ba96f60c8861e33989223698a665d58c3622e97655bacd5a5ba5ad3370932d076cce20765abf371932d5bac75a6a156e729686f61c596ea5b9491728f8d8224586c607082855ccca4e) (ReplayFast.packedGroup 6 0x1a78a197c7cbd60fe4f0300b80323ae428f28c81520a342932d38f0109fc27e27482917c6c83a0f0883d7c5ca3e2ff8cda35e5f133368b062445f0f36b8db23448c457c2c09e7c1c1260585f033539eff2a08dae3078eb9186c2d60b7861921ec87a3e342830a08e457bec7da379496b22a88a625a8a120ad5ef73568a19414cd4e36190523605ef32518bf1414cd4e6c190517bbceba36c5eeb04981a1310cdaa3108dad7b9c8ce30d8c897b6cb6e506cf7a39b42b31ec87da2879ed909ac26e0ac420f09a820e0ab4fc72db80ee37d8fc53acc5922b8941a3ac5ee302181617b7cc0636143e70f986ad79ac1f679a4abb07189860958ab952fc98226594bd3b0ca463b05edb78a9b463cc8eff3bf8d2620249373c88935177ca2e07d85dd7b5c2562045ed33018d7d7b3c7da06a5ecb05f9c3d57aca2a1ec95e92aec2022ae92657b0cc0612b5eb77ad9eca7b09d6e1139bc97b2c40e10e84366f35ec310784226fa5eb77ad9cee6e6842a7355eb77ad9b961109cd97afc40e10f84367625ebb107842676b5eb710584126e74f672878f6520bc98e20b5eb3301849d7aac1ee2ae8811538c0a67a74b4708081f6509482f260899e538481b20b881a25c4b432d18b4225c58bb25e898625f94c1539d4e626498b9792caf6125487b3cb88792bdcaf6792416730181657a8ccea33b93817a3c1f60895e8b1ec86a17a1ccea33b982179ac1ee58b5e672348a7511ec47a08b43830e08ead327c9be3c78ffe3275e6323e9df5796c9be2e48839795ceea38a5e4b2bc8d7d791c19622b5e4331c8a6d78fc9ee29b5e336c18c85788ca8236b8d0a6c18a6a787ccde35f5e1b04b83fd785cec63855e0f0338e2d780db0677fca6a3695dfb1ea8a1977dca1e2995c8730d889d71bc7b27735aa309b9aa1719cbbe2b2573309597316d2c2560a655eb24095ea21f5b4728a9e2a57a89016d0cb0e1f15b3f2ff87cd1f8c7e222749db27688796c9c2560a15b072ff8b196c0c8523ba5aeb33e8ca1093c94625b824d1f2c09e1f25adb2c387d16afc7da22241930ad818f06381920164f030358f016a1cd5a1ba8d8963fc8fa29958f735398f333f8da52c5cb167a74f973a28f955d8d76224257731a897632de8f8e299575f1c98266499428311f82815d4c76a0ab570302787cd29cc8ce5c049b326c8a715d1c87a5d0cf3638d573f03181055c7c75e5c6cd6636a4d0f3a28e4d16fcd0e16f8ca13efc856308889d3e0cf823ef571709b82b55c4ceba369489b78f889a21657031f888a15becffe5bdc49636056ef07d822957fc7da22355fb049816d57bc9b629b55eb3cd8f5d517c9a239f545b0aa826e1dd545377c86e2164544b214888d506de6e77c467b19e8ee94d0cd4e36b4f0f0708f0d406ca3207190193f6cfda3e74f773778f754cecd1636a53372be87cd4ccca362688a6d4c9cc364b2cd4e36950533898da5222c852222502b289916d408c9122fc81de1f3501f02987cd406c7b21a88f6237b8fe9404c1f63fa500f28b916e3e48ff73758fe92e7cb9e2104ff32be87c53f4c7e220e4fcb21b888a3cf8f290d4ca4e0d4458f28b858d3ecca4278c473f33d873d324c8ce32443072bb8305044ca5e0444fa70ba9e853e7cad241446db0ba86d9056c2ea0564f870db9e492b3c2da2b3429f293829d3c0c2e678345b30b785b116dc2de16d432f0b5832d0f6c2da0f643d70b683d51eec79a1ee43030b48301223ca46223490b2388909240c8e224042a329382a1368ca4a36848932918891222ca46222430b0b483090bfc2d20bf4e9f3c08e9d3b7cf023b74e3b3e78e39374d01e3744e5f4078e5d3e0d01e3f44f373fd8f35379d0123794f6f404900d3dad0223da4f2f4088f2d3bad02a3db4ed740a8ed53a8d02a3a847df3ba87dd3dfceea3fc4f7b3ba8fc93d3cf863d34e073e18e0537dcf8637d4a934068a91380d01a3804a933e98a913ddcfb22a449e33e089e13dccf7e2784f6f3dd89e13dacf7a27849373db89353c4cf7224d4de73da89351f7cf121f7401f379801d499c2020a6ca4e0a6516f2648a672908a6545aca4e77f458729685853b3c8ce3b351673539a850f8ca5a0f8469b0b68699045c2ea04551630b99e8d447ca5a7874faf0ba9e191f1c7a21f147d31e887d1328c8ee328469f0ba869d0c6c2e20c6434f0b9834d0fdc2ea0fd4a772948a7529cca5229c4a6f2948a6d0d2c2e60d243470b983450d0c2e60d0491b2398919216c7aa21647cb1e887c91f3c7a21f348a329588a1101c2ea10143fb0ba83f9100c2ea10043ff0ba83fd229ca56229489f295889d22aca5622a48af29588ad36dca5a36d4da72968da536bca5a36b42ab29782a90abca5e0ab42b329782b136aca5a36a4db32968db13d5c74e3eb4c1b3428c191efc2ea1ef46230b98621118c2ea799431711883153c9c2161d882b729782b5376c7e625c430f07d8992290822a376830d3c7c9be3a1cb9234f4e2f0218101161cd121614e273368cc2)) (q (ReplayFast.packedGroup 6 0x2b3e00e1a58e8e01c8ace666996a54a98e25498356692835e67c854a632c62a5a4cb4a0d155278038a5a29792f60bf863a396878279f87c214f96926814acf8038a522978ace655952680092f5549c3760dc835a65e98ca549995d2b3c6f62b383725b6a03681098cd5b6ca5a297952a7fb9fe215287812b3c0728038a5a29792f60bf863a39687821de9e7e1f084b214f855615286662b3999667b9a3654a9fd66374e8f2968a5e662995a6729fee1e0877a12c853e155854a19999c667999be2b38e8e797952a6349fe27f5552b2948a5e64246975b6952a667995a672844a10599e21a599c5667c45610e8422693996a1a59a055b6d906649991610d843e1039932651991e1a5cbca14f86960fe553754a992664c8436645552b54a99ca11099d1184d94e184552b10e844e690552718a83a153ecdc25b6481309988110acc9960ac4baf02383190e8c3a22eb493324c84561139a613fbc0ee37d8e6924cd9d211699e11e1d4fa1c395251dfe00e296864218e80be54d8dbe54c46072968a5e17985ea17285ee662998266799ba01c8aea07481ba3258e5a7ab85b216d860619986fa80f46131e199121848fee666877e1ba99a67f4961e80b850a24c477f1df869624c477f2968a5e1df850e24cd99610889313fbc78610e89311e1e00e2968a523fb9349184c61266d9fea27e89e680a461366899128038612113844210a998a66699960e999ad184d9a2644a00e279893e7fa86120e99e7666a85f217d99822fc99ba09e88fe54a4613668a00e662878666599ae0d586123969e7e694838e66359af168850e7f04787662807227f89fa2968a5e0f2869a3a39e6e18481d22b68aea2b899ae66e99b231b878666685d61bda0361af8779811cb4e0d360430d5998a0d683766638bae66b603f1de99a580ed5a25698dba56a603780d862a6696037663835a6625a4b67298e20de9a497fccb4a0d354ff29794fe592941e07199817f4ca5a2979ff280d9fe6595dfd259560377fc8a5a29796265fea0331cd97cd80bc95e25897b317286352ebcb4a033834d0f6cbae0f657af5ea97b236e97ad80acc5a36160271d199a57f0c78a66947472968a5e58787467f0979d808cb4e0d1594303583411d1c746587d94258747472968a5e5e796361d1983d7f8dfe20d683666345fe3635837266f579f2968a5e5ec9fe229f979e5858712583579f1c787425e1561f2968a5e587979e1c79611587ca5a29787021c1961d29fc9fe27e8a7d807c0ce0d2601b0338341805cb4a0d2601327e89e617d8d8103ac0b203a600f1bca00b27e89e67b760072948a5e800c6520b0467b65399a519dc67619e5fff262986d7fecaea3258ca97fcca5e7fc9ff71c787121c196217fcca5a2979ff25f8870258c5ff32968a5e1be870e5905fef2948a5e7f25feb66887926664787668999a1e199a5579c34a0108ac9577d51a3709521576ca5a29795da2968a5e57995de1cd96c1579ca5a29787021c195e57f9c7421ca96357f8ca5a297979258587365ec5fdf4c09fdb4c58dc24c741af14d81ad7f5c0b67f35fd31c9983d7f0c72e1cc96557eccb4e0d2594f2948a5e0b159432968a5e1c687161bf964164fca5629781267ec590b09082c9631c63a1e0490f2c88b6d0c0c2fe0c08aea6538ada6508aee64f806601e98c62439909694c0ba13e9fcd5a9ca5a2979fc21e056935a49a52153855667c84be65a569312c8bb61a683da65a800e1529fce67c55db5a495da1c796a5243c90e20a5fcf2cd832d7f0dfc21df5fcb18f82c17f1c1363eb5fc327f89fa7f05df725e9df57f0c5ba1af5fbf5ae96b222e96ad7eec32e2db9fb73de8e817ecc0c6067530b22e93097ebcb4e4585fab17d8d8924cc5e6662461301c82fd06bca56297813603581ad183c61224c860d7e9c13614d83fd7e8c06677c5f9f03780d622841172f2846a0455f9b2c88ada7b6807277c4f0702e8f0548bc5460ff4f072cb84c61628f060cb522b48b922a0165f970219f057e4c9aa28f8cce2445f8f30b87ee227482b20a8afa02487d157ac97e57a48fb247892e29988fa0a65f8b33b8b6234a5f876fa9cee1159dad7e0c3fa101812e12b5f7f0248afa20a87cd7dec46e35d5f7746d90ca44385de4905f7328f9e9d7dbc02e012815d7dacb062c38d7d0acc8c20ac5d7773f844e6fe43df0f7816173ddcf67619d0e1039da973ddcf610484367385cf773d841e75d5f672f59e197d8df627439c0a10e9da97d8df626fc84366ea5f63113844273d5f5f7d79d0a1089c057d7c42a1079ba56f5dd826f5844e7375f337d79f326f384266e75f3310c9f317d7dc0e74484227625f5b7d6842a1139ce57d6dbde1079bad7d5c3620da9ced7d4c04e00c816d7d3c2762865f4b00f80423ae5f472c283197d0c5f635f576325e97617cfc53a0d15e6325e9e617ced2a2054938d7cddb7a1079b757ccc4567365f2f1129d95793ca3e3369e4e2445f2b3869f2711f827d7c8de2e0a2469f1188bd6) (ReplayFast.packedGroup 6 0x22d88c256f56531059f2d593dc6a76e88fe772561f1c0961d441c84a20f8afa7a75103031808604250e73538c3a36950e32388a2a3da40f7440910601640f343990e2016400303c800203d55731c186fa55c563328a9e89587c6fa1c19631579c2e65794f070da8f054cadf3a4ca560b1c49fe557cca1e5d855db1039eb9539c82e539552726796ed1f7ca266c9479f1e787dd53fc39278354bf2d39f3d496c12e7de522f26794bd324c2165d446db1d39aa10c1ca5a32442d30b4830511ac46a1b6415b14e8159489c97a2879771487ca3a57b521b35686ea133489b1708c1904eca1a04e88993f2c8523f252133348d7d3f4c9a228d89112edcbb66ae836e0de9cd13e1c3aa0c64e0b2858d852eddb5275a835e7494acf7d79bd52a6c2f27cc84527d646a71a98a1903fc9c21e887a62e680fd29fc8b224f8a7e22e88c24874a7f48988be486487b28888ba214887a77d49ff27f8dc6370925927fd21236e9215258c7aa1e99c85257cc061bc8d7d24fc7a21e99e5924cca1e7c89df51f0de620a6477f1e89f911d1c15209f47372338fd119ec75a5c6458f261858d19bcb3e2f38ac918dc9ba0f8461304d8bd648b416f008803605b456b02784bf2c19e9d072e01280381ca4cb82d66538e090f2cc323098ac90b5e00e1d182d614383ca072932e6539996668842a15a43cb1d183560b58526143851a80183a612f42d70f2874612c86120d5838e0e983be0ee99fa6759a6e63b82d60198ada2b346130728a564ea86360f2874680381ca4cb86121449976145952669d46370f2a00e072932e695874669c8932114867a2a699d5184da5627f89fa68686ba19e842a64e456b665842e10785690f2c1ca29693ba0f2874618486f627f89fa19b86367f486b62978a52072964e279893e17485d62fc87361968dba59447372948a5e1cd46371bd81ca2578a522588a5e279893e18d863e17485d62fc87370b094fd19bc6f60728a521cd866e29f98361908f8519bc7424d94613148850a3679a3515ad98a644869666c43cb1d189fe27e86f60f286ba18481ca803895e258932e7f495da1df863619085ce19b856a1f08bb6674993e256c42264c47c3107842e10a99e26458c6e64f87c119bc9fe27e86f60f286ba2968a52256866e54ad83e60d8f8736e9839256d9f66748f860d88c52696477f072874627f89fa1bd83ca1ae85224e1866e6998d9e29693b9184c356184474727f89fa1df895a1bd86ba1d1495b1dfa00e27f89fa256895e258893e54a95f21ae9a1a695842a107993667583a619e55f31df96a554ac1ca803932d549c88631c9a6924cd93a57c9a551dfd526803994e1df9f6654a81ca66999b665584fe5e7477f653a00e072932e54989fe27e960a1ad85c224c8bca0ff804e3168c6e1df8bca0ba895a25783162c28b5a2b2493380381ca4cb85ce24c560b80381ca4cb87460fe993a6958bca57cc45a69c493324c99326458452651552b2958a5e069552780385a22968a5e631447b04b8479506c2ee0ba86bd3e1cf8668484266984f87107845268b4e8f2f88ac9382d99a66884366624d8b0b58f852edd8ea674835e67d4acf3e183f20c24a9b27f89fa17985ce1ad850e1af47c31f099be676836e63447c31f098d60d899011f0c35e0de99fd1efc0ce04047875068b69072c1ca803816912fd9a2655998e665998a10784bd19ec67a69c87be686841e67586970269f4519ec42e1149a1a675812e100809a2a68319184dfd218e95d9181d4f637094ed155cafe0c0c09a0c641cb1848a5229781ca0c0855665d995a64199567fb9fd218182c28038a5e19480be1e1460711386ea65c4557072a00e2968a5e155863e181867a1a587c258287025ca47c31c7870657c46970728302155863a18f860619e95da5878a52297857e1a5a02e0b0877f644998a11399a11a5c1ae1479a066498422672467b27f89fa29f85ba80b81ae1b046072948a5e0b299a5155c302072a00e256895e258893e181952a155993667598ee801867a4bd8456108843a69c9a1a0459a4519ec37a0dc835e69b9a4618899f9155c5561ba9fd1181c556172830207289fe27e991266299a61819fd2115843a1b099b20459999155c302072a00e27f89fa29785561ad85d2653991266299a266099a6113827a1e1455707285550c0c1ca27f89fa17985ce1ad8302155dfd219e430318481ca17989fa27f85ce1ad83022578a522588a5e18f86361a582c2147a0250c0ca5229799766559fca7f441cb1848a5a2948a5e0c085e617385f217d8556641995665c996e654997e0b0806e09e81ba325821a18f81ca1de8e0a1999eae16d45570c085f617385e627f89fa2968a5e15586961e0877a14f86bd1a5c5e62948a5e18f82c2644999a66884421df455727e89e614996a60458d890c0c6120c0994e655430318483022958a5e0f5c52606943038038a5a29786962b3991264199266459fee5b687821de830212c853e1558666396991e65287c22ed83d5)))) (q (q (q (ReplayFast.packedGroup 6 0x37193fe4fe8cfe4b2932629e8c0a4f98f1e4f588ba4f0898a65c8f96299468305e95b24fd417b05e93fe27592e628e8e421a093c24f593e622d89cd05ec17a16a9d2505ec9d605e92e5275ca5227893fa28e8dbe4ff8d4e275939209b813b1d7971a36b896e254813a5c549d727893fa36f93fe6a692824ad8a3a1b38262275933e4d4c6f264153131d59e25278c9e25159391278da9a4a092b61b385aa33495ee25789e1037c0de0d24edf1da8a853a5d21e28e8d4e33f98e229e8d79384ceba4b249e34c4933d141c17e14141b735686ee361417b28e82960af89ba29b88b223489ce4f9406f1c0885228c82562938eea2788f6a38a8e123b78f420a28b02587866a1a3997201b814a06d817a1a68dde3a549cf4f588524ad8a320958a4e77293921c089ce1bc933e6628e2a38f9e520a7975e19a817e4dd892a4d496da2788d4a4ff49cf4ad9dca4e486ce4f58a3a2739d6a4cf49cf1028152273816a64a5dcb4f592b628e8d5a1ba9ede4cf816a1b5815264a89cd75ac95e6418cd275a55ef28e95ee4f588d24f9885229188b2772933e773cc066865dcb4ad93d6102815205a992a27382626ab9391273c15228c978238a8e363ba8f3635089cd4c4d3ae08686c61ba92b60af939209889d64fe931238693d611f9781275ce424f0899a28e8dbe4ff9ad236386824d493764f986fe15d83ce07d8cee29187da1e58eee3b58ebe275868d4c4ce424f0899a190937619581f64c4822976ec9b633f8d3d75ad3fe749cdbe4fe52671f59265734c2160abc2ce0ab59af1b399ad721ccfe36c5c6b14d8b4a4584e8f23a88ee2808a063a34cb72b98cb54c4d31203993c16f5cafa1f447bb21787fe1ee4cb723f848e7a68cb56d4c8fe1239e9a32b462f252862e6af5b273259ea56afc01a0d380da25c545b79c81d11e0d45a1e05abb00d80260425aa372a835a7225a7700d80260404e077cc9f5a116842e6e541cf06e81cd16ccc9616c418b048869a0628e063a55a7328582b569bcafa2e85a6b0319ee925dc97658c596f28c84f23f481c21eb996e09f49db05f87160a788fa2765a6706e88fe32581ce7a08cb12c3cb0e5c04a1f28795b32888a2656c591f04d84055bcd91e15e857e5bc5a5b1d7826e5c6911e25b86120ad5a5704d83f5690c3ba09081015f3da425f345670fe85661005a4f30d98f5692c06e09e8155691c0ba131832d690da42691843610e9c0d691da426fd844e7e15a43114845610f9be95f3da425f39b9a1169f855f3c4465f35a4373e9bae1109d1168dccf61874bdb2f683f968bc5960f28c7d686c6f24845a0728f8d4e35e54eb53a94d567fd02634584062f68da567ecd6636959f718a854a0e183412f7cbde0ff59f30719ea967bc1c60d4561f09987020a74c4b3458c4a1d98db1274c2a20a789262744d0f5878d0d679c9967e259bb25e99b958cc97e58c501b2619019182c8b618259e31c387165e359db35998f1675cc3a63c57cf1129b9d2a4ca9232a488f3e5888d0c3c0e60c34b832e28b811cbc72e5f34b832e08ac9672c8ea77e59c722f93a966fc1da4eb59bb28789013a9df6a12545070a785063a98e4d274c9d229959b73539f1638999b33068a6966bc6d24cb490b071890966ac6f24cb59a73539f167bf4dff1b49781269cbf224689a637f59a35ae8dba5b04f7f1ec92311d2c70e1d24e833df8e81587c71e587599f33884f10f9c5ba0f9599b0f889462a059970d99fd5663c2ee0ba86ad3eacce23ea598b1b59781203c7da22d880d660c0d60d3597f369889a29a5767080873a3f783225d9597b03180592a4ca923fe578328c81520a2544f054944d1d2c7165e043e71d283e565dc0d606643e71b983e5640c7b26409971528c68230d88d227b89f22278966369549b52888b6526597322d9abd65bc8525d0d74221c595f30e8db5512c8ba51247431d0a031640d902657596b1ec995f2608a2a2404ddb3468dd9656cb061f1595735390e61dc8da9654ccde3318ac9653c8d24cc594b30f88a5651cbde216593f773886a701593b2548da513cc9a213c488b302888936dcd161d98db51a0cc362349e661a08a6d64dcd1636950e321490e10bdcd8a02d82f564ccdf603b59270c49ec1647d67a15d92f55d4cd4e5d490e5645ccde3318a89644ccda2fc590b1c5870e5e2481b2068ba1641cd4e7b759033a28f5d63bc1720d34d1f2ac8ac234796a52c5c0aa2c558e33158da51a4cde63dc42df7da87c50b6c2da0b78691637c12606658d70d083460368171272cbca100487f0b882ea126487721d89ca21f5337208933553ad4ea1ec94c9634cb121208301633cb0e0279e9d631cd1636c579f2f283f95c4cc365c457733538d85159c13615957130c19ee628388562e297115d8c7e62d649cf3618be627357536c18d855cac33a2d654e32c194e15bbc0ce04256430f3868d587c70e1c097e1343dff65879641276cd0e22349cf27389d95b6c7663d656a71e988ea25c55af5a988ba56b56a7) (ReplayFast.packedGroup 6 0x7e4924103dc7a200c805601380427e480f503cc032015804e0108ede03c4cd71e88cd63f4577f356977d63bc9aa34196a55dfca5e09b99c95dbcd4e09d576b3418a5e08596a55d5ca0627e89715d2cbaa2b88bea79c9fa15cecbca7e94e0b27d8e093d2cd5a3d257375f186fe61757277928d853d2cf4a361491328f8e5624487a22b2572305493e15c6c51e458570b27b88ad24dc7da24d880d3b4c77e3b457072e58c7d5becc061dd4ed326a8ed15b8dab20d99ccd581cca632653ff33193fd2a4c90a1a88ae62a4508b1c79171067c76a631403f00f804a06790891f7c2a6069429b09587de0cd82991cfc1f61cf4fdf289825663f8fdd3bfcefe3d1552f3fd86b151acc1e2f853233389a054a5da5a1ba86b945fdd3e70f84de75b460b1ec86093f8d21e63d8c5e26d8cfe3f85173095898667c4ed37e48cce28f9f6a5be402b3b4802a3fa50b70d1a02234492c909dc04e015827667250b33298ab51ddc77602f92951ddc63a1dd4bc728b99ed1ddc652195932e1dd99665c2946a07d8bc52afcabe7a34bc72f18e425d28f0a5db975640695311ddcbc628e87762a08d4e2518dae29b8c5632d4f174048abe1ac4cb75cd8d852f1c7764cb8bc62a18d4e36a8d1632d977645d91725c191667bf99a64c88b8e5da870a1948c22519952e17a81f607194623499c7132dcbc61dd8a863c54bc74cb86562f14c1b0959ea91ddc65632d932e45f865218e934636f929612c96e242c8c1a1dd970e413cc9a32985dd306ca3a35390564138c1a26b50b342c90b651b960628e8d4e306c5ca17b8c1a35e8bfe78056e34cb8f0a05e560742c90b626b55fb0af945d45fc63a195932e2f186525df946645d91725c1917e54b976a4048aba386960211f875e1ac972145fcd4e33884ce68185ca6c199b64b248171e5881677d505328f905145ec8ba40a50032888a6532dc65632d4fbb26d973939ecc3a63d4cb74c88cb61bd865218e932e2f1876e1d68e7a45e977645f946a58197261fa9e521668c3a4398f8a6c1953240a88b23214e7b37194665c196025c890e62678266251952e7aa8aba0708e7a5da4cb719493464cb8dbe4d29ad232d4f0b390999e33885ea0778fd26cf8d7d378c4ce362c5ea6674cb728e90e60eac946248415f1489fb101ac15e01a8432106842e6c98be610283aa6ba9cb65c69ca90eac5e60ea4caf25c863263b448f2c88b6e3ee9e7e1388d89057c15e179848d155c62a808448f6c9806a10c961e6dd43ab05a9b7508ec08657e41cf02695f9057c06a106842e6c98be66ba9caa0e98be66c99aea5b8806a10b841a72a8ade10285566349cbe73285f2717807e1739cae325815e1fc8d266d4415f3498c9601f88fe2b7815e32b88024009aaa37881ce086810d057c07e32d406b6c98be61029c7601a87f20579c9a0ea96e2725844672383a608e85f271643ab6c985e671d423b01f848d057db2671d840a79d83a60ea406b6c99c7672883a66c99c762f9840a01a9c9e155823901adb2671d85f20579aa66c99c761029e76726880201a9ca22f99c5a08e848f79d9c9a2b798d272988fe1238f0a7a58cb232585ce7245ca36c983aa71d415f6c99c7605783ab72384461799c95057db2671d840a0238be60ea815e08ec5e65b840cb032823a0405c7b0d88b2e02e9fb9057daba0575b2710984565879b795b8d6e26e19b7a10b9b8d6badc76720842e71f592b05a9b85629cb2e2da4f870238f852d9cad63498b654f1d3c64e88dc24f3589b21893bd5e4d79271d844e725579310a842271f578749e8152497571b0e99e755b8d6e2728842a73056e3116843272556434f781524af562358796225b885e659056e35b89b7a1039b755b8c43a1059c75590d642110841672556436e184126de56235879c8e6df842271e842a1799ca9587c40a05a41bb23f807e06e9b25585d89a22f98a5584c1c2667560f147997553ed4fa5b855ef3248a1601d4abb1c38ab9576ca2e07187021b3835156cc7021f5975d059c126059432b1d583294ffcd5216f49d71b585761e546a307186a11ccc73227553fb33f9719242ca2e24253f700d81614f9ca4a28b88e209886b23529e554f5ca3a29b4bd33878289216cbd22164ff73fd8e31212c9be21246bb09b8d661d786b94f0dd8675384de7134b6b0cb9fb62da41b730181b54ebc75e2a153932309df525dc1c603989754ddceba43946df1188bca1b784014cfc65602f4c9b1ba8c994c4c70e1c097dd4b9c03e01281a14adc2ee0ba86c11d2c74a4ad96221bf960d4adc6fa1c296111d2c7021d2434f0d3823a05c528310c9cd5422c2e60ba855d1c9d79258587265e1508730d98f138fc8e21ac8e3e3c44f974098bda7c78da532fccbe7af95da75b4cbf73b9d121069cd9308cbfe78747e330887e10f5ccbe1709ae9092c2a60f54237092823625c49af3538a3a2ad8d8626b8cc678049e305e93ad275c2621b49641273db0631692c91a0c26e4c4417b1a0817a4fd908a4218dc2)) (q (ReplayFast.packedGroup 6 0x24e9e41158da3a1dd906217b9a0d0e8c242664430b68090920c29a3a35c884e68a430b680877610e843e6469a2a0c283560dd835a0dc9a2667a98da0b98b4a0e8a01e23c908218a85610c2d07e2ba90920c28e667a588e615a9a1e17285ea682998632588fe32c509368384361dd508323b88ea2bc9c6541fc8e60208072687856a64647cb1fc88021f29a1d41ec0b203b423f08f999123cc08623a88f2049997908fc8e623c823e078506741899de10b99c1418c4521079a29417c412703443341784326f2842e6fa4433116843275b505f6fd9d7a10a9dad2d8cb6210e844a1059ce52d8cb626eb840e6f74b63106843e6e546ab0c88b62758419b010804e066424b09286aa0a988d20b14ee725f8ee51aac2a61aa82c5415c7fe62646ab0a980fd0f6c2d20f69dd11a9c6aa1a9415f0e4815d411dc12745845677b4f9741191963e5918e3719185411d1860159a4e4678f96370918d3e5cf96410c056234921d3e5c056528919e4658dbe4614927049889603589253e0cad22c88f9e3e08b6d18bc96e18b418b13b81891c9c74a1c940eb01880e906ecae606e490b35894691a8c9861a847bb3458f95155cade1ee41231068121153c54e155485726189091f8c8561f84e070e798c91a5c4921a54cd705099452f7c1422f749632588055320cd6665f4bf729895ad2a7ca3a7b747431c78741079ca2607944af5f384ae1dd4a7f021801524fc78e320415f033815d154c5527eb43db2b89df1048c4ba04883d9213c43e1dd47532b99b511d1cae27e8429f1519fc505ece6225b8bf503cc17e1c5829d015d07603c8d5a420805628e8752390825241083e61dd86d641f907a45e8be61ba8d8503fca3a29d93d626e82bd015c17a0158dc629f405703c805605e90265ba8dc644391b6463990a0958cee45a97663919e524578b7a3bb89d645d86ee301990635f8a3e48c8ca64909f7665a80fe488468325192c903cc0560a5817a03c91ce1a091e22948dbe38191f11a0c0f24738dc605e405703c8056473884e03c805633591e205e893e1a090ea42e8a5e1ea88ea28e91ae35380764768a1a4688a2e071825240485de3868ca611f8a9e2ad468336f91f1015ccd6213904624f817a48286da44390ca40d9242071803201581e248c899e46d9f7633b81f67a38ca63858e1a3758ec611f8ef61ba9056463868245d86d61d150571c2861e18589d60c885a666d5047415893d347c96e5c7484f24f8a5e05e8d220819046417906226e884e34750634178cd605e8a7e482505f24f9046081804e010875e5c59ad2068504724f8cd603c91e226e82ba0f880f247c817a36f91cd335ccd624f503728f977d335c17a34880f2013804237191ce27f826e6b4875e5c7896e06882b524fc17a24f9142371912d24fc0f244a817a4209606390913226591ae44d8e4244c88b64378d5a28e913a1ec86ea6d19ede05491211d4ca521ea88ea28e9ef505ec0f205e906516ac7760f9ca3a06d417b05e9456428417b05e83e642880f2478914216a9256482893e1d491b6659910e2ae904524fc3e603c91e242885aa4fe925516ac3e648283e605e9142428910e24f85aa46d493f0f9817a45090a219399ca43245ab48c82565cc8e4611f998a773917505ec3e6424907642889b65da85aa0ae8cd6418817a40d904241f81f624f901a41e505728e977d16ac5aa428504719690c91f0c98a65c8f3e1f043e70f990a1288c9be21143e741f908203c906641d90aa41188ba28888521e89f922789df63e28f8e794847e4108256781998a276906241583e641750ab03c90664eb90aa491cdc241d467b33f86793edca263ed4fdf22e8fdd48acce225745730c8857274b502b7609d7210d9cdd29fcdbe49540f341d80f240a8a7e41051571ec890529fd0f6294866628e8d4e29f827636391ae455903546bc7a23388fd143dd0f6428517b21488b628c9782054974543dcdbe42a502b41d80f24288dc64244f7f3388911381ca3a5db4a7f2968a3a3539a9a09d492715481a11f0cf8a400477f1dd8a9a38141e763f9b4903cd07603c865a40d40f7773877503cc7c245e8a5e03d81e624981f603c877e46d976a63b89be490922228b8f7e241477f1f0917a03d81f603c81e6370877e1ac847e3e38a7e77d477f297924633f96a626a8d8e46b40f743d80f643d87c245e99660988032015804e010877e29f9dce40a87763e3922a67bc47e66240f34438dc203c911943dd0821f0917a54b910e370911a33f98f629f8c0a77d8f8a3cf8cd23c790fe65c90f545eccd626d976a410915741881f654b89e124fc8d624f47c367b866645587c22948a3a09d8d4e49195da44647c31f09966576910d1f0c7ea7948f8a1f080f629f90291f0c2661c081ee29f87c1400c8ba400515742099ee1e891563539f92296913a19990de09d86b228e847e45091363e3917967bc21a37099ca3ee9141672c21a3ee8dc2443908a65959b718091760c4915d491c7a27e49245659c7a2) (ReplayFast.packedGroup 5 0x39a0203b83be00080660bf930e4c58e6a22f9931047d8da03b800e680862267a835e01982fe3969e7e2ba8e6a04781566888a0628088ee23a88e62538c6e3189a2a2278be215592e62e08ff268741570039a0231d80ef68998da019837a0bf8e6e3de8e6a37d8ada0039a0203b9a220558c6668c415763680662b6837a0bf8e6e3de8b2239940ef20180ee02c80b665899ea0e3971a2c78b6d003d8da019830a10283720bf8e5a39b8e5e79f8f7a3ab800e688815668c88c616299ea12c84d26858e066898ada201890d055d8da0039a2201983720bf8e5e3ab8e6e3de8e6a3d38df60c2840a63088de0559a2620181f22dd8dc61644157636800e68880660dc82fe39a8df62398b3e05590820b9802e67a80b603b87f21ff9bd66874157636800e68880660dc82fe39a811e15b830a0bc88e6253893a68a84a21559a1e2be809e44187d1003d8da15b800e0559a2631798da15b800e0559a262329a31003d8da01983720bf8e6a37d856e0c282f241e996200384a21f28c56249400f636837201982fe39a8df641e99620039a26317892768998da2ca9a31003c37201982fe39a8df641e996239b8f7a2b6800d224cb2e2db400363680660bc8b6668083720bf8e6a39b8df63de88922c99a262b6815641e800265883c61f289262439a311f2c30a10282f264684a23159f9a68c41570c282f21f28cb212840036368b6668083720009305003cb6e2cb8b2267a892668c40032d99a02636837201982fe39a8df641e99622c9894e24e88467c2806668083720bf8e6a37d85da0c2840a0bc88e664684a253880ee00089e2661800e0718155379c55268c4b2b01983720bf8e5e3ab8e5a79f830a10288c624f99ea685854a3814b2768088922328c5e68c48cb01983720bf8e5e3ab8e5a79f830a10288c667a839e2d2858a12c84d64589961231c4ca665489327a893a29b41f30dc80662b6880641e8b6e2dd88c603b80022328b222ca8b26267885207c8de63d188912d9cb666364cb323987f22008cb1399c8e62db80461fc880268e9b426874b670198b66689837a0bf8e6e37a8b66689884e68a830a10289ea24e8a6e3198f9e68c4b6727a893a31d8a6d0bfc30a10282fd2bac4b214b851e68c9fd667a47cb23987c9158da42664430b2ba9a0e1588ca60c28a0623989ea35e8c5a31c8c6e68c9a226898b2234985ca6829ffa7a58fc22d987f21fe8cb36569a1d158da3a1588d726838aeb1dd844e05a9919213c9ea))) (q (ReplayFast.packedGroup 4 0xbf8e5a79f80ee67a839a1ef40ef2cb9a45031c04668e807a0039a26000830a0bc812a66482420319a020dd82fe39b8f7a047808623c973e0b987f203b99e9031c002090830a031800e689840a24e83ba69d810e38b87f2646815614b851e68c99ea0d89f99055c736068412b000804668e80c601e88e60249ada1fc85620039a262b6800268083760bf8e6e04a8f7a67a890e0e68de5047c49a35c84a1022c09212f40470c2840a01e800e6898ada0748e6e3de808a687811e01199e904ac00e6898b2e0d880020248e6e3de8e5a79f830a0bc88e66809a46658812a1f487f203b412b2a98b0623c84a1011c00e6898b2e0d88045047c002024839a03383a204040ef2b68362224408b2398089003c002239882a6878082661800e17b9a3a022c8fe2784083000808a08f400f00083c20039a2220d83a2043400f0c282f27ac830a1028002239882a68780822bb9a0e0748e6e37a8e6a17682f20039f9631b84a9003da1e1029962003991a1229a2a217812a3189a31003c11a6924003253893a63680ee0559a220008af22be9a2a687883e21787fe4ef400303b98da000835e67a8b4a0b9800e6808c6e3188e8d000c15668898da047996202c894e28088a2) (ReplayFast.packedGroup 2 0x30008082661400366480c601e800e6898ada000824201183ba04387f203b99ea0d88b2e7b682fd03bc00209083ba043800e0c28a0a253895624e87be024883a16588d680682ca18a82b5011c00209080c6658804668e807a0039a260c282f2680811e0dd8086))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,14317174956040),(2,10700385030789160),(4,16172475043465),(5,23130348164),(6,26757124263),(7,7316170302288301060),(10,21383173386774),(14,44898948),(15,8388060437628574),(21,105667),(26,22859012653),(27,39643335204720440507555951598386717),(29,34291150495),(34,31865277065),(37,20149464254508),(47,23129511965),(50,22588232324),(55,15832234676391),(58,9291426235685385),(60,10068167992557082),(61,127532),(63,59089054),(67,26887663753),(68,8670227179323015),(69,31856088719),(72,20493046666767),(78,4602482998240951962),(86,16448427742887),(87,32124522121),(89,31847160452),(90,88205),(91,45161095),(92,8142874722520726),(93,1173420042735280538865814),(94,17555459489951),(98,3910831337905670),(99,3500961729889246852),(100,917894696594268122326148),(102,26218151055),(103,34288004767),(105,27694546063),(106,5174290599591316502),(107,29975465615),(108,8948390297632296),(109,57767597),(110,8049453185045),(114,114364),(115,23128776333),(118,109209),(121,1750498386051349014),(131,25543392915),(132,34290884255),(136,37587527688),(139,16309915047562),(141,8670639495398041),(142,23123008137),(146,25682068111),(147,16995225774216),(154,13081841319566),(157,8811378325157022),(159,19524392069132),(160,10104240880494604),(163,5118802502559740948),(164,32125832847),(166,1749582213826227220),(167,32126883471),(168,19662099983374),(170,11016497343630),(171,7894377429545110),(172,2183160955518882316),(173,13078081645710),(180,20075359784997),(181,58554545),(182,11056284949038618),(183,28506688188),(189,1894048284760871428),(190,1967305861525429292),(192,15691170269837),(193,34279888073),(195,1750639125022396953),(197,23801450149),(198,15691170269828),(201,65383060),(202,15487026937497),(203,10351220965264902),(204,20080191621636),(205,147229),(208,12530342776454),(209,15829952975015),(210,15828877659782),(211,1050361396995831907029638),(212,1659510221278818836),(224,156459),(234,17003967495320),(242,8531072653024930),(244,164639),(245,33619830459),(246,1381111266239533025348100),(247,11978432912010),(248,34284613792),(249,59078317),(252,151333),(253,12805221734026),(254,16105367754923),(255,16103756617354),(256,16105367230090),(257,16105367754378),(268,4258024827672092717),(280,27295045803),(282,16312200422059),(286,31855302285),(287,213789),(291,1025689331325168799241),(293,17279518606498),(299,16243075664012),(307,65645244),(316,32808217236),(321,1015996246272198065690),(339,32128192679),(340,32122162831),(345,2199384611858842474150),(346,31865277069),(348,1626381770624710497321),(352,8777776389260450),(353,34291176167),(355,4087236378506265),(362,59078188),(363,174879),(364,21043877537298),(365,21043475932690),(367,33618519735),(369,174873),(375,7982882241049),(382,215893),(385,4584398359281828376),(386,850138490570293909512),(387,21311373730854),(388,32123213455),(390,21318889915926),(392,31319215759),(395,8107689534115479),(397,34284585113),(410,19662509981206),(411,4530145099213014178),(412,8177645703238280),(413,3810949247288091113011),(414,34290890415),(415,25146769567),(416,66968793),(417,211839),(420,295536007888346133676176406),(421,31853726349),(422,20493313791503),(423,1182800013585707065497771),(424,11969020128410137),(425,4006951489216804523),(426,1097399799597468485443113),(427,13081982624938),(428,9998211568384537),(430,17548748608671),(438,49114783),(439,2310120247737564354731),(440,156453),(457,6556823548624430),(459,3357086085000224287),(460,5660997938939976221),(461,15971963998916),(463,10915890115400217),(464,12806283623967),(465,10281332988987913),(466,6556823548625471),(468,2165852236374354436),(477,88108),(479,8316454204688524),(480,4582389966818061454),(481,10317281478887464),(487,14327059314675206),(494,17548074113195),(495,11567326368388),(496,7572182309449),(497,30657319109),(499,30654171780),(501,19731230259248),(503,14181893489295),(504,31595798217),(506,19662509981209),(515,5911824375046506504),(516,19662107328025),(517,1750392833345878064),(518,600791061880675568521138326),(521,31998186126),(523,15421656855129),(528,15970888681608),(530,8776879538801800),(531,31868692145),(533,23380213643801),(534,32132142730),(541,11688643994617868),(542,3806589404092940),(543,12942929381004),(546,11768014990776902),(547,12425591528131598),(550,34289608379),(551,16383207118022),(552,14321487285390),(553,16383207117966),(554,16383207115918),(555,16383071587470),(561,20218437193225),(572,14521590422153),(574,1750639124755791386),(576,11970670340647492),(577,850138489812765391385),(578,17555203658922),(580,4404043690497125026),(581,8388202044153503),(582,16797136160916),(584,15491466869912),(588,1750392832666121228),(589,285751209015147019488996360),(591,10703685445507112),(598,4023835158358808101),(599,125101),(600,66953411),(602,8388202041261710),(605,2995972835916313),(617,16797136145044),(619,17553716508834),(620,30256763552),(626,16311525660298),(627,17555327115938),(628,6351137682297994766),(629,11263474168257053),(630,458919543002286356446746),(631,19532855917076),(632,108628),(639,34156414561),(647,55624285),(648,8776878598490248),(665,24202299093072),(666,8988677133927586),(667,30256771280),(668,27836125838),(669,30256767136),(670,17556951106722),(671,23130348169),(672,66972862),(673,66974398),(674,4602202692570930850),(675,8742729321386152),(676,215649430980113407581558491593241),(678,8316453928327717),(679,33613510829),(683,33618510524),(685,34289599164),(686,2995145783654937),(687,19596876460564),(691,3753621256284446765),(701,61196988),(704,9998692604721684),(707,32935873165),(709,55675557),(710,8989020462875810),(720,8213862748890262),(721,8736602387934743),(728,8315216172442157),(730,1108699751950153960966),(732,19252870132244),(734,213845),(736,8530729728574626),(743,8775229330510472),(745,220001),(747,15691170269833),(749,4295601049061874729),(752,8354875116201114),(753,2994940296313369),(756,849723348854443881484),(758,17273598859435),(759,27291900075),(764,16797136956052),(765,7261737586039324),(774,3100489519739412),(776,117436),(784,4602483407068946082),(785,8989294401258658),(786,34279878319),(800,4602343773656676002),(804,17548070436506),(806,64078523),(807,4494186326662677666),(808,17212950832818),(811,2051487104606995819654),(813,65657052),(815,4258024827678390317),(821,54105771),(835,8949636802314815),(839,34274623127),(861,23128775306),(863,64084156),(866,59091645),(867,66940575),(872,13449173917031486),(873,34291182830),(874,34291182782),(875,34291178686),(876,34290130110),(877,17557083483823),(883,8777913827689634),(884,7081983121665035268),(885,215833),(886,4169151857939541654),(887,7298155903778819076),(888,65651413),(890,208749),(891,221977),(894,215863),(895,9997661003594266),(896,199439),(897,31322889383),(898,61962395),(899,32806893723),(900,8988401584932002),(903,19593791305776),(904,16661983364258),(905,8988883288425634),(907,11565310218886),(910,219933),(911,285751209068872729145651734),(912,115401),(916,2300843185038520583330),(917,64083676),(919,201509),(920,17548607307414),(924,65653468),(926,66974383),(927,59093152),(928,188199),(929,17144231342281),(930,217935),(931,4295746193206367394),(932,222017),(933,17556945863842),(935,221997),(936,211759),(937,8847109365790882),(940,1965824610517666308),(941,59095241),(942,8989020060222626),(943,7444104811786046486),(944,7444104398663094806),(945,211767),(946,30256742041),(947,27835850399),(948,33476147362),(949,211771),(951,34290888351),(952,23122482313),(953,11970670339856969),(954,7444245549811274778),(959,3092013497195602152516),(960,17556679805061),(961,7222133280271),(962,115413),(963,29584632341),(964,7786378383466204182),(965,2995146326817305),(967,33484826825),(968,217929),(969,12599194104974),(971,213837),(973,217933),(975,211791),(978,16243347257010),(981,25146769038),(982,66944183),(985,4088064368194068),(986,7516303143849202714),(987,215929),(988,7570346339377648666),(989,276136600307031751799606276),(991,8530454183520930),(992,3912969836582952),(993,15691842407049),(997,51207214),(998,33618507925),(999,25028816327212),(1001,6556823552086183),(1002,33616407228),(1003,16448965138058),(1004,1750498381620848652),(1005,5119507910001701913),(1006,33479277720),(1007,31595798214),(1009,970295055908100901892),(1010,1016519721563463126084),(1011,65382933),(1012,32808217284),(1013,13246176448532568),(1014,27777595396652),(1015,896255139507936706077),(1016,66974433),(1017,2180108357854895044646),(1018,19252869607958),(1019,10313974195424260),(1021,19596466991638),(1023,33484295896),(1024,24202298039885),(1025,55939732),(1027,3418735993172502),(1028,19252876425753),(1030,2995972832768534),(1031,30654171797),(1032,8600684415003336),(1033,66942647),(1034,1921854294739407362602),(1037,28639590047),(1040,65389251),(1041,2199420568770440624173),(1043,7929345685076505),(1044,17552105896098),(1045,13754785077769),(1047,2180107440857894114828),(1049,8318034482592301),(1057,34291184335),(1058,4474265143097881),(1068,34284599413),(1069,17547939893415),(1080,7516303142908893722),(1081,66972847),(1085,34156414529),(1088,13766481484425),(1095,34288008379),(1109,435270907101345798175257),(1112,15828877659791),(1113,66944175),(1115,24202299088921),(1116,5849485163033),(1119,1737170469836129591343),(1131,59091651),(1156,65394876),(1158,109243),(1159,65389264),(1161,6677218756628),(1162,109229),(1163,14595412521561),(1169,51183201),(1174,44911245),(1177,1173121464749014554),(1184,1626381703966952278029),(1189,34274629791),(1197,17205419656858),(1202,66972910),(1218,11557912485416),(1220,4474127646628019743),(1224,66967765),(1225,66972879),(1226,25009615885),(1228,59091664),(1229,31327619716),(1230,34291154103),(1231,33465325597),(1232,66968766),(1236,66959533),(1245,8988125892796066),(1252,24202297252425),(1259,34290890399),(1264,2143215012239865051183),(1265,34150125640),(1269,59093200),(1273,2290824376312674841),(1277,37031556),(1279,124599),(1286,17205151221402),(1298,11758256690334734),(1299,1681757540574412681229),(1300,1803695023932328452),(1301,65389243),(1302,25096042334724),(1303,59091616),(1304,7982875423254),(1318,1903624074043441050648),(1320,66962127),(1327,16448427479207),(1337,8741145934869076),(1338,4583130072620763672),(1342,4584398361429312040),(1343,12185801661065),(1353,19257708261896),(1354,8953903054356538),(1355,2995146319999510),(1357,7859057902819373),(1372,8949346196026908),(1388,2291115287666719),(1398,2995146320525849),(1399,8952246238990364),(1401,4367733418490417319),(1402,2093475991198667276),(1403,34273575071),(1404,7984500744212),(1405,11263473901919785),(1406,30254906520),(1407,11757088458445326),(1409,59078261),(1410,12803062398519),(1411,12185803234954),(1412,59091477),(1413,4582918962890973772),(1415,72237),(1416,23666966573),(1420,23376050819604),(1424,33317476877),(1427,2254040297070268808252),(1428,4258094769580038669),(1429,4582212389222514231),(1444,16036111405223),(1462,66940591),(1464,1736990112672209195556),(1465,1533796807164049945),(1466,66942639),(1467,13766487773828),(1468,4041359189191197233),(1469,4403621339513583778),(1470,121388),(1471,13245351814817880),(1472,30654171789),(1473,17143155482793),(1474,16384951946382),(1476,8986266843046050),(1477,13081841052814),(1479,34290103967),(1480,17471670336013),(1481,4259611841992947874),(1482,4439931887864606383),(1483,21314999447078),(1485,2346778278894571127359),(1486,16309646347919),(1488,5137346045346875404),(1490,3912961640909321),(1492,8987159255146146),(1493,17281662946454),(1495,38401764895),(1496,8671741968487078),(1500,34287499452),(1503,29579114143),(1504,9997661137811994),(1505,20412903437),(1508,6626366317419021),(1511,16311526185131),(1515,8953903051210798),(1516,8668437649640598),(1577,2165429058339360262),(1582,15420046226005),(1585,34288008375),(1587,32939018893),(1588,16860072462989),(1589,4006810749039628455),(1591,11978432912006),(1592,17557085608657),(1596,34291184366),(1597,66974446),(1598,164633),(1600,2183831177381321289),(1601,34283288749),(1604,15766344805012),(1605,8988883283435170),(1607,16105367754383),(1609,12942929384076),(1610,12942389049356),(1613,34291178679),(1614,34291178707),(1615,1921998830070982023740),(1616,12530342776463),(1618,14321487273614),(1619,59091663),(1620,16867739141282),(1621,17556532980894),(1622,31865278661),(1623,34291150511),(1627,1154336520415557232638476),(1628,22967089928777),(1629,11979644804746),(1632,15829951401615),(1634,9997661808900634),(1635,25550747299),(1638,34284600480),(1639,59091604),(1640,8952246253682728),(1641,17552105897122),(1642,49578028),(1643,23101470237),(1644,4602273061315110050),(1646,23380216818244),(1647,40151104),(1649,14169252598336),(1653,34291184303),(1654,34290916539),(1656,4473986359383850527),(1657,13237654550507049),(1659,14677183296715290),(1661,13147877744262),(1662,34290130107),(1663,8988394725660298),(1670,65394861),(1675,2236315609435543001762),(1677,10915891057019926),(1680,12184992418948),(1683,66974415),(1684,20218434833935),(1685,12805221734031),(1686,17548610459295),(1689,2111207811313576452),(1690,14179603651209),(1691,8741766838717096),(1692,17274131786894),(1693,22588495497),(1697,32811104443),(1702,59063961),(1704,3392910798193971749),(1707,65386683),(1710,26887657097),(1711,2273100658525699920039),(1716,66936479),(1728,3811453721503374023194),(1729,17556680574114),(1743,31862131332),(1745,1071499419523797518348),(1746,19662099986966),(1818,16034633436815),(1819,1921998826287517700668),(1822,1895035234691074575),(1825,34290916542),(1844,7894380652082328),(1853,4185967233640484909),(1885,2253679091003568709677),(1902,17556950864097),(1907,127661),(1916,10280714513697284),(1919,4602484650471949474),(1921,19662508932637),(1922,7894104281219645),(1924,25028545501227),(1925,159513),(1926,16103756617357),(1928,8989220839979170),(1930,5984022775561750540),(1931,181021),(1932,4602378543027544226),(1933,174877),(1934,181077),(1935,30255718603),(1937,8388132652801695),(1939,33614573781),(1940,211743),(1945,30256766624),(1946,8738252460667415),(1949,26486067365),(1950,20286903207980),(1951,199463),(1953,8952248132759136),(1955,19253279076884),(1956,1007260601101019797544),(1959,30657317508),(1960,34139075191),(1963,199475),(1965,6626779440683053),(1969,12944407090330),(1970,1737169478684107628063),(1971,2649236786990756434454),(1972,64059565),(1973,19662099986969),(1976,37033097),(1978,14179603651206),(1979,4602061611485199522),(1980,17006517660308),(1982,3885168639929296392726),(1984,17554119163042),(1985,37558916),(1987,8988400770710690),(1988,16317309628629),(1989,65653461),(1990,7614145052117161),(1991,16448965138603),(1993,28664082475020),(1994,19318233638924),(1997,3068228997557279244),(1998,24979724813),(2000,61962405),(2002,17556679805063),(2003,1182643179879889628636298),(2004,51206285),(2005,3392910653373043239),(2008,4185967232828887085),(2009,16447354001037),(2011,45172365),(2012,30659676804),(2015,61180553),(2016,2180937797416389269156),(2019,31058927306),(2020,65383108),(2021,37558921),(2023,14321487269511),(2026,17211602335909),(2031,7895478129950760),(2035,10351839440555526),(2038,17484855935528),(2039,34150109224),(2044,16036109831814),(2047,7472843820673088),(2050,58554541),(2053,16035036089990),(2054,12530342776457),(2055,15828877659785),(2056,16448428265639),(2062,17488091840540),(2065,16448426692230)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24806,get4 s24806 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24806 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c494c5089ce620e088f60f082261cecd1640987f62a086f645c963e4c986b2599873a59847f761695da59a422739883823e882260ff91723fc962d089ce620e08d665ba819a08986f645c914a58b85de1ba8ca63088d7e2c68c81089c3823e88a4279a81c623d83c22388daa25189663398226171900e38586621eb88b23af9f1a1fd965a2ae98013e8cfc26074f471c58bc5398c38223d83c228b8e6253b90d24338d8e6b4948e51e8f461d794aa1b394d240792ca6c18c8622c8a663e38fa211f8e9235895f6510501f0e094aa1b3826243390d253b88f60f08c363078c2a53799521f28fc725787753d1cd4e0e090ce43494ee23d83c2788934235a8fc61bc8c3652a877653782621f294d1398cf461bd875e1db876a0e08fd23fc97de5e382621b386b2163847e3298ef22578e613fcc38207d8ff254b900e4c98c3647991ea22c9e313d1cd8e3d18ff70e08fd223d83c2353934230d80563fc91ba5f7981678882621b3980e1bc87ca1dd4ff30e081f654b900e61488ba6124fd36168f166074f47359826e3d192b630d805635acd6635a4fc743390d21b19e213f0caba59a45c728b8fea17186a13dec6fe1be978d11dc4765e74f4f7179cb623f9cc93d1c75e4474ee727b8be13b7cdb236b896e69c4e7b5c7875e25b97151b0c75e09b86c137dc0866ae81610e0c65a0e04a8705884a9280ce0a50643833f88382190894d066c7aa066494f3b98cfe65543833b783821b59dce4cf48df30d80550e0cee639e8a8669398f63349dce1bd8c0a155865602f838228b88de280857e20587963bb8ef23a8847e37d8d5e2e894720f385020c8894d37dd49a52748df52994ce5bc82620548bd10e0d8ba0e088de3d1857e1e58ef211f8b7a1ac8df65f54f475a296821f09685237c1c67a381f6375952e3bd88de3a1c57e1e5438362e88f60e08e865a397da5b997fd3a1c1c607d8e8654b96a13b9d9da30d80563598cfe1ba8cd26ab8c2227d941a3204e877a398fa57d4e6b7e081a1399cef6398c9d61dd4e1307b82560718a2e3fd828503cc0f22118e4537fcc5235e4df728b947e5f487b21a84de74b28eba0fb890935cc2ce2d9413b28e813935ac6ea78843ab6b483a90cdd7820cd9e05358ca322e88d5e1dd81461bc99250eaca3a0ea99551d6c75a44799163264d5f09886ce0a24d1f1b5877526cc2be26c4cd71f98c4d32fc0224fd4a0f2838a121ad4cb32e887752fbc9ee2838d812e8c26237f4b772f698f12dbc8ae01549f307b87166d245c337389ee27c9f8e16085c22b24b6b69686b92d9cd1e398413b359826e29781392a7c7761bc8a9d2d8cb622d99d0e1169ba92d9c4521159c092d8dc2a748844e77946a733586a5126deb612692f52d0c1c61c94b2f1608d7d2b5cad653e4b2b2ca8dc637097c92cad7c636f97c12c9d9a25af4ad73718dbe5b748d7235835a0d78ad5110c4422c9843610e9c152c9dd7676d44437469cfe1109bb5104d9b2384440f40a8412107840d104c4127424b172ff9f9237380a63c79b3d2bac0b62cb8fc52b5dafa1079add0bfcad634982fd2a2d1de47488c24754a7b0e28b4a660441340a841273c440f760840e7694a0b1e987aa2278055106c41a1dd4a0350c943a1f09435253d44e52149270228839246d6d6578951a45c943d243ca2a3b948eb3018ce235f48df5a796a25a687c25a548d72359d321039d3d235c4361079d2d232cc3e01583c9224d856562885652a484729190e120fc8c207944472e1849510cca0e7e38495106c4321068446105905d111c41a76284426f7441b111844a1069bcd20bc4c674c45db35c8d6a3288e2115cd0b615c43f72d885d904fc3f6695813e0aa482b28f8919176c5da20a84564a0482b6e684266f247d32d08ba11f2d7821cede2e400472f2df85811c9c7b223092251a0c68239f46bf07b899207945c31708ca11a5ca7a15545db2d89cfa75e84226fd459315f93190ffd31258b86fa58f42730ff8bde0fe8272286456b1d2872615a87221ce963515ac72e589456328f9911155c9be33f8e85064c2161d88191134cfd240784f1130de3658c44bf2b6837a77c44a3108842a673449f18a8341124ccba32842f701882f50e0d7aa5e5978a5ef94763c5954d048c41a12e81220e085890f0d4e620b897a26194ed0e8cd5e3588a8a7bb430b329858d04ac12a6b1419b1e980560668c3622b42ff02e8b2e1318b6904ac12a753423f1f59ed507cc4de13b9d55074c49a06edeb61dd41a31278cbe1dd41576be836e76a412b0de9ccd047cae25168bed03bc53e69540c70a982c501ec24204340471358589002c4c2002400f2819939000c00267085e600099c217c8046000800e6704047661807a68380026708a0a28188e6124869615a9a1e17385f60eb83b268286be68e98da689804606e88fe20099ae610407b683800267088e664685f217385f66619a0a68e827a01e40830c4877501ec1ba2c59a1d011c8e6253893a2c58845003ca0627a9fa9) (ReplayFast.packedGroup 6 0x1dd8e86498401f03094561908226186801e1ed41bf3c581bd1d6c7f63c5875a4e247f72618a2e4da91564d8401f3909dce1958d1e00787f51edd36e3c5938d186c64239087b66138f1660444c3130827d171ddda742836275241bf292898623885de07d901233d87121718e163868dd63af879a2b98ec61a18b7a68d861a06f86151fdd36a25d92fd1edd3821d693cd096c1c628b825a5c8827e38c8dd617e901228086a1096d70e5d3875a5d640c308980c21ed8dc209694ce1ed94a615fc7061b3826228b9dce195946615f943d1edc25a52b94f209886ce1ebccd253587ae3418f1e53288c27738932054946d1ebd4d61b3826228b94921be879f773865651b944615fc15215f425b0968dc21cdc25a19080f62618a2e1b5879e0988f1624198121eb87b21f298061cd98191e7c1c65f88b46613425b0968642097457f15f8bd11cdcb9226f8735097ddce1959e0a02f825e5f6968e1c186b215f8e1d097d0123c587123758bb25a8425b61782621b38f1616398223298d063c7864a1fd40c3089887a0308dc243190ca23d8cd277386ea0f5865651994ce3088d7e50f86d62fe8e2215f8dce3ff8f1e25294c20b786361ec85a276840c30898bc621e401f26181c62928a2e23885de07d901233d87121d685c63858e1a37b8f121e68ae61ed8ec61a1847e1859a3618682862778c960308b3a097825a368801e3dd8c0e1e74bc709b8d5a3349dce1b686ea1958d7e308941a02f8bfa37086d60718bc6054827e38c8dd617e901258c91b632797fd2f1c6d660296ce40487123758bb33bd8e852d1c1f640485c64038e1a2189f252c6cd3235f487b09b8d5a23d8cd277386da1ba86563088d7e50680be2fe86d617090da5358dce0548f1e0b794ea05a9c01170ddce334865602f86d61ba8d7e2fe8be63089aae28b81c62618b1a2d18a6622c8b72054887a09f8e32375901247185c26064b7322c8cd21ba8d7e2fe8c226ab923a37385c23c796152d1c1c61b58f8e3e4847e375827e40481526044b1b49598ae6088dce1d68f1e627471b1c687065e54a835de857e5b741bf2ce81bd280d8121ec980516dc5b653c49db45c878a0958a2e0a18e323758b71242d9ee39148df1c487064d843d735683d516dd66e576985d0bdc8020bd40df25c817203741bf32589862928a2e2388a9232a8d463fe8da27ab8bb216d81be3dc489b4e09e064bc48171d89cd11fdd85e53c989e5b996dd1f5c20206a475b07d901918dc26e1d582ad093c6ee7b44227089863e093438315d8505093c3824df824e1d6822618d82ba0e088e24bb8a4e78182025288e426558e4a4fb93ca339897e7be475b09386ea0e0909a42889ad1b9de061c387d5093c3821b9875a1fd897a35386f2093876a1dc881646e91be78848173538dae1bc819a7888c36452919248d8fde48f476b1ce86f2353819a6418c0630889ee2808a6a379424f1d686f20e0824e46e91be5d48c0630889ee4dd83ea242424f1b983821d687f65ba897a0898a2e0b1895e301995630e85963298c7e32188b229995f23e28f8e0709e522de824e78199ba20d96621ec96591d6c3824df838208986e61dd86d61d692ee09583fe7818e46794847e3bb998a3a186525b4475b1dd86d60e086e61d6897a1da91ba46f962e09586ea1ce980e3088a6a05487ca67e893260589663ae88b23ef476b1dd96ea0e086e61da8256781870e3919e5211f8eee66289d65ee476b1b583821ba966205482c664a475b0e086e6607966a0959e06391847e66298a91ceccc622646e708983826b4876a1fd86e61bc8c061ce865242d875a1b393991d6c3821d6935a4e6826228b937e4f7931a0c888162f4886675446e71d786e6663889335a88de4d047f70e094011dadad20e08a2e1dd86d64a5875a16b876a09896422f4476b0e093991d6cf7a5f7870a5e6473b194935a15e931916bd35a15d9345164c5924d142270e085ae43390d21ce8d160898d4e28e93fe39c9dfd16bc9861ce82260e08a2e409875a3908f5a16b86f62f1963e596915659845af089873a5b6838223d86c61b38ab658f8ca61da85ae224476b57689f25e6475b363873b1ce83824a1473b089876a1d6838279a83fe1ce8bc6276475b1da82260e0904e58b875a5e38f4627c86c63918b7a2ad8ca6215475b0e0822641391be46e87591dac3821da937e07d952e4e6476b04e82251cec3821b186ce5f790b217742270e092861da82260e088f60f0873a0e09e6a1fd83fe45c89db54b963d1fdc3825ba819a1ba87f658b99e245c47f70e08aba177914a32989ce35f476b0e0876a1fd92851dacd161da8daa28582ce32447f70e0822635c8fd26b4856e23d83c228b8ff61bd87f65f782621b3890660388162188bd11fdc1c623d83c207d85de7a3952e3298dd65e6895e39942270e08a2e398822653b94260958a8234596da51e932653494de1fd88522764a830e08226398942653b88f60f0948e2d1870e07994d21fdd0ce43488ba23094de)) (q (ReplayFast.packedGroup 6 0x66940a721480a508fc23e07682210f4d6ea1da429b359875e4ad889108fc05a08f86060a68dc201683d2174801e278966a61687ea391847e338895e164429b17483d208f801e01689e262f967261881ee1c086ce1af829a070900662888c262c43d308f805a181801e01689e208f921a338895e1dd86d60f48a2637098620ff8b2a15d86fe09886d60168bd205498b10ffd8b209889922898ba21f2847e62d8f8e3b3916e23098a10f4c05a50043532a88ac2211423f007805a278823e11d96da066835243385b10d4c01e01689e211d823e5b6819a40983fe34583d22898d4e36a86f616c914a0d481c213045b334592ca3539f1638985be29a4477363823f08f84b216c82c211d85d300785c348689e116cc23e12c82ce35c8477007805a2788d4e13393221bc84761dd962242685af2738c7225844c300b932233890066cf88290ffc05a1b186ce479905108fc01e01689e213085ae0ff935a353801e278823e1b184cd08fd0e63428d122518d4e007805a27896ea15f9f1608f948e499942508fc01e01689e208f85c10ffc3fe16c96ea06645b31bd85b116bc05a6b49359130c3d2007805a278878e1e485ae130866665589463448d0a4a18d4e7c58a3e28985c23c38351170d14a3df44c316b801e01689e217096ea47991ea13045c3486979916bc01e01689e26b4919246585ae1bc905116cd16646499a50f4c05a0f4966a53b801e27885c216c96da5f089f27948eee1c58796016801e27885b25b697c2345924a49385765dd8a3e3538c064b28e2635e45b3016981e0f4966a7819e523bb870e00789e2492924e16c84b22759776174877266945d3016801e278924a49386ee41445c3016924a49386c641445b301683d2492924e00789e25f096ea130d9566c193210f4cd8e01683d261686ce6079ad25f0870a492924e00789e213087963bc847e41486f2164ccb262a44c30169ad25f0801e278857648a87750f4c05a492924e00789e21d799a50e8c7a61ea8b6d0b6c3a2310405b01682da0f2c65a3ee42db016822219081da0b083267738656486894e02f877a34386d617a9cb1088c01e27840a722d95fd016c01e0168a3a2788cce3ad84d22a980a507ac53a31340a70c99f920298cce46b921e26d933634f8d0237885ea3a941437048d9e6ff405b007805a37089e242381ea0c9405b007805a27881da05080f2088425f7e487a20c98cce28f8e562c59705050c0f2050985d016c01e27890364eb90a6016411340d8111089c15217042230c981c2289864208882621b38b0238c8dd608986fa097879e535425f2649e8d089c32647081e9088c32647b81eb17a8ed1050d8ae28c83260708b0211f8ef238c8dd638a8ec61b394f219098227a386fa5cb8796088836619596dd044cd5a09b86ea506805b2978a3e09b88e63568a1a0c99f920298cce26a86ea6a181d66cf8bc27c48dce044805a05085d27b141bf230830d03ccd4e28f8cce3e6832501bc8a2015401f06f806e130801e03f88d207a857e0f492ee4d6939a4f793ee35280f107ac4c206f801e07a80fe28e83e616441eb007928606f84c228e89b206f887a08981be007887a07184c20f98d1e097877506fc4c206f9a9a00784c23909286261801e28b93ca4e691564f741bf1309a9a130801e0f98776590928613083e634781c609f8e3217e9606215406f13081be03f88d239083d200783ca15f93ca425909e4e693ee4f792ee352806d06fc4c26a683d2007928628b898606f85b20988d4a1c186b22418e2a1e68ed60b681e916cc3ca007939901bc6ce28b88e21c7806e38a8ba1089c226007914e451942658f8f1607ad3e61c18d4a09886ce1ac8e2a3b5868e2ee858e1a28c9638c85fa1a18a2e26189062b98a4a32a8a923fe8cf27ab8da216c8b3207a8e3d089c01e089986253d95da59c425f596825e59843cb130801e0f289ba28e83e64f58593347877605a964235686ea3618c726fa865216443cb13083e61dd8d1e28e83d200786ea326816a5908c2233183ca0af9b850f2cd5a09b87565df941a6ff83ca3679c111c7ca466c045c309f847e3bc89d516dc9f6383457f095826258f44c30f48dc200794010f4c2260079409097c152130401f196801e08983d216d825e3ee8dc2529857e533425f089801e0f485b63ee864209745b717094ae09886ce3ee87ae16d45c33ee87350f4c01e08985c223789da19088f61c78fba773865602f86d6370948a2469e060f48e85276cfba27648df089801e170908a190822600785c23ee8dc206f9629170cfba170942a53c88de1909491237c97a09590d61c39e060808e460799dce195847e2dc998a02f45c3170864223745c31908fba45485c1097cdc209749db370942125dce2235f48df2ae91c251585c121ec1c6276401f196801d211c8ca1ea9e4601547f705493d91edc4566e1461b1678775030d34a15d935d007c226030801e515864249e921e234928a49b927e23782621b38d4a2119dce1958ef2) (ReplayFast.packedGroup 6 0x2f81763c5819b48a89e105dc0be00780c23718dbe05d8d4e1bc84ce278887a2578ca617797da0ea962905dc01e36f8dc602f80c2617982209381b63298a3e17789e102fc5620078dbe09683e202f86ce03096ea4e540bf02f865209f40bf09f863e0f8825a1b586ce1b1817603080be066876a117425b096863e09f425b09f856e19480c24de82020078cee1c39e063928dfa1878f6e391847e1b9827e0768256096828a030801e27893161fd89820da87763f5895d15bc0c205d92e9117d1de1dc848d0cbd6ea59b41770078dbe15881766b483e105dc56205d429b0cb8e82305423f1be870a5e541770f8829a09f865209f863e030801e10285a211786d609f805a15b82062978d4e42d816a6489bea6ef9b7e17a85ee17285e60909b6a6fe9be66e69a7e349823e0d79bf26fb915e45685862be817669b88226c199b2321456f03087f5141c40a4a5445f15d93550a6c56209f863e0a643376408efe65c429b0a6827e03083e24de87760308c0619481da1bc895e42d935603083361b393950cdc0c20cd870a329825a00787963bc847e2de93964c589e24f68d5e0c88982240886a75443e70c8860d0a6c26e0a683e303094050ead82246c86890cdc57a4c5427f0078dbe15880c209f83aa53c946650886d609583e25b6948a0cd94cd0f8c0c209f942235382560ea94660f89476345902664d85761c593265298c0a53683ce141427f0078dbe03083e6158827e11780c253c9ad2030948a03094a651d86fa2758ef211f8ba2533427f030856209f445f0ea87750f9c56236394f10f8c3aa0309466522947650886d615d86e50eac01e36f801e0ea83e20f98dc635380c243190ca529845e64d8c2a3079952257445f1b380c2016948a78195b2391856e11f866235894cd0f9c0c20078dc653c43e315883aa03082960f494f10eac0c20078dc653c94220ea80c20078dc652986ce363948a33b9ad251d8c0635390c601686f23ea895e30894ce0f08ca633184f20f88c7e2d78d2a402901611f8e9235895f650f43e316786610eac01e37180c2508827f35c94f1030c01e36f80c1096ca2e278413b23480fd030c0c2096813a09f829603f88b23c289e228e8e42528995633993521dd8d1e09583aa4dc83364f443ab28b801e26088e209583aa5e081522148e2a38d9e523cd9e0621c87b24da43ab293936e4ef9e060809ecd096cf0a278801e26088e2030827e0a5939e39095da03f93ce4a288d24fc87da18f8a4e0a5801e7a8889a1f5938104ec27e0a580fe3458d4e28e98e232d40c3030863e03089ba1ba8d5a09f82560a58a3a29483e64f58d861dd816a2348c5631c866a01592ca4d089ae25486a60b89eb5030c6ea09f82960af8f0a2788d5a28e8e7e29d8d8625183e609698e204e80c20f8427f075827d0cad9523888d7909fc32a18e827e26e9a9a4b482623c289e228b93d622c8a3a39094a24d492da4b892de1dd87b2214998a054974109fc27e1a183aa117468709886ce3c28686278445f09f86ce3c289e228b801e2608e421178f161d6936d117d4a23908d4e28e926a49d927e4d4927a1dd87b222d978615d83ce78a9b463ce8ca63a78d7a2f9845d09fcf0a2788d4e49b92d207180764d885de4048ca63868ab611f86c61bc932a09f468752880563538a3a363993603f8c2a3078c5635e8ca616390ae654463b1ac832a3c289e24e7928a3c5938239093ce5b9863a4c7432b1a396ea1a386860ca92f11a1c68e1a1825b5ba83e61dd8d1e09686ea1b697220af99291a3c6a20f9868d1a8c6a226e9a9a1ac93d63568a3a0f994a20668d1e06986ea26b8d860b982ea4498c7245f46b36a692f11a8c3e604e83e33478d5a28e86ea1b68d860af80fe31c9ca904ec3e61dd8a3a1a8813a0af80fe66683e21a0893a29494a231986a658846a31a183e6096c6ea34787763c28e420b7816a5c8825a53a9c011a3c77603085764b3905a1a2c75e22446873c289e119ad3e22428899191cce2134407f01f875108fc07e08f462f255862d0d4c7a60d4460735986c112fc06612f449333e8491174ca2e1a845bf03599f5164c09e4cd457f23387e1158cdc6007405b348805913ccc2a3078c360158ac9130d8f63078c2a6938056160448f3539e2111dc36e123423f2b99a65088c71a5cd41df2b69c79075cdbe007c22208f8e42486801e016937e4f793ca4e68a32076999e4a181c226681932af8b01007c01e278823e28d8eb616484761d884c20158a362688ce2667902207781d62a99e4e2858191130c19630f88d225a4477486823e51782be016857e130939a4bb823e2688a3629b88d20158eb616496da08288e6294805a4f7909a50293ee28c8d4a11d8e2a2e882861dd81c230184f21588cc219187d268b459300789e208f81da57e8592363805a502459308f9612130823e6538e4201693de4fb935a4f28a3230499723d0847e09f8b0205485aa4e644c31b188ea3474477794871e24a86690ffc26e359875e4ad9036))) (q (q (ReplayFast.packedGroup 6 0x2387bd169c04e058459356e959637195b5162c9fe495920a36f924d0a6cb360a644d71d998c50fcc1360fc44a74af92a637192b9106c4a610640177d080150dfc37e0d99d4d10fc8023e043db2508d3d08fcb4a34e823d025cb4a18b86321908819005c0160d580960f684d674f9f5676a8c8620d843e04344d70f680ce12b808602580160d5810210fc24272a43db0259afa0259db20689cee005835e74f837a76a858a7678d9e0d584ae04b81620089ff263192c1025c09658784ad0dcc10e0dc85a5025c1a212b812e7b880950c2c0ce02183090dcc2426a84097005809674583726c740970258c850bec2fa6ac837e74342fb0dd83726c54097025801601184ae0688c7e16483da7449d0670c8baa2b784d61629d021e382f90f6c4ae31f80160118356068812e0dc858a6c28d9e1e381622d280227fc834a5b695a9025c01601183560689c6a31f40475b883720d69ac5005c4ae01180166be803b021803a068401701181a212b812e0059ee26c7401701181a212b812e005840a058805e021809e6ac9b1a0f68baa2b88095005c77600580866ac843e6c645a70909c7d162c532381456f23c98e5131c7a62db43f314d9975011cc7e12b804632143df2179da1011c56e05a80b616481a2102800a73b9db201983da3969e7e6949fce70f84f676783de72a400b10283f200280467159d16131858a01986e20f640472318e7679f8e5e3aa87460119c310fcddee74488c601983f20f6400b102800a7419d162b78baa79e88c5002c40a06880660f68e5a3979e7e3ab88c60029dc60f79cc5161c586733456f15b8169161dd3e10f9d5115bc40a15b85861699d3e7339d527559c361d186e201145a7102859206885a612c853216c9cee7449d067459d022ea8ade1e39e9116cc4b201983da3978eae1629dae5d29db1169c1a22d2834a0088039161c40a0689c6a74f9cce7549d561d18e5e3ab893e7509c8a0f7c53e04b82a60f7456f102839e7339d525d29d55032c08603242735e78d5a09c45631458bd60f8445f20184750f8c466786432f2c488c90a4cb4e2f588960a782924098c4d0c7c2420b3430b032810a207883232b427f2c284863e1425b2c19701094d29a4ac8c124b0423f34b9abd089c76e30e8edd01fcc9601f422308895725638712556422355d95aa1ca955d07bc22207b953e1be9539088d576550872255741ef1bf870a55641d728e9771070d2d64d3817e4ea419b4ac817e4a641936d99b8a23f9b9105ddb8610e9c7d030dcc21ed9c7d02fc01e05493a501ddd167048422763405b4c080e64e8401f05d8d1e15880be01681ee095817603080760078d4e345877636a86f61d99b4a3919e5211f8eee66289d65ed401f016825605d80be00780c236f8776064985e1fa8222391419302f805a07b81d501dc0c202f805a01d887a27881920668ce207091b208f41c30168076781870e3928dd637e8309066ca3e35380c202f821a01682960b0801e267874a1dc8c1a72c8daa07085ee7bc419302f805a21e85c101dc0be01681ee00780c236f81d6064827e5f1405b158819a353807665780c2016913e066807602f962a089963a3c589e2338823f35390e67c589463448d0a2444227030805a0668d920cb8075066c562016819901dc562089805a05d80be00780c2580914244f961a1b58dbe59b902616c963a278965e1bf8075089c05a05d80be00780c23718776586962a1b5827e1c2921a278965e01dc1c6089405b05d80be08680c2007805a3718dbe1dd86d608f82161d8881627d8252285807649492564ff831e278858e3298e56360825a0ca431f4ff8ce21339f163958aca096cd1a0ce97b108fc05a6b4819305d87760078dbe37180be26780c27a19252495982207d81d661782623c586fa2788a3e338823e16693e228c8ba20648e2a38c81c23b18dd62fc89a6185861e5498946169831e03886020f18b862e385da1258cb508fc1761dd86d60078dbe37180c22a087963bc822311f998a4f841d700781761dd86d636f80be48689e24f881c63fa81527ca405b05d801e030805a3718dbe1dd81d61b68d8e0888b29075c1761dd801e37180c2096827e5e581d65e2826208f97b66628e2a38c8ec6375830909fc1761dd801e37180c209f83e208f86fe5f643e303089d63bb8ef23bd8ec611f8dd60c297da2e898090c2cd4e02f801e2678cee07d90127a3861627881c21698a3e7c58ce2401882a39587a21f3802e104427f05d87760078dbe37180c2088c22261789d63bc847e2e898ad096c17602f80c201686ea48689e20718b6a2ca81761dd86d60078dbe37180c2608870a08993e1075c0c207597c5066c0c20c2417715880be05d887a066417705d93fe1bc827e030801e44f8dbe59b8c2235382590eadcc61389c950c2c1d659b427f15881761b68d8e02f80c20078dbe257985e3298ce21b3826216389e1096c4f264d41770078dc602f817607582621b380c209698223019322257830a278425b) (ReplayFast.packedGroup 6 0x61c24a1a640eb04682ce0b1821a0a5818603a424b0929cc1061c1863808df1175d34e007929913dc24a6aa40b711580b613d86e61bf44576ac84566a044bb12e917d00ec03a12b45931758f49161dd3e75485861649ccd185d2ca1c2436735f8cc613c40cb03286160d944f72ea8d9e13d8299164c0663ac400b12b809e00243671648015055c1560da83666c546177d080ca12b81a204b866e1859d3d19bc0ca12b81a204b9ee20cbc0460cb9ced136c2360b342b71d29bc1032cd7e17d8d7e13682ea03282b61308686164c01e4c042b719b80cb13680ca1c38672164801e1c882b64e945931c382ea35f84c216487220adc2b631e470f318813119cc6721c8870d19cc0ca19c872331d813119cc68e0078c7a17082b70c49f7e1c88fe60ad835e74488666e742b76c688666a0420708182b519bcd7e3348709170d88261e8dba61f44df4ed93ba36e93b1136c0ca0b4df4212a40cb032846605a40cb03298d235f40cb1df82d23198c6230285a203289623078c3630a84da2cb804a00b8161136c9626418d7e28f8ca663384da02181620129951136c12a210868600785c1032d21203241c326f884a19c8cd504cc12a0c78735032c77e0b48c621a3870a1778e0a007812a02180ca37d9f9605884de4f0803604c83626908a7270d82aa07042d3136877e168878631d98f61028d7e33398ce0b480861b3816219b81323558be11e1c4da1c3cb1a31e44db1df85a21368c7a1c38d7e1e188ce0158cde1e34787102990635f8a3e6338df60b4470f177870e1c244db1688c7628284da1e18b8a1e3d90635392ca27b8be23ae8f0201281611e1d2ca2bd8a8d136c4da177477f16581691dbcb4e52f876e0d2477b148851a721476f00d90263eb476302196ed1c8c7226c4475b1d687611c8dd0a0d79d4913eddd675184fa711469b77b9d5213d9dc1077c1de75243ef0fb9dea71384fe76f44771a69b1d10fc0d67ba42d304a843e0b49dd2775974a6c342d304a82d22bb8e6e37a87221db9de620084751dbc6be7849d8d1d8c8066c3475b1fe87fe6c5454f2d38bd61458c660d5a0220d2854e18980363eb90262839f9e3134753713836270c474b6e7836270247472b48ada74446c31b09de51cddc7e722836272f44df7369cce1379c31139c4fe1399d8d111caf6111472b76184ea76f47236c69b1e3e79b1510fdd127459d0e6ac843e741471b59d967e370967919bcd7e33283a207c866e466918a37091811c4c9fa28194fe806a01e033810a0828832376470f04a86ce07c466f19b8b2d1c2cad62c9457b15e9bc1187dc126f084e26f344db07c83ab136824a0ea43130c49dde1879c0d0fbc3ee0de9b1e6a584fe6c243ef7459c3213f9d010dbcfa60d083460fb99fa2a59f4904ac36e04a47077149b5e1159c311bfdd0277086fb1159bfd183c57a183845677b84fa71446ef36999fa2f646e709280c11b8d9da2dd46c37438426761436f1b083620db9ab111dddee7799d127629b1a7548ada11d46d72b6837a1e184bd1a6dae21a69a951b0dd0e6c5835e75343ab0ea9c89136c6d61b09d561369d8d1b5dd7e77184e2750400f0038a5a6318db225198d51b3d1022339a69067d942067960d1b0c4f613a9d311afcbaa2fa8f9e2b89d0d1a9c8ae28888d919bcdce2d687e618fc7ee236461f2189dd1183dd1613e9c31179dbc21159ccd15edc1213e9b5d12ac4aa1df43df7428456701431364f88662179c01062c6222d2a01e7149b1a02c888606241f307c9d5674c84ee70d41f30c481f21389c550c4dd8e13e9c39077dde213e9c49005c6a628e8d863538d5a35f83120058e420f78c8e23485f676a81a212b9cee18c860e07a85462c384b237d9d3e70f9da26be880207743df00583121a98a3a3618d5276b86a23178af619b9da61e883de43f44a70b09ca90cbc35e6be42470918d7d0c4d2121a98a3a3618d5235384a635f80163238e42234831232986a2302857a232832e336861e179863d0c4c6a61298c8e2348a3a3618d523538d7e005860e0cb8311183c1a212b81ea11bc12e7b883c50c4c6a61298c8e28e8d8635388d235680162f386323138b4e0c4841a11b860e55043130c48bd91a9cd7e33486a51acd5de54446a735f86a2005868e3078c3630a8247015995108cc24608c89711a3e03a1a38dc637095d51a3d5ce36f95d1129c6a2129868e00546a30b882ea068468f30f80563098b3e6548d7d1a1d51e5448dc6546466b1f095c118fd59256995965679902566463b0ba8bd62cb44a715e8b960dd8d4e3618a3a12946330688bd639a462f0b88dce16085ce328461f06884ae14e812e185dee2011457b4a9929a15e929111bc09a11b816204984b9183d55236f9555179d51e36f95210ddd2be4b08dbe4a9435b0dd835a0da9d0d0dddcce0dd9d4d0cbc2e20cb45df2ca97ad11bc46e7d945db1ee81590a7c1a65c7829d12ec4ba70e84b670d44bb12e882d170d6ae5ad96aa5af99025ac41eb2f58b4e07a45b3)) (q (ReplayFast.packedGroup 6 0x1ec03a01e849a02bc00a027cc0605a40972df872e5bd40830d69d3e7d59da9011c32e0119d3d01ec00a00e855e01ccc061dd9eb60498ee20cb88d6733406730185a1017c5825bd403b002803a00540431d49c3500ec00a31b8131005d302412931637085ae4c740130028c7231b812a171801622180121cd82420b2810e08989164fc8dc24fa40177559dea0d89d15004c00a31b812a4ea882601e8735003c2fa73b9afa0de9da9002c00a0058386004805e30e800a00386320198c8e00e829239e876a176401700280122d382e60058c363078245005c00a004800e2d380160078072106853a0d2804218e84dd01cc00a0048b4e00e853a02e4067002839e002801200382e60198c3a1db81a22bf8365019c012317800a2d382e600e853a07aa0167e7804227b972500ec00e7d081a1004c00e0028c7e004841a12b838a2bf803a017c00e005801e48484dd004c00a0038c7e0e78012017800a0038c7e2bd803b71a83a22d282e63119f0264d85325a44013002800e31f839e0038c7e2bd800a00e805e002800e005801e31f9c6a0e88b4a0b9816a0fa8aca4ec93ba35f8cba004405f0038c7e00281a20e2809a2bf805e1698b4a0b98c4664d8cbe7fc405f0038c7e00281a20e281ca0b98b4a2bf8e8e321805e0258a79017c00e31f800a0688afe2d2801600782e60e893b24ee8082004cdba4ed400f003838e002400f003800a019850a00485621538b4e057876e07a85523199c0e0d29b1a2209c527e780ae036805e28480ea0aa40130039dee00280660c59d126979a6214285a210284660869de631e8b220589b1a03280ce80780122d58b52017821608280de0098832101810e08c867d017c2c6730400f0028066142800e1538b4e1db870a0d2804218e400f0358066002850a01780e201c800e0fc916206b81362aa8b562d484061d3867e09b82ce08d862628186b5003c0e201c8066002850a02799fe00d800d027c0e201c8066119821a002831614285d6061862a0fb40730198466086800a1428fa665083420d18022036800a2a5801a31ea00a06d89ea27b9f7205c88ae1a988da2708661017c066035800a14280ca01783f24588aaa1b6991d017c0d60198466086840a0028316142805e8078071017c0d6019846608680ca31e840a00283161428aaa2d58b520cf809e082802601780921018f560b19c7e7319b8672d8baa21a811d082c10a04088320829756361a00a27a8dd9027c0d60198466086840a002831601cda826ac9b1e6c580720278e6d01cc072035840a0cc40cb0028066142801a650a01a0d083460db98ea6c798e66a580da2d498d603284fe6c284da1e0421b002806614282e62d2862231da0160e880222bd97267dc83124ab819f00793a5062db126c79a96221825200793a9035c00a019850a168406701982d1020d7261258ee62cb4067002838e020816a7628482744840a00285960358c622d3815e3199de60d29b1a77780ae12f80660de88063fb40d71658482744840a6979a620029dee0359de631e8b220589b1a53f8762807a01a082883205c41630de86d6348870a185812334590b5035cc760629ddd020c00a0e3808200285222d380bb32f834902dc01e4a44083002838e0208c7a00280b614780d604985a21b39942637819e02e821604885d6061816277a837a74541876868709058c62a1ca837a73684ea7404123002851e10f8a5645882e615b9ae26c7817203284ea09240cb1778d3635f40b70208c7a002816a120859602d94fe1d8a01e80680861c4820a20ca00a36189ea05c40b700280b632f800f002849e00340b732f840a02d83420d28b1e17580ca77a9d161b5837a3488709032c40a0329c4e70c837a5d240cb13984ee18a9d7d02dc4766c78e9a027cdea1af408358787760028396165803b32fa015002c0b6032800a00e83ae12b403b00280ca00e83ae027403b02d80ca00283b600e400b0029d5202d9d3e03281620f181226f0844a020412302d80ca05883c6026800a7549d3e0d5925a74c81227c19c35058c00a6b180b6005801e03283560ec8585051c98a20f400b02d800a7d084ad04bc7b24e8400b0029f42027c0b6032846e068400b03283b202d803a02d80ca05a8186068812e2e68b96051801600786a20d590764e893b24ed8dba1118d8605893ba28f809e4e989e20ac87b24ea9da230d8009061c0ca02d816a10281a204b80160079afa6c69ab22b88356514805e05840b702d9d52032859e1dd866e0e985e502ec48235d40b708680ca166859e19b867202d9de602e861206185d502ec3a6703859e1dd859a0d59d121d180720ee9b1a1758aea18388063199ddd02dc0ca167867219b80ba0e980b5092c4f66c240b718487760d590460ee80b502ec66e032821a0e9859e1dd859a0d58b621d183ba11580ba31983de2018aea01980626e740bb1c180ba1d190461838baa0a698a6364824919cc66e03283a612a466f03283bf1678169092cd22177421b0ef80c9) (ReplayFast.packedGroup 6 0x16c40db033853a811864e38b85b2074403b00e8656025800f32283a200482e60028c060479fde0039e761908cd20068bee1a9403b195809600482e60028bbe2d38c5630e803a7f7800e2c28161034cc8a0e88bfe2fe825e0348e5225089be65686a5025c0120b9800a31483a2037800a31483a20048b4a0b98e224ff80120b9800a31483a22bc8bfa02589e62d28e2223b80da08f40df0478171036c39e00440d31608bed023c08e61e40931938091032d9d22569a1102bc1224b2409303389c60d3406f01b9a81023c10a23088ba61a40870e19eb5005c386004c0ae0028012316808607480ea00540870028b0a021808e03483ae021c0160028012315896230d8c3a3148c5a2ef808602483c6074904a032829e1848c023ae40cb005801230e92fa30d930e4c5800a3158c5231680ca7c78b6a0369eca4b140cb102930a032409300280123168c56005896230d8c3a2ef82e22c28eba7c080de0a787de02485d5037c016004800a3168c3a30185d603784b903ac0ea037cbbe30e83fa0ba8c562588c2a1ce8e21034cc060c640cb7699c4a7768f06752404f0139109024dc8a72a84b67254083024883901bdae21089ab1005c00a301801600280123168612020801201b800a3158bbe31480d2070877600586120328c5a02186560b88ed21ac865a007942e5ab96aa5ae8b425ad40d3002801201b877600586120328c5a17781ce06d9bea6f084b66f340cb3168c520218c562ef81d273d840e0f1870a070825a1d696aa5b28dc25b1406f0028c060048016151800a316806e020c0822c280c9020c23a074406f0048c3e0158c32002806e00280123168c5202183c67f740170028c06020800a00580123168172031802608b84ba17540cb02380c9020c0160028012315803a30c806f0b88b0a12588ca05c85ce124405f0b38155013c01e481403b1e987aa01b4017005865605c4017004800a3148c5a0208c0600e801630f805601340171dd808211e95360599f6201086b235b801e11096ae0548015013c00a2ff8bbe0ba870a3738c56314854230f8c32160805e34f89f625289c61ac82ae0b0801e7ef9cb900ec00a0048c5231680823018776315840e12e871a30f9fda7ef4013002803a00482ea0478c064d0804e1ea84c614f822d02ac1160e88bca0ba8eba7c399fa11a40471439341010cbca09c4013010835600e800a0048472011925a05c80c6009808e02a822e12c865e0b39b866aa9cbe72282f672d40430108046004803a00284722c2831a02380867f740430028c722828012011810605c40176fa9bc20bf9b5d004c046002803a30187760048016010800a30183c629f865e3228bfe2f282ea0348d5a0c780de04d822e14f80ee0d4820e063819603e88d903bc17612940df0e88dce037858234f8f1e36089425c288d9037cb5a207863d034c2ea159840211880ee009804e0348dce20781323c740430048046005800a00e83c63018a7e1dd81b60c79b85005c04600480827f740130028c062ff804600e8bca0ba8c7204580de3b4801216683e22f7822e22980267a783ba2e7818a175857a077905613e4013002804630185a2005803a00281160048041037c11630187762f280de16683e202e81b615e40df30187761c2812a29f81b60ad4047002804600e8c6a28280de2e58171037c4722bc8bca0ba831a00989ca05c8b7e0f58ac9011c172011803a037800a31b8b922e58371059d9ce68f843a64b404700e81720598046037cb920028c6a2e582ea3b49fda5ab80de65696b671b96a9059cc6e00241573d389e1031cb0a30186560c6408705580c674f403b00e80860028c061dd865a0b39621058ce22125862d00ec03a0e9803a00284860218b0a31b831a00c81072c282e22fe8cd237385ce34f89422d68e221258491032c3ae0c640c7055837e6b1409b6db9c0223f9c15021c00a00e81ae03180ca02682e230192ca1dd9b0602180563e581960b19621032c0c606b83a20324087021861e1058161031c00a301877606b80c6177808615d84dd031c1ae156800a0418c061dd80c6588409b026816506dc68e007815217041af002803a068c2e2061c5ae05cc4de007868d058dd321329d8d042d87222d9885032c00a12e855e032410712e855e17740d304188da03488ad00ec03a042415f0f68b59049c002128992d00ec00a00e859a049859e1dd816205783aa02e416300e859e002812616681f202e877600e815f19782ce01c40bb17780ba16b41332d68581049c3be00e411f6c192c9042c0e200240eb3018009038c09e07440d77439c0a1089d8501edd0275f84226ff40735e49b8500ec03a01e80720358499037c70a7f68b925ae96ae23096a9036c0da1dd40d70028bfa3018bfe7d487767db80d663d871a02180db15d9301035c70a3ae8615032d2ca6c180bb46291823719191021dd3e75b84e276c4073002803a0208c6a282804601e8bfa30180721dd84ba7ad80867db816e0428b922e085de34292c9)))) (q (q (q (ReplayFast.packedGroup 6 0x198017010803e0b1826228986f24cb86ea1b180162968d4e02f816a0a2990e38a9e524b5975e0398a3e4c886de5889b7a16b8c5a0f3918236d91a5039c9e23849271005c2620108a261bc932e1ba803e1b180be0a28e2a79492d600580df190817102ec6ea33f864265540175d780162049481010c6ea00d8042098806602bc1da28986c61bc932e02f828a11f8f8e02299be41b90764e9897a24c87ca22c93aa4c98c3615f8d0a6c18b8231e408b28980ae4e98a6601ac8c24e8406700f865a05c40431ba80361bc932e1ba803e019808a0b380be05a93ba6b4804201a9b7a5889b8e0f380b9022c0661bc932e1ba803e19582ce4ee821202285a2588406736e93b649c8d92264826228986f24cb803e1b180de019847e3e3916e4e987ca23085d64ea8ece4f140e317a8325019c2622898065037cd4a0988a261cc8eda38e80670a18fce01940cb443801e48240c75fd801e55b40af25e9ffd024c2ee0ba8606472408b7c786e1019c06627840870218c4a01540670988fb5010df1e04f896e1bb403f010803e00799a9010c0ae3538e4202489e2102803e1ba80ae390808a010815228c94a200786c60318296095806626e93d605a88b2032828a38a8e367948f36037812e78a40df60b975e5fb40c700792726a68031022c04200f801e02b86c61ba8d4e3908092278938603193a1010c0ae528805600f801e1b1804261d8e9635386ea390987e60a8092619899609889e21f688e20378ca63378cc613c99365fa858e02294b66a69645037c0ae52880560108d4e28e8d7a3958bfe1728411036c7b225f87da0cd40971ec8a2a02540672948a3a35382765288922036893a251804a01492ca2169f4d00fc6f205a80660a580fe1dd86ea02b94a2032803e1dc856a069819a4d09b627c78c663159652710403f01980ae528829603f86ea2948a3a353827632d8c3a31c803e04740cb1bc80ae3538d165b687ba0329935019c06639f893a1ba80ae35386f22948a3a1a0869e2518a7605a80cb1bc877602b8d4e28e98e231980ca35e40db3538a3a24889464b2995630a8c1e4ff8329019c0ae28e8d4e036806663d8cd237f40db4a392a602b82ba1bc87761ba86c63638d4e5288e426b481ee024925e4af89e24a792b2009929a48b8cee23881f629187da15d87963a48f11024c9a23388091032c5fe0fd40af02b83ca02b80ca3909a9a00786c651586f2362932e067927227880360318025034c0e61cf9e1608a401325f8011032d2c202b80ca196925d032c0ae39092ae009899a48788d24ac8a4a1908d8a195929e278929233d81f623887b2039893502bc37600793ba4e980ae278994e4ea933222c86c61bc8ce21dd815265b40af390802600793a628c88e21ec80ca6a6803204e82564ea86ea1bc803602b8775032c01e4e98e4200992721b186ea1bc80361dd80c7098809902bcd4a054809f22d871e3ca9e29026c7b207185d278d828d025c7da3f2409379384d1022ca4e0808cee06a975d021c7660b6406717b9db9017cd0e005404347e801e43e403b592801e54040374e1801e4a840334b5801e4a340274e8801e4aa401700596565fe40171d08015008c61209a40175829625004ca2a182400f6a79a8e0d89a89002c00e0028016004851e30185a2005838e00440170048016003855200880ae05c8012005800e00886426504023002809e004800e14d801615481d2008833a135800a00980320318589009c0120b9800a4ff8e21008c00a003801214d81d22c282e615280166608ab20b685f217d81720028c0679d882a196805d005c012003800a00580e23019739003c012003803a00280220e48065008c012003803a0b9800a00980228078ab22d380dd009c01200380ce00e800a008a01a19380ea38b9a760748c0608b4023004839a003c0220028bfa2ff800e00e801200980ae05c40272d3a0224ff95e5008c00a301816a00380120b9800a061800e00482e60028172036800e05c800a301877600e80121768085003c00a301816a009800a301803a1688026002803a0048022805834a2d3800d008cc060088036031822e07440270028c0605a80120e38b960028c0600480263228386192815a07440272e5800a301877600482e62ff803a31580d22d58386074816654d822e2f780420099f721a9403b00482e600280ee00e8012026839202582e6002808a53f8762270864e31c8ed20068925022c03a002809a09f80120e485220e8850a02582e631c85962ff8bfa3b4877602280ca049809204389be20e8b56394409b026800a00e848a05a409b004803a148850a14680960b9800a31c859a165877603b877a7f780fa3b4809a27840fb0358ace01b807a01d837a2018d9e70c93ce22188264fc409b2ff831a79d864233480a2173809a59386ae02f822100ec00a00482e600e80ef05c8c3a036c3a2047403b0028c0605a800a004865600e80da0e88bfa30187760b98bfe37380ea0599536024810e3348f1d03ac65a) (ReplayFast.packedGroup 6 0x23880da36586923da8eea02781fa07f8f1a3ca8152052814e377880a3f6886d004c23a4ed92a633a8e4200980122a785aa00d826235093a628c906e045825227888e207196323d4871e4ea88d2069401339080264e992a641b8a3a00f961e02f809a2f98bfa09686d24e1921a32689e265681f2329818a07180126dc95ea4ea85e222c9e6604e8c2e1fb8229096cbfe4a980be5878e4200f825265681f270042533908645026d2a64e98e420098a3a00f8d7e3618d5a00d86d2098809a33889e1055d072007903d01ec07a6f4841e6e8407701d815610a841e6ec420b6ec845270441477479c1e1139dc1035c0d6051842a082424f70b9dee1139d29092db5a6d5841e6d7420b1079ba905dc1761b041470519bd905fc85222e871605f820a0a889d224b888d025cbe6025416f05b8e2d004c99a004415f340815d091c01635f423f26d803e4f58cd203d81e235f961e31c816508ec01e08d903a33481e108dcdbe08cc01e4af41e326d803e05a8d7e3ff8d520654107078810508bc3626b2405b0169271000d0660009a5e10999cd08ac89e22a82a628342277579d1e0d79b2d088c8aa229894278f421f569802a62540231d78021086d7f600a955d084d3b200a92a5083cace1439c19082de523e28e4e3a29002247944907cc9e24e887b24e9406b01a93b107bcc0a02541eb60d801e56141c307086b9008c40a008416f102816d077c40a2eb41d31028301073c3d21dd41cb10286dd070c40a69641bf102979d06ec40a7c741b71029e7506bc40a0c641ab1658775004c8b61ec8a2a238801278a8f2a3cc8ec217e821e58c41930de9d91047cf4e064842a7269c5a23f9ca5015c05604741a70158431067c056373419b0158695049c05604941970158e21063c056414418b0159951048c05604841870159b0505ec056160417705d9d221079d9905dc45210b9ce1055dcea1139be1030c156030416b00f8aad059c2ea0b8887e06e41471139ce1032c6f64ce8569015c0561ea8ac22b18aa205d816a0c184f2353934264d86f60328166007802a46a91fe47d912e0808145059c1664458dc643c417701594a205ad07643d816705990420324167491805669392160079119058d87a00795b5056d83a0079589023dd660d79b4d019c066023415705584521139b8d055db761169c8101cd7927cd807104fc2560a09ed504dcca601241137189cca09e9b9103ec8fa22240933298fc5012d39278e890d00ac04a00780fa00a80921a2402b007802a4ee40fb012801e4e1402b2988d9200a8171034c24e1dd404b29880fa034804a00b82e20ba80163018a8500ac65a00a40d300a81da03440fb00599ae00240d3034898e3488a62005800a66b802a2898a4200781162578cc604480fa3639ad264184f227b934266f93a64d9934e19483061bd88e24c093aa21490023e28ec619d83e5044ca6200a801600299ae0348d222578cc6045801e1f181123639ad213c92ca66f80264e993664d386521ec930242d8a8e1aa411334880fb2988171034ca62022c01600299ae0079dce4ed406767193a100aca62007801600a82ce01995ee7738d4e641895e04289ee32983c227880d22158f622de8dee3e3813602290020c193a9034c01e49c40672989dce05c402b005802a2da801e4cb8016298800a1b4803500aca6205c8a620058066055802a03e875618d998e252813d00ac992190801609b801e1958d5a044941a00a98925e992025fc96b604f81f603489be61b402b09b80161908d5a506865600781c6056816200a9881058c01609b8d5a506801e298872641d813e26f93c500ac1f600796ae00a97a1056d1aa5fa813e1c989be5f9402b00a873d055c016019801e4cb90be4308cd2044813e35f94ba52d89be2f9815252c87b223088763cb8f8e4e4413f0058cd20f58ffe25d4067007932e0058a62019800a1b49529019c066007932e0058a6200286d247391ca3348d7e0458ed22fe9832373982a0718f1e1c99825019c01e4cb8016298806504dc01e40497e904ccd4e04240670199495008c17a00886b9036c8b6036412f0e6830904ac39e08f4127005848d048c01626b409722d8095045c016308410b00584cd041c01618040fb2b1835103bcd5212440e300f8ab502bc0160b540671b48009005c06600f80164ae406700f801600793b1005c6ea005801e37180ee01980ae562955a334865a19585560389412543957e28781be55e40af02b865a03e40af02b80fb00580e700780bb37192bd02bc6ea005801e03b80660398d4e1bc87761b18cd219598f61559a4e03899d62878c0a02b80ba0f380fa15d801e1e58eee3be8ea22e9850229983222fd951503ed56655887c255a40bb503954a54e954606f9509019c0ee35386f21dd8016371801e1ba96da3638d1664d80ba5419326302958a554806609987020e095c103bc01637080eb00792c1039c6f645981ed02bc97a2649415019d532010c3ce55440174a986ea00d826200580ae)) (q (ReplayFast.packedGroup 6 0x4803a31580fd017c0162f992ae40e92b2063805607b89e1003c00e02c403b02c906e015803d000cc3a0008c85008c0b64c0401b006850658782c61ce802200582e20ba8071008c016045961e13c80567d080c1006c01600689ba28e93d65dc961e3158c720598055006c01600680220a582be28e80fe1a08c565dc4023005801a0078d66409816a0708ca60af941e589945e07d946200e401b005806201b801e4ec899241b82ce0088032095818e00689e201793a64ed81c63ec819a01a406f0b3806e4a9400b0b3800a01bcb6600792ba01b80b9002c00a00d406f00c801e4ae8d6619e85d642192b205f92ad002c01600286ca03d801e02e92b9016c05a5718dc6567406716b8d7d016d5ca007988d004c0b200482124a98fe24ed9a9a006401300493ba0848ce2038401b01889e20718a2e41b812604886f608480064b581ce017813d001c0624e192a64ec82124b580062788e121b481c60248f65001d3b236e81324ee4003001805a31c8c6e2c280020b8808631693fe065864200693d605c405f02f92a5016c0060059f41011c8be2309845006c9462509729001c77e001400f0078065001c006007806e0034007017800e00581aa4a980be00184aa0928c5a31c80762b382220284007016850e14581aa4a980be00593ba05085164ee850e06a92a602f801600180ea367824e1149bb1001c00e00681aa00188b2143805e2138a5203f8a3a0858f265c58a16072401b142850e14581aa4a980be005859a006807e1b4807a31b8c72011407b001850e145801601e983e16e8f4901fdb9e6ff9bc27019c1231c8c763678b620d896c101ec01606a807a03a8d9e082824d01ec01606a8c727098d9e083405f06a805e02f92a606a800e01780be01bc05a019c23a4b0405f14481aa00584aa31c8ace31b80d614b8076149851e003859a01e8d9e017801e1e29b866e79bc26f38ada0d8845e548806e08f96da0908661017d3ba016d6da001400f0038c5a00680de00140477099ba66f19c22083836206c401b1358005003c01606a80da12a80c21438512003400704580160009f4200081aa1df801601184aa14380ea0018512003805e1648d7d003ce0a081400306a961e0008c723168c6e001801606a800e076800a00681a22b3817201590e64d096ea00b894625985267a788aa20e80661b28a89006cc5a02a8171003cc7200189ba4f54007000859a198400306a859a02b807e0268002029865a046800e0018c6e2e4810e04a400706a845210782f20058006316852205d836274e400706a844e107801616680ee147801a020808e31c88aa212805a0019af66a480a322193a9020c01606a859a04380a203389be31c808204040ef052816e0bc80d60d89bb9003c2f2005859a0ba8516144850a03b8c6e31c8bca0678112016810e001800e2ed88864ea994a3348bed044c9be05140ef0059211029c13a000c09a01f800219682f2029801606a82ce5878071029c01e16685161439c865774003026807e0bc80ae00581aa0298c7231d80ee0008a9a05d811a0d8841e114808e04b9d3903bc0a61968c7631c809a01f82f200581aa166850e046808e05b878a03a40a7196807e0bc80ae06a80ee1148112029811e31e812a143850a1e2822504ac45210782f24199af204a835e74e411f06a841e31b811e1e2814a14681926b9414b0529d360d79aed052c37a0d89ac1047c50e142878a0479d5a0d79b29047c37a08b411306a84521078016166810e26f8b920448c5a05b811e0ba850a2f2819e051cd3e5d88179047c44e10782f2035878a0d89bd21469bb9044cc7a145852a1e29d95023c452044850a023837a0d89ad5044c45210782f205d837a6bc40ef0268119028c50a53f8a99026c016026407f005807e026d21e31c921101fcd2200581aa166811a026801e02f80ee06d81d207781ae028865a0b39b8a69e9b6617385f60169b8204487f201f40ef06a80be5878145026c01606a859a02682e206d81d206b80a219682ce3348ed21738d7e16d80ee31b8c5a065815e4a9850a1b29ec60479581026c1aa58781aa4a986ca0519f3a5ba8099051c65a0b39b7504ec59a4c0411b005800903ac14603a845a1149ba103ac6fa74040c30b180c1036c2ce0304007043805a00140b300493b9029cc3a027c01203a93b9011cc3a01184a900fc03e075409b00492c1018d272007925d004c012018801e37092b9018d06e364801205c80161968cd219580f6045800a3b48d7e2fb93022fe93a60678f1e01a810e01681f20b79b322368c6a31c8c5634f9b366bf9b3a25084360da8d9e22b9ab66b385be6c8401308e93a641a906e0048d2200f8a62055921e39081e23b48dca22c88d24e88ca627881f240b90324ea897e2439b462388e023d48f5e3cf8f22029997220380b20468d9a3048062374818207e8ec1004ca3a08d8e4200492724ed8eca4a9803203f813a22c93aa07693a621493a21f6825628c899633a906a292815627881f2) (ReplayFast.packedGroup 4 0x3639ad23538036199802600e821e00b807208698f201b84c206e83ce195801615c8021009c132010802a3488026011803e01640470108dc6014403f371802a43b80463028c2a3078c36062803e0258245011c02a43b805604d8245010c0262658d8e00d804e03181620188cee01095a2622811a1b481165be8fc63298cc624384f22de900a67996ba18696fe31f404333b804e0188162265801e571811604686ca5be8fc63298cc624384f22de900a34a99e62d780221868c7d00dc026004801e00e80361d780420ff934214180d23028c3616a8ca656f95c66408161010c012371803900fc03e566403b007803a4af8fe24eb806607a403b007802600e8042056875e4d095ba3028c3619a404300780264eb865a19080f26938656504955a28780460c3802100edad201a8026353801e554803a199806204995ba57288c20128ca60918fc6005805606198e201085760179d71000cc3a45980561bd800222c81e501cd7aa00a954101bd6fa130824501aca62019c11a1b280f5014d59600a816100bcd4e0bb802e01482e200e865a334810a04140170058065018c016063405f15081bd00fc01e00a988500ed20e0079111003c00e5288e4200f8026017801e))) (q (ReplayFast.packedGroup 2 0x4a980024e180060224003196802200593b226392a641b801200c801e4d9820200081261dc801a073401f26392a60958a2634596da4c993a600993a9005c01e4ae865a0394013004801e4ae903a005819a03940270a58d1640088ba3e28f3e4098d4e4b280ca03e402308c93b5005c00e) (ReplayFast.packedGroup 1 0x3809e000800a4a9800600680120734007))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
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
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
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
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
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
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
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
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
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
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s24806 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1093,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),Z1093,Z1093⟩,⟨Z1853,(zp true [26,35,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2773 120),(zp false [5,29,33] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z188 u72 72),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1170,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1170,Z1170⟩,⟨Z2176,(zp false [3,51] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1358 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1575,(zp true [21,26,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u72 72) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1109,(zp true [11,19,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1886,(zp true [28,35,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2828,(zp false [6,23,30] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1189,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1189,Z1189⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3105,(zp false [18,29,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u92 Z608 92),(zp true [41,47] [32] 0 1 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,29] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 0 (by decide))⟩,⟨⟨Z983,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z983,Z983⟩,⟨Z1591,(zp true [21,35,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1133,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨Z1996,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),Z1996,Z1996⟩,⟨(R u120 Z2889 120),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1222 u8 8),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R u126 Z3207 126) u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1475,(zp true [19,26,35] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1016,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1623 u96 96),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u120 Z2660 120),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1153,(zp true [11,35,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2060,(zp false [20] [40,46] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,(zp true [26,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u90 Z1287 90),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [29,30,53] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1518,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u92 Z1035 92),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1756,(zp true [22,47,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 8 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1097,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1862,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨Z2807,(zp false [5,29,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z193 u72 72),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1177,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1177,Z1177⟩,⟨Z2202,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2202,Z2202⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1382 u28 28),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [20,29] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u90 Z920 90),(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1579,(zp true [21,28,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [7,21] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1113,(zp true [11,21,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk45.1.1.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2867 120),(zp false [6,29,53] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z267,(zp true [14,62] [16] 1 0 (by decide)),Z267,Z267⟩,⟨Z1193,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,9] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [18,29,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z618,(zp true [47,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [23,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z988,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨Z1611,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1611,Z1611⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1140,(zp true [11,26,62] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2022,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z2022,Z2022⟩,⟨Z2893,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨Z343,(zp true [22,59] [16] 1 0 (by decide)),Z343,Z343⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3211,(zp false [20,30,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1492,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2505 49),(zp false [3,6,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 3 (by decide))⟩,⟨⟨Z1021,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨(R u64 Z1640 64),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1157,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1157,Z1157⟩,⟨(R u120 Z2083 120),(zp false [3,17] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [17,18,54] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z484 u26 26),(zp true [28,35] [16] 1 0 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3319,(zp false [29,33,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1527,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1527,Z1527⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1063,(R (R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z1063,Z1063⟩,⟨Z1781,(zp true [26,28,35] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 7 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1101,(zp true [11,14,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1875,(zp true [26,47,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2816 120),(zp false [5,39,51] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1181,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨bk43.2.1.1.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(zp false [17,51,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.2.1.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z941,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1583,(zp true [21,28,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1122,(zp true [11,21,41] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1956,(zp true [28,59,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2873 120),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [21,35] [16] 1 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1198,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R u92 Z1464 92) u96 96),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨Z2435,(zp false [29,53] [46] 0 1 (by decide)),Z2435,Z2435⟩,(zb 17 2 (by decide))⟩,⟨⟨Z993,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1615,(zp true [21,38,47] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2648,(zp false [5,6,30] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1144,(zp true [11,28,38] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z2044,(zp true [35,59,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2942,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z349 u72 72),(zp true [26,28] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3237,(zp false [23,29,33] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(zp true [19,28,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 22 0 (by decide))⟩,⟨⟨Z1025,(R (R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z1025,Z1025⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2678,(zp false [5,17,30] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z141,Z141⟩,⟨Z1161,(zp true [11,41,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [17,20,51] [] 0 0 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [28,47] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1343 90),(zp true [14,19,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2312 45),(zp false [17,53] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3326,(zp false [29,39,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [19,59,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨Z1068,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z1068,Z1068⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2731,(zp false [5,20,54] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 63 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1105,(zp true [11,19,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1881,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨(R u120 Z2820 120),(zp false [6,17,29] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1185,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,29] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u92 Z3093 92),(zp false [18,20,29] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z596,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z596,Z596⟩,⟨(R u92 Z1395 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.2.1.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z960,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨Z1587,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1587,Z1587⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72) u96 96),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1128,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1128,Z1128⟩,⟨Z1965,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨(R u120 Z2882 120),(zp false [9,30,51] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zp true [21,47] [16] 1 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1202,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨(R u107 Z2241 107),(zp false [6,29] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),(zp false [20,23,39] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1471,(zp true [14,59,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R Z2484 u128 128),(zp false [30,53] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1619 u96 96),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2652,(zp false [5,9,33] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,21] [16] 1 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1148,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1148,Z1148⟩,⟨Z2049,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z2049,Z2049⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z406,(zp true [26,47] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1278 u26 26),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3262 u128 128),(zp false [23,29,54] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z774,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z774,Z774⟩,⟨Z1514,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1514,Z1514⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u92 Z1030 92),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1742,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,(zp true [11,47,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,39] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [14,21,28] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk109.2.1.1.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z883,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R u126 (R u90 Z1563 90) 126),(zp true [21,22,47] [] 0 0 (by decide)),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨bk113.1.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1083,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1837,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨(R Z2759 u62 62),(zp false [5,23,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(zb 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1094,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1094,Z1094⟩,⟨Z1856,(zp true [26,35,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [5,29,39] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R Z189 u72 72),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1172,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2177,(zp false [5,6] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1360,(zp true [14,21,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z906,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z906,Z906⟩,⟨Z1576,(zp true [21,26,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1110,(zp true [11,19,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1887,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1887,Z1887⟩,⟨Z2831,(zp false [6,29,33] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z247,(zp true [14,59] [16] 0 0 (by decide)),Z247,Z247⟩,⟨Z1190,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨bk107.2.1.1.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z609,(zp true [41,62] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R u92 Z1447 92),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,30] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 1 (by decide))⟩,⟨⟨Z984,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72),Z984,Z984⟩,⟨Z1592,(zp true [21,35,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1134,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1134,Z1134⟩,⟨Z2006,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z322 u8 8),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1223 u56 56),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.2.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R u126 Z3208 126) u128 128),(zp false [20,29,51] [] 0 0 (by decide)),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u92 Z1017 92),(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1627,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R u120 Z2661 120),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1154,(zp true [11,35,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R (R Z2074 u8 8) u56 56),(zp false [3,5] [46] 0 1 (by decide)),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z472,(zp true [26,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1306,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨bk107.2.2.1.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3283 64),(zp false [29,30,54] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1519,(zp true [19,35,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1038,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨(R Z1778 u102 102),(zp true [22,47,62] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 59 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1098,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1866,(zp true [26,38,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2809 u56 56),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z194,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1178,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1178,Z1178⟩,⟨Z2204,(zp false [5,17] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1383 u28 28),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u90 Z926 90),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1580,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1580,Z1580⟩,⟨bk113.1.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1114,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1114,Z1114⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2869 120),(zp false [6,29,54] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z268 u8 8),(zp true [14,62] [32] 0 1 (by decide)),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1194,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [47,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z989,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨Z1612,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1612,Z1612⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [7,59] [16] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1141,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1141,Z1141⟩,⟨Z2032,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2032,Z2032⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z346,(zp true [22,59] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R u120 Z1231 120),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3213 64),(zp false [20,30,53] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z724,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z724,Z724⟩,⟨Z1494,(zp true [19,28,35] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk113.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z1022,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [22,28,47] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1158,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨(R u120 Z2092 120),(zp false [3,18] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2988 90),(zp false [17,20,23] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3320,(zp false [29,33,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1533,(zp true [19,41,47] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.2.2.1.1,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1064,(R (R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z1064,Z1064⟩,⟨(R Z1782 u102 102),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1102,(zp true [11,14,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1877,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨(R u120 Z2817 120),(zp false [5,39,54] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,22] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1182,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [17,51,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨Z957,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z957,Z957⟩,⟨Z1584,(zp true [21,28,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1124,(zp true [11,21,47] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1959,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),Z1959,Z1959⟩,⟨(R u120 Z2876 120),(zp false [9,23,29] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zp true [21,35] [32] 0 1 (by decide)),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1199,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1199,Z1199⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,23] [40] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1466,(zp true [14,38,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R Z2457 u16 16),(zp false [29,54] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 3 (by decide))⟩,⟨⟨Z995,(R (R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z995,Z995⟩,⟨Z1616,(zp true [21,38,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R Z2649 u56 56),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1145,(zp true [11,28,47] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z2046,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),Z2046,Z2046⟩,⟨Z2946,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1254,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1254,Z1254⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3258 u128 128),(zp false [23,29,39] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,(R (R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u96 96),Z758,Z758⟩,⟨Z1506,(zp true [19,28,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u92 Z1026 92),(R (R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72) u96 96) u102 102),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2681,(zp false [5,17,39] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z161,Z161⟩,⟨Z1162,(zp true [11,41,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(zp false [17,20,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z512,(zp true [28,59] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R u92 (R u90 Z1344 90) 92),(zp true [14,19,62] [] 0 0 (by decide)),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3327,(zp false [29,51,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u90 Z1550 90),(zp true [21,22,26] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 2 (by decide))⟩,⟨⟨Z1070,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1070,Z1070⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2734,(zp false [5,23,24] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 54 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1106,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨Z1882,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨(R u120 Z2821 120),(zp false [6,18,29] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1186,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨(R u43 Z2225 43),(zp false [5,30] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u92 Z3094 92),(zp false [18,20,51] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1412,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk109.2.2.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z962,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z962,Z962⟩,⟨Z1588,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72) u96 96),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1130,(zp true [11,22,47] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1966,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),Z1966,Z1966⟩,⟨(R u120 Z2885 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z300,(zp true [21,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1203,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1203,Z1203⟩,⟨Z2242,(zp false [6,30] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R u126 Z3204 126),(zp false [20,23,51] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1472,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1472,Z1472⟩,⟨(R Z2485 u128 128),(zp false [30,54] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1620 u96 96),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2653 u56 56),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1149,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1149,Z1149⟩,⟨Z2050,(zp true [38,59,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R Z1279 u26 26),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3263,(zp false [23,29,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z776,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z776,Z776⟩,⟨Z1515,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1031,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z1031,Z1031⟩,⟨Z1749,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1749,Z1749⟩,⟨bk49.2.2.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,(zp true [11,59,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2155,(zp false [3,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk109.1.2.2.1.2,(zp false [18,29] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z895,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),Z895,Z895⟩,⟨Z1572,(zp true [21,22,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1089,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1089,Z1089⟩,⟨Z1838,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1838,Z1838⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [5,23,53] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 59 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1095,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),Z1095,Z1095⟩,⟨Z1858,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨Z2787,(zp false [5,29,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z190 u72 72),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1175,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z2178,(zp false [5,9] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1371,(zp true [14,21,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1577,(zp true [21,26,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1111,(zp true [11,21,22] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1888,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z1888,Z1888⟩,⟨Z2833,(zp false [6,29,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z256,(zp true [14,59] [16] 1 0 (by decide)),Z256,Z256⟩,⟨Z1191,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1191,Z1191⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,29,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z610 92),(zp true [47,59] [16] 1 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1448 92),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 2 (by decide))⟩,⟨⟨Z985,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),Z985,Z985⟩,⟨Z1609,(zp true [21,35,59] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1137,(zp true [11,26,47] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z2017,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z2017,Z2017⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),(zp true [22,47] [16] 1 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u126 Z3209 126),(zp false [20,29,53] [] 0 0 (by decide)),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1489,(zp true [19,26,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1019,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨(R u64 Z1629 64),(zp true [22,26,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1155,(zp true [11,35,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R (R Z2075 u8 8) u56 56),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u126 Z2983 126),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z480 u26 26),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨bk45.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [29,30,57] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1521,(zp true [19,35,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u113 Z2521 113),(zp false [3,18,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1779 u102 102),(zp true [22,59,62] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.2.1.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(m.conC 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1099,(zp true [11,14,21] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1869,(zp true [26,38,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2810 u56 56),(zp false [5,30,39] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1179,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1179,Z1179⟩,⟨Z2206,(zp false [5,20] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z565,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z565,Z565⟩,⟨(R Z1384 u28 28),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2328 109),(zp false [20,30] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 11 1 (by decide))⟩,⟨⟨Z932,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Z932,Z932⟩,⟨Z1581,(zp true [21,28,38] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨Z2574,(zp false [3,29,53] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(zp true [11,21,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1939 u102 102),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2870 120),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z272,(zp true [19,47] [16] 1 0 (by decide)),Z272,Z272⟩,⟨Z1196,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [18,30,51] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp true [14,35,59] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z990,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1613,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1613,Z1613⟩,⟨Z2626,(zp false [5,6,20] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1142,(zp true [11,28,35] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z2038,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z2038,Z2038⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zp true [22,62] [16] 1 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 Z1234 120),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3216 64),(zp false [20,51,53] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1497,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1497,Z1497⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u92 Z1023 92),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,28,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2673 120),(zp false [5,17,23] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1159,(zp true [11,38,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 Z2989 126),(zp false [17,20,29] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [28,41] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1341 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3322,(zp false [29,39,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1540 u26 26),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1065,(R (R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z1065,Z1065⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 6 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1103,(zp true [11,14,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1879,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1879,Z1879⟩,⟨(R u120 Z2818 120),(zp false [5,51,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1183,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1183,Z1183⟩,⟨bk43.1.2.2.1.1,(zp false [5,29] [40] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R Z3076 u28 28),(zp false [17,53,54] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(zp true [14,26,47] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨Z958,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z958,Z958⟩,⟨Z1585,(zp true [21,28,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.2.1.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72) u96 96),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1125,(zp true [11,21,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1962,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨(R u120 Z2878 120),(zp false [9,29,30] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zp true [21,41] [16] 1 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1200,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1200,Z1200⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 Z3193 126),(zp false [18,51,54] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1467,(zp true [14,47,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2479,(zp false [30,39] [46] 0 1 (by decide)),Z2479,Z2479⟩,(zb 17 4 (by decide))⟩,⟨⟨Z996,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨Z1617,(zp true [21,41,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2650 u56 56),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1146,(zp true [11,28,59] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z2047,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z2047,Z2047⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1266,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1266,Z1266⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3260 u128 128),(zp false [23,29,51] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z772,Z772⟩,⟨Z1507,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1027,(R (R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z1027,Z1027⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1163,(zp true [11,41,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,20,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [28,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u92 (R u90 Z1345 90) 92),(zp true [14,21,22] [] 0 0 (by decide)),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3328,(zp false [29,51,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u126 (R u90 Z1552 90) 126),(zp true [21,22,28] [] 0 0 (by decide)),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1072,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1072,Z1072⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [5,23,29] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (R (zp true [7,13] [16] 1 0 (by decide)) u8 8) u72 72) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1107,(zp true [11,19,38] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1884,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨(R u120 Z2822 120),(zp false [6,20,29] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1187,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u92 Z3098 92),(zp false [18,20,53] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp true [14,28,47] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [20,57] [40] 1 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 13 4 (by decide))⟩,⟨⟨Z980,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z980,Z980⟩,⟨Z1589,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨bk49.2.1.1.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1131,(zp true [11,22,59] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1967,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),Z1967,Z1967⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z318,(zp true [21,59] [16] 1 0 (by decide)),Z318,Z318⟩,⟨Z1206,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z688,(R (R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z688,Z688⟩,⟨Z1473,(zp true [19,22,47] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1005,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1621 u96 96),(zp true [21,47,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2654 u56 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1151,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1151,Z1151⟩,⟨Z2051,(zp true [41,47,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u126 Z2973 126),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,59] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1281 90),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3270 64),(zp false [29,30,33] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z810,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z810,Z810⟩,⟨Z1516,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1516,Z1516⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u92 Z1032 92),(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1754,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z1754,Z1754⟩,⟨bk49.2.1.2.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z183,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),Z183,Z183⟩,⟨Z1167,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2174,(zp false [3,39] [46] 0 0 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [14,21,35] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z896,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z896,Z896⟩,⟨Z1573,(zp true [21,22,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 31 4 (by decide))⟩,⟨⟨Z1090,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z1090,Z1090⟩,⟨Z1849,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [5,23,57] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zb 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1096,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1859,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1859,Z1859⟩,⟨Z2801,(zp false [5,29,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1176,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨Z2201,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1381 u28 28),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,(zp true [21,26,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1112,(zp true [11,21,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1889,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1889,Z1889⟩,⟨Z2839,(zp false [6,29,51] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z265,(zp true [14,59] [32] 0 0 (by decide)),Z265,Z265⟩,⟨Z1192,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,57] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z613,(zp true [47,59] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R u92 Z1449 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z986,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z986,Z986⟩,⟨Z1610,(zp true [21,35,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1139,(zp true [11,26,59] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z2018,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2018,Z2018⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z340,(zp true [22,47] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R (R Z1225 u8 8) u56 56),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R u126 Z3210 126) u128 128),(zp false [20,29,54] [] 0 0 (by decide)),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z696,(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z696,Z696⟩,⟨Z1490,(zp true [19,26,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u92 Z1020 92),(R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1634 64),(zp true [22,26,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,59] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1156,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1156,Z1156⟩,⟨(R u120 Z2081 120),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z2984 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk45.2.1.1.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3318,(zp false [29,33,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1522,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1522,Z1522⟩,⟨Z2522,(zp false [3,18,33] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1044,Z1044⟩,⟨(R Z1780 u102 102),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.2.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨Z1870,(zp true [26,47,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2815 120),(zp false [5,30,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,21] [16] 1 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1180,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,20] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3047,(zp false [17,30,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z567,(zp true [35,38] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R Z1385 u28 28),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z936,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨Z1582,(zp true [21,28,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2575,(zp false [3,29,54] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z35,Z35⟩,⟨Z1119,(zp true [11,21,38] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1955,(zp true [28,47,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2872 120),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [19,47] [32] 0 1 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1197,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1197,Z1197⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1459 92),(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z992,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1614,(zp true [21,38,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2628,(zp false [5,6,29] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1143,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1143,Z1143⟩,⟨Z2043,(zp true [35,47,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z348 u72 72),(zp true [22,62] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u120 Z1240 120),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3220 64),(zp false [23,29,30] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,(zp true [19,28,38] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 21 5 (by decide))⟩,⟨⟨(R u92 Z1024 92),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2674,(zp false [5,17,29] [] 0 0 (by decide)),Z2674,Z2674⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(zp true [11,38,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2102,(zp false [3,20] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [17,20,39] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [28,47] [16] 1 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1342 90),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3325,(zp false [29,39,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [19,47,62] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1067,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z1067,Z1067⟩,⟨Z1807,(zp true [26,28,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 63 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1104,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1104,Z1104⟩,⟨Z1880,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1880,Z1880⟩,⟨(R u120 Z2819 120),(zp false [5,53,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1184,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,29] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u92 Z3087 92),(zp false [18,20,23] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1394 92),(zp true [14,26,59] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72) u96 96),Z959,Z959⟩,⟨Z1586,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,30,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72) u96 96),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1127,(zp true [11,21,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1964,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1964,Z1964⟩,⟨(R u120 Z2879 120),(zp false [9,29,51] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [21,41] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1201,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,24] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 Z3201 126),(zp false [20,23,29] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1468,(zp true [14,47,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R Z2482 u128 128),(zp false [30,51] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z999,(R (R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z999,Z999⟩,⟨Z1618,(zp true [21,41,59] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R Z2651 u56 56),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [11,14] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z1147,(zp true [11,28,62] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨Z2048,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z2048,Z2048⟩,⟨(R Z2970 u26 26),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z352,(zp true [26,41] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R Z1276 u26 26),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3261 u128 128),(zp false [23,29,53] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z773,(R (R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u102 102),Z773,Z773⟩,⟨Z1513,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1513,Z1513⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨(R u92 Z1029 92),(R (R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1731,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1164,(zp true [11,47,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,62] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 (R u90 Z1346 90) 92),(zp true [14,21,26] [] 0 0 (by decide)),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨bk109.1.2.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3339,(zp false [29,53,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u126 Z1554 126),(zp true [21,22,41] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1077,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),Z1077,Z1077⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2757 u56 56),(zp false [5,23,33] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (R (zp true [7,13] [32] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1108,(zp true [11,19,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1885,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨(R u120 Z2823 120),(zp false [6,23,29] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1188,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,33] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3099 u128 128),(zp false [18,23,29] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z602,(zp true [38,59] [16] 1 0 (by decide)),Z602,Z602⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [14,28,59] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [23,29] [40] 1 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 13 5 (by decide))⟩,⟨⟨Z982,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),Z982,Z982⟩,⟨Z1590,(zp true [21,35,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72) u102 102),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1132,(zp true [11,26,28] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1969,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z1969,Z1969⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z320,(zp true [21,59] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1212,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1212,Z1212⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R u126 Z3206 126) u128 128),(zp false [20,29,30] [] 0 0 (by decide)),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1474,(zp true [19,22,62] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk49.1.1.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨Z1008,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨(R Z1622 u96 96),(zp true [21,59,62] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u120 Z2659 120),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1152,(zp true [11,35,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2054,(zp true [47,59,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u90 Z2976 90),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u90 Z1284 90),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3271 64),(zp false [29,30,51] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1517,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1517,Z1517⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u92 Z1033 92),(R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1755,(zp true [22,41,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z187,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Z187,Z187⟩,⟨Z1168,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1168,Z1168⟩,⟨Z2175,(zp false [3,39] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u90 Z1351 90),(zp true [14,21,41] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk109.2.1.1.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1574,(zp true [21,26,35] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1091,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1091,Z1091⟩,⟨Z1850,(zp true [26,35,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [5,29,30] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(zb 57 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
