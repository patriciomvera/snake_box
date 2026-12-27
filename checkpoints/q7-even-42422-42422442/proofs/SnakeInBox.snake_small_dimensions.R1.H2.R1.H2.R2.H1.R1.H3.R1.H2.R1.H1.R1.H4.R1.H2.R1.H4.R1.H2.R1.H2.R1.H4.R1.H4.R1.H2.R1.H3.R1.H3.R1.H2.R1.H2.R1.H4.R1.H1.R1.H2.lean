import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s38655 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457297) (lf 8781587024572645507120) (lf 90119)) (node (lf 96218610196615) (lf 864774695634042904) (lf 96218610196615) (lf 96218610196615)) (node (lf 102816351084699) (lf 9297996775047603634216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349))) (node (node (lf 756688309476966532) (lf 3408207) (lf 134154378182736) (lf 756688309476966532)) (node (lf 129205167055019) (lf 7379535382582227583000) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953567408) (lf 9371783754641110941742) (lf 12953567408) (lf 12953567408)) (node (lf 7181262891) (lf 9002893890470824935436) (lf 7181262891) (lf 7181262891))) (node (node (lf 663601) (lf 878307490654584856) (lf 663601) (lf 663601)) (node (lf 96218744414351) (lf 864790088797028380) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 9298086856935755857978) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 9002803822876323872788) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 1135001675037114412) (lf 12550627475) (lf 12550627475)) (node (lf 31339638464533) (lf 6862999530218191224862) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 15839420524) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 97867675353126) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3309861) (lf 127555295051826) (lf 1597587)) (node (lf 31338833174565) (lf 9297870665461944008728) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356146207) (lf 7379481350381815316524) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258181) (lf 7674485122781442850828) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3318163) (lf 9445831948510564352062) (lf 11476787339)) (node (lf 59926672416781) (lf 9371873814539030609944) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495621) (lf 6863008549512073887796) (lf 13490495621) (lf 13490495621)) (node (lf 139104127639725) (lf 8707610878401625505806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371656237060) (lf 107214597963804) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 954865381221548060) (lf 3288719401) (lf 3288719401)) (node (lf 129756332327052) (lf 9298113886230101524552) (lf 129756332327052) (lf 129756332327052)) (node (lf 139104664576181) (lf 8781505944386189901844) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771350710796430) (lf 927848737702264884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 134152566636692) (lf 7600896314765679738910) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023575) (lf 5239505895649074839560) (lf 2023575) (lf 2023575)) (node (lf 140754468946156) (lf 8560226090190170095654) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 16375513144) (lf 10000375941)) (node (lf 57728186064937) (lf 6862963498122637312024) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691405487) (lf 9371783753541599313964) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3359091) (lf 9445831973799331790956) (lf 43433863667727)) (node (lf 1062946280693907620) (lf 774711497837576220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 1062927584633225230) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 3691241495) (lf 3691241495)) (node (lf 864788446912544936) (lf 1144030862041055260) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 1098994316951322636) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 6494019616045590200356) (lf 974903) (lf 974903))) (node (node (lf 1368227) (lf 954870335869190202) (lf 1368227) (lf 1368227)) (node (lf 855784546461073558) (lf 9298113863140357341214) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 8781289765007005958152) (lf 761931) (lf 761931)) (node (lf 140204310388927) (lf 134151828045866) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208351879) (lf 3277119) (lf 1153055653616320568) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 6715425574329711493144) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551833775) (lf 7084360467899201519662) (lf 140200551833775) (lf 140200551833775)) (node (lf 860261) (lf 1044912086343680012) (lf 860261) (lf 860261))) (node (node (lf 5435940877) (lf 3506557) (lf 5435940877) (lf 5435940877)) (node (lf 61027123585063) (lf 900814488306286620) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035269) (lf 9371810780636921724982) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657952817) (lf 8781587005880947834894) (lf 8657952817) (lf 8657952817))) (node (node (lf 84628054252196339615170568) (lf 878300894658461736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816619585683) (lf 7084324430306089467934) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872483031964266987576) (lf 107763145932836) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 99517413499013) (lf 1135017070347386952) (lf 99517413499013) (lf 99517413499013)) (node (lf 3825639465) (lf 9371729708147047514152) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 8781415865796572561416) (lf 8389369941) (lf 8389369941)) (node (lf 1056833) (lf 1153018270220484656) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 9003056039848619868208) (lf 1138821)) (node (lf 127004935774343) (lf 1134990677302804504) (lf 127004935774343) (lf 127004935774343)) (node (lf 1126004372998078618) (lf 9298023796645367906344) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351))) (node (node (lf 900812294652502150) (lf 3375445) (lf 140753058660456) (lf 900812294652502150)) (node (lf 8633859947400709554314) (lf 9371783742546483036184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140750441922736) (lf 9298023799943902789678) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726059) (lf 9445777877827245113356) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 10403094675) (lf 10403094675)) (node (lf 131403384971407) (lf 1135006070465789980) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415693) (lf 9372080998813587701818) (lf 14027415693) (lf 14027415693)) (node (lf 16577880243) (lf 9932570644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 837765199141748782) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11363716797751741530148) (lf 7822230222052832739358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 581655) (lf 1044951124778221630) (lf 581655) (lf 581655)) (node (lf 114852675792889672658419804) (lf 855775192826708006) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 140749434781746) (lf 1409359877)) (node (lf 26940786663433) (lf 6641584554839210524696) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 9371729710346070769708) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 11068532859376786243596) (lf 756691601501437980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1630279) (lf 7822239241346715402292) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 8560054940210190172174) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 107215269134364) (lf 99516071190661) (lf 99516071190661)) (node (lf 401455) (lf 927847081589604380) (lf 401455) (lf 401455)) (node (lf 100949364644900102929465358) (lf 9371900865823608832078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 9445777882225291624468) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253977) (lf 837769597188259894) (lf 253977) (lf 253977)) (node (lf 34638441930791) (lf 7379562407478526738462) (lf 34638441930791) (lf 34638441930791)) (node (lf 729173) (lf 7231754255613330292744) (lf 729173) (lf 729173)) (node (lf 115457138711704186634747998) (lf 9445804913718660546598) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 1062953972912341048) (lf 13221666949)) (node (lf 97318121824421) (lf 7822194189957278826520) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372703) (lf 9298023798844391161900) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449927719) (lf 8781415867995595816972) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3424633) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062946280693858444) (lf 837761893560287260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983726) (lf 114358739402766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282175639) (lf 864777994370547742) (lf 12282175639) (lf 12282175639)) (node (lf 105564995944616) (lf 6641584558137745408030) (lf 105564995944616) (lf 105564995944616)) (node (lf 663625) (lf 950373880517230612) (lf 663625) (lf 663625)) (node (lf 16577880247) (lf 96768029491236) (lf 16577880247) (lf 16577880247))) (node (node (lf 29140078370853) (lf 900825489529700416) (lf 29140078370853) (lf 29140078370853)) (node (lf 1107989974220062870) (lf 6715389554328785485864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007699) (lf 6125057697579801018376) (lf 1007699) (lf 1007699)) (node (lf 1153061708850118846) (lf 9445804915917683802154) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 129755123646526) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7600869289869380583448) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548590) (lf 6863008546213539004462) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7047028777) (lf 107761535320076) (lf 7047028777) (lf 7047028777))) (node (node (lf 401423) (lf 3408255) (lf 401423) (lf 401423)) (node (lf 91277957943850287122137102) (lf 1144008871808172060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 9298086854736732602422) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726385) (lf 9003056021156922195982) (lf 7315726385) (lf 7315726385))) (node (node (lf 972861642219094152) (lf 864783498371137576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6863008549520194945170) (lf 9297933719155262193694) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974708232082422267924) (lf 1071972721602969648) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523849851) (lf 130852890460196) (lf 8523849851) (lf 8523849851))) (node (node (lf 6641602578041397330052) (lf 1144027568137027662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 1040479) (lf 8560081958509419560968) (lf 1040479) (lf 1040479)) (node (lf 17249050817) (lf 127555160834096) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 9445795912016963928112) (lf 1138823)) (node (lf 127005875298439) (lf 6420178589958019465240) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 9298059825442386935848) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8781505937789120135176) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3539285) (lf 140753461313646) (lf 2885787659)) (node (lf 26941055131685) (lf 9298023787849274884120) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 9298059828740921819182) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 90169483231246) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 107212987154460) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 900819985864507420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513093) (lf 9371846814931498893376) (lf 15906513093) (lf 15906513093)) (node (lf 7852679253) (lf 1153002877057695764) (lf 7852679253) (lf 7852679253))) (node (node (lf 87421577519247) (lf 900827139535339566) (lf 87421577519247) (lf 87421577519247)) (node (lf 134702322573477) (lf 7084369466302363254814) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 1071972722945146948) (lf 1777863) (lf 1777863)) (node (lf 14020088513050675347548) (lf 1153012772662345766) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 8781713126461723738162) (lf 4630618117)) (node (lf 57727112241161) (lf 7379454317788934766616) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 9371756731943835041836) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 3342701) (lf 8781713156148537688168) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 819741997224149020) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503794375) (lf 7379535397975390371892) (lf 15503794375) (lf 15503794375)) (node (lf 8523735119) (lf 7231916388498450808846) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 113262784528412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 401453) (lf 927851479636181020) (lf 401453) (lf 401453)) (node (lf 131405666967695) (lf 116007603994632) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135041812513849524) (lf 9445831925420820168724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 4362313753) (lf 900827140072210486) (lf 4362313753) (lf 4362313753)) (node (lf 93696104730989123407855638) (lf 9371810767442782191646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729113) (lf 9445363544462503018504) (lf 729113) (lf 729113)) (node (lf 115457101795695841518534718) (lf 11408965674) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 1044949469739221048) (lf 4764803079)) (node (lf 128104984289447) (lf 6715398552731947221016) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117023) (lf 9371846803936382615596) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 954855485616750620) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754491495030974873608) (lf 9372080995515052818484) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449976937) (lf 134149948997646) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 12282224791) (lf 12282224791)) (node (lf 63225878470707) (lf 7379454321087469649950) (lf 63225878470707) (lf 63225878470707)) (node (lf 1712329) (lf 950356289538883622) (lf 1712329) (lf 1712329)) (node (lf 1144050111280365750) (lf 8781442902787499622436) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414891845003001860) (lf 954868685058244672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825655861) (lf 7822194198753371848744) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 8560027915313891016712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8658083965) (lf 8707664940288851722288) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4899282953) (lf 3293509) (lf 114362363281476) (lf 4899282953)) (node (lf 90068884478223274941366282) (lf 6863008534118911098904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9371806279240076607646) (lf 7822239238048180518958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108541542568) (lf 130851279847436) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288440841) (lf 89620398440472) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221931) (lf 864786790262095900) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769540) (lf 7600923351756606799930) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8657903665) (lf 9445831922122285285390) (lf 8657903665) (lf 8657903665))) (node (node (lf 118757524668552) (lf 810742501865848876) (lf 118757524668552) (lf 118757524668552)) (node (lf 8929061901273685835922) (lf 6862972508620426952734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098997070630109380) (lf 116011630624824) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114833147) (lf 9445615761434799013924) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 67624193450027) (lf 6863008542915004121128) (lf 67624193450027) (lf 67624193450027)) (node (lf 1769680) (lf 8560090965708674318344) (lf 1769680) (lf 1769680)) (node (lf 3350935) (lf 140749300564016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 11945836594) (lf 1204363)) (node (lf 8486322021408760414342) (lf 7084261376612771282968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956091) (lf 9371900844932887904296) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990819) (lf 9445804897225986129928) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3490135) (lf 8781695118660283990078) (lf 10403029131)) (node (lf 59926403964965) (lf 9298059816646293913624) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940559313576148996) (lf 9371873826633658515502) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389501035) (lf 9445471634152094990350) (lf 8389501035) (lf 8389501035))) (node (node (lf 46731190542357) (lf 107213926793244) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 1144014369366392860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129756332376260) (lf 9298113881832055013440) (lf 129756332376260) (lf 129756332376260)) (node (lf 7852564565) (lf 129752305074196) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421510402190) (lf 878304193998700596) (lf 87421510402190) (lf 87421510402190)) (node (lf 134152566751396) (lf 9297978755151535980574) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023635) (lf 1153049056546455635) (lf 2023635) (lf 2023635)) (node (lf 139105067245805) (lf 127554489745446) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 13959299128) (lf 9463472261)) (node (lf 31338833158153) (lf 9371702677753190219800) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216607263) (lf 9371765739143089799212) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906676933) (lf 8781397853597086302220) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3441009) (lf 9445804950002544263272) (lf 1171471)) (node (lf 130304007577765) (lf 927828389891653660) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503777927) (lf 7379562419573154644020) (lf 15503777927) (lf 15503777927)) (node (lf 140203773485263) (lf 8781442890692871716878) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087049461892) (lf 138551552344092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97318524526761) (lf 954876376337989660) (lf 97318524526761) (lf 97318524526761)) (node (lf 936862535504150670) (lf 1098994316682887176) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 105015642841239) (lf 9371846796239801221150) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777865) (lf 7010402333927667777544) (lf 1777865) (lf 1777865)) (node (lf 141304358953199) (lf 114360618450986) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 1071984262045827128) (lf 10134560903)) (node (lf 128104447385737) (lf 7600842268271616311320) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911243935) (lf 9371900847131911159852) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577781927) (lf 9395699724) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637770743823) (lf 810742494416699420) (lf 34637770743823) (lf 34637770743823)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657952873) (lf 7674728318260832927758) (lf 8657952873) (lf 8657952873))) (node (node (lf 1677893641) (lf 1144021518340046878) (lf 1677893641) (lf 1677893641)) (node (lf 100617462112403) (lf 6420241643651337650206) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (node (lf 8657903673) (lf 11006312484) (lf 8657903673) (lf 8657903673))) (node (node (lf 125905692598437) (lf 1144019869408149568) (lf 125905692598437) (lf 125905692598437)) (node (lf 3825655833) (lf 6715398561528040243240) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 91268592222216) (lf 2056395) (lf 2056395)) (node (lf 8658083905) (lf 1044931877552980016) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110512261111943) (lf 3424585) (lf 134153572876356) (lf 110512261111943)) (node (lf 129204361732267) (lf 7822239225953552613400) (lf 129204361732267) (lf 129204361732267)) (node (lf 4362592305) (lf 7379535394676855488558) (lf 4362592305) (lf 4362592305)) (node (lf 7449976939) (lf 8560145011103226118156) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 810737553325326360) (lf 5436219405) (lf 5436219405)) (node (lf 105015240155279) (lf 1135002771930857500) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 7822320309438543102010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380159482652917808) (lf 96766955749396) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 3959676955) (lf 864785697394393132) (lf 3959676955) (lf 3959676955)) (node (lf 64325255864371) (lf 7822203200455068467230) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098995421161226388) (lf 14161526846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816755) (lf 93469628776486) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120685952419553314) (lf 783709901133414424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911276715) (lf 9371765736944066543656) (lf 105015911276715) (lf 105015911276715)) (node (lf 942181) (lf 1044909887320424456) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 8707746005082144538672) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 9445669811227397324848) (lf 155655)) (node (lf 127005338443943) (lf 900803493189877784) (lf 127005338443943) (lf 127005338443943)) (node (lf 138001260109995) (lf 9371783751342576058408) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3440975) (lf 129757942218856) (lf 900803497552822404)) (node (lf 129205167022219) (lf 7600896311467144855576) (lf 129205167022219) (lf 129205167022219)) (node (lf 140750441922736) (lf 7379562416274619760686) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 8560226075896518934540) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457404407816) (lf 900827138058944536) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 131403384971431) (lf 900818886352863260) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 9371873833230728282170) (lf 1663115) (lf 1663115)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627467) (lf 1135014320024813612) (lf 12550627467) (lf 12550627467)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 729111) (lf 15973638254) (lf 729111) (lf 729111)) (node (lf 9372081034555501134010) (lf 8560090982201348735014) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956079) (lf 7600842279266732589100) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047258149) (lf 8559928838321111941132) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3514795) (lf 9445777908613570691140) (lf 13624270987)) (node (lf 59926403915789) (lf 9298113859841822457880) (lf 59926403915789) (lf 59926403915789)) (node (lf 15369674949) (lf 7084369478396991160372) (lf 15369674949) (lf 15369674949)) (node (lf 15906726061) (lf 9445480641351349747726) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 102265520603164) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719401) (lf 1135009369000722460) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9371900862525073948744) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 9445615752638705991700) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080612377) (lf 1135006073083625524) (lf 2080612377) (lf 2080612377)) (node (lf 1499191) (lf 7822257243650597011486) (lf 1499191) (lf 1499191)) (node (lf 1108004269683425430) (lf 6493884492663606050824) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 139105000128748) (lf 8707800042780114944038) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 17180917816) (lf 11074117765)) (node (lf 57727649128457) (lf 7084324427007554584600) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405471) (lf 7379562415175108132908) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911371) (lf 3252619) (lf 9445831974898843418734) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 783718697226534940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 7600959377255090946100) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143362735) (lf 1152999578522812430) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10268893331) (lf 878301993499017246) (lf 10268893331) (lf 10268893331)) (node (lf 97318457409704) (lf 1144052852273938460) (lf 97318457409704) (lf 97318457409704)) (node (lf 5436465225) (lf 950356287928270862) (lf 5436465225) (lf 5436465225)) (node (lf 8523800691) (lf 93469494558756) (lf 8523800691) (lf 8523800691))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 1107989974220161190) (lf 9371900839435329765406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 666607515399782408) (lf 1007709) (lf 1007709)) (node (lf 1153061709118619886) (lf 140748897910826) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 107764890763326) (lf 13355835527)) (node (lf 1044928033423917192) (lf 6862999526919656341528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 140200551833759) (lf 7379508373079091216430) (lf 140200551833759) (lf 140200551833759)) (node (lf 860233) (lf 1062926485121597452) (lf 860233) (lf 860233))) (node (node (lf 122889) (lf 3539325) (lf 122889) (lf 122889)) (node (lf 61026049777679) (lf 927836086473162780) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 9298059833138968330294) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449747505) (lf 9002947934765865107470) (lf 7449747505) (lf 7449747505))) (node (node (lf 84122774184073) (lf 878301994170105896) (lf 84122774184073) (lf 84122774184073)) (node (lf 133603213631667) (lf 7379472335485979164702) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 950373882396278832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872528069060052320312) (lf 114360215797796) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 3825639449) (lf 6715425583125804515368) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 792708304966385672) (lf 6241820701) (lf 6241820701)) (node (lf 17249067261) (lf 104465416306736) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 9445777897618454413360) (lf 1204357)) (node (lf 100617059360903) (lf 1143997876691763224) (lf 100617059360903) (lf 100617059360903)) (node (lf 1126004372998013082) (lf 9371810772940340330536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887))) (node (node (lf 900812294652502148) (lf 3391829) (lf 130857722298476) (lf 900812294652502148)) (node (lf 8633913990596238000266) (lf 7379562404179991855128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 17181450416) (lf 9371810776238875213870) (lf 17181450416) (lf 17181450416)) (node (lf 16846282987) (lf 9003074034455920082956) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 1144003925751349272) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 1144013269854748700) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906463941) (lf 7600959383852160712768) (lf 15906463941) (lf 15906463941)) (node (lf 16846315699) (lf 855765297222058004) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 864786796906020910) (lf 1302559) (lf 1302559)) (node (lf 11363716797751741530132) (lf 9297969747952281223198) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974871) (lf 1062965523287736382) (lf 974871) (lf 974871)) (node (lf 14020102025499227619436) (lf 936839987327336486) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 8781505960878864318514) (lf 2483101701)) (node (lf 57727649128487) (lf 6715371531134182948888) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705591) (lf 6862999537914772619308) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3342691) (lf 9445777915210640457808) (lf 1155085)) (node (lf 97318390292645) (lf 774706000279355420) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302198343) (lf 9297978767246163886132) (lf 5302198343) (lf 5302198343)) (node (lf 16980484269) (lf 8781415869095107444750) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108257235077) (lf 109962102112284) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703017) (lf 954868679756480540) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134705544077493) (lf 8781713109969049321492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4362330137) (lf 878304194132918326) (lf 4362330137) (lf 4362330137)) (node (lf 34638307680295) (lf 7600923336363444011038) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 7674476113383164837896) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 96768432144426) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 1071961172301299768) (lf 13221798021)) (node (lf 92919941079177) (lf 9297933715856727310360) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117047) (lf 9371810775139363586092) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 1433647) (lf 864783491727163420) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 9298086853637220974644) (lf 57729796874249) (lf 57729796874249)) (node (lf 1076488969238724782) (lf 127552879132686) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 6715371534432717832222) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1062965520469164052) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 900827140743299136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9076653868811560468630) (lf 6862963506918730334248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 6493992579054663139336) (lf 1007691) (lf 1007691)) (node (lf 1148555360443678910) (lf 801737494453698608) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122313) (lf 3547567) (lf 130854635290686) (lf 1122313)) (node (lf 32438747504683) (lf 7822230218754297856024) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751548574) (lf 7084369475098456277038) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 128108608430249) (lf 114358605185036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 663567) (lf 3441023) (lf 663567) (lf 663567)) (node (lf 97318524510375) (lf 810743593928343580) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 9371900852629469298742) (lf 128107668971721) (lf 128107668971721)) (node (lf 8657936433) (lf 8781713106670514438158) (lf 8657936433) (lf 8657936433))) (node (node (lf 118757524684948) (lf 878307491728326696) (lf 118757524684948) (lf 118757524684948)) (node (lf 8929061901273753084066) (lf 9371720695450234617886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134704738771141) (lf 14161428530) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615675) (lf 134151425392676) (lf 8389615675) (lf 8389615675))) (node (node (lf 8412526040113757855906) (lf 1135023667417153620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94298575369917379513745432) (lf 7600869298665473605672) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778271) (lf 8707655911099364409352) (lf 778271) (lf 778271)) (node (lf 141304291885248) (lf 129754184122416) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 9003083061446384140336) (lf 1204359)) (node (lf 6715398561535624495238) (lf 6641539518842936737816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244535) (lf 9371846801737359360040) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3359063) (lf 140753863966836) (lf 2885804043)) (node (lf 26941055131661) (lf 9371810764144247308312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 9371846805035894243374) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 7674584203072756809742) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 92369915805724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 927841584031383580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027366541) (lf 7822347334334842257472) (lf 14027366541) (lf 14027366541)) (node (lf 7852679221) (lf 104463537258516) (lf 7852679221) (lf 7852679221))) (node (node (lf 105014032031895) (lf 927848737299611694) (lf 105014032031895) (lf 105014032031895)) (node (lf 134702322573461) (lf 7379517371482252951582) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 1062977069569114216) (lf 2023641) (lf 2023641)) (node (lf 14020102025498824900700) (lf 104464745218086) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 9003074055346641010738) (lf 2483200005)) (node (lf 31339370061861) (lf 7600815246673852039192) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638307647519) (lf 6863008545114027376684) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241477) (lf 6272640659568023879692) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3285391) (lf 9003074085033454960744) (lf 11610988683)) (node (lf 130303739125925) (lf 837756396002066460) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512007) (lf 7600896326860307644468) (lf 13490512007) (lf 13490512007)) (node (lf 8523735087) (lf 7674638246268285353998) (lf 8523735087) (lf 8523735087))) (node (node (lf 954846693886673028) (lf 116559171977244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362477609) (lf 954873077803057180) (lf 4362477609) (lf 4362477609)) (node (lf 113813078204559) (lf 14161084424) (lf 113813078204559) (lf 113813078204559)) (node (lf 1103514964915290292) (lf 6272640672762163413028) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 532509) (lf 927848737836482614) (lf 532509) (lf 532509)) (node (lf 93696104703966975552176150) (lf 7600959365160463040542) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777877) (lf 6272532570977943535624) (lf 1777877) (lf 1777877)) (node (lf 141304358985975) (lf 1044928579018096682) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 1062963868517138488) (lf 2617368583)) (node (lf 128104447402121) (lf 6862972505321892069400) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911309487) (lf 7822347323339725979692) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34637770743847) (lf 1134999473395925020) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877768) (lf 7084387493895012302902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657952877) (lf 140747018862606) (lf 8657952877) (lf 8657952877))) (node (node (lf 12282159239) (lf 1135014319085289502) (lf 12282159239) (lf 12282159239)) (node (lf 92484965266054652776169490) (lf 7822176178857304195102) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 116009617260582) (lf 696403) (lf 696403)) (node (lf 8658002025) (lf 97867541135396) (lf 8658002025) (lf 8658002025))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543159) (lf 9297933724652820332584) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 6494001586253917896712) (lf 1728715) (lf 1728715)) (node (lf 70927023841345) (lf 8781451916583824146480) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 127556503011396) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 7084369463003828371480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 134149814779916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435924489) (lf 107212584484888) (lf 5435924489) (lf 5435924489)) (node (lf 105015240155303) (lf 900815587817930780) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 7822284280641524072506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047094321) (lf 90169885884436) (lf 7047094321) (lf 7047094321))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 7084333437505344225310) (lf 1482805) (lf 1482805)) (node (lf 972894631594852500) (lf 127557509644344) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980599027) (lf 8560226089090658467876) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 711652306021744664) (lf 1368103) (lf 1368103)) (node (lf 11585104751532957909018) (lf 7084369471799921393704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2097368) (lf 9127264264) (lf 2097368) (lf 2097368)) (node (lf 3514795) (lf 7674701315354766327856) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 855781789896474674) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7379409281792660979736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211759) (lf 9372080988917983051816) (lf 35738356211759) (lf 35738356211759)) (node (lf 1597603) (lf 6493893502061884063756) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3359067) (lf 9003056047545201262654) (lf 11476770955)) (node (lf 59926403964941) (lf 9371846792941266337816) (lf 59926403964941) (lf 59926403964941)) (node (lf 11953940565910645915652) (lf 9298113871936450363438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389500973) (lf 91268994875406) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801155093) (lf 95668450738204) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 864793387331960860) (lf 1450033) (lf 1450033)) (node (lf 114362766885004) (lf 9371900858127027437632) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852433461) (lf 130851816718356) (lf 7852433461) (lf 7852433461))) (node (node (lf 104464276209814) (lf 864790088797028387) (lf 104464276209814) (lf 104464276209814)) (node (lf 134152566751380) (lf 9371765731446508404766) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728663) (lf 1071986467847127148) (lf 1728663) (lf 1728663)) (node (lf 141304224719085) (lf 129753513033766) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 15570108472) (lf 10000343173)) (node (lf 57728185999397) (lf 6420241640352802766872) (lf 57728185999397) (lf 57728185999397)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906676901) (lf 6494019602851450667020) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 3457393) (lf 9445831971600308535400) (lf 3154370575)) (node (lf 130304007577741) (lf 954849988058529820) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485231) (lf 97866064740366) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250813060) (lf 139648916504604) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751783085) (lf 1135020364117164060) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071971074416656526) (lf 950340894631034892) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974963) (lf 7674593222366639472676) (lf 974963) (lf 974963))) (node (node (lf 352291) (lf 864793393975787578) (lf 352291) (lf 352291)) (node (lf 135802505322675) (lf 7822347315643144585246) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777817) (lf 7674485120582419595272) (lf 1777817) (lf 1777817)) (node (lf 141304358953151) (lf 127554758180906) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1099005860212703288) (lf 11208302727)) (node (lf 128104984289417) (lf 7822203197156533583896) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551866543) (lf 9372080991117006307372) (lf 140200551866543) (lf 140200551866543)) (node (lf 15503777959) (lf 855760899175546892) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739465) (lf 3416479) (lf 1006739465) (lf 1006739465)) (node (lf 61027123585067) (lf 819749693805658140) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035271) (lf 7600923349557583544374) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 8560172033800502018062) (lf 7449944145) (lf 7449944145))) (node (node (lf 3825410069) (lf 774711505823563816) (lf 3825410069) (lf 3825410069)) (node (lf 133602945179827) (lf 6641602572536254922782) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 950357389721616432) (lf 1990867) (lf 1990867)) (node (lf 13872528069060857757784) (lf 855774093315080228) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 99517145063557) (lf 1144021520621748288) (lf 99517145063557) (lf 99517145063557)) (node (lf 35737953542169) (lf 6862972514117985091624) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 1056893) (lf 1062946276330897456) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001325701) (lf 3457353) (lf 127557308317776) (lf 92919001325701)) (node (lf 102815948431499) (lf 9297978751853001097240) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362543153) (lf 7600896323561772761134) (lf 4362543153) (lf 4362543153)) (node (lf 7315742763) (lf 8781505939988143390732) (lf 7315742763) (lf 7315742763))) (node (node (lf 401417) (lf 878301993096364056) (lf 401417) (lf 401417)) (node (lf 131404458762415) (lf 1144009971319816220) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 9298059835337991585850) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380158383141290032) (lf 8560081965106489327636) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10671579283) (lf 878307491996762156) (lf 10671579283) (lf 10671579283)) (node (lf 29140480991253) (lf 9297942726354516951070) (lf 29140480991253) (lf 29140480991253)) (node (lf 729171) (lf 14161576004) (lf 729171) (lf 729171)) (node (lf 17114816747) (lf 792724797640802342) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811084653856798556166) (lf 810731499300290584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911276699) (lf 7084387486198430908456) (lf 105015911276699) (lf 105015911276699)) (node (lf 876647) (lf 1062924286098341896) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 8781532981377116962864) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 927825091356753944) (lf 100616656707719) (lf 100616656707719)) (node (lf 855786745484361882) (lf 7379562412976084877352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 900812293645844612) (lf 3457359) (lf 130857453863016) (lf 900812293645844612)) (node (lf 6862972516324592599178) (lf 7822257240352062128152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 17181450430) (lf 7600923345159537033262) (lf 17181450430) (lf 17181450430)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 927848735823216664) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 927840484519739420) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415749) (lf 9298113878533520130106) (lf 14027415749) (lf 14027415749)) (node (lf 16443662515) (lf 7010564470111323176980) (lf 16443662515) (lf 16443662515))) (node (node (lf 837756402512576650) (lf 810743601377476654) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64325255864341) (lf 7379508364282998194206) (lf 64325255864341) (lf 64325255864341)) (node (lf 974943) (lf 16376291444) (lf 974943) (lf 974943)) (node (lf 2072701) (lf 8707664934791293583398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3162407) (lf 130853829984306) (lf 1089541)) (node (lf 57727112241189) (lf 6346436649659320827928) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956063) (lf 7822203208151649861676) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693637) (lf 8781289767206029213708) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3162467) (lf 9445804930211334963268) (lf 11476885643)) (node (lf 11068532859376786292772) (lf 9371900836136794882072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295801989) (lf 7379517383576880857140) (lf 14295801989) (lf 14295801989)) (node (lf 16980484325) (lf 93468018163726) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235091) (lf 107214866432028) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477615) (lf 1144016568389681180) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 9372081006510169096264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461525) (lf 8707908119275567382548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253981) (lf 1144013272338382900) (lf 253981) (lf 253981)) (node (lf 34638441930803) (lf 9297996769550045495326) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 76974940848136) (lf 1777753) (lf 1777753)) (node (lf 140754468897004) (lf 9002947947960004640806) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 936853181466918968) (lf 13221601413)) (node (lf 57728185999369) (lf 7379472332187444281368) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117051) (lf 7600923344060025405484) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 3375481) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693907596) (lf 810740295393411100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 57729796874309) (lf 7822320306140008218676) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773255855) (lf 104463134605326) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671562903) (lf 878304192522305566) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961004) (lf 6346436652957855711262) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465225) (lf 14161133582) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 8707628904894762926116) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 1144016570873266234) (lf 1466531) (lf 1466531)) (node (lf 1107989974220161174) (lf 9372080983420424912926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761883) (lf 81372987424776) (lf 761883) (lf 761883)) (node (lf 1153061709118619838) (lf 8781695107665167712298) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 114361960628286) (lf 11208417415)) (node (lf 1044931881915957384) (lf 7084360455804573614104) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 140200551768223) (lf 9297969756748374245422) (lf 140200551768223) (lf 140200551768223)) (node (lf 860201) (lf 1152998479011184652) (lf 860201) (lf 860201))) (node (node (lf 3288457225) (lf 3359103) (lf 3288457225) (lf 3288457225)) (node (lf 61027123585039) (lf 954857684640038940) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 8657936489) (lf 8707908115977032499214) (lf 8657936489) (lf 8657936489))) (node (node (lf 119307280490633) (lf 837761900606865448) (lf 119307280490633) (lf 119307280490633)) (node (lf 133602945163411) (lf 7600833264370896437278) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 1044951123838697520) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528067960540692536) (lf 127554355527716) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 125905692565637) (lf 954876383787122766) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543145) (lf 6862999535715749363752) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 96766150443016) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002305) (lf 107763951239216) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8781713125362212110384) (lf 1335429)) (node (lf 127005875364007) (lf 6198817661073102192664) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126002723126591642) (lf 7600959370658021179432) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 140746616209416) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3424597) (lf 134156257230956) (lf 1138699)) (node (lf 8633913991695749628042) (lf 7600923333064909127704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 565315) (lf 7600959373956556062766) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 81373390077966) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403111059) (lf 1144021517937393688) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 837769590141796380) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624713357) (lf 7822320312737077985344) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056519836713138) (lf 1062930883168108564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4228112399) (lf 878307492130979886) (lf 4228112399) (lf 4228112399)) (node (lf 11363716797751741415444) (lf 9371756724247253647390) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038938879508502) (lf 1071972722542493758) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14020102025499227619420) (lf 1044926379994841126) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 8707908135768241799218) (lf 4630585349)) (node (lf 31338833174537) (lf 6862945483724127797272) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576082975) (lf 7084360466799689891884) (lf 34638576082975) (lf 34638576082975)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020005387) (lf 3178861) (lf 8781713142954398154832) (lf 3020005387)) (node (lf 97318390292621) (lf 783713199668314140) (lf 97318390292621) (lf 97318390292621)) (node (lf 6912811079) (lf 9371765743541136310324) (lf 6912811079) (lf 6912811079)) (node (lf 1135037413930598572) (lf 96766553096206) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 109964249595932) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477613) (lf 1135012667535654940) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 9372081013107238862932) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135041812513980628) (lf 9003074038853966594068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 532511) (lf 864791194952532022) (lf 532511) (lf 532511)) (node (lf 93694038668630720082395158) (lf 7822284265248361283614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729161) (lf 8559919828922833928200) (lf 729161) (lf 729161)) (node (lf 115457138711704186097745982) (lf 8707655929791062081578) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 936856480001851448) (lf 1006706695)) (node (lf 128104447402149) (lf 9371720692151699734552) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691307167) (lf 7822320301741961707564) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577798375) (lf 7010555458514021908492) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 3473785) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637904994347) (lf 900812289282998300) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 9371873829932193398836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696787118) (lf 129751902421006) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 12282159251) (lf 12282159251)) (node (lf 32439284441139) (lf 6862945487022662680606) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712335) (lf 14161313828) (lf 1712335) (lf 1712335)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414894044227608610) (lf 927847087293972544) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953558581) (lf 7084324435803647606824) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 90169080578056) (lf 614427) (lf 614427)) (node (lf 2105473) (lf 97868346441776) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668233) (lf 3178821) (lf 134153170223166) (lf 2751668233)) (node (lf 58827831877675) (lf 9297969744653746339864) (lf 58827831877675) (lf 58827831877675)) (node (lf 9371810785588751483038) (lf 7379517380278345973806) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474212521) (lf 127552744914956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5436219407) (lf 3473791) (lf 5436219407) (lf 5436219407)) (node (lf 105015240155307) (lf 819750793317302300) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311039013001) (lf 9372080996614564446262) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315529777) (lf 9003083042754686468110) (lf 7315529777) (lf 7315529777))) (node (node (lf 972861642219094152) (lf 900812295390167080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1728568) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523833403) (lf 140748495257636) (lf 8523833403) (lf 8523833403))) (node (node (lf 8412490009117514285188) (lf 1144030866671910996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1531963) (lf 9297969753449839362088) (lf 1531963) (lf 1531963)) (node (lf 17248755921) (lf 8781442887394336833544) (lf 17248755921) (lf 17248755921)) (node (lf 3195139) (lf 130853695766576) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 9445804919216218685488) (lf 1335431)) (node (lf 8486322024707362447522) (lf 6715326495137909162008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356244527) (lf 9298086847040151207976) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925283) (lf 8781695088973470040072) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3424599) (lf 8560226103384309628990) (lf 5033517067)) (node (lf 59926672416811) (lf 7600959361861928157208) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 7822347324439237607470) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 8560027918612425900046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 107213658325020) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 954863182198259740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513037) (lf 9298086860234290741312) (lf 15906513037) (lf 15906513037)) (node (lf 8389566549) (lf 114359142055956) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 1135014320159031342) (lf 105014032031887) (lf 105014032031887)) (node (lf 134702322458773) (lf 7600878300367170224158) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 1071984268823871592) (lf 1777815) (lf 1777815)) (node (lf 141304224768245) (lf 107763280150566) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 12751192120) (lf 4630683653)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 7084369473998944649260) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241445) (lf 91268860657676) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988677) (lf 3375473) (lf 9445795942803289505896) (lf 11610988677)) (node (lf 130303739125901) (lf 864777994168942620) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503843527) (lf 9297996781644673400884) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 8560081961807954444302) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813074) (lf 116561319460892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 401449) (lf 1135017065582231580) (lf 401449) (lf 401449)) (node (lf 131405532684431) (lf 1044951121154342920) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298262528114529304756) (lf 6494001601647080685604) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 532505) (lf 954870335600754742) (lf 532505) (lf 532505)) (node (lf 93696104730989123407757334) (lf 7822320294045380313118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 6493893499862860808200) (lf 14564368585) (lf 14564368585)) (node (lf 141304358985967) (lf 104465013653546) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 1071971067906097208) (lf 4765048839)) (node (lf 97318121808009) (lf 7084333434206809341976) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309471) (lf 9298086849239174463532) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 8781442889593360089100) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190347636870) (lf 3219847) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 25841409253391) (lf 1144006672784883740) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 9297996782744185028662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976913) (lf 8560145012202737745934) (lf 7449976913) (lf 7449976913))) (node (node (lf 6715326495144419672198) (lf 1144001175226703902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 92487031301390908245950482) (lf 9297915704756752678942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942163) (lf 14161330214) (lf 942163) (lf 942163)) (node (lf 8658001977) (lf 7010564478907416199204) (lf 8658001977) (lf 8658001977))) (node (node (lf 99517413531813) (lf 1135012670153392192) (lf 99517413531813) (lf 99517413531813)) (node (lf 31339772715033) (lf 9371720700947792756776) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 6567788562548890320904) (lf 2056403) (lf 2056403)) (node (lf 1056895) (lf 11811618864) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325703) (lf 3375433) (lf 129755526299716) (lf 92919001325703)) (node (lf 102816082665643) (lf 7379517368183718068248) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362592313) (lf 9371765740242601426990) (lf 4362592313) (lf 4362592313)) (node (lf 128108541313192) (lf 140746884644876) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 401421) (lf 878288798956634136) (lf 401421) (lf 401421)) (node (lf 97318524477583) (lf 927837185984806940) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 9298023806540972556346) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13577380159482921549904) (lf 7010501419716539875348) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 2080612379) (lf 837764099630121004) (lf 2080612379) (lf 2080612379)) (node (lf 31339638579237) (lf 7379481342685233922078) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098997070630109332) (lf 130856044576824) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980599019) (lf 9445777891021384646692) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724216359) (lf 756688302966538264) (lf 30239724216359) (lf 30239724216359)) (node (lf 11585104751532957843482) (lf 7822239234749645635624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2097360) (lf 855758700152291336) (lf 2097360) (lf 2097360)) (node (lf 3547567) (lf 8781505959779352690736) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 1062947375842525234) (lf 1597579)) (node (lf 1384489) (lf 7600770210677578252312) (lf 1384489) (lf 1384489)) (node (lf 35738356211743) (lf 6715398563727063498796) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3391835) (lf 9003083069142965534782) (lf 13624254603)) (node (lf 26941055082509) (lf 7822347312344609701912) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295834821) (lf 9371900848231422787630) (lf 14295834821) (lf 14295834821)) (node (lf 13429788191944845590572) (lf 7674593210272011567118) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801187861) (lf 98966985670684) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 900822184887795740) (lf 35737416622125) (lf 35737416622125)) (node (lf 129756332376204) (lf 9372081002112122585152) (lf 129756332376204) (lf 129756332376204)) (node (lf 68727329169461) (lf 134150351650836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 104464276209806) (lf 864790095440904244) (lf 104464276209806) (lf 104464276209806)) (node (lf 1098977826827436180) (lf 7084387480700872769566) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 1099008065611399276) (lf 2023623) (lf 2023623)) (node (lf 1153060609606975724) (lf 130853024677926) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 15838576696) (lf 11074084997)) (node (lf 57727112224777) (lf 6641602569237720039448) (lf 57727112224777) (lf 57727112224777)) (node (lf 96114251527134608588390430) (lf 7379535393577343860780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16443547845) (lf 765688906225369100) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301854223) (lf 3482023) (lf 9003083094431732973676) (lf 5301854223)) (node (lf 130303739076749) (lf 1134993975837704220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 131407411798191) (lf 9529917454) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 1144027563506122780) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071971074416623758) (lf 14161117196) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1040503) (lf 8560036937906308562980) (lf 1040503) (lf 1040503))) (node (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 105015642742935) (lf 9298086841542593069086) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 8559928836122088685576) (lf 14564270233) (lf 14564270233)) (node (lf 141304358887615) (lf 129753781469226) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 1153049056546455608) (lf 13355786375)) (node (lf 792726454291169416) (lf 9297942723055982067736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 140200551866527) (lf 6715425586424339398702) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 882782497342423052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122893) (lf 3441021) (lf 122893) (lf 122893)) (node (lf 61026049810447) (lf 837764092583575580) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 8781532962685419290638) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759285257) (lf 878296496611885096) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816485367955) (lf 6715389548831227346974) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 116010288349232) (lf 1728659) (lf 1728659)) (node (lf 13872528069060857757752) (lf 1044925280483213348) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 125906229469349) (lf 927851487487967304) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543157) (lf 7084333443002902364200) (lf 4362543157) (lf 4362543157)) (node (lf 2056347) (lf 93467615510536) (lf 2056347) (lf 2056347)) (node (lf 8658067521) (lf 1071953475719856176) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110512261111941) (lf 3490121) (lf 129756331606096) (lf 110512261111941)) (node (lf 129205167038635) (lf 9371765728147973521432) (lf 129205167038635) (lf 129205167038635)) (node (lf 11806492703664705568816) (lf 7822257252446690033710) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449960491) (lf 7674728317161321299980) (lf 7449960491) (lf 7449960491))) (node (node (lf 663561) (lf 878304192119652376) (lf 663561) (lf 663561)) (node (lf 131403519221903) (lf 819754091852234780) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 9371846811632964010042) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 8707655917696434176020) (lf 1990771) (lf 1990771))) (node (node (lf 10671579275) (lf 900814494413422636) (lf 10671579275) (lf 10671579275)) (node (lf 64324987412517) (lf 9371729702649489375262) (lf 64324987412517) (lf 64324987412517)) (node (lf 778329) (lf 14161674320) (lf 778329) (lf 778329)) (node (lf 17114816699) (lf 96768163708966) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120682653817520134) (lf 819738698689249304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911211163) (lf 7379535391378320605224) (lf 105015911211163) (lf 105015911211163)) (node (lf 106994141370981130044981282) (lf 1152996279987929096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8560226095687728234544) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 8781695110963702595632) (lf 1106053)) (node (lf 127005875314855) (lf 954846689523630104) (lf 127005875314855) (lf 127005875314855)) (node (lf 1126004372998078634) (lf 7600923341861002149928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3490127) (lf 134155988795496) (lf 7379454317793297612932)) (node (lf 8633913991695816810658) (lf 9297996766251510611992) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140750441922736) (lf 7822284274044454305838) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726091) (lf 8781695091172493295628) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746027) (lf 954862082686615580) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906513099) (lf 9371900854828492554298) (lf 15906513099) (lf 15906513099)) (node (lf 16846348531) (lf 8707664924895688933396) (lf 16846348531) (lf 16846348531))) (node (node (lf 1946329101) (lf 819750800632234030) (lf 1946329101) (lf 1946329101)) (node (lf 64324987297813) (lf 7600869293167915466782) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 17181597824) (lf 974919) (lf 974919)) (node (lf 70926889558125) (lf 11140530214) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3211559) (lf 134152364916786) (lf 872488965)) (node (lf 31339370061863) (lf 6420223625954293252120) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 9297942734051098345516) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3195235) (lf 8707908152260916215888) (lf 13624500363)) (node (lf 11068532859376786292748) (lf 9372080980121890029592) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8412670170696942895236) (lf 7600878312461798129716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590573) (lf 7674611224670521081870) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 105564055535644) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477615) (lf 900825483422728220) (lf 4362477615) (lf 4362477615)) (node (lf 100948774286038799349235726) (lf 9298113889528636407886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 8781695095570539806740) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4362330141) (lf 1144021519816441908) (lf 4362330141) (lf 4362330141)) (node (lf 31339772796967) (lf 9371783745845017919518) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 7010393326728413020168) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9003083055948826001446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 1044939574134423608) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 7600833261072361553944) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372719) (lf 7822284272944942678060) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047274535) (lf 8707628891700623392780) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198697611) (lf 3408249) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062944631225090188) (lf 819747494782369820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120437257) (lf 9298059832039456702516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983758) (lf 107761669537806) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893319) (lf 864780749256523806) (lf 10268893319) (lf 10268893319)) (node (lf 105564995961000) (lf 6420223629252828135454) (lf 105564995961000) (lf 105564995961000)) (node (lf 663631) (lf 14161182740) (lf 663631) (lf 663631)) (node (lf 17114783987) (lf 792723698129174564) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 1107986125593821334) (lf 6641602578033813061672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 8707529810309797806088) (lf 680011) (lf 680011)) (node (lf 1153061709118554302) (lf 9003056036550084984874) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 127556100358206) (lf 13356032135)) (node (lf 1044931881915941000) (lf 7379508360984463310872) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7084410014100092207262) (lf 9371756733043346669614) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047028777) (lf 104463000387596) (lf 7047028777) (lf 7047028777))) (node (node (lf 5435940873) (lf 3383707) (lf 5435940873) (lf 5435940873)) (node (lf 91277957943850287122169870) (lf 1135001672419213340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502109321) (lf 7822347328837284118582) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726417) (lf 8781695092272004923406) (lf 7315726417) (lf 7315726417))) (node (node (lf 84122707067016) (lf 878304193193394216) (lf 84122707067016) (lf 84122707067016)) (node (lf 133603213598867) (lf 7822194193255813709854) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1062965522348212272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436549) (lf 1135020368882270286) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543129) (lf 7084360464600666636328) (lf 4362543129) (lf 4362543129)) (node (lf 778319) (lf 7010555456314998652936) (lf 778319) (lf 778319)) (node (lf 17249067201) (lf 114361021104176) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 9003074054247129382960) (lf 1597573)) (node (lf 127005338427527) (lf 6346391613663047041048) (lf 127005338427527) (lf 127005338427527)) (node (lf 9224227823600260169882) (lf 7822320299542938452008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 8560145008904202862600) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3490133) (lf 140753327095916) (lf 1006739467)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 7822320302841473335342) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 6493992582353198022670) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 89620801110044) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 864791188308672540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906463885) (lf 9298059838636526469184) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 1098959680723943444) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 900815593925050414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99517816152213) (lf 6863008537417445982238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 1062965523690389572) (lf 1777875) (lf 1777875)) (node (lf 14020102025499227553884) (lf 1062940778772758566) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 8781695112063214223410) (lf 2483134469)) (node (lf 57728185999399) (lf 7084306412609045069848) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705583) (lf 7379508371979579588652) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906709733) (lf 7231862344203410636812) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 3244397) (lf 9445804936808404729936) (lf 3020136461)) (node (lf 130304007577771) (lf 810734797835190300) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 7084387492795500675124) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 7010555459613533536270) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 113260637044764) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362477613) (lf 1144019866924613660) (lf 4362477613) (lf 4362477613)) (node (lf 114912858267791) (lf 950340894362599432) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135041812513980596) (lf 9445804903823055896596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 237593) (lf 878307492667850806) (lf 237593) (lf 237593)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 8781280757807751200776) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 97867943788586) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 1153029265336860728) (lf 2617319431)) (node (lf 97318121824393) (lf 6641611576436974796824) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117039) (lf 9298059827641410191404) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638257863) (lf 7674638245168773726220) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3506553) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 927833887449874460) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 9371900851529957670964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1144045712428351662) (lf 130851414065166) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10671546503) (lf 927848736225869854) (lf 10671546503) (lf 10671546503)) (node (lf 63225610018867) (lf 7084306415907579953182) (lf 63225610018867) (lf 63225610018867)) (node (lf 14027448521) (lf 1071972720797663268) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 8707655926492527198244) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 31339772813337) (lf 7379472340983537303592) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007643) (lf 7231862342004387381256) (lf 1007643) (lf 1007643)) (node (lf 8658083965) (lf 8560090987698906873904) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4899151881) (lf 3195205) (lf 140750240088126) (lf 4899151881)) (node (lf 58827831894059) (lf 9371756720948718764056) (lf 58827831894059) (lf 58827831894059)) (node (lf 9371810785588483047582) (lf 7600878309163263246382) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108541542600) (lf 129751768203276) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 106505) (lf 3539327) (lf 106505) (lf 106505)) (node (lf 97318524510351) (lf 837765192095219740) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 7379562422871689527354) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657903697) (lf 9445804900524521013262) (lf 8657903697) (lf 8657903697))) (node (node (lf 118757524684936) (lf 927848736896958504) (lf 118757524684936) (lf 118757524684936)) (node (lf 8929061900174174208146) (lf 6715398556030482104350) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470204565) (lf 116011227922488) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255266875) (lf 8781532974780047196196) (lf 8255266875) (lf 8255266875))) (node (node (lf 8412526037914533249156) (lf 1144052854756982908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576115755) (lf 9371756729744811786280) (lf 34638576115755) (lf 34638576115755)) (node (lf 17181638864) (lf 97865662087176) (lf 17181638864) (lf 17181638864)) (node (lf 3252619) (lf 134152230699056) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 9445831940813982957616) (lf 1597575)) (node (lf 8486285992611741450374) (lf 6862900447727854010392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244511) (lf 9371873823335123632168) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990851) (lf 9445777875628221857800) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3473751) (lf 9002947961154144174142) (lf 9597722763)) (node (lf 24741897609229) (lf 7822320290746845429784) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042054213) (lf 9298086850338686091310) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 94568939094044) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 1135007169977434140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906414733) (lf 9371873836529263165504) (lf 15906414733) (lf 15906414733)) (node (lf 8389566517) (lf 127553281785876) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014031999119) (lf 837768497676632116) (lf 105014031999119) (lf 105014031999119)) (node (lf 99517749035156) (lf 7822239229252087496734) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728711) (lf 1099005866588143720) (lf 1728711) (lf 1728711)) (node (lf 141304224768237) (lf 114360350015526) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 13153894456) (lf 4630814725)) (node (lf 57727649128485) (lf 9297915701458217795608) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 7600878308063751618604) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443613413) (lf 8707610877302113878028) (lf 16443613413) (lf 16443613413))) (node (node (lf 94567463469188) (lf 3408241) (lf 9003083092232709718120) (lf 94567463469188)) (node (lf 97318390243469) (lf 900806791724777500) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165191) (lf 9371783757939645825076) (lf 13893165191) (lf 13893165191)) (node (lf 69826438094895) (lf 8707655914397899292686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230218758660702340) (lf 138549404860444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532529) (lf 1144024264971190300) (lf 532529) (lf 532529)) (node (lf 1071971074416656582) (lf 1071972718918615048) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135041811574325428) (lf 747687701855387684) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 105015642841255) (lf 9298059819944828796958) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 78074452492296) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985919) (lf 107763548586026) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 1062977062656868408) (lf 9597689991)) (node (lf 128104984289445) (lf 7379481339386699038744) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551866551) (lf 9371873825534146887724) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310794) (lf 3375485) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 61026049810471) (lf 783720896249823260) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 9371783759039157452854) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976881) (lf 8781505941087655018510) (lf 7449976881) (lf 7449976881))) (node (node (lf 1253401) (lf 1144001175226966046) (lf 1253401) (lf 1253401)) (node (lf 102816619602099) (lf 9371702681051725103134) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745107) (lf 1071972720931880998) (lf 1745107) (lf 1745107)) (node (lf 7852597305) (lf 8781451909986754379812) (lf 7852597305) (lf 7852597305))) (node (node (lf 95119098552453) (lf 1135014321366990912) (lf 95119098552453) (lf 95119098552453)) (node (lf 3825655849) (lf 6641611585233067819048) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 747672308692598792) (lf 1728667) (lf 1728667)) (node (lf 8658083905) (lf 936845484885475376) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110511187370119) (lf 3408201) (lf 130855037943876) (lf 110511187370119)) (node (lf 96218878664843) (lf 7600878297068635340824) (lf 96218878664843) (lf 96218878664843)) (node (lf 70922862583865) (lf 7084387489496965791790) (lf 70922862583865) (lf 70922862583865)) (node (lf 128108407095464) (lf 7674701295563557027852) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 663565) (lf 878297595049787416) (lf 663565) (lf 663565)) (node (lf 131403519221927) (lf 954858784151683100) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 9371810782835944980538) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13577380159482921353264) (lf 93468420816916) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3959660571) (lf 878304193461829676) (lf 3959660571) (lf 3959660571)) (node (lf 31339638579221) (lf 7600842271570151194654) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 134154579509304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980598971) (lf 9445795905419894161444) (lf 16980598971) (lf 16980598971))) (node (node (lf 88858040197222780681601030) (lf 774702701744455704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11585104749883086422042) (lf 9297978760649094119464) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 876645) (lf 936823494652919816) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 9002866888664269963312) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 104465550524466) (lf 1335443)) (node (lf 26940786663461) (lf 7822131139562495524888) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956087) (lf 7084333445201925619756) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 7010402336126691033100) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3490139) (lf 9445804926912800079934) (lf 10403045515)) (node (lf 59926672416805) (lf 9298086838244058185752) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369576645) (lf 9372080992216517935150) (lf 15369576645) (lf 15369576645)) (node (lf 16980484331) (lf 8560036925811680657422) (lf 16980484331) (lf 16980484331))) (node (node (lf 83417800140907063963435012) (lf 100066497314844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 927843783054671900) (lf 3288719405) (lf 3288719405)) (node (lf 129755929673868) (lf 9298086864632337252424) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104664576213) (lf 140747421515796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 104464276177038) (lf 864790088998453300) (lf 104464276177038) (lf 104464276177038)) (node (lf 1098977826827436180) (lf 7379535385880762466334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 1099009165123027054) (lf 1630359) (lf 1630359)) (node (lf 140754468946164) (lf 8781505954281794551846) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 15972810808) (lf 13221568645)) (node (lf 31339370061833) (lf 6715389545532692463640) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691405495) (lf 7600896322462261133356) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 93467883945996) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3506545) (lf 9445804952201567518828) (lf 5301985295)) (node (lf 792728653582860428) (lf 1144001175226662940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452495) (lf 1044913185855307790) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691192343) (lf 810737553727979550) (lf 3691192343) (lf 3691192343)) (node (lf 106114751766697) (lf 1135023662652096540) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071970524325265550) (lf 950367282910494732) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974951) (lf 9445480653445977653284) (lf 974951) (lf 974951))) (node (node (lf 1351843) (lf 927848738104918074) (lf 1351843) (lf 1351843)) (node (lf 135802505322663) (lf 9371873817837565493278) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 8707502788712033533960) (lf 778333) (lf 778333)) (node (lf 140204578824383) (lf 130853293113386) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 1071986461069115448) (lf 10134610055)) (node (lf 1044931881915957412) (lf 9371729699350954491928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 105015642808479) (lf 6862999539014284247086) (lf 105015642808479) (lf 105015642808479)) (node (lf 1908841) (lf 936825693676175372) (lf 1908841) (lf 1908841))) (node (node (lf 3288457229) (lf 3473789) (lf 3288457229) (lf 3288457229)) (node (lf 34637770711055) (lf 864785690750451740) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 9298023804341949300790) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952849) (lf 8560226076996030562318) (lf 8657952849) (lf 8657952849))) (node (node (lf 3825410057) (lf 810740302842593320) (lf 3825410057) (lf 3825410057)) (node (lf 133603213615283) (lf 6862963501421172195358) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 14161412144) (lf 1744981) (lf 1744981)) (node (lf 13872528069060857626680) (lf 104464611000356) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 125905424130181) (lf 954873085252239432) (lf 125905424130181) (lf 125905424130181)) (node (lf 31339638497305) (lf 7379481348182792060968) (lf 31339638497305) (lf 31339638497305)) (node (lf 137453047988378) (lf 7010528434717234380808) (lf 137453047988378) (lf 137453047988378)) (node (lf 8658067521) (lf 1098975073886732336) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 130855843250256) (lf 110512261243017)) (node (lf 102816082649227) (lf 7084387477402337886232) (lf 102816082649227) (lf 102816082649227)) (node (lf 141300197744817) (lf 9297996778346138517550) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255266859) (lf 8781532961585907662860) (lf 8255266859) (lf 8255266859))) (node (node (lf 5436219401) (lf 864780748853870616) (lf 5436219401) (lf 5436219401)) (node (lf 105015105904807) (lf 837768490630152220) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695947) (lf 7822347331036307374138) (lf 1695947) (lf 1695947)) (node (lf 111830139851395719213236274) (lf 8781442893991406600212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550660251) (lf 900827139401121836) (lf 12550660251) (lf 12550660251)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 15570985064) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 8560081975002093977638) (lf 16846315707) (lf 16846315707))) (node (node (lf 100617059377319) (lf 837753097467166744) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001528610987) (lf 7822257249148155150376) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892581) (lf 104462731952136) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 8707800048277673082928) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p38655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43225e5c5e517931c543c64bc795822f245e385a50b2a164c5e98bcd23fe2f2c2dc85bb0b662f3c5128bd10aa604648fc8bd50fce47d28fcc3d9027e1d042f4876d08561f543d588e511d6239c46588c5100e22543b18161098616325e9c1b10b7628925e3cac1179247e45e38bd50fce17ca5e3c7410bd2486c5e987690bca1f3c0d78a25028a47fc5e5842b0f56239447488e711b6235c42d878d24321c3c38a9211178d486e3f485f2a4330d340b852178dc63faa90ac45d2195484e3f185f2a4232f442bac557025a15d2907c5ad0cc61d8a906c6510ce5482e7178022a4131dcc3cf52078b0e134a902c63503d5480e224920100ae067a900c44923aa469c0bd8022a3ff110c86551fd804647ee0be8198902f21ac40b51f9979a06cc560485191962142404c8cb101147de3bb879ea36346c447251f588a247ce3e285dd033547c63bd87790c3947be2ad87790e1947b63be845d0f9547ae2ab85748ae312742b851e98c5e1ab28f3c5570ae1022e085836881130224003808aa3cb192c8f1c62f0ce5478635d86c10c39477e1ab8404a3bb1dac3c651db869a407a8ecc3570811475e1e783b0a3ab11248e9c151033521564358854a3a346e444551cf8d120a228e6c8e711c9472e1ab83c4a39305fc8658409029605441b651c78bd21d1421b87aaa38b12bc27c51c391b623628e0c8dd237a159a446c88d0f1a232c46e51bf9116236c43b51bd919622328d6c45502a2432a3e9c5e90ed21f4c8d687ab237723648dcc8db11d146de0a2816aa36b192c3e151b3829205aa40ac8a31029203646d880ca363239c43251af82921d341e251ad8fa646ae3b4878ca353051486551a782fa066a0e7c037039d469624e8572a22b026c1819114a347196c32c85a2a3431a3c364519f8e9a1f128a9c1c10cb6454a8cec6110c2a04441b7519b84f218728ccc09b016d465e0208e2f016d465631e856f0e6d464e3178670a32318c4338518f808202da8c6c68901360ad4145516d875219248b6518ba2ce0afa8c4c6570d91461e05285dea30b0bb43448286a2af07148ab518385fa0d128c0ca29035e2b128bfc5a102d945f6317865104a219c28b8c1c522e145ee31e872e85bb19f416e809304e145e617a865104a2445a8bbc0d122eb017c2d15173834a28028b8c10b072644828b7c09305aa09c2891c47f068d2076891881ca2db06dc11082e103f145ae050916a8937123424d4871914221c28b5c2ef051145a64128818a2cf143c2ef51658216458e0208130a2c314342ef515f8cf61a728aec64d0c3912ce2598022a2b702440585159838a1824308821b00260dc28abc0110032086c3058370a2ab16d42d1515380ce08628a8c6830d59453e0c181810045453641b87ef2221452e30886c88fdb060420440058fda00128a4c63b0d59065e0cb80d0a28f1a442ef4841891a18a42b0849a8a17142c2ef480b91a621023fac7f5101545162ec851ca287018c2d1514180ce168a88bc061042d22c60df91168fe31fc4458482591a6209289fc1bf009619040f748298c9619c23f7c7ef105122ae2fe87f1115514d624880630a6a195425d513d8d0a1a1c2ef513b8d061b2289cc4930bbd084630e802304221874011874f226f054c1e45135803209ec1b75133837e18fc38281f100160db2898c7050e5d20d646a8834a24f09240df82eb226207b42ff8601224d44c60038009042e1824144512f85d60a1a896c8330ff544ae17c8344a253123c0258641094d20ce4698832908723544215127842e004414451258b2a0f22891c7ef115e1a72890c70506dd447e0df804b0c8207b288ec2b72237010c05b48c39186207288cc693014e0a2a88bc63f0e0a0dbc00581f091531fbc45485fca22b1a3c14451138b6617c2888c1bb00a60b540fd510f8c9619ba06cc6330cdd035e06b801101b1443638283910e65442e1f283d307ce28aa85ec3d707d229ca85bd0b7217a42cc36990baa16f42f485b50c39eca0e1c78b50c1809e191c0fd50bda17a1b9436890c2a17b42f436c90c0a213099412e86350cdd378605385de9bbf1c14318872c9b670284344828c85b7377c16d8dc105b2378216dc2e505b636ca6efcddf1b720b7470851078cc619945a85105919a21ee45e887aa207198c50d46778cc62e1233ac6770bfe19d2880c5570b66168a87fc54d09fe14e2799c1b9036e06ec79950fd81360ab405b50fb860643da87cc4e509ae168a87bc68f0d9543d61fc83710c220a32879c691051143c687886f30dda415a878cfd90dce3f6a877c68d0d8d43b620690eb8f021dfc30e50cfa19e068427dc17d004513d627d859109e943a616580bb21cd1a36346868b0bbd439e50880bf143943962de816ea1c7236c44550e1837e070413148878b461ecc2ef47f38fe6221a86fc64b0d914376096816ca1af12bc27f90d6a1b71ddc86cc2750815435e2a78538a1ab1df43e350d38aa217ba868c7770f451b3e6e98de3045e37a2366c68f0519101e36786090d9905c60bb83f282cf05c42ca8166880b101c2ee8404a19f052c0bd81a0a19b18c433746a78d3e1a9430e46a18d421a9c30e50cb82fe066a864c34d0761431e2d883d90ebd431636d86d5210516fe2a9857d0b7e159a717c099013a177a6e7c10b06d936a60db81ce804f009c017802b1b51009e71780271b9d) (ReplayFast.packedGroup 6 0xec01f857291cf01742d148db829a008a46ac7d524a9234e0a892009197054490148c98e8a496a445c7d5111523060d49172917b071487a41cf8c5a073a459c1c32309229e0dc916e914b0bec89148a387ca42f2450c01b2269227e11890c090d7070489743558b6e43720fbc1b903ed06f60de835486a706f41a941fb837207ea0fcc1b903f109c60dd827084e706ec1394499891a12622b4c5530ad107360db81cc83a706dc0e945278bce149a2b3c5530acd158e2a985628f5717a43d5418f8bd6063a3d6c5e90f591ea62f487a88f6317a43d8452b8bce14aa292c5e70a4914a62f3852883a306dc0e841cb836e072a42fc86b10bd212e435884a8ba3228c2e848999146226243ec8a310f9227646a889c800b2354002486f91aa21ba401c8d51005206e46a881a907b22f441e4801917a2002418c8bd1061225646588949137232c46448479196211a44bc8db112d211646d88449077236c41d46ff91ce1bfa439c8e711352166473885890c7218c43947f791421fda430c8b310c1215e4598856900b22cc40245fd91a617f237fc8c10dfd17f645285fc913b229c2fe45d1913e174244dc89b0ba1225e44e85d08b1b225c2c64895912a163244cc8990b194ace32381fd837207f2958c01906dd15c62da8570a18f05140cd47af8bd21eba420c741218d022e0e2808a806b00d442042dd83760b728b5c1c322d5445e0e09116a22b070c88a4db3838636ca886c63f221944860e2912091630e444585133872244ca87dc65721f543ce0e190f28d9b070c36641f1837e07c20f7c1bf03dd129e24784a68e1b156c38641138aba044a0f5c1bf03d507b60df81ec83d306fc0f442198382086210dc1c104350a160e18284842f070410b421583820852109c1c1042515e62ab85788ae7155c2b945778aae15da25dc49109750a360e1828c850f070c143428b83860a2a144c1c305110dbe0e2836e86e307141b8436d838a0db21b4c1c506d10dae0e2836a9b9f07146e752898b724a2291cc455247148ae225922aa3df1d1c8f7518d838646328bcc1c122f144660e19118a24f0aac89352af828605a2956c5b90be54aae25885a2826f004c09b52a989fe1472953c17f08b20672952d21d0ebd4a8e01c8080a54318c4396929f8c1619c28dac74b23694a763b89278a53716840b55299895e168a94bc385070e3d628e0c71d23814a562a785f0a4df0cd437c4879a4de21e2949c5410be14a060b58145250147062a985e523814a4644788e0a51f1f342f9528d829205b28e0c78d023a4702945d28b24b12d162d885e516894a2e2dd895b0cca0d2419a8fe90cea4a262a885f0a50f13fc942c54d0a314a0e39e87cf0ed2179438b92410f1949de463875a91b3236c46c8bcaa4bf04b49145205837e481292bc11502d546c68d8847c948706cc52152438eea1dcc30e52198bba1e8a8dcc8cb10f12046435881091cb1d8c46288e70bd223943d550d38eda17a421587450f55216e8dc885a986b1db421592189487495c61d895b24ee290c2d883e90cca30d462587e30692434c19a85b924bd30d62f4876d0e7a1f543b188c511ce23943d5842b086230d45b08151248549de93b9281834a2d8293bd277189649fe3f19264a4fb0f5c93dc7410ec515d62db8574a4f3118c8cf5277828a495c61d895b0e7a49943e686650b7617c42a083352486239447388b50df21ac42a68c44a4871db42f487ab0f52104421786b1033e490c60f45658aa6159293ac73d189549ce25584d2a4af069492b50d392b60cd41a48fd921a619d2938c6fb119249be46588b8a4db153c33a526b837e0e62933c39924ce0e6a2bac7290ae949a60c185030bbd499e02381eca4af495c0d98b60a4971d8c358924b1199223e451888ea4cb16ec2f9526380c6035243fc8e710fd498632586c6a3b31ddc8ec525f92b602246f1806d00e2291292ec039016d495e0d99256a4ab17a439e9254a39f070c8e75257a4ae256a92dc435248d495e92b9259835e290a92bc5bb235a46a490985f10be630d42088459189615043e68741183e17a4191866524ab1acc37c87af24a7473445a52518b0616041da524f8aa616a408e871b0bc6159a2b8c5570ae146962ab91a4a49b19a42d6807109561514269524b8df222ee45e88baa49311748d446cf9efe0914367524783ea0ed2922c8ed107f22f441f5243819e3112920c75f07870f0c46c523f8b6217942a981190e2a159c91ec95d0ebd2d162a98119168948ee0978127004548e60a8923782fe068291ac66309a548ce27f85dea463176c28f488b8bc2222a1e1c8db118d0f061e085a10785203e40788a311c1222e3b4873d0aa616a438a888aa45f1dac916c7170f19481e903875aa4571d345e652298292489e2db816a979b1f945ea4bc78aa62d1638a8566958314c406b4a258b6e47aa445c5671116223c46d88a3118e23a4470875b0f521b443c4495da1c6231a4adcac1168a2b044ad81af1449256e5e3815112b625742dd81b3179a05bc0b5803b24051f4e39e87d2a44b0ec4911c3f3109f213c910c8db10b5487e3b491c6909b239c42646bb8d7647e290ed1cd11894846255889391ce224c2c651f98e8e1d2c30e486990d621a2864c8ed110b22f44424bd58ee21f125e9c70f07352f1e5608bc7168b06945a24bd18e2e1d7a5e7c74107a2)) (q (ReplayFast.packedGroup 6 0x179c908458d8bce12ac2c653c790ea134a9e2c66319914f0e067819ca78305049e048139026063a9e0c429179d17462e888e0a72b1d049ca484990920e2a9dfc8c30ff94ef63a0873d19d94eee2ca85f2a4831c5c92053b5a76a4ef49dd8faaa77b0a4414e8e3ea7770a5c72553b59e924ed47a153b985220a7c7de53b785323faa9dac2931c5905560838154a7674dd433793b18c161cca09bc007026d4ebe02393a98c7e07c29c4d389087210bc5c7538996de10c463453618fea10ac21b8b709127198c46a47f58866109c21a8ba68b7f198c9d444c38aa616fc444889121c6224c3fa88c702c2130c3b048d18faa4e22403d21d0ec516fe2a985bf0ad24ebc0b088070fea224c4689360a75f13042648893118a1d82275c4eb09b6168a9d6c64f0c9a168a9d5c539061a14da9d4ca6703522e129d3c7d514dd4dd63189374a74b424c814837d1ed94e8e31d82bd03e14e8653681a917154e7e94891aaa54b1da495287aa99d71cf43a08ceaa73b1cf43a08a7ca7370ad48e75399888243629cbc33f0591215642a88eea72b16a438a85e1247921264478848a72710ac5e753918e361c5c551538f90824e3690e90d2a71747348695241a48248ba427c34d08561d1461a884f07614e2695290d2827701fc0a490e4826b04ec0058134a70f0f645ae53858e2a1d7a9c1c65104354e060048082a6ff111c241537da3861e329bdc6b30f5d4de619486b30df14dde0508022a6eb18bc3d25373889205fc91c835707821014204830126e30284879536f8ed247022fec5fd10d94db634783030511452634491489027204c295536b8eda10bc3d5536986be18729b3c89b10814d9604d8288a6c718fc39652df8ed21c5496f5361897e1d829afc44109054bfe38e91dca50310bc97f5275a3e21f0a8e5c5950b2610fc8e551d982fe476292cc04303e131260ff825e988b01e403e8022988719ac336861c98770d5c616c77d08112d861f486650ec92b7e140840a9487218c41140c381861f34932925892f71afc35c861c92f305f4062819881874964061928115be04ac09291130a82155c2dd897912f64a242a68c43188a12ac6168a430b5a198c0d28b61028a05bc035807509a6008c43a850302fa473493a85de985b4a2462180c32226153462284ab24b24a040968c2d15be16ec2f9854118921fac38b85ad0cc64d7c5b08145249205bc61d806b2406134c43e88e0a6b302e40cc534b8d621da48e6932b0f5a02e4208819ea5e31334945d1050eb5312e25d85a2988f047478f4c1f8b7605aa4aec95d0eb5030e623855324b216ec94485f1188615042a685a7188a179c25580c32426312c331873d0d62220444188eb25e122068dc889509a604f49a540c3a512310c92c85bb0be2153462284ab188e169c2a08c490bc24a0408a935f16c205140618881185a1c742b38889112221fc4088adf2382173c2e5818901ba149a440d2590b7625e44bd812302522b7c011928b00ea05ba061d259028a4a2462185bb0be2153462284ab0b4e1504281817d033202e40618097183e0ca435a852b110221fc87188b50aca4d6437b535f834a2b7a940d2590b764a0456f535d8e3a4d6e08e8f1c919f226446753598d2e125428f53578c624334471c60b0e5d217e1f9885f11c54d56281851ea6a71c0c3975351828e02129a7c097016d4d363be87caa69701ac0b75349895e14da9a3c14902dd4d1603a814702d145be44d91b922dd43de18490f6a2ff164c8bf53438bb614729a0c0450c7a129a99fc4a70c72147299ec1a12677030c0648022a67319a493e5337a62e1e8a99ac52b01ca1be2999c3630e194cc63a292bea40f46e444d9206a65f13fc29f4ddf872e377c1d0532d8b4205ba980c14502dd49d63b8927526014cae8e6887f0ed21ac43d485870a554ca602d825ea53b1f8c94e532788c6066a92cd25915bd4c962ec87a2a47b48f42b3532389724402990d2910f114c7e29290c90f514c7685e8266a63716e42f8531982a21d3423183c4a62f176428f5315840e1d3c32e5313807e020a988c74d08c61f2a987c05701054c363ed876925f71cf497d530b88ba4c12984c083260f004c09853058efa1f12409c88510254c0e92185dea6031d9c3b892fb18954bfe35987aca5fb162c3af52fb8d621ea297cc519008a129a97bd1cd10e94bd622f9200a5e71d241ad870ca5e31494977c5cb0f514bb613f840a8b1b163443d84d2a5d716cc2f752e991d2470c90152e58b624b92973c78122d54b961f19282a5c71da439e87a8a5c3100c2ef52dfa38e487442052dd8076020a96dc01902614b6601c851aa5af18c486692d58c161cb28dfc4d5237e158a969c01101054b4634b86f6a4f70f6493d52078e2a198c90352cf8c6e1ab2966c5010bbd4b2e2cf853891b7054c46d4dfb82b237ea964c84d179d4b1e29590c90f591bd629286f50fe71fcc45f52c5895648d2961c14b00454b0639e92bf8ed21eaa95ec19902fe11a295dc4ff0a6d1cde255852a8e631cdc3018730a573188c6d452b78296044a95ac68d0d95496e3b887c6a4ab1db43d551738fc645ca901c5e523b948060ff83c8a26f081489b516fa2de1d6a8c2c04b0c8207c28b9c74d17a945be2c384cca26b1dc43e1512f871e09341e3512386ae0f0287ac6b3086a1eba86ec1ff0781430628385dea17b) (q (ReplayFast.packedGroup 6 0x55143f3953f0b66479c3979541825a54a2a9fc1150c0a1834944866f001e184c01085eb026616ec2f8854d0d8e550caa0953f2a93069449e553f8cc654faaa1c60d0c261b1c00e818b002e034c302866f2a85551e3c185deaa8b003c0109265284e04caaa1c9f113ce27843319532aa83277c44589e2aa7f00740c5801701a617aca99888b13c9374638a8dd0aa7b058c2d1553b851a0afa27bc07f09ed42a68538ffd0dae42a2a9cc6c90a7d54de3318878aa6b09540f655338d6202f477355318bba1e82a97c43f090954b63f492652a5154ae3318902aa5306940d488f289ef123c24885bd09ed549ea2d8fb8aa4b071ca1f552387fa177aa90c8110311547ea3a82c0aa3b1ddc3d053dfa7be3d4aa8dc559092254563a69514aa331ddc2ef551784ae53b2a8ac1490b45544e0a883c8aa23075419f8266aa1f409481f83751ed154360f8833f03dd519e1e08205040e453c8758408a64307541cc48798a8649cc43c86fa9ba3178499085669b933724a33950d1eba08fc6e8550da8ce3d32a85c1ff08a60f22a84c56f094d1e4e325868b0c391e2e19895068b871e2c2e18792aa0f1a6c37b548b81421a3ca45538d8b624e3493d550589024e6e04d939b08824632a81c011016d54062168b6aa9ff0e3c20454fd817e2ef2a7dc1c503861032a7cc6950c39227e0dc889ea9ef45a40e854f580b602024b9c04312e553ce30081eca9e3538c0e854ef81360a12a76c63529d7010c0f654e98ca20852a73c63504b2539601e81eca9a7094ca6954e38fee2082a6cc25b069152d613c827729b252d410c54e18ca2464aa6fc1a312a553762778084a9b7111c24054d98c1a083c01154d780b6015c18954d584f20b02a57d4af176117e62188cd2837b17e40de54d38ca2534602d8218a99f46e493954cd8d62325aa65c657042953260308212a98f02f464254c580760212a61c05b042d530602d8212a97f194410b4791867e120233fc67f16ae10cc5fc467f887210d45a545d18cfe1a042e88790a97b0cec24054bba2d2529aa5cc425083e10645c754b7842e52d600b861ca96710dc2158b9ca963013ca5054af885233daa56c657042d52ae1d481f883fb013c0fe54a980ae0352a53c05305c65282a52c05b0045528e5ed8be108622d1aa50c64903f5527e5d881a5165d5276351861ca937025c069549980a6191c0fd549780ae034aa4ac657222d524e332832307ae3f622c5c3811ed50ebe217843916bd0eb61d7858b075952460b18154a91f02841808288a2d71a24157916aa91b00bc6d4548b86120a22a44c73d0faa1ea2a43c70506d9521630590cca5831f3c960548389d218cc01f84a6a903042404f8022a5031db4940547f98de434c63d547d82a211240cf547b8e8219a43b054798b5a198c8b754779c963d241518feaa8eb0a1c146809b059151ce8298fd70dd24142a38c663125951be0fa84351f1151b61f083d107c628aa9fec73d27f951ae19d8486a8d3519c7ae8f3d045a3742a33d467044208e46ed54679bf2088c7c65465897a19baa19c6390c7a1e926e9c6651599372e3318be89b93372c11b822b048637226e5cdcb047a08946e94dcba866372aa31cfbb1eca0a447f454618d1e4d92a2fcf651cda0a747f44f838d4a1e826f8c66512b537566f8823d044a37526f8cf83044637c2a2ecf531f5e0a5c72b545b9ec60a5c73554598742515e0858370a87f515ca1f8e3f053238b2a1fc29b287d515e7378f67052e3ef2a2ac2250399514e00480190265514600380130265513e8348fb50536399aa26c1dd0e4e0e624b9c63b03d925c64b98970a89739643ac8e7492eb419c1f78fba92e725cc1a68974a89315342f754479cea0a5c7e154458c7e07aa1c6c71b0719510e9ba8670a8833d8c735829d1fcd50fe1518f42a87b010c0f4543b87de399a425c00d016d0e36927811d1122212c1c6543985e250de3478286a86b01d4011543384623cd2a18c25503d12f365e68593243550be00c8138a85b38bc9fb80b6a85718ec0f55429808204e2a13c5b30be550963268750a8471e9c9ce54218e2e2a1a973c17f08121014973819ca4ab1cf492a40c581960314011541f808e15e2a0ec047009615caa0dc607001a1864098872f23d55066325866f282f18043655415838a070c20289968a4b172c2925413a5123292a08c19f0bb6167c29f540f9136483aa03c5b3280a1c146e79406a6e34dc4204540d8e0a502e31b872ea81316cca01d1e7280647aaa03c72f0c7a15caa02d1eb23ce042ca01c04902615006101865ca7ff1f3c3b493fd8ebe48743d451a5a346086a2dac5b523494fee52181d0a7f3182433753f7808201142b953f584020c3a27dd3e5033e06740a784faa7e747e43e453a380864e8a3e3c09701a91aee3e286bb0f8d4fc6301836aa7df176428c53ed888605fc20453eb82fe06729f4c6110e654e4e869885527254f9e3a09240a7cb05ec0a5819aa7c71d141d853e19486126295bc17b256d4f7e1488fcca7bb05e43b59222a7b7110c0ce53d9829647fa9ebc6ab0f414f56927811d069a21229e9cc3510b6434a9e8c27508094f3e3ed90a0a79b06041b653c18e160db2961c14f2585488e1a6842924464f029e5c5a90b5a2a5a8fac7e723e923463a088d0a7931d0439e8b18a3eb17cc2c9859523e9233e4678762a423) (ReplayFast.packedGroup 6 0x4aae3a792aaacef1d3422b934cace302ecb3856758e4e1c8430e5673a48a0b9ab38c0bd14b159be2dc854f0bdd59b63328580acd746e426652fd91364bf2b34c32914a9599e8898a8eaccb198c37f56638b6647aa259c491096559868e185c2ac731c5cb1c565f87c60f64651565d8c7218bc278565b8cc632e2b2cc74d08c21f2aad5c3392b55594619c9650acaf046c44656558fd6509a3afc74107a61d7ab29c62f0cdd59460ff9588ac9f0e8431b9558ac9b1c9c39091e0ac97181c30c872e91c717fc47156499eb240641bd8f0890bf217c8ee56478c0a185c39756458c1a185c3a89584ac87185c30984932a8d5906303860f0cdd58fe302860d0cdd58f69d6866eac77183410b56398e2a333aa9cc60d0922184c2499538ac6f181c3078670ac6b181c30781c1037e19bc12f523d8b5248f2b16c0972c5958ce12a95ceac6305241e4562f85fe097ab16c05701a158ae1e483c10e920dbab14c0711469589e332873d0eda10c44725443a36a510ab12c6010c1219c2b11c04703dd588627786749b670c146d9561f808e570ab0ec1d507415166a2c8398ac37025c06856198c02180c3c1561782160dbab0ac74f0e921a82b09c73d2c26556a03cd32900f2099ab09c665100d584633195f8ac1f1c0439785ff0ea15836109821500ca468ab05d047031a3afab04c21700ca0f12b03c6d720a9426e053828c9dd3426c0c68ee8ac0b1a241455603837e070c15f56018fca1e826fdcdc71bf557fe0ea82beabfb1f94add55fb8cc642aaaf0c26704ba19448664bf5abc20fa41ec8bf4ab5f1f9cad755f986522352afbc665181d57d690e920eabe707549cb4dcb8cca372a60cc335183157c6ae88dd0abdf0cf42404bc78b522f1a82fcfdb20be1b8c82955ed835228e2af5c52d0bbd57a652b929514b1579e19f848aabcb18c44718670abc70ceca6d55e1946a0f5c53c55df8b2616541e255dd8e061e0aaedc6010c221cbaaecc7030f0618049a955d780ae0202a9fc7692a7d467e3f3844b233d57563a0873d17f1574e30086110e5957463b587691805573e31f82b729d5371e0ad815f1b8d57360ad8f18829b0f041e4814d06dd572e7ed90570dba417aae4c74d0f9154fea9f92c09e231c14ad24dfb9bf63c326fecf1102b237f2ae3c3d1248157163448286ab8718ec0f855c184f6102aadfc63f03dd4d9e9b388dcab7b18dc39655bb8ee21e828aac4af22a956e613a8310ab6f033401155b5888a4352994d32904cd56ce0f082c8a24b164c89255b1aa220754994d329010556be2228484ab5b10c492a55ab83aa3122982c445260956a612795a780b60212ad2c63f0e5d568e3be8de108154fa630093e8ab4306fc1cb559f889e2f32acec26b07e9566e85e8168ab330f0c2c054b9883a105c66b547ba97251ec5d35597800e002406851c58b72153c8e25271a4e21d8a197c333065e256aacac74f096a4402ac9c46122e52f563f18bd4ab231d6cac7c3c30f1156362f885910a79562e3a0873d19c1364e6c987170e2a32f26c9ccbf0e3634626b3cd671b261b746cd558983aa0972ac3d0691f7a0fbc8115585892215642d152af8b6e049495750b386ba560a804c58f0b3605a27e3d00921660a547e355838286044aac0c58f0b3605aa94dc593253555fe0a38068aafb07140e083c688f73f947f785611df111e623c847508f63f8a23cd03508f23f52827d0611e221584827547b882e51eaabdc057249700e40424dd391d248841f94933926624d401149219242247c01147658cc6374a3aec73d249516063ae85810ec937462d48dd0aaf311843a681492401250e1d083970e0a0dc24a0c9411286008aabbc14700ee05a25d0c6b1174155d622c90caa7774eec0cf55738e7a1db4358931eaae31d343a3836ca52b16e494a556f833e16542f8556d8832104c58c556b82a2117c0cf55698b2217c2a5bc60f0382070c30a86c7062152ce3328663146151ee2098419173551ce0e094b6a8ab0f5ca3d50f1a1e251ca9ffc73d27fd488e0bc9222a6571f449954b618b622d829dbc41f296543d63a290f48297052c0cc53898c4651522c5c3850b154d8614893b6a4f74e243d393609877115c61d46ff8b6249ea2aac5550dfd23060d688c0aac31f5cab055098c7a5422a48c059292150c601e9430a79716c49e5532782a24c9a8ecc45523b1073e0db81ce91670abc459488b8bd2222aab3c14523fd55962d98572aac716ec90d53af872a4ebaab0c76d0832556a8f7c35f23dd557e0a48c1eaabb1ac429287acaab71cf43d5546786ae07740ed9466a2ab155c8aa555987420e5c382872caaaf05fca8c554f82fe0662aa4c7e9284d551681e908d07063d9aaa0c60d0c0a19c2446c71d111a159aa9fc8e923861e22776d52d091e185c3028eed0e5a1cbc2d995410ae53bb6a968613003a183400b818b2a7e034caa287db2a9e069449880bd1de21f9c7769548aaab1f9c932555391d2470c8d54eed8d8e1ac4776553faa7e554624784932509553e247954b0e2a069449a554d888e0c5aaa5c5b323cd55160d28938aa87123c30b86050b6e15cc8f3812d0e5d54fea94953f0c0a54b430992890d5a123c93285bb0f9a1f9caa485730be215042a6954302ce003c00b806b010a0cfc2408411258223ac0d2892d126a481e2d69206aa7f54b4302848f0c2e)))) (q (q (ReplayFast.packedGroup 6 0x4bbc0c6955caf6b0454aaf57b380ae1f1abd8d28929895ebe067956aa6a305ac9a88166af5b0a648af57ab8726373abd4c6310e5d5e9e009801901a942fe36e86e9217d5e960848184af471104a5e57a18d624bbabcfc2c10f4643443ba828caf3b0284146579b84ce097c02d821aaf33066cbcbc16f02d6015c01d9480af2b00f4bc9c63503dd5e460508284a15715742ab8138a02f402c3ab9016a00742ac80586db200542ae37186dd21555e3e30b800f06de04e494d83c4af1b051402b816eab3716dc095959aaf171c141b5418f82f20504214818eac470e54b1157898c42227cbc3c49910de209a91dd23b2cc55e1602b80832e97002406a5477a8ee5d2abaec5830b12134a3b0c7150ec128eebae8a3aaeb75d6c061546788562392141c43f28ce0d5c20283c1072e0e64103820524761cac39182830c39519e21f9466a957089ca5557838d220a2abc0d0271ed60dd482052ef90fe4734977577f88921212bbec7e7284d5dee0fa82e8aa1b14dc29d84b701a13d7601e950c9e8f3d1c7ae822b1e6d51debbd9477053a39babbdc2a3053e392aba5cf672e9651dabbcd1a318955dde3b887e30f3d5dd63a283b4aee71a441435771821204c2bb7c42326f55db60a292bd2ecd5dae3a083d7248d5da63a687caa5df14ac294858725dd5d9e0a2819eaecb1df43e1576389921262366c3f90d995d8615995c2aebf06d4061575d835e2b5abadc1b315ad1a4e3498288aeb30f049b1c3c50e9e3092613d363073530960b7848100b6093c10b4c238fce1212610c12d2cc53076ab18c270fa21da42f485bb0e7a307461291130a824a242a68c211846198c358930d095623acbabd31f2e63171c4404c1daac6309c2dd8715111616a408a955f183a5cc48db8b58ae631cf43e8921f11d6226c3ad92890cc63082b04c3c10c161d24b0454b9802a006c068547ba97251eaa2ac5ad28a955de0c09730a2b316f4abb414b82f6052a84dc6932135455e1db82ff07f2455c8ac828c910316b444054b5838252d2261c5af09854cd62a39334a8cf06fca3345d18cf61742a16c5572859506e00f941aa7674ecc9ab534b8fa24d2a8b7c5ad22dd46fe2d391bea3935b6c8e456c5ad8a146abaac5010d291cd63828734aea71b0c29f575187b60f3c66f574f88b64d32ba6c63f0e695d2e1508e2c981f01bc60757458ade5d12759c7690f1d388671080f11d655d262ae855b06d955763d785872ab95d1e25a853891930f544645745a59e147ab2fd65f14ca0f4453957438e7a2a92ba0c59f07915cfe2168cd2ae7b140c05456e9add21c8430e87272dd144e62ac9138a6c74d8c1cb573b8caa1b2ab9cd08d1f820a547f757378c0a185c399573580ea4a32b99c55b0e655cc61b09582ab430714ad0572f8d561e8ab96c55d0ab60dc2b95c69b0f1d5ca6100957e97a30f745e844a5894a15cab93c5b522e215c2b92c20304bd56de06395b6a5a313fc2a593490a3a1abc96857238b1214aab90c69b2e3f0cc437d571d866a199475a571b8e2a1d6ab8cc07109a54d2627f854b26915c5e22d86baae2b1d3422587c8ae2719945fb57118bb25962b87ce131ee6088c7d05701ae0223a2b86c7712cb125764ae8566ae17166c0a3920aae1309dc162432386462352b83c76d11c94bb68a792ed00455c16332927cae071ac45945701a4420fd2870d64121c15bfeb7f8a2f07c22992b7fc3e307d22f9ab7ec5b7268a15cc2528022adf700ac31381d0adf3042c0238138adef189c0e656f5a36a1e76b2990cd0f3954260249508ade7150488956f187a60f9c4fe56a1883a5a82b77c5910a714cb62c9932ca25f0994897825caddb052423548e58e7a2392b75c04703d15ba697986a70f455b9e1ee83e507ce28a2859c12321655b960e281c107955b8e17e9658a9731094a5c56e18e52598ab4dc3572d355b7e909859317a94cce38f9332adbb08a4a5840c1944e030451943338cca0ccc37c56db838a070c20256d98e521e8ab6bc4cd220a483a46cc8d911d15b561f09282ada702ac0c456d1a55e008a923c1410866491ab67c6390c6e479ab66c54309560304b65c6b50fe55b260208132ad8f01ac939536da6da1012b62c6390d5956463b4873d2b21233e2d883d90e82233ab61c1d504ea0b02b60c6090d595afe475889b0eb55a561f09694a3a34b048e88bc6911b178444656bd8c0e1ab2b5dc6150d59595e2f09656a2eb018c8ba537da43e4df447456b98e464bcab5bc05700454e162d49384aa6f1a6c2d69536ad6b16a42f087150ebe0f0c8ee53398b5a4ce2b59c66314055ac63579568ad5f00ac0e856ad896e43fa859c18121654cfe99f851aad57164487f56a9a71245a495956a780f604a40b354f38086026c15894f305115a9605e8c96ad471c548ee56a1884231a2b4fc59f02dd5a7622d93d083a718b40e9569b88a64f422e1c69b0b855a6603080d0ad2f4784b2c446183fe1d3423083c8978f17845e356958cd21602b49c7eb24c95a463989092ad1f17848ee55698a9a55a495d568d8a9a17c2b45c54d2d1316ec2f856878946552a3f9c6f90fe614aa54ac5470a922a528bdc57322f647aab42c8bb11bd4bf62c192fcad0714d42d1568187a60f741f38a60acff0f84b36567d882e107465055f78cc657da2fcc4370bf159ee3328663180959e666c83d71809) (q (ReplayFast.packedGroup 6 0x621e7c68ebf05aa3ecac42c1b513ed620e0e081bf04bd5de68a09778b10306cc0614c35a5d6552c31984e10ce5216e3a2876d186a216c3d8522582824892bd5c7052f5561fe0a3816e919304fc464587d889a1222c3dc60b0e9e0dbc1e2530980764c229eac71b07a24f52424d24f023a2122310c02d0c4161e67c682371ef561dec068dd8b0eb618c5265225869a05e4912587390a620540c75871842a532c3a59134b0df0854a6482130c1a001c27d586d803a00840c29138b0d728fc0a08a0eb0d31f6c52558678fb62b9ac32d42b288a1e92c31c1af15d1618620991dab0bf1f34932550d832a027ca8680d6a95b0bdca56402982ba00a4039585d8b6e479ac2dc039269d5e26264802d2f114836128920cb0b3218c3fc8072b0af0bec89a5535807a54d2867c4bd0105155699d90ce869f1d04389834f0aa9542e0a4950ab0ab0ce415f4a439486073aa0fc04b283d4c4699385dd2621614e96185a2aeeb1d1442888952eea12a40f9865cb0a31d341e4584f895661362a2852aa58f1adc963584b90a24942952c70f21a1356e38a873d254935466ae8d5b074e35426cac6d70dd236528dbc5bb236d612622c91a8a5e71dcc97958478d565472c22c7cd284d610e0bf85dea5c3100497058418a9a146ac1fc7e90be9203e4078188b07b01ec0b65839880a60e4205583b807a059ac1cc181290d60de09e816ab06b11fc7e15833885e1adc3b687b0a66f1aac99b58318a62101a8e2d1c5080d60bec17842d085e2d5ac17cb4d0872300abbdc63f080a0e448985763828a5f82b11c63f2c455c3e2d184df02dd57ae0e281c1078142965648ad5158610e421a8aa9235a2b1a310c6212ec5229e0bf877d08ba102a000c6490cfa0b5c00045fb904a20cc88885fb114d3cee2c8859f0b2e4eb412d84df0ce53b7676e8f3b04625c3a76ec1c7047a5c3a5b3cb671dbd3b667738edd099237026ddce192172132485247af8fae1cf43d74b679b76132476c4027805a009a29fc465019e1f2c2ec85dd0a7e167c0d04b598e3648f23e9c5e10e2a1f4a404c07f21c91596190977a89834cec18293e482c31cf42f48aab141e55242d88b670aa6178c08c95eb16b62d645ae813f07b248f438787e923ee4ab45af8b6321a623a447590e3101222542b284c102c157ae38d83e324792d665558a0f2a922d9c08c85e30b621cf43d387e90bea486c242848b0a82472c223831b16be2d649b588e911da438c45d85670e1e1e942a686972bd61bdabfec357087e448cbfe8404b05b44643449187051560ae39487e925d6552c28887a4a4df199493758298a8e1d72c13c01500360352896c67b012202c489682709cab607c72a5825838a070c20758238ab60dbac10c67504b6059ac0dc149079205bc0b596cb80b6531297ed10524994b260a281988b8302fcb65452790ea21dc43f91c30a4e170491745c58ed61c5c1ee834d0e824bf42e2922d2482235c2c192c8a5fb1d041f9922525fa2172197c32f0662030a6f5c0e31bd53956c0d8b8a9bdb39540778dec8147028c06a581f8e2e1c6c5e056a1ad42607c5c7841516dd607e209841b16e1607672880ef1bd1606e38a8b88b033051c47356a1882e5a827a0c29b1e815b062ff96c0aeb7574c96756af89ba017425d462b8c565abab9dcc7716e610a4635468d8b461a34b9d570b82865c2aaf5c6b30d6a2efa614c1952bd530762a486631ff928ee51d85bb0be65d6c60e87e718514ee69dc90c5a18a41ec368907ca77341fc84286e721154d86c0c93b926c23eaac0ccf491ece0a547a158178e2a480c948d291178d60560a18370b027002c1b85811888611241b8580fb01e1d643aa9086b01f424c3ab9088b01b08e41168f38a8871dc4a215297a52e3c22c05c25502cd0dfe820837f1e116026c04837907063d4ac04cf5906fa4062c03c58b252f4a5c820580584ae4812c01c10b1b9e10fc1b75801888a2f32ae0c023229e5702409c4ab0a8a02f440941fd805607f48b48da8afff0514aa7572b8bca5caabfec3992ff7449c24057f9887e0d5c202912305d61202bfbc03b02715fd61ec920eafe7164c2f956018ee21aacb0057f1889a1202bcbc151088e431cbcb8480afdf192c36486010ce15e5e0cf979705ea164c1e44dd3869a374c86957eda512129abf5c76b02e1436e0bf90daafd349e4bf3c5dd264d5f96966861ca1b7116486d558d8a9a5632bf1c32711255f862dd9799af325d9a931c5bb02a21d3423193272ece469c2eb85f10b4614bc93157df80ce085a42fc76b10bd5f763b5834d10bd01de0a3807721c95f6e8478f6d05323f0abecd1f922695f5e3b487d10f515f5605980b500455c1e2179706afa75b6c3be874d081644dc8a757d185121104145514da29a229abe7c5170af158a61808651222d53e62ac855b0ba61754a7c4c0fac5201b46075629ac522a5a275c4eb0ce95f360a485bd25555f2e8a9821900ca168aa5dd4bb03a14af695e846eaf9302dcbe3c09903315f160d28b26af8700440048084870f0e1c7798f6b06fe3d4a1c3c3871e060df478e4387870e0dec81357c1802200240404f23806e00cc79157bf8e021c241cf57bd8c560e1c01981d0af77188c0e8483984420742417c82f107200060fd800104e15ee62de84b3004601dc27953c3889a4f0abdbc45117994bbe8e6887f0d62) (ReplayFast.packedGroup 6 0x324c3ea925511d2470c2248c6d15e6427c90181af18c61c3c6108a5698df16e490d458d889a11446378c7118d2163452f81452ac6499464f8afb0f9a25fe99a98168b1b1124226845118de31d43a086630a9231c42d3855312fe31a42088157027e01bc2c68c990a9a17d43f48c8c98df1f546388c69089211342088c9718de31cc960873d243a326a637c5490b4e12f4ab187e914a217d492a866300de23ac44d91b924e615346374c9798d2434c475889b0e8a5fd464b55c78a9a17d264bcc6921a623b445d88eb2372226c3a28c710b4e1134ae3866326721d6c387971b2ac616ec980806b0a9249ccb468c96ae37198c52e8a270fd21e942a495e70d2e5c7c51d55c798d2434c475889b0e8a326c6385335822a307a64dc5a70cc65c6a63ed33524e531c64bf8c6908921134228841118e232743b687d521a631f44748a5b101a48848e181452ac6326c57b81770bca5cac3c783f514761a5c1348c1f022a49940c4847f01560b1263ec1af15ed25fe634844d08a216cca13921b0f9a25fc64f85ad18fa297c0d78afa98fb1124226845118ea1d040a28c1f025a2bec63385e52b8d25fea1387cd0b66486c6348449089a10443b68c7d18e61d1486985ad0cc623ac472889b07a20f643ad8c6512fe297263ecc690eda11242268411284e1f3488985410b664b042d6873d0cc623ac472889b23721d6c387954b092a133426a84ab00d64c0463e806f14a131f61ec8c798a9a2962634c44308921134228841118d232043a297e10f9a1fa463f92bf11d6226c9448c790cc6483c2d686ff07a21d6c5298c5f0e2a05149138c7cafc3110c22685f30b76294c0d78aeeadeb3794aaec0e91b6d3236646955cadbf04e4003974aabeb1f3c1ec8d5aaabb297c4fc8a5b25d22972646d55d035e2bb42d883d91919572651381af158550dea1b8a2700de2f7aaaecaf9035e2972a1bc06d00e2295a974c7cf25821c549745227825a489a646cafb27e22bda637cc6f2cca3232933d26b24cd4fc63e78d5aa78f4fc40f753839b9a08a479c415982b23c240af8dc482b3056c0ac8df2a6db16ec0b752f384ba4e0c13351d78436442284fc1771f931db46e94c55885630f63a2885521a52b9e331905c82c3058461e881315ce3154c408fa9a43616548ff4c5b88ba5b7a62acc5518b60f4c0614c5b92fa47d43f495630bea15041eb83d912b62904526842b09160c6c19e8893147531564be988123ea558c90d85a5035e05d45208a4d08561db461fc66311c92b9e4098c3d02c22b9c3f18c5515d225f43f480c302ea107c1e985ad0cc630fc47297ff0eda2b7261fc97d0b5a05d419b8663059a60a44728a3b0eda61240678c3e98ab1fa4628d88501852b9e409816115ce030c2fa854124361694a13897d0e8249942a689f715ca2b8c09f806f0aa6198c2c64ae7a4ca62120b0c16115ce030c0d98ada95cf0584409956315cd30f64098c3d2ac6030c0d681b3155530f661e8aab035e283a61ec1a5286d2b9e56d81af147d0586409816115ce30f491587e3018628ec0ba832712fa12f43318c4f068a402a627c7712de930f657498812ac661d2259c4f909ea12842594ae7ab262ba40d995930186558c0d78a4c82c3204c57381608a4b12ac2a186b10a4a5222573cae7035e2b9c61e81b5018631363f4977e987b2b9c61dc1a9155530be387869721a12b9e57389f731022b9c3f48c2f2efe283a617cae730d52da61108fd896c71c849794ae7aac6030c0d68ae71232245c5258aaa95cf558cc404a4b88be5d8a0b0c81302c2292c4fb95c901862b9c0d28a0e95cf1fa451d86b30f4e05d422491ad16c617d45209831085e427a525ca3b2ac6030c2dd897d0be2150452542cd8a92292a0b0c16112fa28ec21181750d662b9a0b0c813059a030c0ab81a902ea0582166ca3b02ea1acc1668b630186108c573897c96c71fa422493ba95cf1cf41f395f50f5d0b3651d86b30f4e05d44be91ad2f2206d406187e9089217d4c18909f1f920b3416990151f52198c8bc90b89497108cbf149838bb6146242ac8551305204e4098a4b035e2b9a4c1c13f069a475a4c0c12d0aed204e4c08813018526062dd8983130205d44be85ad0cc6152493285f10fce153462d8c5509562b9c0d28b69028a5f840b7841100d629149e34ae1888a59dc61d83572246060c9b64a45a39a21fc35885472ab925fe3878c2092fb4a244be9869018525f65229563189e2b844be897f310e2d8c8fa81452ace314461e8c2f11ae473496084112fc130be2f28175240648bc3878715185e30846265887834a2b82c34c1b315c1619e06792a6ab9306cc4fb4a45a5122912244c2fd091150de0d489f6a70f04644454a45948a06bc570417582ea617c9c387d515d14e1e0ba81af0faa29320bac1750fc2030a409c1b315cd1e7623195c882eb05d48fa879d0f9a4994c3481a330cd1e763ed8b6882eb1e743f080c31026567c51d91f530021dc43e6938702ea17cc2c99135286e1e84341854d01ae1b2c32b988682eb1f3495687e10186558c4098bcd0822567c51d922b23ea62242a681a902e9622ebbe80c2a75350749d4479d8f9a1dc48da92ad0f394e1e3f080c323ea558c9159387311661ae0d289f690271f342fa417593ee291c522986b02ea1ad4409588b87b2068c56d5387a70e283ac44c66316c5))) (q (ReplayFast.packedGroup 6 0x600409992ad12b225fe36387d512fd236627b894503261f6cad789590ed223649864f9f8fce56d2797c9110366252a794c4930ab254626ccc1b3124931c64889567125131be35887450f51278e333927293bf158478c49cf82fe4f6a279c5bd091e124427884f300fe55024d9c76d25f513de27b89b330be0fb43ed87d5139e24e4638893c939f1f541f689cf18e206bc48649cf8faa1f6c48489f123ea537a4d9c4f70326003c010801d002e26cc4e789e30b62277c49989b12efa24e4247954b0e1e16cc49e873d261a23ac44d85f10eb61544a3849ed889205440cf83c109020bd406a49df832613dc4d989cf035e278a4e7d5632a8627ac4e789ed0d624c3447588ed2372221445d928917a6277a4e7d1f5139d278e247890711e6552c4d8870f1212480c3b588d7239a4becbbe890c936713dc0c9800f0c2e0084302855f136604cc4f187850ed61c543968c6f11e6480c46b91cd25f624343f392ad2c7e428a637c55f0c2e18144f187850e5a1c543b5800f004226cc09985a909ee064c63e8c6f1b321f9c49e86b102b64ff2637c71511163cc43f3893c93c726cc27b8f9f13c606bc48449e3801e157c01089b3026613dc1f681930c2618343f48c710d8e31bc4bfd63f13c60464486952b12fd278e7948f2f0cc61ac44f14f9f92721fa46ccc8f3001e005c956963f125a51c47cf49b389ee558c0c98d99227227c44d986b125f623ac47691b9110a22ec9448bd313c144e6ab191f51dda254a6ccc4f71b32555449e888b022a3bb460f81451221366630b95630b760fb43099817022a557caaa87832c8a0514c364c71af6e31c264bc451218d233e38a8c6889ef233c27b81930a8e0cdc2dc848f0922154427884f32a82096c7f3496f8fb225ba4bfc6b1217125060a88460919f58fc27b8193091e003c010897f1282233c2af95652a9604c41ca8373192e51c447983e72075325e0d8848f2a563d9481d9073006e18b41f293fb0935233e46787e1036651c44798939126a0f9c38a95992d1d233e3f0963f07da179c0078021003a005c3b887e330da49e464b892d28e223cc49084ab1b3204fc4674c978fc6325a851c48f2a56241c85d8f290ac2428a64bc7e1036254ac47d83d320b926c6247800f00425594aa589938e5204c24a0d27f0fc2550c24885590b76545493f894113c226c4b5a89de928312442ac85bb2a2a003c010801d002e16b43318993128206cc4994993a4fe264a4a0c5bb001e008400e80170ed61c542f08c690e721d040d69585028a25024bfc4f70326325c4bf509f836224327cfc08300de385a64bd56111da22ec44288eb23721ac43f08bd3036624b2631cfc31fe20a54847496b882a567227bc4f70f9a49944df44f7992e13dc4b585590922318c4df81450b76561493f951512521ce44eb9543135e274c1eb8c998e2a4e141e19202992f252c0d28928991b1c544e94c7d8232605a638c77130d931b6ab293af2a9513de63189bf0ab212442dd9515125226bc3a084f724fe275caa1876b13a61c542f285a90fb631a63c691c324ed13de32f866309ee272a631c19313b61f54358876d291223ac8dc88ed110a22ec5e989cb091e003c249801d255a15443f5851b0a321aac05b4bd38a8e16b433184ab18f92d8618580d493d3113ca3549e7889e120a4f2cf9f074e412a4eed8092f01273e7768950937f24040d7892893671db43b589f0934306cc4794993836624e24bfc1b3127925be20c87ad8eda1ac43d6494f836224d2498c777098516ae2d596568327064c4e781b3126124162db8572898705fc89c41938326130c4f3877712de241489c893102fe253a4b7cc6d0325130e2618930929f068c4a744c3991a1e140c986170c0a559c4a7954313ca1cb44b795af13d2130c3b487cf11b125be00780212abe5ff409c44c393d2318c96041939262064c0d2894e8327130c4f381930f9e264a0c9c9310986279c64b89a1137e064c4828145244e25fc4f241938986279c4df893112de26cc3a0855907b248fc4f291f50b6627a4b2196450856064c81a44c3898627a48fa8c708987558c482896f136604fc1ec87e9192e26843a080210c2e0dc400785e9126231a4a1392ad13ca04cc4ee8bd3098526062db898092df325c4d089bf0ab212444b795632abe16ec498925f13ce0454a8a89e5302e1f3c4f4496f920a26fc498896f13ca2d844f387e903465dfc4a74b6198d2605c0d187cf129e264e8fa89e892df24c464b89a1137e123c30986172aca552c8b8870f0e52279ca1387cd0fce480c4f4878311ae237439e986d239a226c224936b16c20f044c981ff12dd325e30b860506e6325c4f28c992a921cba64cc48f2a95325e1b9855f2e6e1c6c0078021126204e49ad4c9184b25e52647c44d01a932360d7890498e354b44a74c6daace3bb44a74c69891e045408c956513c9318e4f48437136530f62ea85a297bf0d140ff83489323345c35a8c8a931f4fdc9a7462b85ea445a2c6c3830c550ec62c68c69089211342288411251231b4649898f13221d142f487d524aa23ac44d885118e23244ab1921b0fd2295c2c985a50b6617d409f83d9187a1bfc4209705191e15341d88c630cbe1c3c5ef8553080e0d2cbba879f289a490a638c41118d21634228844d2512324c6388c8f25d22bca638c41118d21634228844d2512) (q (ReplayFast.packedGroup 6 0x1774863441d8efa107420b81a7161955d60d99574ab6b0f3475e8f090262010401d8e5901b637caad1c7b703350b8e17182d71d765e747d755758efa1dc43bc8b232b460dacaba8b16ab470f743f090430ee217743db91d32b4556c611e8f38ab4706b455e559d8aba608a97cc54d09fe4be49545585835a2aaaabac3cd2ae70d3480c555188b24cf2623c135188d540662986b118b10ebe1d79501188155061829790aa7f0c04bc855398b32166c1e2552d97c210dc5a355238ab6155ca91552b8ab6155c39654ad85a252b2a91c79b0e593676b27879b0741363e1508d809a97352c6ce85611b1d15660e1855b0ab21a2431d861ca957215c41542cf859e52aaa8cc5990b360c0c18383c8aa2f097c4ac895aa9bf1a0c31b879b0d5935de6bb85611ae1537612594c2a95b19240fc4d2f81de34ba339c4bd0ce552562cd858f02dd51ae41088710069513625e8088a7fb0b44b6e53fb8072016c12994dca7b71a0c36553bd8d6a345a9adc58f0be5492e277924aa66b174c28f533385f611fc3de92bca5ff00e42ac855d012e5ada7a2cd4702ba34ca723c58f0bbd38c67f58e4b05363eaa714ce29053a0a841498f449c5338a471882911c8d38a614a829f1c514bee29b950d0a654b8e2ff86010d914a7e00b801d01a14a5e31b82c68a67165c29985dea4ef0284068458ba52e162c77983831e3948fe009801901a148b63f087db197d48563188732a40f1fbc457515d87fe548a4d5c24f135545263a4915ca273042c09950c9a192401c372900ca1931b4c36c9004985b05fc616498d81765a9247bc13f219215342fa85f10fce16ec4c681b511ed432609f84910926184c30686c90a9a14da85fc337065226325b0c0970a6201845b050a38efa5c5a84fd6a12e7517163ee85c48ec316a43b049af806e26ba4bfc30d12fd23f607e88fc93671f544d9504f8faa4bea42dc42b10b5412603a9728a03b0524c284f9f8c4e5eb27bfc7d92edd3d1e37890be938318b44e04f3d856645222c6c2390b193cde34191e8804f01ac0134f358f9e4b8a794c7012f511b3618386cc938f1dfc4e34eedaa7204fa6f4c2b72a2d25ce15e89728d27029c3494de3aaa204fa6edc33f2b610846af582108ebb1f543ae495d8b52257203cc00700f136663ea957297a31f6c9034b698fba2f42199c7e1066527c60c195a293db1f3ca9f49eb8fba48b24f0c5e125fd271e3a4933293875b9cb7f45f9884a17e24e0c037093526fe3d489bda192613a4dcc065228126de3509615136b08341e449b1807246624d7c62d27c2073a4d5c05b2959266623483b108e10c2e1859494932b189c6d4497f8f7a60c2367d01d07564122115c22b12fe1b3c120823f1bb525fe1158dd71ef6090c7c6422b92fe2654114822b1bf126564bf8de304623f624bfc227045e08b46f4495992fe25647a38227045e3d324bfc97f30f208cc11d8f7e92ff3cdc79a82411e79256610f822516d1254e2ef859b033525460e18009003a028427d494f83d607a4300800905152516bc8828502fa0672488c25d04be01f43374909946e06bc569490791f628a45f78be5271a2f8a481c03d1bf523f607d80ef1c9d23ee0a8962a912b12f425d45e7975e1c545d6453f8c064a7a27bc3392d85064e362853e827f04fc0d28192898707546ef4193832624a40d6813e8907164c89a41939dda04fe27b8193001e184c010860d0906251409f89250bce271c44a89b1138204cc26192ad12fd130e4a284f7027e23f449288950fd2130a44ac13f09ee120c4a285e7138e249447e89c3112a4e1c4e0489589ee04fc0c98483128a179c4e3892511fa4b944cc85b1091e552c3878895091e13dc09f95652a960e4c4a288fd0906007400b83e707b226f44f689aa912b1ac49ff45e7924a23f48fa84c3836226f209fc483235a064c2418945027e16540bf8f29098647d49ed80b9112a4a242f987cd11f606bc48685e7120523ee49e892d0bcf1ac42f34895921206bc49c44c3898625144df44c3928a2254241817f1e52130c47d84730fd6123c007861700421814a138133120e1cb48274907929e241a261c4830efa130a47dc7dd0fae27c209fc483242a04fa44ac3e707a623ea09fc48302fe3ca44a296450b4a16cc09f91ff219624044eb89af13a6276c20895f48bcf12ac97188ed110a613209fc4832c8a16cc2dc85a502fe3ca44a281932aea432c208813f0fba179c4da88fb13720f9c6ad45e7882211cc48883d30fba003c010801d002e356c48381b1126504fe2f3890913d626dc4ca93bd13c227c42a9813f0d6e12ac44a88eb0f5d2516241814512a2254c2dd894492a7120c9248951890613dc4a88d991379220e44188eb0a4925460a285bb2b0a185c30691f52ac6271c3a889c32a86557c4e08115111525361c783910af115de247800f004204c4b238576928b46b4b22491193b6427c49e48f5a3da23662d092148f130d5c61344839e5e23644a8848312a6558c4d84483891e23644a8954b2aca185c30287850e5e0e4c27b8945122217940c984830f122562241c6130c1a11143f38f9f080a120c17886ca8f131f6c3c2954311ea16c4247954b0e1e124c39e8769261a23a447591c311361e243ad86970cc614642a8894c91b3244485188d912a5428e2af891109ee25140c9800f0c26008430695630fd2) (ReplayFast.packedGroup 6 0x352afac13522720e62adac2890d260a1c0c185dea13f5a8484f95b5084e10cc5ce55b5ae7e2e42ad1c3e5158d27c614389f105114fce352851e985b117461652db8612015c298922381420352885d223221628ba911d10b07b22fca8f5c623047a36a287cc9f90d6a281280cc2971a993cc631990f90cdd065e02f81968f671cac8f54779a80604d2244cdff1bba0fbc6f742e38e3a047409a87311e3906c63bc877b23c24fca08bc489034a488c96d95a3036212243d982e3022e47d450f811d2031045e0d8922325b604d4ad1848905c61dc408b87e723ea607c39887db1e61568e0d891f50912069491184892b3306bc50954cba996412aab9d2cf0d5a18ec4ee55258b16585c4ee47879c1638343c38e06a79f07040e18310a60f4d3c00387c6a5b75df40d85297800e4c1a916d5992405488eaaa81b0a0331f6cc0b4417882e37625d1c207079106c624481b117464064830c1af14c9406680c8ba3091206c43bc87710efa585c91150198f6641841a683d1203141865d18489036217748305223ac8e48b48eec11d022e2a3a850c00925b541868129327035e29ca812c1af1de3069450c4ba38ee21df424482e30f6605dc2f281b10ef217743b38ba31de2590c08a9617284e1f343db90c70e2e48bc20e88d70156409442c83f507ee0d340d295b517214096134902507de41b439795a50c6e3d7c163952501854096813872f2b4a517494b80c29e1f5de41e54ef197461dc424482e30f6606c46c985e50bba49943e687b723ba431c470888f249e06945d64ba3891206c42ee92650f6e431c4f0c1a5170521763ed922e8f670b8c24485e503621df43b387b3195e1c5c3ed878d11c22374447889b249e33cc0d28b9d0b661df42ee85f3264e1edc66990c7108229fa3d9c7b30efa12248fa95551702068c53147b385c61224aaa85e50efa1d9c38b87db0f1a2384447924f0f6647d4bbe8ba28f671df40d1977d1509122617187db0f661f9c932885d13f60b8c3be89ff23ea27cc9ee89fd2e2a112c38b87712efa1cc4850842d031a27e42448ef08f67217417181b10efa177458d8b01140240943db87b3161e4f7478747b3836240943d987b710ba46bc50047b3a04a1edc3d987cd03622c0417187170efa2c6c42e8a010ee21de41b596172c8648b43988b2b13c2237444d81490f9a16ecb3f8acb251a601c12583c8a04b06c442e926514013c3e8638ab491570f3cab9485d85c606c43bc87710efa217457f8b010fce47d45578f0f0e9a112c45583e9029a2b140ff8aeb085a509c3988b070e2a4f3a455c1b110ba2c043f382e30ee222aa787c85d03622c043f382e30ee22bf41ec88abaefa2c1c38a87310fb6418242ec85d23ea3c3a417c8ab105d3c3e3b88f0f0e62055c09a81a906fe2aea787d77d10b9325e332908890bb06c43bc87710efa2c6c1f1885d2c8e585c64b97e703522ad264bd573161d21760ab8135245a1e7608d8b2a86ff0f8c08d871b1e1d0b8e171877106fe28240d88b2d23ea0eb60d48abc86ff49943b882e303621f9c59642e38bba488cb5b8c9724465adc0a285dd2b460dfc0d887710efa33d4b5b967d0ef21dec3b3879d06d6337c1a690252bea1044232817119120b8c42e885107a20eb2afad6b72bea488ab5bd223036206943b89555175d5a96319863123cd488eb5b96a524460dfc3b8977d026a1cc41f181170346607c78756b7ad4a488c0d8877103462ebab52d22306fe06c48fa87710efa33d43bc85dd264e0dac66f97512ae5488eb3e837f03621dc4548922323ea2882911c7710efa2a1c3b387e72e2a488c53d4f5587023d52b3ec1af0f6a06c43b8967d2d1f4994548567d8ee21ed40d7926523ea595e0d28a20ab6302fc1948eaca45b1cc46c98f1c86ff06c43b88cbf06fe47d45c5437f8ee22c241bf87710362555465f4cab80160212446c1a517150dfe0d18a6c83630dfc0d896570ee217749938cab07a61df465a841308e648b4ad841b18bba06c4b2b888d0f6e431a446d26503635a3c3be837f0fba5a04ad8888d08262bfc0d88a62911b1df41bf968f0fba5a04ad8967d0ef20dac3bd85dd111a3282b47c5dd264e595e1bf81b32c2b06b4557557586ee3c7a1bfc37f2aea1f741ee95b1a06a1edc8214417ab623e621bfc5dd06fe4c9cb0a877d036606d44ff841713e5591e2d9917aac2b06b4208837f2c2a177499395750efa2acc2f285dd264e05243a687790ee21df43b389eb11c2223c9278ba32c86585c1e256158bba0dfc99387710efa1de420b96152c2e590c398981f08ea4102b21c5b722f558561bf95b5882246ba407c975204110762f28177101e480a1bfc4110efa1de43bd85dd06d610741bf9861111a431c0d98ab0911b1044b40847920320fbc7d8888d033a0bbcbce488d956206c450a437fac2a55d41bf83cd0e2e41021bfc7710ef20dfc446917b2c2a10743be836b0bba238c39795a50c6256d4b1fc1b3156556d620890c7079a1044b1f93e5026256d4003803b0432086c17a8266ab6b0454ada563fa0320eac7c3437f911a1074aba877d06fe2acc5d187670be61f342d491c086ff58541e6877d0ef20dac20887710bba066c0a281350e620dfc80c488d882217742ca819b0efa55d420e85b30b4a1d9c5598ba3023a1f7c4465615883a10443be8b0d171e57d40d88a70abeb))))) (q (q (q (ReplayFast.packedGroup 6 0x47761128f868f3b47743ce8a00a03739d4847829b1f853c2e7858f5b06f6406abc8cf6b1fde0a74739576faede3d8a3e0c7c12aeb1c043a85029aaea40a280bc5910b2619727f0d0171fc15e363bb840caf031d647d857759f860a4c73a576f9f720a447f357518922124c29b813eae7f3f5472c82a120795cee1ae87eca31b026c8c697830f415cde04d828a8e1b1ddc1af87212f7e1c32b94c09b2fa15c6e01b862d29755c5e73a8f6d053a3fc2b8ac00d003e04ccad057019fde39cc1498fc0adff3f5477c83771f9938c671896ff2e020a4c73757019f7a5bfe15082951c7d5b9e2ab85deaa7b003400f813882cb0594855953cadbb004c0038138ab934cec27d54a383fe23ea729c5b71ca550be0a490dd03fe4ffeb1583c902164a6a9bece4724354d8e21788929c5700e4c2d97c89c5338a471552d582ee437e3b6826b085e5c049b54f41885610dc5c04e53a30a4ea48f34e3b8d06437a715ce531c560a8c7a04e2b9c560a6471d4ca19942317c2158c5c994310bc21a8ca0a56310e457750e58032002c05b504b801250ba7aad2b105153c1631f92589deb3bd47aa8f049deb0dd41bb8ef4a03b00f40f44f218faa2c2a789c31b01fe03947104e118bfe4b526adc33110251b06360874b2e9d2d2632894c316913006225901c8907120c2f94bf182d6050c4a14bd980de2d425e5d1cb0292448c1ab9362969305248728674946b1d340a883c926220c2c0cf4961825a059a484c05701ae03540be90c72f81241e8d194c28f63198c608414d8f62053419d833f120e24242dd9301028a307c93285f108fe5d9c42a8b49304d24268fa831b2b922424208847f12c228e49568bd90be92586ae492ad0bea15040d78ad50eca2352484d1f5090a1f343f48909146a25840d78912946b5754ae4937d147227d49bd876911d2470c5e58a3522264a245ecc541296623524b0cc010b6257243b48961035e0f6421a86b311ca412c3b28915a52a101a483c4492efe57ac3f4885512125724224977f0fd21f340a8819f2bd646b48fa890717b2444cc188bf1122a28e4359842f20d5245622495eb035e2b5448a86b3085e3c84825812f02be232c7084bf1822a598cab2870f0a262fc40d785b102b62b5435993fe97e328e44fa86b3085e061c73d4bd997b22fc451c89f5146a10bc9744bf1835e16c40ad8ad515a210bc6ad4bd997b206bc56a888b15a12f669e08a3890ab5d8c2dd8017001e04fc98088550be11ec60a6833b067e0c6c78993c72506558c2dd955f24be04548ed87b117e2528a3d8d2830b762f643d851dba3b62d5a9e3c44b1845476e5aa888b16a53c4e19d833f23b60c6c78953c1946e222c51a4f138cfe4a0c3d885bb17b22d5c94485f11e262d425ecc1a517b1476e19f87e723b51ec65a381a51585053619f814d08fe1ec48edd26525054606a138138a29717749eb47b1829a11fc93287b0969300ec42dc05710ab153c04247b1829a110c19f87b1145a06bc56447b1867e0534224845116920ec420887b113ea28e451586b310b51ec60d78ac715aa1d14359876d10aa1ec25edcad30fa22b525a4c33f029a11fc5629265035e28a23bcc60b2295053619f814d0ef22f6c5a491a923012f6e19f877917b5429645a86f68ef3053424287cd06760cfc18d8779250616ecad787e917e22d1c5aa8b5715523d7638b87690d6652242f2955297e30fb40d28ac3214a2f6656a92890be23c4c56649678ed2554caad4779829a0cec9f291a902fe46b48ff8595029e259c5eb82ab0ef2162a5ebc4052782102a4b3d1ad27d64f94a438405102f5a3491141a78eee5cba0a6c48506760cfc40b8bd912ce4a0c0a685bb034e4d1c1e08f5d0bfe53720d3c7e9034d05365eb8167253600f47ae93c70bfe180ca61814c97af011cb0b860303dd259e19f833b090a205c5ec81bf27ca5b741b4833b067e259cae488f72ec5259e19f890712c2258e21391da92c3258c56381af2ec628aa483c967159206bcbb18a2c902f2f5c4af8be517e22f8c40b8b4930de1f9c9f2895f12c21f34bb189072bdb4a246e548178f9a02ec3f3818f17de205c47790f497e35b744244bdb834a2b125ecc33f067612141c18bdb2dfe5b743f38bf12bda2f625edcbdb2dce5b74b7fc7e729455b9e3f38bf0adbf4b1c5aa4f138a82224a1c1d0351ebe5b7c1c1838120da45c478956dfa06a3d7c1ba901eadbb4f940a8819f11f661ec88b54a3b05e528aaf6c42b17c12fc65f8842f084e2fe25f8cbf1086a300aae8d5ed16ad4b1e0d28ad2a5074a0c9638a0ca50706a4941552d945606a45a5467f8cfe54b45ec537d944e28ac21a8a38a58f06a40d78aa8a50706944fa4c01835e2b525ffc0bf258d217e3f585f4909f0f4494141a7834e212656281a51691069e4248ad318022d545fb814107a2213c0d381a318363024aaa8a36909321245f88b4d15921f6c0d38bfb0bca0f443a0871710be5df45ff811d2479217eae8937d180521264248ac7169617940d18a2b0fb648bc46b91cd2b5a2fe4aaa81ad17e5212638b93dd07a20d34554884916a661149ee83d10e2e0d340bb85e50e8249049e9885f0b622d5c2098a0d2aaa2d3ab61d7a72dbd5ade2dd9300ad4305140b44fad8762431a7a7d21d1e69394e7148f4f1f5a0a5c729567d8cc6152437c554f828a553caab85032f1a) (ReplayFast.packedGroup 6 0x25e406580229833163c9194bc38a8a344a5e0c6b516f302fcc2749d18366274259fc5350be1274e0fa92512e09274659f85c916f2346c3ea85bb17862cfc2dd85c916f2346c3ea81a5175a61242f88cf313a2337486988eb11da46e444288bb0faa4a242a68d0d1b32344a4e8c9d313a2292a5bccb7924fe2cfa5bccb3f0b925a4c59f85c90b762de45e08bc3990e4a242f88d0d0a82153433185c11a252f062e48b3f034a2eb44e989d108ca5d8a3a5c17f0fc611745ea90d50b2616643a5944925692eee3f185f4972f152444191b916812de63f087db1a312d062d8806f25892cfe0d985c9035e2a3a2e0c4ab0b8114d623181510e9a15449939311033e175c2ee853524f217b42d14b158e920f12191c66506452aee6ce82c094f317642ed939894d716c41f49612943f183c30a86ca937b17642ed84088b9317243e692650b9226f450f81af14d526f64de8fc92f6e4d8a535cb3f0faa2d04bdb8a6a94930ec49dd4a1f8fb617224dec7d5154924d6c1986b7017e26f22e4c5c92b5e4a2449a8a1f0b76558cab385f117862ed45e085490a9a198c2f4873d0ed25f245dd4a1f926a172450f8fa9193a2aea50fd2890b9256bc53c8a1f162a33ac5038b3f16822cccbfa8c191e9d287e49a92890b9256bc53c8a1f23fe273c2ca80b90be215345248ca919d61da45bc81af152d2de648881af1539287e6759289143e2f0c5da8bc1172e5fd4462889b239a220c79a96b1177529e649a92890b9256bc8d68bc3176a2f0453c866323965fe42f88b792d3a1504629d37924a63cd249acc532ac624d2629d2890b9256bc49a85bb0be215340d28b3f16822ccc59c8c190ed21cf405e89be97975fe45e54c198d5e1ac4ab48b38950b179438b8c688b93172454285bb2ac655542f88d052512341c2a0854d19f217a43b4873d19fe198cbe44a858b922a140d78b20979710fc5e54b89a07a0a7c7ac4b0787360b1408a96d295ef11242404aa3a99e220a53ccb07171129260d78aa291975cacb42878a8b93232c52485bb2ac655542f89823251215042a68c190b9229e46968d232e56198c46f88bb2e4129e653c81772ac61cf486f8af701722d4c662925511d623b48dc88851176424a5a9c3b12ecd2bde57b8d211222349a57bd72b11ae473499590d319cd29e6198813f2ac616ec9a3806b14b606945da8bc12a6e2eea52dc4492bd65f8a2e4c5bb12fa3164a808c530cc61cf42f484ab0b91292657b8ccf16a6232c57b8a4925121db40bb81af152e29e42d68663085660bc4728a5b17ea0cf449a8481076232725a9caf716a6333e66791f519512d4e57b88cb14924a245a98ccf926a32760d78a1e96a71db40bb81510892067c05c873d21be06bc54b8a5b019e244454e4a49835e292257bca0725122bdcb088b4123ea29aa57bd2891666232c5728a6b23ea054422491d51682067c0b9876d0e7a02e486f8af7019e2ce4488c6b1137d232e46585bb2aaa17c494485410a9a244460c95550b7617c42a08b531a4634a433184ab0b823274a5e83b1034a2f0a2e0c3290b812d4eaaa8b53067e1204208925511d623b48dc88851176333c849c1a5176a2eec6ccc6b117a5333e1d8844d0d660ca464ac4071fd92d4eafb8c9516a633162158431172d2d4e92a88eb113606945cb8bb526722d4a64ac5bb0be215040a2930102d6531400a8855082257e41d84c1996822ccc59c85e90e7a198c44184ab2e623662488c13f2bc6244460c833f2c6a1204bf1841101ae325469495b1193932560d28cce9833101c2dd93472abe04fc2a086752bee531400a80572fc632546918d29193a3064b668bc2992b325421795f8992b3254a998b7892232d0457b832925c9232e46587e7255a2444af38bf50cea57dc82e4911a78e232e66290932512232c4889363940e069450f4911ac22068c5cb93631769232e465909325121db41f69743284629e454b93cb21a610ac33188eb11ca226c5fa875b03aa0cfc3879459074257d424086030c165144226821b12215d0e94481af2c232c5459993638cc64e32849d289198a24d484984110892111c6675093890252f418d92e5035e2a5c8498a5aa5cb2ccc57b90938a924d8a667cbb516f2303e2a4961094d7281c0d48aba9197232c5358c0f198b2d04654c1af1549303e60781af303d303e5038c55162929ae6548ccf14d6434c3a288eb11364a24bfa8cc4960f2aec50f8bc325ca2f02465cb072512232c3f495e70112303c70648cb826a608c3989289119624d60d481a5140d232ebca858b119606bc5518a970bca16b433193912e8631a2465c935140e2aec0ac803d119540a68218f1f20520e148909092960f2c1c0d78a6ab0874f9499d819eb05f1d1486f58238eda1dac696581f94f24f4c53555b3816a56cab4ec6b316f14da636084f72d3a1aa43519368b0131adc79a58078d4609e416257e7819e04fababc51305913f263ed8aa282f310c40bc8fc88b935d5c44145c78b92171abf1c5bb268e232c01d955eafc3420c7b282a31cd90ef61de83bf2ef15f2644186b109565d5a2e3c5c7263d4c76a0e931ca99b533469586b5193d533635994ccad43110c24045338b765a82051c0630b2e177c29980a29487290c4e057bf838607142208404af5b559428992eaae930db41b497490e16610abd4c0432f255e560e281bf070d)) (q (ReplayFast.packedGroup 6 0x16a490e8bed1012303c6634c5f8d66444c2a08c0f24de331c4048bec8f1f05142f2876912ce4cc4387871511d2172440692212386444cb31954b0f1e150408a869718be05dc1fa818904d202ac162833f227e0b1a62fcc5f0646303c6584c7f8e7a05149e9985107a21724a1391132b36150463d8c7f065210d4191814d188e3f8a63dd3d3028a179438b89672356104421a88d72ece4f944c4934b019631ea5fcd3c519ae31d46568ced028a1c5c91788dd113659fc0a68bf91012339419486631fd24d5c7f753c5afba334465b8c670ed617943a0981f0b9258e42d4981718d204549e286650a6601fc5f7581f8b76444c2a0981eafbb1d04c2883d10b92509c6498d09193e0ca42138cfd988e40d2649c5bb0e2e17941e88741251233f40bb92412fba16b42138c9299fb33f46405861902e6182c37ca151446284c9e98a16b0c36184a10d42114e229445308a7b30db10bcc35c71712cd5086a108a4f19424a246078a66a8434f4ca108a8714a610d44b3586994c64ba45365861954e297c53e8a8914de17940bb8427309f1c5cbee496383662de44b18dd397222e745d893d31705258e2dd846903665d9c86381730bb605ec2f897493062258c6e986b320d610bc21a8cd29ba731ac63b8dd318c1258e2348c8b198233844b18cf696f306cc53f8a6514e64f4c549481796f2205cab392bf2aa716ec944968d0cee554c5b78b6d16ea16b44278b7aaaa710d45ca8c43172519de2dd92892d1a17c42a08677177a2dec6218bb68cef4b044b388ed0e2e22ec5b6867726f14afe2dd8bbf96fa4a24b468bb918862efa623c47f1fa9205e5bc88172aa52f5e62385c8902f110c0bf89cf23fe4f645eb814f0b2a205a5bcc1b3309e2e4450c8b73175e2ec43a285bb086a4afc476888525125a345d48b791755613ec2791a9082259540d9958b1b2661544b38d19197e614466f49678bca259ac2ac1b32b1633046708d1b30a30f445ac5553944228545118a132aa62842c27c1b31522299452a8a731526554e2f28717086a554c9984ba38e9e2e8ac26c74107a61d8aa71c70f0e2a30844e8521d8e7a4dec90e9704a9ab1e6ca6a9674a3d700ac03994e323d55cd60a2845f2402164c69395eb256e5cd2c19c66911c95cd6c199734b08b0f9447252b782460d6495b583d9bca036c7565735ae6a1552c19c1292c2160be3ab8fe89097006c42558298cd201c41234c45ad4a19c23b7c009188909be3b7826f07e948be2f2922eb04b4b8c97c4cb1996220245f2582388be57ac68157e78a86149633185249a075d9cbf3976299fb4a24b468cfd1886340ac0fd2892d1a4f1466485c11999159e2d487150acd3116281933e9887151cc0f44b39886154462284b2b03f198c2e04ee39dc63b8470895d30d952d662f1811d16b15fd61938f7f084646c2292c6b10df222d443f91cd0a495f96614954eace70c9c7bf86b32ce55b462ab86090c2a18443a885a300c65abcb6855f9a48657e2bf1c06f00e228e2912c14924c6118cc214429885248920fec22303f9374e3b68dd28f83194c3e04a3588c628d2b51c5e12d454fc62d493f0881f1df420744838fc6120a8f5c02b23d5548e31b9522aa5718c4a954f1187223c42595c5c91655577e2db95de95830bf4560578f80425e3ab87c5bd2e1d5f7e3ea9828afa7115cbe952edadb64bb2912c76b2449374e2158dd299371f6c64d56a38fba5a8abecc1c130dd54362ed950c9dbb01ac76e44c1838613022e2c4130b895f2678b81871cd95de633287b0ad731954b575323a5125a34bbc4f0f8e9e4c8a3bfc77f2d7112962d985572cc6591c25287490e0a236c78757758bca46ac9018ba6ae875a94b1e5731a30a31b2b6cc145244d5b4e23281b0ad9b4b0ca8956b18e565a1ab56c4010bbd5a7613a92790a2e13dab42c5df0a0a552ab26d6a50cdd584e09784a4aaef0494abb56118292117cc214b798d6e2de2affd3f7283a0b0a35dd1f10f9506c60d886baabf31a84b6c438b8e1e0e2aafbd3212e5e071492155df825612929e6c405279a102aaa8d7551e9e4ea2a9dcccf2e9d54de0979662aa3712d487f551382fe1164c129550aa0343acbf254cf99021ad468154bd8046527609295829f1f14e409f46cf8d9e3e3aa39c6a32a754eee89e86aca73311ccb4951fd828a47f40a29398a73f01c470153999a4e075498080cb0d5601d43e39223058d4d8e1ab91df0782577ca9c827d234651ca97bc0af1c954b962eb81a09abb3574b068f7aa58b01ac9804d6f9ade5834a3752bb85fe09728fec07523f942962a386b1148a429295ac54d257549e619c95fea4a30334b5651f3a51202128f0c5a323465f7a8e9c1d504ea6152519c6b11465472e163851f0a3a154489450d982fe116486c50dfa5ee49ca849c45f23a5159e9cf85669f9316eca8d81490e9a55f423197629f07199c26a4f4f8d525272696c8df107a0a9a694c7711f061e843cf869f2c9a5f62693c1293079348e2a692a89a430944683c74d08c6544a682c46503264f9409f95c8832711940c980cf0b42067a67fc5930b2a47ca67cd7751fe133ae22e90d4881f11740bf840e99cf14242ef4cdd85825ea41624c4b8026050c625439d82660e7262cc60b18b1333e362813f23c133161348310995325ec06b4c9d8bae066262cc6110d9525e6362974e8197) (q (ReplayFast.packedGroup 6 0x10bc9b588e911d6488444d8171075e4a2454543af8b5a483c33183790eb50d3e0d98a9314ca29543bb817f0d660ebc09a879d1a8e3c6c1a785de875f05fc3bb81b32dce46b452a8a930d66299453983d1207e0d3e27f84068417082c1d78813076625f425e834f16b615ec5b5434f8366030c4be84bd30923174226834f27ca0cf41b48df10cea340c4b89020876706cc0618a4d141e28f4226897d27ca16b4b6a884f12b628fc8d683b2875f082c51d88130ace15f42c18b5b16d60ebcc3545838366030c4be881318ba160c2e485a70b9a4dbc65092e9185517360d980c318ba4f1461c45838366030c62e897d0b0630c46508c0e8b0706cc0618c5d0b760514b2288130b0617349e989868b9b444c2a081452b3631ec6194583992630e22beca41149a61b451e45678366030c2b3956712fa2d6c5b584bd0af716b439e876931122a122b3ca4d141e28f4c3591ad086a28fa105c20b0acd0f163b591c087671134a514389828a566cb08420b87120ecc2bd84470afa160c2dd81492abe4d1ca1781150076082c2e48e550272178c08583c50e7217345c58b5507c248f22e6d2912ee9082eaaf85bb268e111ca178149024a58ac10597b08b07285c5108a23142648bc46b88e1239a223c92785c90b664c34b468a1c8afb0cec62e956b2126033c0b9857d0b06172409a87310b9a178c536811d2722493c780889101ea54822e6c5e50ed217345348bc911ae473498645cd8b524dba2c1d56b019e04fc22393e518ba054419d85b328365024c219121078a58ac3a48301281657fa2becc5d11f629ba2bdc1b30af65a4c50c457b836615ec4eb89d514962a422bdd693036629fc532922f07ef2384447924f0ced0ece1c497a308a606cc8d68b83175e2ec43b4873d0e2e29e446b88dd239a226c3d486af07ee56e40ff83b287ef0ce41d9d67f169d0e262e68b6d067629841a7c5bb069e31941c48b7f17022e2c7a0817721a61794974896711d21724387880d2226598c2a0811503121544b4680f5170a14945c3438987122e645c787690e7a48bc46b91cd261a2e5494a8b930b5a198c54243898e8a4f4c5d285e50ed21c5c427878d0b5a235c5cf91cd252a2e843d4434f859631945d38bc5173625544ab8b8d02ee1dac1a6922f0bca0f443a0871711ae2374920922d109a21641a788470afa160c2bd83f707120ecc2e88623044a191c4174c6585962d4c22680cf296e340a530d86f18ca31bc2f28769150217242d48bc926de235c530938b14c531be5438a7b27a629b2540c44d27ca502438794230ed229e446b91cd0f521abc5418c6f21a62a045314c6fa61a29da541c44d2786033ca084a81a7a6213c2d6930d15024a545414c65889a4f945538a7d151229bc2f281770ed60d349ce985107a248bc92085c911ae160c2d69409109a21641d98a9b11c6576c1fb81f3252a1b1c6624c5f836626ec4d693d313392db60d996551b261facb484a798bca46aa40bc1b31ba5173640b97a3309206cc5c18b91175e2ec43a285cd0ed216ec0d98c6f12c75a345d545cd8ed217942dd81b311d220348e191ab0e1e1c745d69663022a15c45d485492d1a2eac358891109564c7c2e680dd0311205e13a881714f211042028963142a288c3a28a13142a501cc2885c892c74f64ba44817836629cc5488a65152628642f2876908b24a9c9f280b9019e2a344b18a8f0e3a205c8d549638bca444ca0485410e1e46ac99588d6902f46ec637478f92222a3233bd655151d159e3c78963102e159c62f8c5d17022db45c6842f0ced317e0d98caf197e3304630842f12ce59546c94567ad26317495f856716f62e9439e876d085e1eac47490e3249e17248898541181e0c8c5db813b16a9159e2f2955f022a16ec9a381490e2e61ac2b397750822172446b88dd222604948e685412c5661ec79a94c3049e094ca6e821d00fe1acc5b88b75083a03d4331947914863d3262ec1490892296caa1978e97f306cc68e922f11c2223c92796551a35205e4b181b3102e29945098a4f14c629bc53691d5085e05ecc348c5f12cd205e4b18bf9102e47540a8844902f6067c47d8c5d150e29743b6842f2ab623a447590e31136493c2e4911328121c3cc18967f0d660ca40a68ff498bf1c3ca0485c898bb179438b91ab11ae23848e6888f1e6a493c2e491130d66294c4d98c7891f747540a88449033e05ec553890d12162a2438b922f11c22374447889b249e17242d99409224259fc0a68a3911f60f140308f29263a234a5fcc1b314fe2a4452a986d1525258e0d98963235a2fe45c58b6d171a2e0c2f2843f2abe120408a814d0d663cd42b3866511da172445d91130a824de25fcd1ad029216ec5fc843f2abe120419f814d177e31745bd83e10d66199481f97ef207531762dd8bbf0bca1c5c1f091ab208223744719623113630947ac91dd0b012fe68d681b316e62ec40d991ad1eba2eba4b1c963235a284a4b1d1ad102f28845118f5d14211e3e40b896330c21e3caa98bc517362df45c68ba70bca1fd40bb984e8f1f2fe40a285bb2c8a1e3c4c38c5d1942303ca0949878e7a05144c38cd518e64dac21788e921c6317c92785c898bf444c2a083291126235467188092e25261e2f2871712ce46ac20888d7239a3cd435989872ec51e3e0a28c7f19421e3c65a8c6521a623b445d8c5f0b92) (ReplayFast.packedGroup 6 0x69402a80cb14de2e340d98cc12ace32dc147956319a2051405782a70b921cc4b1c98171ce604547158532854f06cc6609567134e296c6569563028a2694acd981f278a0ec4c2140cb80aa0d3c06582a70b920aa4ab185e9178a342462e93d519d90aa608e85e31512493c0bb8891102202bc0c442a7869e032c15495632a860a9c5e289ef028a296cacd8ced06a24f12153c28f2ac616cc1c48ba70e2e48bc057869b0662107446f8115107a590cb3182a70c06184438193a904d21ab4a16943e8713558caa1814514b6566c1c4844d27ca610c1b481bf2c9627721c4c5e52ac64f1466b8c750d36217419880af04d634b2154c0cb0b660d3c1478a89243602bc5538717245e107446f8115107a1a6c198966322f60aa4aed870506f64b3c811434f81960ebc1c4834f0b9217a638e811d178e46f446e85c2869f032c1d78389069e17a4ab391130a821c5c057869b0662170c46e88df113620f445d967f05525c845ab81c70cbe198c19e826700fe2ee22f4c5b3075e0e241478a23121a242c8d689cf27b202bc53e933b28120f449fb95db259e1a6c73143afaac63ea45114389978a559c553434f819616cc1a79567177d0d3e3c2828f1446110c8d693d923fe29f4a039409029e0f4447195db04364b3c34d86ce819706cc54981b317620d3c2f480cb07120eba2f4c1b3069e2fe467b434fb09246b41a7965530a917468ae82c48b9b0b4c7d545c7829216ecbd1843f2eb1162621c832280ab069402a45839106198cb35455580de01b460244d38d661ac4642420bacc6502485092970296323c9f24055835e015410544ad887e12021a8c44d308505c61eb89d2812b4bf4b4a40558f0a05840d981712ac6015404a835117610fce33185ad0a921cf44888883095614948dc80e509a50d460d9956306a24a245d443518b7617c42a081b32ac60e2c4b140958f0a058486d826f13a21e140b090db0596558c1d798230e7a17a42f185530b7617c42a095630366148c657899f1336328c0bb876d0856434c47488eb2442225c1fa83f30d0202541a88271106e162444d85a90aa6198c440875b095a1c6445445238e7a178c0d9811d249e1c6cc28888912ba334c8e686631366160a1d7c1b313b2276c525985484df0514acd956303660e241d7852304de15542c193d319764a5465c458399b64a5466c4523828a566c0d985230b0616269448cb88a47148c09f845f2bd658422c1c58303664f4c9448cd88b0706cc2c143af828a566c2dd85f10a820e2c0d983af2d1a32ea1d7c1b3075e155622f956b27ca033c064813f139a15521d7c73d2c8a317cc2184110b1205dc3b6925511d223ac910889b075e0fca2c4c1b30af75a34678438b8e7a1ac42e684ab0b8d0e260a2959b0b7617c42a081b3198227644ed8cf70712610c670958b08220e2c9448d1087170d341e885ad0cc6483c46288c7119a2134422887b179e1624bae84cd00d61254299954b022a0e2a02ad5630b761e140b081b300aa2dcc5c18bb10e7a15ec5ce881702ee1db4217936b11d223ac910889b07e60ebc5d485f1027615041918b4e8af7558c0d98bb10e7a15ec5d685e3023a1c6c5ac985112ba0f845c88663169e05244048ba88af706ccab18bb10e7a251c4a58b730b7617c42a0857b17564a545d485ad0cc6303c9bc843511722e4444d8149138e56543ad86a1254915ee5b98bb10d6615ea2e6c73d0bd2198c44184ab110115ee29180bf01ae101c76745678e360ece331895c80ab0ecc06585bb0be21504ab181b30ace015463b857b2d1a32122bdc6b1136623ac47691b9110a22ec6cc8c83027649bc5ee40558b7617c42a095630f0a06cc2bd805504de10bc191968d1a1604ec603426f99e24a5467740558b7617c42a083a30366160c0bb876d085e4a0447488ed244220fc45d826f06461acc19480bf17fe4de485282e900aa198434e92072565160e9448cee8af716ec2f885410af65a34678857d885e303a2bdc6630b5a220c25591b9258a134a2b3c1450b7611a4b228c5f2ec5032eab185bb0366322c66080cb13a26154927871b21c6231cb3f8c0b0276159c68840cbaac606cc64585bb0be205142ab959b019615ec6889295255604ec2038d17068e302c62286b506521994803457b836616ec2b3cc432d1a345a065ccf713b627646608c8b028a5db42348ce130624f94213834d06d2032c9de902a876716ec2f892652ac61ddc8d4817f2ffe46b44bf834f0766274405c84110a8206cc39e85670d664dec6c188e911da177c61490e3110a13f492785291975159e0d98c6130a231aa1d9d1a90b7617c4bff87770aae5f921a7d1ad2ffe1ddc8d485bb0be2558c0d98c8b30aa155c6148d170aa2310c688417182e20d3c3f4833b30fa0ecc9bf986e87671fa419d935e869f05c40d98a651526286439e90db16f2117c1a78a8f16b2270c9f294a2869f06cc86d8a7f0eda117c0a8873d11fe24042ab85b30be655acc2193e5069e4fdca0e940315161e6c392871f2556187413c82c6869f02e4067878e82e306cc0b88a191422288c50987e90e7a0d3c50b936b11d2438c92795490b910d3e5118a112a3a1acc84884071c7659bc881908882e305c43f4921b0bea361c2c985950b6616e42e481352bce3c7c08e8a67145219a4275908882e306cc52a8a6515261cf41a78a7f0eda)))) (q (q (ReplayFast.packedGroup 6 0x38ee14780b697f3299c5fc8f4898df31bc70e80e31b4938ae7cd8e071be308b481e4dd3a62e1e826ccce351cb208b46d24d5b81fa3692696c79d14c934769a085189a373774703829b1b4934267a28d6c9a03420c369908499fb1b64372908a99f700e4ad34ce9844240f2345c68b0d9133967d8903d05323d62662d85322ed32dea2c836a996b32d4c3b8f86996b32d4111980d1eb132d66e682211be532ce030922299633da414c8fbe992701843e34c73a1063eec14d8e6c899731cc83984cb1c010b6616c8c9298e713142638e0485bf31cc84142d985b23a6c1698ea485b30b7c16c8f789947373470382991bb932866508f5306ee3bca650c37507023c0a649cec51f260b547da4c31986241f2647cc8f1eca37341228f58991f323c11c823b1c09323e81d823d1be531fe07180eb1c0531ee7da8f5f053241a2637c0dd01de36da20bcc6f082d31e67668e1d05463a4263ac7c32eca5dca615cc2b1f3531ce7b282991f7531bea34822504623732632c98d16f5317e74882991d4931767b082991f6d30c67dc82991ec530ae79c82991ef12ffe5698af903ea2c5a5fcc2231bc92f66c1e8e4a97af039c75648df91be2aa25e7d4270e652f1e3c195dd2c321c2c1cd9258977f152c3374bb389c64c4a5d0c28f050d28f651e8e0301da36da1fbc3f704cd2e7e38183ff0f1d2e5601e94f49727236c1e34b8d919e2ab25c3c0891c092e1695a859128912e06021804b0a3d2d660698b5922852de62c885930cba49d20cbc0a1060a065a5b6cb6d1b4a037c6db4b6d81ca03c470e4b5980be034a5a9cd851af615846a34a819066000253cca791c0a08fc81d4a79848609046f94a6d81f65572534c29f210508de11b8dcd04863d9211bc237046a3812533d383046a087c6ec4a63820241f2168c2d129412986a9f948f14c205fc8a34a6186025a6251ec0ff01ca3b22509c1cf20e9274e14b89d292131a0c317864b04b60d2479b8f3b0686567c29c86c688a30bf42988ac130620d1c228890893df0bc434789c693d718b401b8223009e131cbc394a093b7274c9df948c93a700bc8ad49c7855a4d924e1c2532c5126d602b8084936718ec15c95348bf717ec40c81ce934f27d40378acc933f0ea495943c3878627aa4cdc53121ed263e01c95d6930f5c0c597496392c655b4592841f161925c6147834892c72c6c597842b161d256e05f8b288837256c20d8aef08262bb24adcb1b15e2109c587495792ae10542118b2492af2bbc20c8afa8837105420d8b0c92ab0ca419b8af0929706d44fc491191821ac43598af4921b2a2c0388a2e9217242c50d80711419242e0368bd891f723ec05d94c691f72eac05f8b7291bf06a44fa48cf817602f457a48cb8cc62ada460cafb0d6a2cf2454cc0f1405225ea238f6c91130a5c73a4881888e121242ec6892136461c1464859a33a177a427c8c1156a06d44f94847957a06a45044845a136451a41ec151078257ac4698061033d20beaa585112225205eaaf9815183d204e30186110d591e3e34887828f1b1cf43b488ce8e332544b0245cf8bc62f1c44891bd102223740c485cf17911a062d9968c8cef434cad68b5c8cc306cc0d28b908bd333cc38a8cf48b5706cc7784577851e43443d1978326c1159e28091192fa226f2292ce590a473d6414b8fb0894b3d64151903c883b00e496980b687ef00e499443afad9e4eea1c4c7690b5501560d7805484df33f4821420ba03a07a4023816681971d3c4da40558196015413781a504161fa4ab1838914261cf47d4921b2a9260fc5318595026a4b5478f83b1030e066c73a85152a610e2610587e92ac655245eb420b84160e242dd828f25125a342f8854107ee12943b4972b11ae0ebc8e6813f028a559c52d934b1966434c65343f7a51217242f1811d083a0fdc72a8bb70e7a0eca1fbc11d0b765a3409f92890bc6559c52d83f70e7a159a20ec11d11150e262dd828f25125a3420e8389094b356c66397e7199510762dd968d2512444c2a08389083a2edc1c58bbc883b16ecb46928922261504aa1956714b60fdc1c58ce927a634021fbcce327a633ea1c4d1130a824a242dd968d07120ebe3b4972b11be22ec46597210d62198c5d94389a22615043b4972b11ae05149a5954314b6559c8e6869b2bbe16ecb46828f015e232c3598fad16a651fc0be817b269e5b4499d96bd1cdd082e10585c90bc64a241c48a6d14ce1da439e87150b52198c63443898b921cc409a811d27223c72105c28f0b6615dca0d80af06624a24b468a950712082caed83af089246b48ea95d90bb605f4a16974509490ebea0383af18de2a04a1043af8b66110c97389cf131e392a1c4ca1b0a4a2872137c1a504dd0d467b3837520450a9e085942884df032c02a82a70b7609bc2f8854113a20a3c0d992892d1a0aa40a2835121ca38aca14853286a316ecb4681b30be2150494480af051e0cc4725834506a232ec1c58cb886a36124c118522869f3da473882971f7d09be2dd96552226150414781b325125a34154833104de0d142698c9484df612413742a997560e2c5d442a783662864532873d054e0aa454781350f3a178c38d924f30a225744448a73239a46b453f8f1f1e3a1db43cd87a90da23c62154c1b30b660cc4944968d15165f9c54642a78366299454885e50ed21c5c1fb878c8197) (q (ReplayFast.packedGroup 6 0x5822ae0c2ab2ef54d8eb6d95c08eff0d5c1e0877f002e58ea3bfd1df04fa09ec1ab877f26c60e5c1cc812f024e1cac1085363a3be09ecb6d81e103c6236c9b15787a2e24484655816ca3370b2416281e3233532ae0098caaaeeb2e64b828b54aed31d0464d432187ae0c840fa982892cf1c544b357658252059cbaec03d00760e825c5cb8b17895d665a28a40ae9319941eb905c988f311c821574590ae0faaa1ac79730592e2e5c593d317310d562db83551a4e50d2b95c33506522f728acc39322b1597e094965e93c701c44f1572188aa5b6a7c1c0711f0515962b290f4ae27469ca54819ea00340040b3526b838a49aab88c44d2705335666a91d119ad5c3e33a853f284a5c3a4afc6070c32257c3999794ae0711fc7c8500182d616f4042800b007a250a744c6d120013996300951e993b532464e960c9b6336c473282451d115a060e28607037e186439683989b87182c708945887bf0f7c0368dc2a057155c9194a89886a109c54449e58d6610d44f2902aa7535144979523988aa48e29b8c45d275148e60bf91df24720d5c9b84b1586b62c52b39d80f2085597e0ed83a0ab471dacaad88e9101a48848e183f48d77080c18186ba944f0ca45135551879251629d4c8f52752229a439c5e510e51e2e3e8878a8acf140c2b3554f884659caa74c7d92fe94bd60a892f4a6b35a04b2f49578366255a99dc7d52fcd33ee1278cfa99670c046594c9385ea324a5cac24b17294bee2ba8e52a48b1824aa85237b092553a4dbd5eb136d40a61b9902897e346cc5f8453ba5f614ea625c55d1895059601d816496932d24a7445c18a9217025a0c549168148760d995a2a357033c09f933a95bf07841d08041057d1e063c08ade9d674ed4b029476960f10d490e4a27866a289a1fac76902ee5fac8d58eb307ea0d2c387869704d22c1a2b2d2450ac9053ea648213029e48da143d1192b8a0a1a2a5c4ff0a96435c95497030a310a1e143828529de029428f860100125b9c253496b87a62b6a18ed6a71a0905ce135876d082a0c74359928111d223b4910883f12d60b9c0b99358ae0701149a756f58f1e177ab6ac1452f315b4655f81b317615af6332938c8cd30c7c1958bdc881f07140e1840f1375091e1eb93390cd201c44668831048d4d9e9b39202a927045409698170b913deea4994e91ef554de38787152a6e17223d8cc150f6249cc60856998d065da2b4ac74130a157760ab855f2bb94ec62ff93b0ab470f4cad14cff88ca33fc2f956918352282a439c76b02ee21cab3fd611134e01c4501566b834a2ebab21c1af151558e60d18baea04b06cc812561182ae01b44d355ff8ed21db45914d2d8abe06cc08c8d2cabbb04d4398837ea71757849c5547b835e572268ac7db16852cee59d81b31a292ebe5d781b3157917e6a3d85f8ab931f6c3ea8aa692cf1f3c4b343f38faa0fcaad6c7cf0ed20fca49ac73d126956963ed8c42a5b34c4c96c557d80ba43faa52d57d294a2e4aacac5b3217a5572ab6d0bd0b6a5576041955380b20174880553f8cc62c42551c6630a862a8a9f0d3e103a154869448088aa0f4a2458142a985522ec2a81d4c7302d4d7e0d9935ea9bb2ea40d98ab6a8232c2ca088a0aa6574cac45a52358b5a48d2a63c115236d52be0d48abea94706945e2548f8d8a5c4429b548d9ba21dac592547f9a0a336c6218c6aa88f5a34546542f96120f4458b5423a84606bc4235423acae2822a10c1a514454fe604f8b6c9bd737ac75b49918c024fe2269c4d31321504e34d8dfaa6ff29fc2158a728bf317e4a578ce0875f155c1d745f98bf24dfaa08c13506fd4f66b468b28a78b2c241bf8a08a77b4a249ab53b78a8e2ca29d4d48b27d530fe2d68c3ea73b0974103964ca72306bc53f538baa96099c12e84e10ca203629c1d3e52b914e0679a86af15054dfe9db8b90a6f716ec9a3536f8d6228129b2c1b3035a2ae29afc1ad157d4c7e2a4806f1c054c7635892ef116a541a3c5c6b10a8e1e2a477c6090c161e0a434c8ef10d20cdc23e4d1fa512347a969d7e715e94b16b77968c96d306d450443c38ed21cf41e18b689b4303b407c8da0a57f03cc70d510ba34618aa451c8a322154ace2128aaca54b2cb40d28baea52306bc5495275952206bc5964bc98bc22f228e0d7e318251e362d4878ca37b52ac1f5501980364062265c4cb2379462634191889d4b3a9414b8e90a37746ec6d24d5ba38203dc6ad5241870240e2911cfb71dee15847e05207821e0da28e0ce6b01de380a8ded07b1c06132483851bb9bba0a5c6e6519d9c6a39b46d297891cd145de7dd82971ec93e3e24884931f1d43de34490f72b89456e35988c0a28f00449c05143887e111c14351039a9a357c14e8d3ca1ef1ddcada50a59c4e39a42b08e72a1370a4c7525019803e06127facd59203234f27dccf651cda0a5c7dd4bf99ebe3ed414b8e6694cf2fe45338f7c85470a8c73a4bd78e02569253cca791fd23f541228de4846f08dc7a48de5047a3fa251eca3d17ae37927d6c24d09de00f4ad34f5da89639b27a6c03d00b62e54be680849e83091481e4f3b847640f25ecc0072a052db65b68bd89e6f127406c4f1f81360ac488d4a6d94da5bd278dc7c32eaa47e25ebcbd71fcd29b653680e31d593c0e3b893d69e0303f483e4ef185fa14c498348e780b2239a72ac03d2b7d) (ReplayFast.packedGroup 6 0x2acc55e8ab1066a0f5c3ed8c47156216ec6118481157e0cecc0a8d6f15590ed6bec8f8883c75c0c6ae418f834a063c0a680770316122c3e68ab70902113c5698ac715aa2b24aea93dd21a62b1447586711136172464d853e831f06940f1833b09161f34240844f0822063c58b83351632199441885c909c23fa20c7c1e30676120422793c909161f34208814107ae2a0c5f084e10ce219fc0f983b510a6214440a88eb031e495407495e516852f862e485a917c2589c5a14be18e2a0cd43328fdf25423f62541c33b09161f34240844f082201dc5918a832bfe2dbe33885c883c706940c5807716de2c34576842d2aaa078c58c85c9177b5bcc1914b6f83160f5caaa847103c65fbc2e484e1169319948234ab78902122c3f38470888b1794ad1805480ef5e8cab380770aae16dc222843f24be48a4256934718021214095814d0f9a444c270854110b62adc5a3c05511832ab455e88c1157d2ade0d28589968e162455b8aea968f2c2c55bc66507c2582a42dc85b01ad1116ad780772ace1114bca8ab7155219c402a4ab7aace56bc222979500ee5e8c88984e10a821ec45cc8b6f1736230633286b318a51ec61eb866520751d863328f8c8cff16dc338963b12b11116ad795672f46111433f8745834a171a338c5b7025a32042da93508b8f2b0c56a8c0f0a7f4a2456644e1a22616dc2704445834a1112270c53f0cea588427096a512c21cbc8f34445af4601dcad785c70b6e155c88994272c1a150423f84450ce22bb42c48b188ce30f5c3b08afb248e19947c48f5b208e088cb108df48b8f16dc240848b0f9a444c2a081a50822171c57683231631171e19a83d71aba2ffcc14876925121d12222d5c118425dea03bc07717964dec2e3955f06c25fda03bc6710b92559cbd185a900ee0534ad79795088a1ec455b9289220e230255bcb7b160e2e62460c5e30f191ec65e28b7d17361c541909289177111165568ab1160e2afa03bc67100ee5e8c24587cd0902111420895670f622d5c5a38c0f25122d423d8c5bb0b921ec42f185bb0b924a24b46867501ae2db4a608ab712b200f45de41e38b5234540f1924710622c5c5838af8906316a441847b18b520cd40f187b107ae2c5c418c66504251ec6c0f8d5c83c7078c5a146718b92559cbd186712b5e069493292890b7611fc33a87652d1a101c06b88cf1dce3b5492388c08ec30f5c0fa84331f1119c62d495670902122c20884450f9a4a242dd968d0ce25b7c3b0821312ce1d923b0cc1317c2310c60b467181ae19d4338876112ce1ec23b0c765119e34aa338c831034a078e3b083d7163101de33881e3055a053418d97a3016a1724ab385a900ee178cad79795177a2e6c55b866507ae16ec5a48d732c192ef639e92890b76441cb469351022a257438a8bb716f617045de4ab796fa2e6c33281f507ae4a2433a8f8c80ef559c2398aad157a2ac4638890f03ea1f6c1238b07156e2afc03b8445193f1df48a7840a92bf3b0c75182211d3119c60f182ad029a1724ab397a3016a56bc93292890b7611fcb469351080a035cbd586750cca3ba438a87b083c7078c303860f038206fcb40953d0ce225644af47ab8b225a7a109c73d0e2a5afc96041e3816a122c3e68481088a10442e495672f464a242dd86752d1a4d4408a87ab03c605bc11581470425078e94485bb2d1a02d49a881150f5617c42a0867500d6569c65594c5285201744ac81e30bae606439c8d25193d34ae19a8eb49a4b035c8e887b106462dea3d8c98d080e19d4bbc94cd1dcd1eae3d591d12dbd1eaeaea8c9e83c7045420386751dda078c1c782b121da103432e87670e72327c3d588eb113646e406b867523a216a4bba87b1131a5c7264fc8310bc21c544ae8765034a441a418cd251836327c69586670b810c86a2a88cd10620c82bb5d76b017661cac2ad2890ce95af63ea96bc871b04741c68dc5047a3c5aaccc1a52b31614695787d5295d471e4f98a030862471a640c5b32c251fd63fa927b1901610e0d28a16b07b06945d24179941627cc4fd89fd02f260ce3e88a0ab0532bec0fa8b189a2b1f5468a581fa7e22ffa464c9ff16462c9457788c916196056218842b15614e064ff8b23164a2c3482785b1066a1994b8297df118a2c7c8e69380b01b5fbc2178aecabff2c8c9f88b24a09f27fc0d48ab295072c945868aff0cca57fc38b8581118a473479a921f209e1abc5598a83163d579610e8b0b0e2e19947f795e51fd15c1e2d89706afeb5fbc576842f163131565a18b171612315450457efafde109c21a8b24afdf2bbc2158afaafd707d412352158a7e4852bf3c7d515a95f963ea8a38a55f1f54505518199564aba426c10b23011d8657d8abf16325dac42688c50ec15f7622287e7090d0b8e17185c88ec34f243328760aeaf1444bab558f908e06a455f8ab111922ab2666c1a52f29085610a821322a61964a28806522013326301836c98cf33346338c4319914e1639e87690f9e1c54ac79384a48f10e421b8aec9193232421a885111d64b028e3c5ad30651d168e3874511d6226c428924726722bcabe6c01d2f995dee2db963baef658eabe6c011001200649b157b1a95e282abccc7d514455e563ed87d517895e3e3ea8a7c8fdb50143f69402aef744fcb118572ac7744fcc2e4eeda53e3bb2600c1490e9a4784600560986c6))) (q (ReplayFast.packedGroup 6 0x7d60c7814f00ee07d4af18215235a11240a891d5090212140cf91a70bae176c1da85930e721d3c2f8910b30620f540d785f10a820fd4543826f14b90fd62f885410bca1114332878d07ea17243588c4514b257a42a78071170d1116332842d8d664de492997d687ab60c40d78a5f0cca0fd435a83d5154249b483343f59f3a40fc842822d2c4238221eac2e10d6a3e649368aa0842b053caf181f5031e01dc10a83d5035e069450b8a11085e4a246078a1a87ab06bca104215829e578c0fa818f00ee015421f96090efe5ff489187891c22514410b41f5831e053c03b95e303ea46b4224815123aa12148d3819f0bae176c10a83b484df10bc19142158b2617c42a0873901720cd410a806d07d216c413783350cca1d743b188cd100222ec081937901560f549688af484df16c41f4866504dd0ed61e4830b00c2445c8f080d5096a17b429b426f95f6164c39c85f10ec6150446688bb0df25a348ad4215941627e44ff842f251222a20fac1f5075a52bc39e85b107d206a455686650d6613820faca0b13f227cc21c8c0f0646280c0f1c5412635063e9e3814f80ee053c0a6848b09021f343f3818f035e104451b8a2b1472179499888e9101a48848e181a5141a110c51693d307ea28a20c7c14f029a1204208848b0fce01dc2e3844d2505053e0f1833b09021134208848b0f9a063c0a7821500ee06bcb2b9843088a50820f1c1e3035e053a0f1c18f042a01dc0f18a7d14a229c42179289181e29d20f1c18f029e085403b95c9144e078c1eb826f03ea294c4cc842b206907d654481f5188e0ed2137ca5f07ae2a24137418f80ee08540a797a3035e10b40c78a7d14f629440d286b3142a47fc2ca8f3511da22ec949926e885b1f342428443048f50843e8965682e30f5c0b8418f83c6110c4e7848101720c6c123818f07ae199494483d5811250dc33a8df8848f297c0fa824725122a6a0f1c3d7284205c40d28a1082e307d487a8435160e612c475414f842a01dc0a7817103c62c6458b87690fa20f5419d8481082229aa1eacb19162e1f445868aed25121d941f4970683c701dc10a814f02e20f540f1833b09023454226938103525af455f41e3866a563c68a97ef11920f5429f81f5085a078a29fd6bd15f510b61ea81f5076a11fc7bd417193fe28244fe8a0b08561db4c1990d311d6226c42881710676120422683d72512471a0b8c17113f1053e10a80772f4610b40a78b19162e2bb43e886b327920fa42d8866509c3201c79a414f885a563c221814f23fe16541ea833509c22bec2d886652fbe5a3457a44e180da0f540fa95211bad10b650489fd141627e4c19818f017202ec4e789f2842b01dc3f389e9042a06bc8fa842d034a2852216d1f50fce10b40d287db144110b61eb9042842b56bc8fa81e1042a06a45584215ab5e1f9c0f091f507aa08540fa81e323ea1f6c42341e383c63e4210ac1a91559078e10a94c11bf907868fa89ff13fa27ccbb589f8831f10d4359856480ef07840a6818f00ee120420884490896111c24587cd0e8a078a0f0c18f2abe578c03b81e10822112422584e10b9210b429f8589294606943388b7a8b1333343d8453f885a078422584490822557c08a983d23a206945d3442d83c2112c22484112abe10b45a1853f15f110b6208811523a210b455f44e1831e578c9bd85bb0292155ca1384e1120e11fc33f442d8b762bec05d92892d1a499433a80d708fe5c720f0d55f184612143e6858903c210b43d881a516f62f142178671981e4a245db442d83c21624c1e81e10b1212143e68c232abe04540d28ba711161724889812d0a822d1a0f0c589184610b40f04589abd62152216cc23085a2af45a18af9086214fe6079289166910b624287cd1846557c08a842d11822afc2a0888b0a7d10b6611937b2abe00ec08a842d086247442e4911309c204b42a0885b0b1110b624287cd1846557c08a85bb15f610b433286711616497c2e485e10e2a4a244ae8739303519c61f090348a7f444c2e441e1aabe04545928aef1646249452d888b1566172421c8bbc831f07840a6848b0fce1f342408411031e01dc0f191b7089a0ec42e3853f0f62306c6079289182114fe03b818f03c20534240841109161f343f381e30762300c607928917f9078e5a68b55155211145ab41e183c616ec03b81e1236e05148fa81152c8a14fc208844d076232743388665066a1d843fa8ced181e4a2467147f58fb61ec6a4980548ec3335c66a88148ce305141eb81f51aa65c3c3b0453fa36e5adc01d81452ec61204bb391a7002a0cec06a9295010907860f185bb031e01dc29f8671171e2e643ed8335188e0f845bf94932536059cac08bf1303207848f9467180ee063c0f1853f08221d041eb87b12aaa5e543fa8b8b178a19c43b686650b9216a447247f599322dbc02a47b187ae2e943ed8335188d14fe6118481067614fc5c78b991736199493d92e920ce13842e4453f98460f5c3fa87b116f62f14213853e8f630f5c3a08c232f2a32642e484e10f611fd65b88ba70fea14fe35994cb28dd078e2dd80770a7e46dc0a296b723ea045401d8d152c8a078c5868b17123e0cd458c96d52e221994c0691d1076220562e496f311a9078e0a285bb23ea59141eb8815089a0ec419a8c9d03ea078a40ac3d72ec6248c49d963708562d2229fc18f00ee) (q (ReplayFast.packedGroup 6 0x4ec240811508221d1412f92d70a7e0e64b4697d506b657cc15f878f10ba474420385890e2a533c6cf4745890205242dd83bf076e0e64ae9951f2a464c8a29fc077067e120420881792abe04541d981230b7614dc3f38eed2d021f3412385c92faa57cc34b91d129190ece03b833f09161cc43f387cd0b9205e403b833f2bc6120420883b300aa50442d4888b04264fc40ad92892d650ece39887e70f9a17242f085bb26f6557c0a4813b00f6045409c853f02161c7402a89dd04960f1c39c91d107662cda123c24702f10fd6af3807682f30fd40bc807703aa1d1410a85b30aae0cfc64096b10ede444c944938b1bb658f402c92dc8ae31e243b740d980ee32040ea82152a9651642b8860b01b2376a3c4d6b10b66155c0ea833f22264a249c58ddb292258f23b7c55703aa0e5c4a185b5021e58f46ed42158b6608523a2c077067e122c03b817903aa0fd419f8dc30e8a12042268761a51211123a2c17907ea1596171807703aa370c19f8ab709021594a28928925ba4424af082ff15be57d22b2c1d51576130cb1742e3ad0201dc0ea833f0b765a9c5f88ab70a6e048cb46813f00465f5413b927882f301dc19f8179091505f655781a913f505e61fa8077067e1f343f3817d0596159417181788ce31b9c7f442e3859601dc19f84810762444c2d9855725125a3417190a1252e4b740aa97a501a61d845b688e30a26552a171c5b32c8e598cab294852c1e1444289956d058a0bfc13241798e62172424083b102f20154a088aaf13f64b7c57e41798b920b8c82795dd02f115960be87e707ea01dc2b295430aae16ec29b833f25125a34aef96350ce2049401197d504ee140c162882f11c65764b0784bb0bbe05949fc4671a2260cfc60f95650286144428997092df915962dd87e70f9a4a24b4685f10a82159402a8b0b16060e2c5824565a5121cc403b833f090210442dd87e70f9a0fd404581d903ae19c408a8139215615940a1963c8ce34a241fa8731011644a42e485bb2d1a04fc03b833f2c6a14dc60f8143240e5f54b7f80f52149022e4ee808b0b1515962e4873100aa47442b2417d8fce1f341fa8077067e05f43b7940709024a2420887890f6207640eb874526ae19bc326864f0ce11ec622288e313b91dfe2ab85b50ae24284aed95d92f4a0a348c5951e8edf01dc19f83f502fa1f9c3e68ab709024a2420883b10efe182c1b5876f0f130154218477f80ee0cfc1fa817d156e4a2424083b10e6217242229129026a0ca423d476f826a0ca4b7f4445af3619bcb298e6482fb1f9c2dd8ab7251217c4b468537236e5adc0a29635027e01ec8558445024a008c0be87610a06182430595468ec312ec2d1960f0ea21c1cb424445ad86052c09c43f587ea11143aec07703aa0cfc944875d0b6632046ed964d0c9a1944aae825c8ebb01dc0ea833f0eba544403c83f725ba593caf9475d83aa130c96b945104de4b74b6491d325e519fe33585b909be01f4afa81332a5655d408385a28ba31c544f645c795fa10dc557444587ea01dc19f97dd2f461204245841108861f3422285d103ae4a243a2867f0b8d1d162ab85b30e8a238cb07875d2aa626e4132475d8106475a3a2c5b30aae5024b318013020e4c248d282648b8f10c42e487310b8e50448e8811b2d65174603b833f0902110c20897a32fba097cbcd88e30cb2196c33881350b164a242e8444580ee0cfc24587cd0902110c20883f52fba197c222801325124d5ca0485c90b8e19fe17195988ba35664218444580ee0cfc24587cd2fba015432f8077067e122c3e697dd09025e8c20883f5088a096494491d726ae193432785d10ce35024b318107220117462e485c7a8224f2c1094445a5e64a2496e935708890fd603b833f0b7614dcbee95672f463bb427083f5091616c63e680548a7f5a348e88c6689c3075485996a725e601fcb1a802304f65f5415f43f580ee16ec29b833f2fba559cbd18eed07aa0fd4c4188e30e625e6c0ec81d71e22138229bc07530fd13868a790ed04f652f21fac077067e0f54c4197dd2ace5e8c7768481082213840eb92890aca14fc0a38143004609ec29b816702725f541fa453780ee0cfcbee95672f463bb41ea98830902104427081d72512159429f81470286008c13d914f0b3e14dc2dd81652cc616c413d82bd2d1a1dbc28380d7015116c6bea82c48a7f0cfc24084110b76307c0b78115215601d48e8853e8acb2c645858b3707a21c5c331905a8a6f0cfc24587cd09021044bee85990e724a6c996811500ea14dc29fc5c92226552c09297d5105e14142e84537a3a2178458c8b0b07a21c7491e44e184be5e6c13386590cb601fc0b2844487ab01dc9de833f2fba559cbd18eed0b760f540df81d704b2059c0b781470286008c09c827b2226552c28983f5905e0b121eac5bb07aa0cfc240841107ea051c979807f292211162c5843196162bac6078b0287eb16ec60f880902de01d40b2864f2d1a12ea1eac5a10b32509440486032c790ed603b81d507420e64bae92dd0ae244e21d6c79100ed09be1d0810b0731091e03b833f095908560968bf083eb1f9c4f4418f88624ac20a7cf7520ba08e470b4077829e063c0a6807709021124941418f842a053c0fa87cd031e01dc2428449035e091a10ac1f5031e053c03b87cd090a112410a83ad0fa25ec210ad8331411) (ReplayFast.packedGroup 6 0x18242ba814f05920b0404d80232aee51d40a485b7078e3124191414f8aae16dc0a4874f0b4612e48d1860f0c1a15d4bbd83c708e2053c25681252fa912b60a485570b6e1d3c2d184b90c1e18342b9850d2faa04442ef879525d5053e05997d50a26053c2b944718b6e05242ab91a30e9e0f1c5d186ab058a0fe48b891b2888f111c7fe90050daa401a223c4470dce1b6c80644479d123ffa222d0a90dc61bb485844398dba1bcc85643f58dc21bac85843df9dba380a1eac1492b350ef65788b2f08722ad21dac2ef06850ecea3b94ef26c10eb65c48fd4871b51dc8cc936086b30ebcb6785dd2d321ab219fc635221d0ceeb6583c686475c9cbc3432182924ffc1e041e1afea5fbc586418b8cce437c3d6417da8a6250a0a7c00b0042042c5c9414da8e60b2208dca2900de2fa206ccb8d119e02fc55c4077829a1f34af380772ac605f40f0811b029a1f340c5921b0b1e164c2ca85b909160364242977f307e13ac1d88323029e1c3c0d7978f06421f5454d414f829e1e92191c089255e58443b283e91bf1062e03b9563031605f40a68359035e5e62171cfd50eb23fa20c5c0772ac6062c0be814d034a61420bed60100ed046e1918077029a0b8c19f817d0236558c3e680d92a920fa42e4813502323c22191c14d02fa0b8c19f80772ac65f94191811b0f9a4e9c1f09549255a172409a921501120e3208dd5630f9a3c84bf392af2a924ab42e481350112046c1ef41e180ee05343e6984682fb0b8c19f833b00ee558c191814d0f9a5edcc00922b2bfa5e2c15c80d92a9204d40be959928da59220bec1e107d259240be43598faa2afa191c077029a1f343cf877323ee5ddcab187a505c60cfc15c82bb2a4a3c84aa492ad026a19d46e597c885c705343e6848a829f0ae40a74247a6ea483210ac5d5275a490a0c7c359078105e6575928115fd053e9049458829b01dc0a68c4d029a01dc0a7983f0fd2150424580d9090a0c6c332841111aa0ec20a7c14f00ee0534bdb87e9255a0364af380890cea1994ba48e1700da29f20a6c14d00ee053c3f492ad2bce022433a91071216385a0a7d56300ed05360d2817900ee053caf1814d2ac606a44fc414d80ee578c0a68247031e0852123d5632d2105e603b8179029d0856c1f87e90a820c8c06c41798fd254ba0a7c14d031601dcab187e9255a122c06c84852bce19d4044833b08e2547415c8665029d05360c5807724561f94acf848b01b20cfcc38983f2ac6120c95695fd28862b0404482bb0572257c06e8db0827752e494f8ca881b3053424540799f1641441188df680ef0fd43f3807900ee0cfc06c8af702760754af18eed02f2155c2d98c8122264a24b589329271658d4b1e914711b505e606c813b2bc601dc19f848102f201e40ea858882f301dc19f84ad01b101e603b833f01b22bdc03c81790292202424095e30822112c0d28bc5176e303c5bd40d980ee04ec0ea833f042a091c06c91f50902113417185570b66320488992892d1a4e2cb1a8445265204fc8a392c32759036603b833f0916091c10a8077027615942d980d919021cac2b842e383aa370c222979b098619fc9d44247842a1d7409d421580ee04ec0ea833f09020854ab396d9028a11346e188090889085603b813b03aa091c10a82e2848f01dc19f813b09161f9c2dd85372f463bb4270407982f201dc19f807915ee211c19f814910121204af18b350822112c57c8c0f168501e603b833f091605e41d68a09162e091c59180770276075419f87cd0fce2d0c9c6938f0cbe1c3ca88807907690eb61238179127224dc03b813b03aa0cfc10a96a71b860b8cb888760848f05e41238077067e5a84423424782f224e409d8077067e16ec25697a30a6e138209dc13b00ee0cfc24581f58fce16c209dc17900ee091c591813b067e07d457b884683eb2c2450483e316462c5caee834d0b92501c7e5832915f207d468a8c5482770cfc240848b08221f343f38b4324aa23ac44d83ad0276578c59a8c0f15f10eb639e8b09162e50bc9c9920f027a202459a424780ee0cfc256824700ee0cfcb5097dd02f25e8c44683ad034a2dea1d6d4a3090210440d28b99181e1acc19483d1176e24547ee424780ee0cfcb5084ad02f22c5c03b833f2fba2d0c55e8437108e05e4a178077067e5f745a183d52f462be460786b306522cd47ee807f238905e61d9942700ee091c0ea833f02f22bdc1d985b30aae1f9c64096b10f2210fc22382151dda444c944853f2c6a4ca446d963c848f0ecca138077067e05e457b95e30fce0ecc2d9855702f201dc19f8eed048e1d14a0d83ad0b6a42843b781d903ae236c1de477f908a0a321ded2892d1a4c24b1e83bc8b6b591c30587492aca16cc2ab85b52d1a3cdcab683bd877a09923b7c5b30efe4c249ce82668e8b091c3f383b30b6605e403b833f26f6557c0a485370256049409d8481222658d4011853f04961d148b88bd7078d1d1688985b30aae552c28885052d1a02cc16280a50bbe1e3c30587490976059229fc7e70766155c03b833f01665d5c15f93972a962e7c42e43b380ee0cfc2458077067e05e457b95e30a7e01dc1d981d5048e05e419f84810b131624ae9951f2c9e514494492dd2bc116261d083992bea0eec1dc83b7007644ba29fc7e71dda0eccb40807703aa091c2e48179067e16ecaaf85370246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378a007c1ab001e008400e801712721c5449943c38eae403a0d5c13f0a9a12fc21b8eed091e3e3cba8830905fa109479784bf086e3bb47c7975105fa04fc249849127560f0c0d981ab12790f0e1e19528884b003c00e807701861fa405b8cf8878712fc21b8eed1f1e5d4417e860d0c0a558c279866f1396198c2a48ffd0662030c3558de2835711cc0d98425078606ac7f988f30a9213cc4964437886e04fc3f495c6886f04fc49884bf252a152c0d7968b086d152e09f893d1252249449681b50832303c47988f70b760514067956b2c8904ee09f86170c36124430292b521fe333c09d44bf827e15345dd448f8f9a571c09f443793422402162ce31058a030a216c13f091e124cc20431f91ee42fc03b831f01850f0e19b8928858f14542f742838bb6154428d4213858e50fc06141758a0244f428c4161aeba098a0a0c6c3256904f61108f98818710b409e83c302ea01540a0813d078606cc061811702c2467c5ae4161878606cc8fa80c282830f0c0d980c3027a05040b081752d2a15c20b0d1f516b505060ba8054827b0f0c2b8855f050612fc09e81610f0a5a042a592650e8216ec0d9857112fa16a42a9816101861f9c1098c412ed2559c4628b6b2d1a05049088c5684271d042dd857112fa058438a85a902ea10dc33182130eb6104446291cd2d1a058409f9763261a2d9221bc43712cd152e2dd81b3018615c44be8161186656bc61c873d1936226cb468883186d04f60d980c3027a28fc619854b0e721cf461c87e72609152e0b08571168a438c4638c9b12f904f62b8897d02c25da42a58741036615c44be85a90aa605840618175118a231c8e690e3243e3cd4bac8b45141e1abc8ff9569027a4844523454b836615c40b080c30b6a231c8719759168a152a2dac1610ae21c540ba88411482152ead78a4c897f06cc2b8897d02c21c542f280c302ea31f4c0b9203022a235c47088dd239a226c25f9769147d12fe0b0876b02ea16ec8db98370cee12fcaaa8c38897f05842b887150b52223c2b1897d097a154c0ba874118d212fc44c85eb31110a0e1e18283085a06cc4be80c3278e05843c285710abe5a042a584490b6a31044bb9763270e29022dac1610ae21c540ba8c7d302e480c08a88dd2abe226c526873d1935152e2b8816102ea2d7c63e98172f6a283a216c1a507850a0e1e181b3018610b421f91232db60d5c57091df26e605843c28bcb09025ff489383970a963bb414183428a97574ca298288885b0f0c0d997f901850f0e2da816107862ba43b485710e7a25f464d88c52ad247343579488878716d41e180c30fce571a1e1c4730b6a0f0c57481ad1556064c1a2833702c21e1421685710e2a3fbcbad84ff0a9a348c2a58d1c87870f0c56e841902c21f4c2b843c38b6a06b455581610ae20f0cc338ad6878716a42f083c315b20b2c211923912d64fc22dac6e10186561437080c30b6a2b5c48c89170dd61cac23281b52ec627da395c1610f0a1faa375c5b515ae33fc57481610ed225f41f98ae28dc316d456b8ae30dc2113c61146e192fa0584ad68ae88cff0514acd45b58cfe27dc2da8ae9187647d4baf467f8b6a2ba4165817502c219fc8fa924924c6030c56e8adb2d6a15c233fc5b515d22aac0d69555018516d657181610ed225f435b80bf02ea1cf44df458984fe5b322b8c571085b16242168aab085a16d42c485b302c206cc061955516d625f43b483f32d1a2d92216c5b50b66155c0a2959b12fa12f42169555018606cc48b8d050cc60cdc1a297431fd110b62da91130a820514acd81610f0a550c0ba867f0186296c216922700a910b64be816102ea245c57493c92e22198c2168a3a8cff05843c293988b6b25f42da977d018606cc62845b582c219fc34085b48cff16ccb46867f035e2b8a33fcb9730c516d652695ad148d16262d981610b1225f40d28ae90ed20fccb468ae28b1306b4c4545718ae206cc57245718b92030a21cc31b087211122b2c2951f763f043ab8fb081473af476587571da1018e051809f00c6034229fc74d02925b94231850d124e06944a3450d836606b448744e193b21ac44e643d5933a06cc48e4349959a2b3c99d8ad4867706b4a6e432392d206cc489414f829e155c2db81492555053e305857509c20c8c2868349067613840a783d5029216dc2ab95770a7e114c1a3453f8eee1d3c30693630972168a1a4c33b09c20d240a7450da3020dba191c74f029216dc2ab8322867713843a7860b07aa05242db85750a7e14349a3833b26a114fe27085b70e9e606a286d80326a113863a7860b029215d41038ba3078e1384c01922889c3053c270825526f513862ff814909c2053c355874f220212e432a8339040e0f1c5d1860f0c1a182c30485750a1a585c1b791b7003211b414687710fc63c6a286c74f0292081c1e38ba30c1e1834abb83f92faa0b1a270c74f0292081c1e3860b0b6e15d4270950b2c2e46ca270c345029d130e5a781b3155112b6801901521721bcc857447197ba06cc561414f8e9e182c30483d5029216dc2ba8557029e4bec8d183c9078e4eb42d19517097211c41fc8f5488e3183c30685b70aae4ed49b0851730ba15cc3cc81252415053e3a7860b029216dc2ba85570d56053c8688a252c2e0c8e8d183c6829f0f542ab85b702921d3c2d184b923464eb4355860f0c1a) (ReplayFast.packedGroup 6 0x3ea405788de927f1fa403b80c3065602ac03b80c3125a4ed4a3b910321ee24f6c3e9563250524e69568674926740f43ab9082848b5c0423d90a505263bdc2b08fb6845b5ce4c178fd480f301e411682451f4124c69d7863f29ca059a496c1bf00ee1fa490d983f30ca1214245858f0b22164c2ca84eb125a113422082fb05e6197449887a50f421dd440a4931b0ca06fc31d81ed0e6a0024005879f030a44f440a492d80ee0d0a494c3c1224a0e3c8d94925887e477cbfd912292432094540491d83aa0e5a1b4c1110802250c1b4491b88f642941508f1920ea1584846491982ba08e4a7880728b131a3c30e400f801e162210ac00f0429245e007919a922b003cadb4913801e5f52062c00f0189243e007971086ab003c1aa46bb801e1aea485c00f2da9241e00794a49203003c9c148f9801e331247bc00f16f123ce0078b92907b003c41e48e9801e614a472c00f29a9236e007973491a7003ca8048c9801e5b4a460c00f244922a600792449133003cafc488d801e57da259c00f0965222600791fc90cb003ca89485d801e3d3a42dc00f149521660078d2890ab003c9b44853801e4cf20d8c00f0361211600791489083003c4db4831801e5d8a40ac00f2ce9203600792c28983003c2604809801e5c2a403c00f2145200600797968feb003cbe947d7801e4bb23e9c00f2f711ec6007923a8f27003cb4b4791801e5ba23c4c00f11b51dbe00787928ed3003c9814761801e52023aec00f229d13ee00784fa8e8b003c4bd4735801e490a395c00f11a51bae00791f88dc3003c8f84211801e0842362c00f21d51a9e00790ec8d43003c3534677801e1a8230ec00f0c39008e00780228c375d744d995f52c9d185e9698af28c270fa49c2438993ea2b145698bdb071117462f085d08c1b422c303c6dd21050f0e80283c31fb5181630396ba8bd717ac11d91dc8bd73ce41178f58827b40ec09e8f648b6b429c7d1822f20a515e60078c9e8ae318cc9f7454b9eca29a47f4453f843a1d92286c0772e51085e17f8216876701dc1d980c289e70fe424044bf86e60152249c37303e9124616080770922030a247c6370e690f6ea05857883234fac4a9819121950f56ace885887970adc12494ea870f11fc03b80c3306a22247b642a39eda0a8c847438387060e141bb903287073cb478383791e1907260d9891a81771d340e081c508c605441e5401b8706006c05d83d5037e0714006801f026206cc47883db2c91006e05d83d5070606cc00d81c303921f8c49b81ad0a7e243c48f88a70b8a248a0e4c0bb03920f521c1c01b017626741c18387039110de8a580c2870f02ec493899d038a1f8c4ea964b0e2e409c0d2853f128e26b41a6840e870702ec187c927035e23fa00dc0bb0036249c2d880bb133a0726a138382803710dc18781c90a1a02ec1ea81b30636007c006801b002a0e1c490972112460f363eb83dd236255821c3c1b3079a0c6c1c185b3284e1f341c3968d125d0e1e522886508f90e0e0df801f001a071409c8383070d10de05d8436861f02ec187843793b206cc49d430f801e070c0e28411080a02ec30c8615003e003400d8607061e26ec215821113590c3e0e181c5082210140d98419124509ae72385f0839302ec1ea826b037e070c16081c5039227743cd830e8757070c0df9603276a030a160c2c126c2030a1c1c6190c0e1cca0e4c3d50177072405d826b8c3206fc30381c50e5e27720e4c1c9017606fc0e2826b08fe2774187c6190c0e2f3a135c0770186070c0df93b5091e4d820e4c0bb0706070c0e28405179a271430a860f03921b244c484370d663efa0e4c1c3179a07040e494b7061e4f3c298983e839309ac0e181c5080a01dc06181bf03820cf44b281c91ebe3ce41d595eb135110de0e181c5080a271430a81c10c1e1b244c486b320d60b4c7ce426b838607142028077018606fc0e0901f1f5e3e047a982d304d607244c4833d12c90e0e03b80c3038606fc0e28437070651747a982992b0e123e28a983e870710dc05d81c3038a10140df83ef070510de05d81c3037e07147d78f4306ea3ec2135c1bf038a4f7a05dc437127e123c05d898504d6113c4d28077018618540e181bf0c0e268c35687d126c2124623f97da84d702ec4c297bf132e01dc06181c3037e0714135443781762614bdf899700ee030c0e181bf038a0ec4135c91d109610dc057943b28b902ee05d826b132e110ca0a40bb8596006c00a893f01a202ec24880770186185430389a30d5a1a6c7664491927e123e0d4956311f109ae03b80c304d610de03b80c30386247442580af1c7d069e0d380c2885b17fca0b4425801e070c9bb431f95d606cc63041aba85607a402182c4827f1ddcbb9413ba2e2585c38587a28043329c656838b19490076a2c9267302607b200bc007028a559cb5381292001003e0078681027d003e00b801d0366185c30281ab0e5a183400787e1004219bca3890ba8043005cb37813e802f378c00b801d036611cc30b860503561cb409f8491004210b495a813b056a0aec36287bd114e003c4aa88f71fee1054492401d8356007418f89d6803b007418fc077002f184c30281ab002d0076646801d004306ac09f86130c0a378c2a686ad00ee217a00ec6170c0a06ac396813f0c26124409d8de3085a43fc06786ad063e0aec7f740178d5a)) (q (ReplayFast.packedGroup 6 0x29821c5c7d5071512ce2dc84b28aef15dc525483d840e3d32224c4491079331639a87a0859351dc1644caf9a1601bc5464cad990601bc52a4ca99a1606cc598495b92b62bc214acd591abe0a546c045f7816a17da653c555036659fa4e9c4ff13a532962d692f098cb2cd40d98d0e931b26346324bc3978634324c6c98d29f9327e59c854516652846874967114213276034802299330e3c50b4c8d9c5e2b7a640c58b13ba04d4085940898eb44fc5e589bf0a412436b40801a844b0894b5445558aaa24323c7c4030f1d31c66a68d81053e357a636cd591b020a646a64c6180aa2c9a62bc057084931062c8968c884306cc21092b315f517de0eb82c8884311cc21084232da10d9692b91d081ff06ccb7840ed81fe380c0768c411b6903fe2fb80fe81175494045836513b931567038de5053e3732391c7231841314e03b884fa04a213a628cab30565313635585209893096c1a34c478eba1032622cd650bbd31067898da08b13192c2c4435786ae030a61dc4bd02ae300627f854d263e274e4e992d90105274e02b957c8ff736242d146dd9dea3c2a1bbc6dd0ff63f6c7e883771df91fee3fd87fd06ee3bfc3688efa8ffb3f643688fdc8ff73f4c3688fce8dbb1b7436b86e91e4e40bc1bb90588dbb572c3fd83771e4a1b7479547fba05a1b748184087897a021a370c6e10f9503b607680e11b4517de0738c0081ff388407f92be84e300bc04889d30ffa1fec46188331b5217dc1384bbf8c962efc3634c399f66415c14d8e60986f04940114c338a8e4cac3c54c198d2a187260bca830a3d046e1ef811a980706cc0da89fa95ff2bfc0d98cae98033c4c71080db1c9d2ffe31d86ac97fb18ec5e64be18c4a457a223d78d08161154a43437f967228141bf8b04888b2cdc3588b308873111c21c86e90889182630485010ed12f7e32e861c97b73064b464bd988be24024bbc31706322b64157428f851e25da05bc28f016d24c61478930923b0a3cb9b40c3923a030a09fc28f027d0076147801c979f0a3c9b84bcd851e4542302c28f0c0906ae14781aa97970a3ca1e43b5851e0ed25e3c28f1d6505360a680c286b30a3c1ac438d851e0e32489c91301852f16ad980c2977b5d5c0614ba7af9a030a105c28f041501de03b80c2850f0a3c1434ba5851e44aa20ec28f08392e6e14796c097330a3c92e43af851e0eba425c28f10952e4e1478bd8971f0a3c87b4b8d851e31d25c5c28f22852e2614794e4970f0a3ca754b7f851e3bc25bdcf03018529861478a608acf0a3c2b34813851e204a5bcc28f2dd52dc61478e5296df0a3c8c74909851e24225b5c28f178d1c66147871896cb0a3ca164b5f851e5cc2472c8e501852d76b0e80c296b7474c06148999132030a446c88d01852d5eb4e80c2911322240614b55a4f2030a5a6d1cb0185217642e80c296930a3c9dd4b47a642030a5a2d0d901852d0e14791ce962f33740614b07a7ae030a57cc28f20392bdec0380c295d30a3c8c6485590aa030a572c28f232d2b8e1478c6c95c30a3c7824adf851e446a56ec28f2b692b6e14790e493e30a3c4f84945851e251256cc28f30592b5e14791e8959f0a3ca774ac3851e550255fc28f29bd2af614796c495770a3cab94ab7851e4c1a197c28f065d2ace1479604929f0a3c4a749b1851e26c2420c84101852abe1478bde95570a3c9024a89851e54d2543c28f30b52a0e147918495030a3c8c14a7ba66e030a538d847018529ae147980494d30a3ca224a5f851e5d6a52ec28f24b1296e14797d094b3436c0614a53851e5e0a528c28f2ee52936adc80c294975e7c0614693851e1a4a523c28f259d29069e880c289ef13dc0614a3fad36030a51dd6510185289ead580c294430a3cae14a17851e587a50ac28f2b89283eac480c2941b0a3ca7349f7851e53624f6c28f29d927a6a5a80c293bf0a3ca3049d7851e50e24e7c28f2915272e147934e938b0a3ca1849bf851e50aa4dcc28f25cd26de14793ae93530a3c93349a5851e44524d1c28f223d228645080c293430a3c88c486b851e21aa458c28f11612676147913293330a3c87946778cee030a351c6a301850af615e80c285730ae406141d783ae030a0f8c28f03e10ac615880c2856f0adc06142bb8576030a15ac2b5018502d605a80c285670acc06142ab8556030a157c2af01850ab615680c284f309e4061427d84fa030a13bc277018502ce05980c283ab075406141eb851e07aa0f6c28f03d907a614781e886830a3c1a04343851e0d0a142c28f05090d16147834485170a3c1454289851e0a22164c2c901850b0e16180c28d531aa406141d983b2030a0f2c1e501850afe15f80c28d5b0a3c35643398672030a13ac275018509ee13d80c2932f48648494989ae5e030a355c6ab0185245e48b80c2930b20240b5497d887e477a4bdc039008237ea4bbc5d70bba02648cb925d02cd200620f93e2816f2f6405b875d0136102a00bc801002e243a234c96908d2242a4b5c4651a0525a60a28d2702d614dc09191ab12cf47ec01149659ab2357c1488d4c92bf152c28a945e927f3e4c6ff90632f12419a49ec47b24460a544ef907491bf24b449f8f4900ee030c46f80ab28ee3f5411d822128be53847be48df91be01dc06180ab125a440c9da9477286a01dc061892d01564ed4a3b893d2b89237e03b80c32ac6) (q (ReplayFast.packedGroup 6 0x28e4571869b17ea17441d483a51f0926761da833d125a01dc4d181bf08fe1f34498801713020e6c08a85c90fce476c4ce92c70d3657c24cec9a3080a26f478f851e876b0e0c1d1833d00ee293c4ce838f076a5d942dd8a23a5124d421dac33d037e11fc51180430769288e1c183a300ee0cf44ce892d13462b8c5fa83d9146e27d434d8715015e3a2a1c1c33d125a028c23f80770706240e19e80771206079c10581e903d6002c301836f235a4a0a0f3c0a308fe0cf40df892906b6079c1dac9012505079e0df833d00ee079c941947d23aa054417e83b50bb617740658c18920724b40df8077149e2fdc1c7869b12da54b45158903121d25b600b8a22870706fc1e08bf70d3625b41c180471202288e5a581a5158d0e0e1c1839b17c525b6b11863f12622a246e38a2a8f17082c57c8a2928262fb210cc59b0b2e157464e40bd817a0bc419e821912da17b419e92892d1a19d418d833d0fd21f9c50e80771446198c6098c0d261a494c3c54a2380ee0c6c3f487e7143a1a6c8414a1d9822305499d8c1a92db4a2433a93b8843301dc051833d017a615420b85eb13625f8205ec0a3067a01dc61880bd196a588433282de817b084c10c89c50fce17b43f48077067a11fc944968d0cea0b7cbbc866312da304c6068901186602f4883421980ee339419e9289011219d416f94b302be328a0cecc5f1d99028e05182f505d6070419e847f00ee1fa49448675033a084c16f97790d3641a4766818d220e20c427d897b2965067619e847f01461fa43f38aa5251226a403b89a315c619d417b82f505d6086428f85db033a4a0c511869b2ef2287461c4a238cea2a9c9414219867a01dc1e58a23172617fc10c49a980ee059c53b820b126217fc1c789a8954f420c7a08e06954b0bac19e928919f6569c424c03d0425028e19e80a3154a4a244244aa580ee1fa45cd40a381460bd46374a9f9d4a3872051d17d05ea145403b8a9f0fd2444c52f8c7f01452a7e9448cfa953b38ec04c8e2f0f2e2d2253ec63b008e07b253bc5bb10925254996937b2f9528761f483d705d60cf423f831b00ee287453b82df18e6288e19e892d00ee268cae78043170e2f2c3008603124a1e0c56d8e3b0b925b245a98e2e943b01dc1f483d714ee51f43f492892ad2204cade8a7d1446286c99d8a1c94fb3ba453e9533154e1c545524a7d953e1c5454e4a77a2a629f49978a7726764a2453a42858aae0a12252c4a5159e0b7c3ac97da95d7333468a4ac5ab9206bc68a4a518d26457414242e399f20b8c7ae82932f023eea252c2a32fc2512c3ac84a48ea759ccc07903b0ea64102142c69314a2461c142494fa512237a48dc0af1cdd237e5cd9652853b05e458041abb0aa0a740d588df15fa2bac04448df83562be446f95ed2fc1237e14e81ab15f22e6c9448dcb12e2022493295550f9a212409e832a9093022402d96cb2abe0862195c05515890a760d58af930aa237a0d5c1ab10920a7419582c90d122b5c46fd2891b96517a195cb5f1e7a2a0c5348b79123605e42e48cbc853b06ac14e89bf14d243444a7429d909205e4195829d1cb22f946d2429d853a237c7ea8de504722f9a195cf491c5a0cac46f8be697cb08e40af8be72ac628a2424c849035625c45f28be902b227ec0fa848517d70bb41a14be996f24a5c65a8c8f05d652fa5f2c971109228a456281f5284e04d40ac4abd85d632d2424c1ab06860bac10596b7196a21220d5c1ab157a4dec0b3820b04262bf44098b9b2512373c932897128ba464c23f8dcb12ea10146478be495fb558c4b84aeb8b72486c4b84abda51219d46e58abd16f20564be489fa957b4a240d58abd12e2372c33a83430a9a2bac3f38c8f17d228a45f58b9717dd2bae242844d05e651a44244abd835625c4c1f8343251231d435e95270a8e152466146bd9a4655a427f86bd157929ae3448a5a949f07a40f5800b199117362e68fe2938b00e402081668f5b2d0c0049760876701dc50a83b28e6f04fc3d041ab83560afa20acb83034a2c0218fc0772a3a2ba416442e995d60c7c0fa81af24ca293a0f9ca831c9627145358249233905e60d99615180606cc0f98aeb02f22bf42dd82e9161649fc58487df082a5a345824415a512310c58142e983662bac3ec90f511da2214b468b051782541a0f9c1b303e65a2c58241f3866e06cc0f98b0b2676541a0f9c01b12d505e60d98c3f02a211cc8d6819f15fe02e40bc80cf160a151c0f98b0b0fb210643d686b111da221439b950683e7054461f819b0bba067c0bc96e30366033c5828547066e14d47f34179836605e45859263180505e623991ad15fe06cc575841502a230fc0cf80b927ca0cdc3ec81790d6623b441f82e903e658aa61fc1b32a0e118c22f8411097a06cc218408b84de022a138c29704e101e603580788c13180430449db852e276a309c5e10c25003e0e1800e88430dcca9243bd88420ef24f1c5491f051f3e2a189e28f1b1f3c3c6499f8faa30fa460c22f133d0f3620c83cc82e31f540b845678ace01da05dc0bb11811e3e385878e83a700dc0e94589838616225c5cb8b00ed3356b8a801a858738a41614a5b94b601da15fd3b5057d1e06935801a88a7568400d440988a65b6c36284090f020d8c30e4a61838a1c1430e4889ad4e2222454c615115105ce3ec81728fa31f4498e4a4b8142) (ReplayFast.packedGroup 6 0x95410e805908fe01dc1da8dff07520b4c0fc882b10ae12dc1b98a1702ce05646e2818713f112de03b847307d605643ab89b71c150ed60f9863b0236095403b8d3306563692170ca5703522dd2142c1f3023609546f941f381de0b840f9847f050a07cc31d80bd00ee356471e832b80862a72142c2851cb60b4cbc48e5d0a2203f472f42858a2a145c07e904d050a4112170c1f3023609247c341f385c203bc0f942e182be046c10e847327460dcc170804f074a1d5c19543a5875246f4460432b8a2a11fc03b832b157e03f484b432b8a2a11fc19590970db64272195c0430c760e9403b42e18086145431d811b049201dc170875706560e96a918a9c86573e9c36d8fa485c31454287804300b201dc3418bfd0fca101c36484b5139614e20f9c11b0492087423f807703e62afc71a815f1cce013c03b847307522304413882b10de215c31083eb06e61d5c5418e8083e7057c08d8249043a02f423f81f31c82392471982e1113e5e244158e4310ae144407e832a83e7057c08d8249043a11fc18d807708e60e9471a8e67009e0b5c46083a903e620ac1b99744874b01dc2398e391cf6013c46083a905a620acbc488571cfe0fac1b98a82865701dc2398e7d1cee2a0c1d4837307d50a161699788845f042409941f5871e585a08dc07700b20d0a05ec07700b21a4c0df847f0fd24a2479e83431e3e046c5c0851f04aa348c0ee84a7050a02f402c80d718dd046e34987ad182d02f686589511019016602c854108fe02f40fa811b0fd2151c2a48d1e83eb033c9e1819f0bb64b2a08dc0bd08fe1e1402c854122262434418956f019e033694485490a8e2cc40d78a94817b01642a0833d0f9a1fa43f39113017a152408d80cd251217c42d285bb03ea06a454d8a9729661c542f0959083eb2ed45dc86131435033602c85490fd21504066411b80ee1a6c066d289176e17c40d485bb153102f619e80590a8e15249448c0d16a25a340d485bb1461028e25b80cd0a7101e688381a92965016603c811b017a0164051833d06361f343f487e70bda082c944851101125a3416581f5065638146f9822f1bb10cae04480770c0a0d249418a1d121e0154a9b961314be382a0fac08901de467203cc0bd067a01e4a908e0280f30cf402c811b01460c6c03b87e90fce082c944911314be01e42e486bd143a1c5484041e785de4fac38c411ba51201dc19e80a300b202f44b9851517264a8c08d80411c061f340f383df134e1f9c8898d9d09260caa0f3c33d0ce9046e03b80590a1e14544e592c500b201dc4e580a308fe43f418c8abf1c76145405e833d17264a8c7018973074a42842c5928923ca046a05ec05901460cf423f8077017a079c4e290fd1c76272c28a83190a06145c55f985d03ea0e9482581672f8624242de84f10b3e05aa1d2cabf10960e841d2859b0b32156c2ea80b72aa10e963418a9d15ca17fc3da86c683eb140c86b85392f861eaa0f3c077067a016405e869701460c6c3e681e705e20bbc34481f50fd21f9cc2a92890d5a291c37d958d2d0e22dc2e491c3027a287438a85c283eb4a240f380592d1201dc19e80bd014616ecb4685070bd61a2403b87e9148e0cf43f382ef05e2028c23f831b069207d41cc878f074a5ab44bb43a59ada0e0e3ab8d8483cf01dc02c847f03ce1fa4302883083cf01dc19e8059017a079c7dc833d041701dc3f48b9b2325079e03b833d00b202f4051831b0bd61fa43f385bb2d1a4a243319779220e304c3e88c0c817b26cc53e816680b3028c19e847f00ee02f40df89a303ce082c02c89311252005cbb281ed0bfe18043018383074a01dc051833d017a016449881e704165d940f6863507060bbc1da842b05e213b4368903e89db01dc051833d017a016449881e704165d940f6863507060bbc1da842b05e208bc3688f9c885739b406e8eca876b0ed4841842b045e0374760442b81ba3a821dace851cc608bc71b43a5814611fc3f385bb0ea217c428f854d0ba6140c3638b5906310e0e03b80bd067a079c105805912625d940f686010bfe268c051847f1e3e38ec4e58382871340f41178f9a80b3079c19e80bd125a01dc0df80590d360e24a11890f008e00f4051807702b228240578d98871301dc19e89a3014611fc0218b871e3e38ec4e585ff0c020e0e18c85030fce4a1436340598146079c715833d2f8202f40f3820b00ee0cf44d180a308fe00f45c48a0d0112020402c805700ba17fc30086030c7e16d427687e715c6153c2e494510d8e352c18c85a3051624943a8420b867a01dc5bc8bcb14d22be41058aab125a268c57181ab092617249e2869b154d079e19e80bd125a01dc4d181e704162de43c587e715c6124c2e4838915a9079e19e892d00ee268c0df80a308fe0e943f38ae3076a4a0c4878009007a010c0f383c1073626e4ae9828b02b2513c51c842b1455079e0df833d074a4a0c4878043007a002423f93e500ee268c571892d07061f9c1da81e712061b3c1b8861105160564a278a39085710ac51646cfa54e619c17e8159207e28cc51c43b5837e045402389012ba2476c0d493c0874b0cf403b89312eca06fc051847f125225b44d18981002e0e0c49687e70b760e941c78a22874b0e6c36781150d364b1c8ed4383867a01dc1c1899d04150e0e1da8383067a24b405180770fce0e8c4d183d9146e)))) (q (q (ReplayFast.packedGroup 6 0x12c02381db0a46167c1c28d3901de35021c2c5570b9216946bb856102b60e1469f818713f516966978d3a8b3f155cb9945239ada076c02394951e8a13b41ee85570f3a351a276c17914c9124e04b8b6e870f0e1c03b8fb91eba1d64291447f9f760a4c7f444739dee0a5c779444985e24682218c021171658bcbcd43f7857e01dca0f804b008e0f2612285c886ff4dbc50542e5876e086c220837085c31d3cba0865c85b7159411642d9825a241205bc02100ee0afc05b81f30f36145c523868512ca2b94ab28a5e84172d243cb916683e701dc05b80210fd22e6c0ba946303234a24b29417582ea008415f85152d12197c94483f682eb01dc01082bf0a2a5a2428b954b0416518c5c98adb02ea5b2495183a109ea372a0bac37313ba45942c540b780420b0202cc777016d008601080bd00b211fc3e680770fd21f9c0f9840702ea212c56d8ab705b20b6c0c880670b7616ccb64964f00a9064655b819103390b6e04d89c721fa2dbc30080452aca556402a4191a5122adc18d898d03221a6c87e906912f627140c690e685b302f423f87cd09f64faca3e8041128601520c8cc7b031a06444c685bb0d3617c4845854105ca2dd45bb838b16f907ce03b81f325120a162a69569222660920f9cb9b227655a20f0ceab1d521b6c753419198f606740c6898d0d36422c17282e116fa4cec5bb417588fe016405e80210fd21f9c0f984070f9a01dc55b8911251210740ba80450082559414282d903224faca3e81e118f50b66423869b1bf6284477542858f9a367452f8c8116060a14582417583e601dc944841d12222adc5c98adb1096101c1a18e3b09f6026404e88470d36422c4098b9b00ce145428b88df0b1e16cc723817504c6297c099878304365ff42c5837f16060a1662182e883e701dc1a189c50b7614dc03387c72ece01dc87e80d90339019e28a85f08043016423f807703e61fa43f386051736019c2dd88312d1a4f6c06b802112220364767402183e61fa403b83c90d12291c02c834300ce16ec29b8b9b0f9a11fc05e87e725125a349ed82db0436181441880d70be215040ab88df043a124c01082d91afe11cc6aa8d6d1a8a0a146bc402187320ba463389e500410f2603385bb03e601dc3f48b9b25125a3440987e70f9a11fc02c80bd06864f6c16d8751189614dc30288df0436098c03d8023097620c406b8fb92e7a10c42eb818300aa168ca488bf085b701dc30285bb0a6e20c4b4680d7173605249bd955f184a01ec08a83c10792042c2cc802305b25cf40c1832122e2308416d85c88863035c48888cb119e389474b82971d550b6e1a78911299a02bc2e742d98d121e3c56e406783e64a2403b87e911be016405e847f00ce0b6416d8b43228e45ac63742dba35a01dc7dc840512fa503464085be85b311fc02c80bd03e61fa4944806700ee237c1a18a151f720b6441785b322262afc52395db2d1a1444b09956522e211241e080d70862093c16d80ef01c6387216cc06703e601dc3f486050fce01641a182d923120814ab484ed01ae0354004872a89db01dc02c834305b2093c63742d385a6549a218c66305c10b6603b81f30fd2204c05e8a5f0842016450a847f2512019c46f834304c6449430d968d05d25e1416c406783e601dc3f48b9b10261f9c3a8928911be01641a180bd08fe1f3403382632b2a451c52f8b430c36320417484ed0106002c1b6840500aa078421844ed80ae0b62033cb9b10261d4430291890436019c0329569000e004c0309101026613ec52f83a10b16319cacc85c7086112de5b18210874b4f9406284fa865758f413142d381d603dc70e41f383e617b43f387e9017a0b4c02c847f074a01dc23f8059017a084c0c887e928461a6c19541918d2625144a8899903210cae03b805905a6422c3f38d2306550e9610981c300ee0d0c418853724ee348c63c898d0d36422c195c91b12210b4e02c87e71a46101a142c053074907ce03b80bd00b2084c349851c823740f414d8e58817b046c12a832b1be611fc05e811b03e6095419580591bba0a1403b825504923764323821d1c0e37fc14d83a905a636940fc80431056215c25b837314ba2b843018e0b070a0de46e28def0da2585c085836d1c121fd4971432b865611fc05e811b03e60a14124807709da40f481a8f8705360b4c72c9789206e144c373903889db07cc03b80bd065611fc08d82850492095412b821d09da3e6c14d8e350086038c4e58e9a89db057c03b8473009e00b42768a8306e60e94a2790690a261b9c83244ed80ee11cc83a906305360b4c1d2919d06e62b843ab9078865711fc05e811b03e60a14124821d00ee11cc7d88f791f6a057c02783a511820dcc4138a8310de18847db402d899218840169858850b092412a8257043a419c7028fbb00ee11cc841903b1f320a6c1d4804f05a639b40fb83b50086209c1b9886f150607c457090730c3e421c016871b093507ce08d825504ae07cc70280ef03e618ec08d8257017a01dc1428d5906563912142c1f30236095c14293a31cd90a160f9863b0236095c23f807703b60a1473c8d8915390a1608d81db06e60a140f9863b04ae087403b847305a60ed47308d7315390ed6027815f07520faca5581f6850b07cc08d824904ae3e620f9c11b049209540f98dd903e6046c12a80bd1bba191c14281f30236) (q (ReplayFast.packedGroup 6 0xda415f82c90d121e6c523443194d612021b4c02106d212049cd80b686d3008424080210582026c03b8c7102ea14341fc915715861b343488acf22e255341b492cc83e717742eb81f282eb13cc0108077067e1fa40ba96890a2a0afc881878f218207ce2008ad882eb07cc3f484f3004201dc640928911be06ac0ba946283571fa403b928911be00842408b9b27361a2421881aa83e70e842798021090220bca298a6b03e50a7e8468f6b053e3fba279c021058213cc01082c1059201dc1d9891d0c22536c65b497d825616dc29b497b807a28824bbc5970ab62f7a4b6c7b92d05254e0238c8c8fcf3a1c14d8fc4867f1f9c19f49518cc616b4b6b494586724642095c12b186d24f610e8346926f05ac0a4920691570424a1448918dd61f2a408c1452dd90f8e1ee83e314011a061ee83d1161d103673a82a1211d0626b44884e801f05fc22c973b001e102a08ec1892226346408e8b3b1b261cc42a390808313153465f81891a3224dc59692a5249233d49ea853519bd062659d848503124a9493281450f9a566c6828c89188615446324189965a2a443408189081a4c64b1c4681997e2cb45488cdf280e22ac67a8c2d2c71062659691ad2c71047665f8b2d0abe178c08e924f0e361cc44488811127a1a0467a81770a9a420407b8188927b24a45964937abba2a42340ccbf165a1a0468c95dd15224924b35492991ee0152492ca5514fe10bc54942c38142025c161491b84260b144db83392c4524560528de0921f18dc3cd81b10dd6615a0a7c7250e3e053c30e49098e1e2d721cecb070d564c5a00fc1c5001a007c1ce46d9869e1b647dc4903a55a4a1c2a692eb268123de3ea87e1165e1f340d792651525233e28a85f491973f0414b8e7291831f6c548489f9b1236343688d8a86f33f541bc8fcc9107434409d4865837e070c1604853871e05b412594d0908f151c55c47f58a8e336a3f2c5470a92342a3e2d0d50f8a1f4634186ea88d316ec23446f5a16614dcb5387d68b974a249328681197632e425585430f9a1f443f1965b198216b439e88830d620fcc44d85cb0eda1d6c37a8c2f15fd1f4665c868119760a74aef89e10f9a006c3f58c431a0a0ba23e4c7e32b751f0e2dd928c8f7f4704bf1806d153515867688ec70ac23a323d5c7ab0f411eb60a787328f571ddc529478b8f2a1e0a3bdc14503320be4863475580862b7c4e597c68e5b3b2c74d8db72f123b1a395c4b92afd1c66aac87308d9f0bbc10946bd9962422a349c9a12de9155604485551c05046e08d903c8c3700841a2411b82360a6c7d8411b823638f2252c07f04c5112e7b29073210e3c5ca3597bc879724f47e3433fafe60cfc61143878f0e5de4702433fa4ca0cfc30083cb070e113c225861b00ee5f6c6728603260a47d42528755255a313c318908d0842516434d93a08c370cfc31a863f0ea50f2e98280770c36279c5d04387867e18bc31b8752867f01dc19f800d003e006c2299265070e1814c158132870f06fc0e180771096084a19fd30523ea01dc19f95fd17aa44d4acf8a15255a313c245983f0a2a2b041c38a8918dd0cfe24580770d7a1a4c19f86cf079637a447b85f2867f1c649568693067e01dc35e87c5089e509c97c8c590e5a1d4a38cc7bf18451b3e95687c3262e509c89446938c3601dc35e869304251af63568bcd0ef61f0a349c61b23ea01dc611844f0bea153428a80d72fb606743ed898c8c374c1403b89d70f92113c5c64613994259222f5c17920c20a722e1cfe51bca3fa4bc48f7c8b7f1a3c34182c0890b24dc0d989d4881b16cca02870522e2591a1c2c54d10bd0e0e2428219804212020efc057004502f603a8022808f155c05e85c92512011c0ef82552f8644720efd495008e155c2ae96c9017a52542ab81590709011e02385ce80cf092417b8346808f163c03385990b360ae40ef8a7d0492285c1c783c7008e26cc0df85d5081a170c10c8ba5150235e43e585ea83bf0ae42df838303be26cc6988557251244a46b882b90c7637a41e58d731aa60d141659788870726cc15c81bf0ba615742cb8383008614541a286130c36245429c461b817a155c9448bc30366327a309cd4902ba380a1c1c2b903bf25c40ef89b32012076c15c8345109e09244d981bf0baa15742cd886523560e0a0efc9b3057218ec0ef45bf9366402405e85570709077e2df81df03e10e0e2e18218817b163c05e86130bae0e0c4d99009057217542e9859b109e06645d28952817b02f42f946138706011c4d985570aba525409945eb8bae15742cd834510a617e210cc5d70ba608622e1c24904ae0ae42cb85990ab2275c32e440d8b32166c15c8a17071e29f412483c704ae26dc2eb85d50b2e53fc206916b0ab2197479e93330f3d0e0e2ab855d0706170c2f54219815208622f5c557251244a41c185eb07222d4a2f5c557251244a42e785c716a5173e2ab928922524cd22e3cae1056d170e023838f02710e0e2e98557251244a428f82b71bd2170c4db8d6d070635fa2e1cde90aae4a2489485990b3635b45a98d7b1ad635fc31f9633079640246998d09078e355426483a714e916fe4df82b88b6b172467945238b2e166429145a59a7a363c6af45238cba53e222ac5d70baa156c2ae840b081a11541b642939ab234f41498d5e870b172454781b3140d077ea4a81df0086) (ReplayFast.packedGroup 6 0x59ea224c96515c9110e04d809912ca459a21fcaaf1b3a44942f944319a9a35ec6a28d832e3635521ffc3ff24ca0cfc95687bf0cea1f5464b43ffa4ca4ab44d3833f255a1efc3ea8675211206bca59402180d6087453c89712b9e00843a943fd828e239c0b643f58b6e4fdc40443d78262617409c41df8072025c0ef43c3a1921bc41fa43b3876642e485a86d720150ece7a390110da21ba480a439f8a924e7a151c60b0c061cd44c441f18c6e0b920f5c1eb00f20cfc0f8983f255a15341c8831b05462c14585933b16050a8e0f8956303d60cfc02a833f0faa06bc53741f180f2509c2e481eb067e07c41518cd10faa0152151c7db00a907c603b8b0916161a6c2e88411070507ae03c82a3067e01dc1c883b3073e07c40f58a89000e002419e8d5b18de60c45c280d4873f0ecc03c942705460cfc03b83c30e62167c9f48733073e60fc3b992ad0c16141c2a6937d27661b1c1e58ad907fa0e0a1e5c6d9112d0f0e03c926519010ece1cd839f00ee0a8c52e807913ba162c020884c873f01e4a1382a300361cc4399860b19890e6e03c88ce872301e424543638222177a172c6890d590a8e03c833f054618fc31d87a50c6a01dc5418b5f0c0217fc94392ad0d8e42dc03b83310b921c6c38a8cc719a24cec66542a3854618dc31780790ea50a8e03c82e505450d86176838285cb4dd42f9858f05c90a8e2ff83610c860a8c28985f485470a8c03b43618bfe01dc1b082a385465f8410982c9067e112467e4361a84e18042ff833f00ee240c36387312a3a2474bed8cfd05bd0b9603c92ad24ca0cfc03b86750706122c04e825b09223394651815f2b910b6e0bc85ca851f16cc13a8a41280e0d8c1b094052c8e50348b1891a84cf2b2c1eb8b0e845b4874b3c422b8dca1b4c3f3421b8c621dba086c0372f7502763008a5b014a029c03b8a5122ba177c227961880f301dc04e821b00f2026c56f40b79ace36546b286d11ad101e60108481013a08b41838079043601dc50680b72e7e099c7f4810d00ee01e450680b7004208aa086c02100ee01e410d8a0d016e120404e822d060e11044d0844f089a26dc2d287e9173e10e42ef80a5030a296c009810d051e307c5d9426783d20a843748e6c848b3fbc1508e72845b0084240809d016e086c78f8021045a01da115c75707861b44809421b8042027405b82c900f2026c5cc807682eb1c7c392861c80f301e405b802104560b240ba807704ce120412e8441087e19445c9821a82eb01e405b802104560b2404e8077159e4aec2404079804201e404e822b02ea02dc164809b2fe20912147c7e92aca574a122c077076626649f64079813a02dc010822b059201dc240850d048a58942a5928900f1091603b82c9138a0e32115c09d1e3e008403b80b7013a08ac116848084570084240809d060a08ac5b6422f8c022e1a116c5a514a108ae78f809c81831ef4203409d804202dc16282c100ee0a54432809d15c218fc1c889b7067e1fa456f80c10132574c7088e2f0d4e2daa105c20b0dda19c2105d07b0dd23f9a0f4c60d1fd506ae11697390aca24ca04ec09d00ee008405b82c505820306889851315c5027601080c1090202dc16282c1008601dc14a833f0fd2086456f89cb25124a1c04e8e2f0a3206ac1268635141a26445df866f0626182c3c18443066201dc01080b7058a0b0402189cb1bd61a6c4c68eac835701dc01080b705b602dc010807706623faa060c5c9004202dc16282c1008601dc14a87cd125a27b40608115067e2b7c5c9928928a602141478ae5135208ac3b3822d23b615946e892c68183008405b82c50582010c03b81e9134627b41e5839b09022e1c30186010bfe0cfc9438adf17262b6c4e592890d8e1a44be182e50ac2441c0ac816704560c4c06040b788620ffc105802100ee120405b868914d6514c3f48a5f17fe2aec1cf81aa816f1fa405b8021057e18ec03b8293086217241ff821914be09145a483f7045d10c603b84310d12159c3568a472d0d159e03b8021041610c42b385570f2e5b9c56c83fd090110c603b80b700420afc889851115c50ffe1ff80b700421b3403b8b71057e10c43c743ff8d9a02dc105802100ee205c15f91030d12159c3f492890e62237c409979128be0ffc2ee80a515ba29acaf785c91b961c74bbc43ff80ee0cfc1ff85de88630294218481780ee288450b983a8f1f02dc366820b004201dc15f91030ace177c08b879710260ffe34983ff09011b363f480b70042082c03b86cd025a297c1cc8f3d0f1e253c23f478f841602dc01086cd025a01dc52f83991e7a5c0401080770eae0cc47ea46cd80ee204c1058c27120a16dc28885f088ff11fc736428f938a0a3c4e592c887b70e7c00d438f939613ea05bc5150be2163c03b838f016e0f26021863b15390e3e010950480c30184b0d4369871e5be210cd2892251082e105811102ea086402181c50132008c5c980768417086403b817506d23264be785170c7617245a9820a84331fa410c807702ea0f244d183db071e00845ff881317363cf434282930a1604441fd981106e206141db8011102e4a2498991088d231134c0897a702950f260ba83db129a0e3c03b8369079113ce1b8801918a10f6e0ba807706d22884a0f8a1715060f260108f3d07910da64db870507221e6cba68a8307b505d6010807702ea))) (q (ReplayFast.packedGroup 6 0x41d2001cf670c46014c81e821f02da015c0e68819103e2094405880502260d1c1278f9b124245b47de906901420ab493b81951cde047c01780031e31047e05080571b0200ec21281050216408c1d3835307da1dfa001c11502b6061c08f829d020a000c1cb8225074622f2089c2f505de3e6c4908fbc8003014c7b3903d000208cc11d822100673fac84191791f3500060298f011c0e40f410f80571ece06f478c84530066000486281132f7a0744846862d20ea13a4a41803f262615ac2128197828605aa089cf011c0e014c4e18f9b1ece3c64019821f20fa1abc40c881f104a20148b69069060a5434ae6811303be03dc7374113832e3c640828113023e0fe40c38ac31cde04041568fea80033d9c0de8f1900663c0470386af27720b040b6800104b620644b881ca837b40f40298f011c0e015c7b3803b05a2420c1708819037a0b040b6825b010a25c42748a12837b3c04703803b00a6087c02b89c3084a3e6c082810b20460e9c1a88feb295a209c153884303790d460b682ef18910b8616890831e02381c029903d20fa3d9c412800113863e6c8b69069060a1b8c7f5816d18910006419882500a63ef4160816d22f2096c7cd897100010b4636d907c854f3d9c0e681d1005e2a1c737421f80ae3d9c1b983510702006c78c803b021610940ef8212839740f47b381cf2572072c83a90832a8a0e04274848083a70b5ca58882d0fee013c2a4807280a73b340e98feb00a60394703408f90360e342899075207a18b40e8838116de3c62029c1d31fd60db4047803903a63fac7668f67054e3e6c029821f05a2209c40d82e1071b073c19742e183a60e32153c08f03a61abc9fd81e883a7023c7668f67026e381c01c82a7055a3ef416e883711861fbc0e9907d05c23e6c9fd95a92106138c81e862320ea08ec01b8da883a704dc703808f054e0ab47de8ecd05ba1b6c841825b106e1fbc46180391ece100432895a909d241d48c8954503a510067668f9b05c333a4a5342a78d5e04dc703816d12e20a9c12d93b8854f04dc703808f1d9a3d9c0b6851312e241d410e824f207a00dc3168f9b294e52ec413837307020d444378f19054e157c4e041379d9a01ac0718e06811f3b34737844f0ac20b24047825b2c41023e7b390831e7639bc2b082130592023c12782eb02da0d1a047c49120ea12347b390830c4639bc017808f04260b240db86af1f36014ca5394bb104e0dcc40d8005257204140f58971207a55141c083511e32521c890803b080259dc20183f905c215941a284090fae01d409b87250fd515968418cfd211d12467b390830c4639bc01782c9207a08ec248856181b6381a286c4bd2a11124681e8f67007e138cad48f9b29760e04aa28481aa123c62227cecd20fa038473743898712420a1d7cdf11f350db6371907c86d327b415843558c622982140c23f2079090e120903c845308a41218f9b2c52420a0b6c07903d60dcc19f908f00ee0cc47f5816d255a499420e8e0707fe087419e82812106095c1288f671f3600ac14f8407156e422c76686df297641f4316832f8a2641d214fd2ad170a4b8c887428199fa1bbc203854d20f905b619f807706623fac8478e6f015e05b40778e0704aa24b468a416d842601dc73780af06623fac0b682ef048b0374766416d84260cfc84780770e6e3452031c1b30efa113c2408bcf053e05b4031824505020b24881868915b90a060d9844f09022f3c14f816d00c63cf40578e6f0d3659aa122c16d053e12040d9835505920a045af8d930e620914846428182da0a7c1aa82c90366113c2408bcf00c60a04360845b075616ec3be832f0c3a47bc37a8930865f077419792f686ab06cc2278481179e0a7c0b680630b761df479e81f105ca440cb67979106aa1004860968886ab0e646c94063875616ec3be82c5057e18ec031845b0d82204c5fe840b080a1f2c3c9831103020db42d0885280c70afc162806301ae23ec70e909b1d59018e5fe92b500c656320b6c44f0b7625c40b68355068a42cc3be845b05e20bbcba785a10b3a349c82487d686ab12040d9811d06aa05b40e18971089e0d1413f82f105de5d3c2ce874720920da46c987310d3642321b4c5bb025645ea1aac16d053e12040d9835503e20b94b43849086ab113c2dd89710efa0d1422d86f482db25c414f844f0b7612043be816d06d2084cb6783450c0a204c1d7845b2af254ec0c08183279a16841aa436996e204b42b0416d92e20a7c22785bb090206cc0b68213008e14341b48d931f82423414d8e7286d325c414f816d0426120422785bb008e14340df877d2cbe15841b48537188d1586c0589708a1b06fc3be95d30e6218fc78889b703b61bac1fe8c4682db120452f829f090206cc0b684919b2602bc739416d889e05b4288968882db25c422787812cbe0a7c1a285bb0efa116c3608579081610140a3820100ea0a0c0b696531932098a14fc44f0efa5a2428a8491053e3c7c56f82951c5d1246227877d17262b6c1a2845b138a1f5a14fc44f2d12145428492890b765a343be8b65090206cc1c68c71058200e4020915d22fe4d344ef90fb092219d496b86f51b260a7a248c2612cf6257a240c44f0efa16ec92487e30f3e17bc3e48637091614543f194490901122e22d96db100d12060d988fb01ae02bc70e444f979e213a226d107035a) (q (ReplayFast.packedGroup 6 0x57e3558213026e06f428981b90eea0b040c380d7016a057c047801b0272458c0a783d6837b444cb4496c8811f1aac3e4807711ee4a2410982c1068e02d4059808f168d06e63558213058204dc0c380d70f9201dc23680b32f4a02d44c4811322e25a24673953902bd061e355815b8f92014209bc6ab05821f2402886ab0212042cbc681070026084c16080772512047ca4d815b026e057e35587c900ee17e423588f704260b04203802d09a623ec76b415b8d56084c160811f0f9201dc944810902165e340ad846d109e041c091936d19f60c820adc11f00ee4a240838137867232ac9b6884e823f004c0a587c702960be49f24113932604ca081c2c100ee5a24081840709a641fa081c07706721552028d2890a9a13fcab4968d050a0bf4b77402da51201dc016884f2d160432016c1b325120c6c05a86ab036a01442dd802d2d1a2cdc59e893b0cc616b46218afb06722f641a48b1925fa49f2028d289063603a44789569050a0bec1d2402d83664a2418d80b501561aac2dd81452d125a342a08513005a4cec16685ad125e2bd419c98490ef62f6458f9219243a2c4c38788d0805b06cc495802d0822106421190cb12022bba016c077195206cc222831b0f5e291447687ff116a221419986f9159a0ce42038617017e14ac081805123d600b47b7410d909e4d942dd96890a824d7c1c5833a81d3280c502933b141502f620380150c1e590466a982709761d442dd92bd2eda168c20285f9113d023e3948067029233543c4406786360d1c03383c70e9e20541e08411011e06cc4ec89c9181e262a047c93b1256303c30b40678382081c40a40618b9a3df2029d0b3017900ce4519042800701e43f5400180063fac089805300063fac000908b00c214c4019406180c200e4029800310ca000484580671d9a015c0ef97b3293605ec2a8830d218e4c3a033c00301d23faa030c05300063fac000908b1cde0b1406f92db1d99014e0018a631fd500ce0748ecc800705b4001402185fa60c2001c0030042381a001c003021900860108ecd00060004845803325b6114412a82128067000c0198e6e80430184001c001211627bc7de80031f3606e418d802112e208740298ecd01d6038c16a8e0713ee00e412a8345210640f47b382fb0c8e188c8349111031a11d41d488271056218421d843d04da561c1f887a7038a24044a4889d0e86019c3e686f724a61ea2033c8f7211d014e010800121162dfc83e80fd150e381a010c0031f36000484580211c0e014c83e80eb1d9a0bf402b87c720fa03ac7668039252a5a249874053856e3d9c000908b13de3ef40298ecd0a2641d467485fa80a7015c17e85310f8d008615b8f6700063e6c000908b044603f4071907d1d9a0e3417e8531104221c42899075135e188425e94192105000e000908b1356381c0b6800300ce04dc32b8b611336084a001c001211626ac7808e068003000483e8021242d00060008e07004203ec7f5400180020084357815b0006015c010808f058a1abc92581e88007008404780011fd6000c7cd8fad0c0d000e7668fbd0cfa000c00086af0c92014c8a6408f8002023c1588e6f0042047a0adc25903d1047e07a8fea811f000401086af00a728340f440218042381c00080e301de3b34737809722390086000803d04aa014c7378245251226d2001c21d0042000c766800100a6018606e8e6e804340f4000802100863fac001821d0d5e3604120823f044e420c7038f9b06d22e54a6986512b4e530c18a85bd0292137c1df85a280433fac10e8001037e0b140108e07207a090411390831f363244506805b172a534c32882172986052458a891680430a047f54003843a00040018e07004201847f58229058901860018e0700c245e41d7406180062a9a010c2811fd637a401082b6800708740008057007a021400180531fd6090c84184ef0002087400180531fd6090c8418369000200f4aeb81bf03be050c02b80850b7a1abc6c086352f52137c27493ad0246168c4c193ef2b065d54384861c80a705b44b882b6800739bc001803381ee41f2001c21d000200f402b808509de420c00182431fd5000e10e80011b02000c17a862b107a5322001c001043a015c01e808509de0e22000cf6700a60004001821d0066381c02b80610592084c0b682ef068d018610e924b1e76420a019c23d046a088c019400380060b241608feb10ca00040298d8102b6047c7cd806103be044a030ccb30a5a018404793e4823f056c08f80030592014c0af8e07030e58b20afc00305923fac0008f6702be4ff20c3c00302b6014c4328feb0592061c83482c100023604bd9852d011d061e20880fb1c0e077c9f2962c82b7047c00182c9058200040298f6706020c147cd906902b6057e413881b0719056e7f58649059e40f208fc05300060b247f58a87022703ec703408f814206548ae877e8007000c703808f021b03bc737408f811e000c703800100a63d9c086838d055a20647de89211f3645e464980612106044c81e80771c0e153cb5b815f151606cc501411389920cba086c16d0689023e7b380031c0e00ac000805305960bd41778f9b042652c404b808f104d000e0b6805300ae0004001908304b6492c3678c488007014c81e821f02da00047b3800312e22e941a2824f20d20bbc7cd821322da209c289881b021a) (ReplayFast.packedGroup 6 0x62e427810d165e2ca41c58b26830f0afc28a82c0820707ac01689290539019e47b88cf112d0196508819c805b0cfc01682c1057e14545dd402d803600843e497770d3e243c1a24021805a1f8c010402d80ee1aac1098067005a040c05a806502c624041d0858b053a05e44f04163838a0f6a081c08f0d560b0403b8346811f00b4355921900ca019c03b808f109e1aac109806700ca00b405a80b307421aac90c801b030d023e03b8b5d0b1605e48638414805b019c355821301660b040e6833902c600b42dd8051268a0352016c6ab0582073419c80210f2a01940478067042602d40598077005a213c02893e5080e5d540c58396805b006c0b186ab0582073419c80210f9a019410980b5016601dc427802d00a24a24406971319261f940cd82630206175c31885ed2c79058e0dc86ab0582073419c80210f9a0194047821300ee213c05a86ab00ee014427d928902c627644c589bb139224d44e641b98d56084c05a80210f2a019c10381c50371081e1cb8795016a006c0dc418b8e0a062a0fec3e507d228020f4cbfb03662b220e6c06708a601dc355821305820d1c03280b51202019c229807700421aac1098795016a213c0dcc5bb130906862ff860b0f59008603b8b7b11ee00820c5c37122421c9c25b4187901a066a010c6ab0f4a084c48186ab00ce019483787a10baa1e9421b8b7b011e084c05a80b3058201dcbd692ad26824fbc9328c53030e06849878021212206e40c58956837301dc269818b8672329c706418780ee054440689630c1e06cc87784e121210196355806516f6084c3d28903255a019cbd6934100ee23dc160811f00ee1e147e1909103163c8c0008f9f115a22bc41988c305ba26540c38ed2831701dc3c28f711eee2f8436888ad1eea20cc12382dd1e7e3a64490818785f224f208fc2fb080d030e33c881c80cb023c03386ab04260b040c3818b00ca1dc4231839712865cb40bd9233023d01960c581870f9a023c03386ab04260b0403b8051251200b40dc811f0fca040c28985ed039a0e8c0a8845f068e134c061845307420edc1dd89130f2a1c9c03297550f224eb412d86451b22353c6ab8d9b1a6e18940fe41cd84260b0408f89428397336466d933b19c1062e04780670d5601dc42785bb0f9246cc2354187811e019c35582c10426061c35580770f9211b403b9289067202d442785bb26a1061e0338077236e17ac35582130582019c04787e300a2047c8db861322423202032d755002a1e44291901700c9023e047877700ce1aac109807708a60e5c1ae8913030e102c2eb817f109e4a6c2dd83fc830f019c04783970eee0fec5ed86ab0582084c03381a714e2023c3868727072e114c1ae8913030e06e40c58a710f9a1aac03b884f0f92296401684d31b05019625c85a300ca19720dcc2fb0181062e0478067072e0fec3bb86ab0426339c94486ab058229c43e6821300ee1f2401687e50205061e1fd8453028e56040b5816722b2234c03a805b114a608480b408f8eee019c3558213016a006c0478013188e043c60f8777011e060435582130aba48cc1608077023e213a047c1a700ee023c42786ab0426006c48980670b76051c0b54137a4823d8a047c77702fe111a033c067011e1aac10982c1026e006c05a90ab22c604e405986ab00ee1f2416d968924ca23dc02885130a120f5caab9171106225f4452950f005a01544c3408f80ce04dc35582130582023c48980b3016a20340c381130266069c1cc82a32d6222647878cb6830f1aac3e4807711ee244c08a85bb2d6e5a2409688310a6e4a24028806b03be150420897ff2592175c90c88e70e1e1ce401688f72cf602f45958acb16362cbc5948b270b52062a05ec9d10bc62572047c6ab0f92019c09b8213016a0b0403b8015038a185430c878102261ca40a296b7251201440428339011e02f20b1c6ab0f9200b20afc411080a427a033c1370d56084c05a815f034e044c03385132d11019e3559287042602d409b815f034e044c2dd8a710f9a1f241608077251206f42a0818728520e4cbc685d70372244c0e0964100ce438420b832280cf1aac10981371226183c25d861507261c8405a8113058201dc0b180850b460ce4033875083734a242dd8a710f9a01dc35587c90a6e00b40dc81cc830f1aac1098137037a14242a09287016a057c0d3811314e21f343bb8077058215d416d96e700361d740c380752aa6072c0a797550d5e073694485bb00ee1aac3e4831b005a113415486f9293e069445a92ef1651072e3558213026e06f42a09289016a057c0d381130b7629c43e687770f920b0403b98392f561f04016950f03730aa40d28986830f1aac10980b5026e057c0d381130eee15d400d880926d9057e09b86ab042602d40de851302be044caa5813282bf1aac1098137037a144c160815f06724a2433a80b5016616ec0c38163010a005402e81b907ae26241cc864305461dd461e8cb7077608420dcc1870d56084c05a82c102be0ce4944808500ba058c93285bb0cea04dc0de80b32f4a1f2403b91710f2a339c2cc890708d617e422687fa830f49942dd86ab042604dc0de850901665e940b79495028e177c48987950f01057e0dc87730eea1aac3e4807708da084c1608347026e02d405981bd0a26057c0e2917128ae244c108954b0c8644dcb64825b2659))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc15869f003e01442439103171629ac528801904fe05f2028c017003e01dc1c1921b116611042c78a50808f4ec4395812a803b05b4000401780ca014403b8047134624b40f58ae3002e18ec0f6881314be0fdc1a18079110201dc1c184410039005e032805100f201dc80d8047067e24b4575806500a201e403b901b058a0cfc0f58047125a06fc1a18d15002e51ea032c077008e0e0c5f5839080a301e49328079008e01dc5c3863f13da25cc49683ff255a02241c34047872207ac0ee80650706046c1cd824904ae011c021833f025201e40df807713962b7c04c80510be6254c08f85910b26165432e87550d8a01a208dc3830722019403b8079284e095c19f8047025229440f581db255a056c08f811b14be1d4a0b6d0890da2424208dc11b203608ac3ac908280cb07ac0ee83830492095c19f8079037e486cc1f80650a9a047c80b41638bbe1e645a4416199fa34020add4490a9a13fc2d9933e82b306fc5fe84070ef2546c3504069867e01dc5a4806911de1a2c5c2898d299a3b2c77786e51dd5054e3be87c482670a840004129867a0e42086cbff1e7a1a1434382930bbd040e34d8000818f08bc48e408387860eca034c0770d3605b2032c73500421c843cf40218e6a1a843d0401f803e004403c802d004201a4ab1982b255a0e6c56d841d0582547402896c919460ffc19e894302b22adcbbf806480d30cfc008401f80220cfc010801100f20afcab1983f0a9a0e0c08f834f079624e419e8911003e0ec435a86b3035e2a8200fc0d7153e06bc508401181d21a9401680210022007c03482bf112e3fd41a2808311ee1dc4245885920324302041c0110be901a600888cf01d1007e00885f500224ab407486a50042061c28a8345112e23dc4648c4f1f721f8433189c8802303a4352869f005a00843cd87e30022007c0c385150a2217b42a689710aa20d14aa580692d6e061c198852501060d3c06381b307ce0dfa063c987035e2a34549933b1515020e17b8bbf04c501a6bae8781074225a4afa401f81d21e6c0168083003e5d741cc81610be1007e041806901d200443cd801f0bb605ec28d80492d6e20bc099401f81d21e5c008802100d20afc1a280c72a4e3fd43f1879b005a48cc00f811f08be0d3c36d8fb928b2182c0c8401f8fc603a43cd802100d23fd401687970a16552c9198011057e0d1406389712a4e1a7c5fc90c7003e1494081815117461e42081c96303661fd42a383d91519031e0bf84590815020e074879b074200b2034c02101d21e6c0168adb037a0e82008c0e90f2e00840638011068a0afc0c38443068a0afc06b8b9914790046074879700221454287826b01d200443cb879b005a00842eb815a80231f8c07487970f361a9434f802d00420afc7fa89710022040c93480690302213c2dd965f0f020e64011835f0402051c03a84b3065501a601680e90f2e00847fa87e30022040c93482bf12e2031c3cd86a50d3e4304a7d840b2f1a549c17c835d06be12cc46987e500420afc4b8802d0a4a0e8409484b920920f9c54a401180420afc4b88153069e3fd406387e301d21e5c3cd87cd0d3e00b4557878107420e64137879100d2004400485030bbe027c18c83b902c24eb49558fb904c61b6c041818b021a087a0b0c5bb0b6644e2034c74f057e25c40b082f9077204a425c806904b64c52094c0230252213a0b0c319226e034a0a9c0c70fc603a43cb879b0d3e00b401084070d8e183c32b86530c96058c15f897105f6054c2ed85030816040c90081610f11054e0b18021057e2a0407481530a220b4a0a9c0e90f2e00b401081631fea177c06387e3080e0afc17d89710d3e1b1c32a864b0ca6195c3cd954b0a360a0c2f685a302a6040c37a884e82a725c4b18843f02a64b7413141638fc6031c074869f0d8e194c20387970042058c2cd85d712ca25c417d9201081617e46bc4163804200b407487970f36056e57283a0818f1f8c074869f00421534ab480c7068a1b2415f81b91726586a063c0e90f2e1e6c352869f005a0084361815b15b6310487f8a81018e2594224923302c61874386818482b7153427f8021057e2a0496240e98582056c074822500424a243e4821118da0b04109802d12e20d1442587e5042e30c43ca85ed1c5e25a45cc8ca3195e038c0ce8a810d7a261c3589290844b03a43e482110f9a213c2dd92890fca062c10fc1a5055103a607487c925120432074c02125121f240d9821105820c6c6368213005a0d1410b87951c5e2b945cc8167036a03a210bc7a3243243443b9909328b1084601095bb11ee5f6a0dcc4ff2e8d040e2fc846b17f1019e0a18022805b06e408187a103d600b40338020820707ac01081b9020600b43bb877311ee5f6c44b8799274a2b6c1b74207836a280a0dcc2070f36040c0dc96891901081e08182070f4643443b98420840f008416081eb12e2081c16f825b19ca31b410987cd020600b43ca84bf15ca0f8c3e18680840f00840dc8c310dce00020dcc7cd020607ac01685410bda15342a884bf0372062a0e6c00118565e2462e41b98372084c0108c6d03d6061c1a285ed020600b40e681450ef605ac2ee8ae4839b1f3425f83e319c906e601081eb030e25c401687cd020612fc2a8854d0bda15043cd87970a2a14448f38ff52182062c0bd8c81028a05ac09c807b2601) (q (ReplayFast.packedGroup 6 0x5dc1e987410366248c3ee80bb0b5a11940c98b1f0a8a12ac0da89ff218e5d9c9f285db01920cdc331927112a21a5c34d84951226147a0bbd1ad114e05dc5e7827482ef05dc0d99249129623d40bb8325017616b43ee81b324921abc331967d1172226c0da984d13f905de00b88d923da1abc98587cd249202ec0bb82cb02f228044aa85490cc61be445c91ad11361bfc5874179802e02ec46c930b0f9a05dc16591ed0d5e4924453845d035e59a42a4866318861be454688b90d7e226c8d693eb14e6266cbb4966682ef005c92488a702ee018c13a81af14a905de00b85ad2492229c5008af100de064c13a86630d360cc443c8b2882e71524afd4171882e00ca094c0330cea14fc83d40bf867200ca05dc129017e06cc59b81b5035a280c93f80bb166904a600b80bf02e204a40d98b1d16661db420c83370b520f3414e81b5140605dc0b9833a82ef1f640d980330eca61120b9c017028a06442dd80bf036604a458e892b0f4e11a4b5b88db256e2bcc0b9888882e3064405f81b302e215d41034171825202fc0d98b1d017e0cdc1e68178825302fc0d98177002e05c405f81b3053a06441ee873d0eee5a242a081b929ba46b40bf984923524b245888af301721acc7bf954f11d623b41348851110a5e3422a834b18522004b91812882e302fc0d98207017e06cc0de984915e646b4588817f259242cc49581910f4e16ecb44983107a605c435980332d4e03146ba9236837b005c0de417782ee280a0ded4dd037306b405f4191832202fc0d680ba832302fc0d98b3482ef06d405f4141896a05020adc7e316f502fe00b81dd002e2c9c0bb87cd00aa005c3e681b902ee34440c88ba902b62c9c0de8129017e1adc3f283292f4222d49bc87eb0e7a59ec0ed8cd903a647644768cef107e10bc96a82e703aa09a400f41db802e0ca435b80bf2f4222d437b8697059610d487a88ed110a20fc29482e709fa09a4008912903aa076c28f8345139656c20e9c01730121cf4687936b23b233ba0dec0170f9a05dc688819117521fac39e81bd0eee05fc5ed41bd802e05dc688815b05962c9c67792d50d560a120dcc01702ee595400b8b272c86005c0bb8b2724ca15d42d84177802e2c9c0bb8d0f0fc6074a0bbc01703222ea45939643002e1f6c59385e502b60b2c931924919b233bc21381772a0634348db812d309e32e20bed64f250d056e00b8b2702b60694a6e415b802e056c68881bd0372320c4e481e902fa16ecc2489690aea216c677822d2cf6343466c876d0b52519a0f4c01702b606f4630415b83721f8c0ad41bd802e1f3447b815b802e06e464189c92eee56ec31b88c929ba49fc0ad41b9802e343c3ed80171906005c0f48cd90372005c0de81911752343c59389c9197231842328117168a1c5cb4a8cef26ce2404686867f151507a600b819117522c9c4e4885b2c85077659381d3a4ca590a0dec017164e02bc687819117521a6c0008813037232e4494940b0e2e064c73987e50a2a42020dcc17d002e06445d48d0f164e27242dd984912d2216ca718cef2cf659e49164191802e5f120bec017151606bc593417b802e16cc3f596131a09056e00b8a8b03462c9a0a9c45b0fc61f24bbb863702a502ee00b87dd036602eca6e8b330b521c540da8a030b7605140ad9249163a5a8c46e889b0ebe2c4493197e92ad64c9c0b6d3110bae25b20adc785027f000c93240bb836a005c3c281b3140653740a292652b36000c05d924916222c742e2922702f104a600b8ca880d3199c2a49718806700cc0d79289002e00cc0d98a2f0b7617c400b8033036628bc00b8033036630142a485bb00d215341c58c0680d34a2400b80330366302c00b8033036601a419181a5035e2d3c4b58a2e80d3005c1a38017006606ccb3d867500d230243ed8c05002e2f742a4972b18863ff42a68c0680d3005c0d987e316f619a41a08fe88067005c0ad8acb0fc204a40348ad50fc649fc0194069802e04a4034874115964874a748471027e05ec564984902d905ee00b8acb025201a420f921d0fc221a4ab0413f802e04fc5654129802e2b2c0bd8ad5027e005c0948aa9159646b4b4481e90a8210640be8471064e224c2a88acc82fb005c191885a82f7005c565815b253a05b60d684c282b7005c565816d02b606b451a8aa882db05b400b8acb066e4a241a4416d802e0e120adc01700d22b4c56583d302b61fac56a841f27e2509c568415b802e01a456583d302522aa40ad81e9082640d42328471064e0d1c7ea415b802e04a45548acb249204fe0da89f48253005c0d68aca823f00e401e82c88237005c9db409d859224741604089802e213a03cc25f00ef0c0c1604069802e2b1c0d98bf280cb051c8a040519f6e074c7ca401780f2014400b807700ca558c3d0951d0eea01a409f87ab063e21ac165833d05de5f0465a8a49250501a60328017003d0196028801700ca01dcbed833f0be616ec562406580ca0e0c03b935b14a101961b0839080a3005c03b839b03d64994028806500d21a240f882e505120e84b43945280d301dc5cd833f255a005c03486832ca60f2a034cb9b15ae1b241e54065802e0e6c028806500ee2e6c19f92ad067a478c03488971f720f2c37786830d8e1534a934069a55a2e6c8f181f10ea5019603b848722060afc04e82e480a349940f5839b002e) (ReplayFast.packedGroup 6 0xadc20b82f505ee10643688e09083b038c76744199c0a038c76542318dd237941188f7c846f106411b8033066a3ab407585151fcd08de4b98419006608dc944957a846f08dca708a6688373f9c07e8de488330c9415d4101820203ec70144158dae1b447f444138a261022207c4f5099602ea0a5c14b12cd1026889821883cf0c9415b8e6c83171aac207832125120c6c00f82f105da120c0f384090642007c1788483251202ec2a48413034a062a209c5bb0111103eab4968d067a5aaa204c0bb070e4cec1df854d18765a241a3c34713e5100ea2c87730f450de61bc8fde8803132405d43ff857e440c5c743fb8006509a1fbc2b90a410fc625780ba87d3197c33184a501750f8e3be8bcf16890f6e33180ba87b316e405d43cba55a02ea184c30905fa0afa1e1c6ab00050efe18181b315710ef63e497770c6e1f8c5ea87d124b5088682882211f410eee59e81b30629072e15381af05c1005e00b81ca8317005c0c541fd802e07f2074c01701d1057e00b815e8773005c40843b7802e0f8a1d9c0170d01099e00b82668313005c0c443b1802e1f921d7c01712490e9e00b88f6874b005c2e543a3802e256a1cdc01725490a7600b829c8727005c4514391802e527a1c6c01709c10e2600b83bc870f005cb684385802e2e921c1c017130d0dfe00b8bae86db005c6964369802e4dfa1b0c0170bf10d7e00b935886bb005c269435b802e49d21a9c01711f50d4600b841a8697005c4b14349802e19821a3c0170b550d1600b85e68683005c3ce433f802e427a19ec01715010cee00b8d928667005cac5432f802e27da195c01713150c9e00b8946864b005c4b84323802e0d1a190c01706890c7e00b8ce0863b005c5944319802e344a18ac0171a2d0c3e00b8c84861b005c5464303802e2eaa173c01719b50b8e00b8a7285c3005c54942dd802e2c6a16dc01719a50b5600b8a7e85a7005c4dd42d1802e2c3a167c01714010aa600b8b2c854f005c59742a1802e2992148c01718ed0a2600b8c86850f005c6354285802e2952141c01715e10a0600b8ab484db005c5c8426b802e2eb2126c0171739091e00b8b72848b005c5d84243802e2e0a120c017143108f600b846e8477005c233422f802e322a116c01719ed08ae6f28dcd05223772114cdc904c200ca0d5c7950355089e2ab8218844b005c58f81b319e1087e2ec87a0842f1d340a89298842301fc05d4207a51202ea0f5c551017505ee0de817a83d312bc86b92ad0b721afc35c87b90f6a077404b809f255248ccb2e855b0e89077647c87d30ab6127c30e41d3802e5a4c0ded28900d106c6bbb87c90fc618dc0d841b9802e24a20bdc01710bd05b64ac803280c7005c03141298b5a4ce488287ce823b005c33a83471ff901a600b80bb002204a40348b2d0fb60474578816d18862ca20b6c017025201a40b68a01180202ea0bbc7bd0f6e14ea0b6c01700d204a408e8af100222cb405d85bb2b4a4f6208ec017025201a449384651062005c09480691402064c5948011165a1f6c05d8b4110f62334b328b0f0a6a005c094806900222cb43ed80bb1402064c5948b4110f62334b328b0f02a2150c230855480d305dc094801100d2005c3e681af2d1d01a600b8129002205dc0bd8a9102da337c2dd811d017606e400b85ad090a12ac6218c89063a00cc99c910500d105ee0bb801702ae0044094927482ef05dc0948011017605ec0de81d303b7005c4e885a70aa617943b598170e2a31f45e481151a5a235c47088dd0cc6223c44d8c690ac65da42c2849514e6341c98c88730a6a0d6c27e85190a3656f4b278973049a421a0e9c017002204a40de81af118106f6c2f817b13a2540c0bb417b82ee1dac09480bb0b6605ec0b6968d002e49943e681452b3616b433181910e8226b4a3f4191802e17946348a8529c60b6a0bdd427025200440bb8191035e005c3e680bb11fe16b43318549037a2a342e0927314aa21dc8e1922f02f629920dec54d13a6380a0c8c0170252509c3e685b3017601bc3318191195a1704a234191802e04a405d806f0b5a23fca1387cd0b6605dc2f28011167e05ec53984ed26b24f9a094c7e1036602ec0c881290b7605b448f953f2d1a2c4c2e0896b15d904a60c881b3036a27f405d86630a920cdc29a8fe720f63484094416d88c605440b641b9ad1a2cea0c8c74107a602ec0c8940f10cd06460bb83d3082611f40c88017036625520c8c31b08ca11e20bcc87f10f622ec5e94011802e05e43f192652eee1f2431b8c4f0ee205dc1f681b91192056c34f828700220d143758191226a008432b82e312e6107413241b9802e0c3a0c8c0170e4200449d182e282f31f8c6279265253a1f8405d80ff15cd05de0bb8c5b032105de0c88179036605dc9248b68832305e40d98177164606cc3f19265032105e600b840f02ee05e422e91a9037a005c0dc8a90837b06bc00b8b2d0373054c3a54179802e33d458d87e324ca4e420bbc01702ee05e458d9391002e16ec2f287850fb615ec00b80bb0cc615240a285bb137616b46218c7708ca499468290c72ece175c2ee896d2b361f2c2f48cf30e721d6c4ae88cd022a21ecb63853282f305dc0d9817902a2118c0da89ff02db16ec93290c702da5d9a0c8c1b513fd05e60bb81b301762c340bc8aef036a27fc2dd87dd0366310cb468b1e82f3))) (q (ReplayFast.packedGroup 6 0x874000872d005238046ee8dd91c0a123431281bb0cf6024c3239499104e20d4437889d04e61bf41f68489116207d401a40298082009400281011bd2103c192824916fe0c8416580e30e59009e0d98b0c804b0104013802505ee0c82012c0250082001401389ef0052328c19e819c805318bc0fb4025800a0404012840e804f00140808029081e0094020802705d60c8200ec161003900a60028027013604040208325043a09440148e011b9a38246f98dd9006e18b419082ef1b6e52ec1c08b6f1b8900a60208027000a040419082ef083a0c84177802901c63a42014c325043a094419082cb05de026c0718b6f00563b1c74d8ebd1d1a18b4a58838129ed009e00281010082009c04b80291c1241dc028862d00560c94190821d04a20b2c28a903f1f3a41fc02784c700e61262028c101012e02440024029812e009c0028101005202440808e01006e18b4699800500820c9410e8251003e37cc6ec8ad70d0a2b946e28381297607446db8819070a20948b68dfe8053009c0808041015a103c079802b064a0c8410e8251059600a4028838120e23e5c316804f294245a441c4051805600a41c0815d00a200ac31684c727c103ce056800501e603f476484931e2903ce05c826081d32bd40d9830e815b025c28a8004812f009c00280410002328c35e8299015a3f0c30d819d05960c9410e802b00020a64313809705ea30ac02794a1104e206c67281d107022dbc77b40ad8da60002013cdcd1ed2009c0ce8f430cfa04047b080270002189405680411b9a0c941288c2b0c9212340dd821d009e0c8416594a1104e227437e8ce5070a31ec23a83b506e61c4c7b5863101d21cba056c02700021b4416f40279b9a009c00240918a2a103a013c0fd0a2a3d8a002c091027a07ec002802701b63a42014d039206e40fc4f58f86804f02b41188029000a07ec0488101027a009c0208325064207e407980db05d60bb4178862d009a3a6c6a28ebd1d8a3b3c131916d0c5e209c283881b0b1a0744768837502c607cc75d40ad805204f4020821d157a0d0a014c1fb0122001409e80db153d00160fd82310122040409e8027008245ac15e82cb05ea0c2417c834f17f20c9410e8005052e07347db94b10c5a209c40d886f0a4a16340e889c111960dcc1c083750abe11cca2e848f2f565c341bd4005843a02bc0568f33004e3d847a18f39091a19f402786492f1252c48bb8827105620b4401883510de001442b87f70a4a09cc08283a907da0fbc7a98029097a01bc090889d09361bf41b7837307d611dc388889711be1e6c7b541218c52125c7b5912122e20dcc09084728053126401486291de645c47b542bd864201020fdc041057a38740fd82f5064107ee020810103f60e3c19041fb812204f47168e350446013c1188041057a38748b58e3f020239a43168d3d004e18bc19e8e710c9219f416b81fb104e206c41a81d106e60c8417c8e590b1a0e041ba8e731c4e395c8b897ab07da4494b3b8273011a27aca2d837b16923ca40bf854d16b10dee3cd83a7112d07de00f8bcc80e721b44388863104a20843fc81f703a20f3c0394231827a08c4109413d80820dec09e8101064a0c8412b838f859646721bdc0ef012107e619080db05de3b1a09ec04104920c92048cda50462377404891bb1a3604047008041064a087412b82491c0a37646f9864706420b2c15e8db7067a0e147048dff0cfa0ea40fc8827106a21bc13983ed027a122215ec0b918dd04f664c88b1006b371401a8e0a820304f40208101057a084c0df8a8300960c84637821912c20e144808088857b04f4118c04106420bbc63740e781ce03cc70e404d9c060134764413d80820c84289823105de04f4130c0fd01c63b22118c4130a26040465180fd18610676071819c845324440d9835c839b3de414b8e348203144428b8d5a809b039c06d8e6a80870a740d182428083040402185150081010e5368041009a010c4e5404d98aa03ec1608041039a26947f68001009a1b442a5404d8462040402081cd0ca2315463882c10a12292c756804d01362dbc77c80011e92189c01585131fca0eb41c096fb1232208425e88711382433423d41cd94ce0974019418d8e6a1e8a030c40d1fe1010620d83311bc90096114802505960c82012c22915b6142428a80010a2601844f790fd004a010413084171c0a35fc7cc90851eca3c5c22594b10c4e209c40d81d106e60dec81092e12241018616f81cd1945016603081bf056e010c19082cb0a2a000434d85131396016417d8261083101664e5872d127e0e3c0c6808906fe16ec9a3927f00b20d82130c6d11c123e74bc4907680c3107c13082b1057a000420a84231fd23df47d586470cf64534756897f00c2144c2e14423883e098415e80010dd203ec702441f94da0cc428a8513000210542e1897f139e018220ac4151fda1ba4842426184c202aa20dc0fb01de392a185c8fd1bca380c07c8da4847f29444f842399bce393406d8eae846f0b246d982be846b0c045b6423384661bb436a8fec84673f9c36b907e846308c41198de504723d22119c23f04663732118cdf31eb208d47ea414b828a052a09ece0301d636da080c101083502aec2a8237000200cc1188039066a02ac94480bb2b4e199c7f481e7027908c619a841f14da3fa4368823106163fb220fc3250646) (q (ReplayFast.packedGroup 6 0x3c1ac411d801e2392080c00f111903c62a1838a81bf003c42040c5978e053200ec1c1003901a684487bd235d004600880892d16004406f818a8023031406f9289017601a41dd80110afa0892008d1ad0021031607880110202047409b87292dc204bc09381510f0203140cc4137802204742ab85b3026e16cc0019448826f085c034411d8022040499380f100220b2c1d383292512153405d85490cc6047409b8003053e05ca09bc00f23b21aac0ea92f91a46007c30080b305190406b45929500d202ec0bf82cb0366072c60781af075d03c600880f1020205440d981b90e9a4a74034915513a20cec09a873106da3c72080c1b301be03c407dc1af061903c600882cb24c606e206fc0df251202ec1d38c4281bf018c04987db01e1018e007815a802303ec0448163002203ec16585bb00c602ec080823d034a484c06f4101834a0b2c0d98101026e054a080c1b3064e0ef406fc1b3064e0b2c2a880df03660d1416583bf01ae0d4c35a85471dc5018e2dd8329002204040b189d12d2a1d0407d82cb0366198cbf58c43006605dc0c1833f086604dcb6d806304860efc1de81d5068a067405e8495022a05f20bbc101188603ec165823d034a0efc27f94490a9a05da0c1cc0f1886152433184bd13a206cc0d28327070e0efc1de80e50a9a425c96b909482c7058c07d808882c74a2405d810101f600440d983290a92058c0c1800f02b6198c09b88d50721060e24a80bb0126060cb31870f033b152419487410cc6310ca3c8ca5117212a4b3e86af256a062e0d283be830706cc2b7812d074a05641e8904082c74a2405d810101f600440d9954b05b20e940b180bb26ae198c1e8903a82c7152419481b3001e056c3558663026e4a1c46a85c1062905660d994e30e2e0e920a9d29506ba101c06b83531dad04de21a8433070d04061d387db0126003c3e68b7a81f703ec3e683a7255a01a207dc011251202ec07d8435181d03ee05d8069035e06cc17096890cc617042a683ba81eb0fec4e840e58e1e1c54bbb809280234a241a480bb01ea06cc008831f06521524072866311aa104421791a905b503960d980e481eb03d41a4854d02f503d604987db03660b9c078cc43040d03960d782e281bf037c9a48009003207a206fc4af0a9e16e4a2490d726921ee4acb923f0d721afc0ee40a78472029c07280f11c3d029e6d380df1b7102760078735013900a60148dec813b19dc3d1409b8416000204cc6ed0daa3f7203ed5cb0ffa1b5c374905880c30b142128b6c807303ec07a8dac805303ec07a8dae802f04dc78a400f80fa003c00b82c9000a28340828663040d005e04d8017000a01f4007811f05820a545068e3b035638ba00bc07d001e1e84add8777002e2ba40804017801e001403e87a10eea1ddc04e8a0d020a5cfc3ac8060801f058c0078689051602840048a151342054c01c800500fa00a43cb87e315b216642cb855b22061564ba9863b03da092c9449401060e546423c84f30662354400b4029800a003c0b18689051617cc2dc85bb228d003e0a9807d007200143bb8099001e00a414992688053060c31d803d03da092c1d586890142029c13f85df0b3225dc94491470b2e43fcbff81590662018c06c8d42801f001404c897b007a1ddc03e8039075618ec0f68029001e058e0b1815300fa00e40b0847e801f2d0c007808882c74a24198815300fa02ec1ed85491ff9026601c807d0132054c01c807d28be05862a883da82a701f401c83ab000a283488182bf07fe1a240b0850702c609fc8ae9557000a13bc03e854d02a6525c930831704a619d20b1c161000a13bc01c807d141a0afc8818bc715b2451c3cb985f2e2d058601c807d000a283404cc133288100e600289b1000a00e403e8121003e1a9428a85170a1e28340b08e3b0792026471781630ee20e9c1988fe082c328342cb928925fe14e405d8161065a0ec46be41618bae17546b08d63098a31120aec663211104061d38c6280fb01f40ae40e38d6a0efa03ec0e303860c8417681b1074e01f434b826902660c6c2a880bb0cc61bec45b883b0316071c15240e38642058403e809b05de04cc0c589b31c06102408080e30176036c5b3416d8b364b920b0c32504b6001203fc33303664f2203ec13d01360c8417782ed03860c94002832f2fc20f6c03e807f09f6022204dc09b173200120aec01f027b0c9412a80048267078c2a480ba824306fc0e1801e820b3fa40998e6c82030c9412a825709e903ce12a832481c739f46d58e8309ea1002056d28b24e5024e04981b30736024c0d981d306b5025e04981b3037a0e6a049c2a916d20aa40d681d306fd02462a780ba80e741b47af837d203d016613c804080a70ce4432811f04b213bc98782c905820b0c0ef92ff04ea0c1448094970a5e014cbd2810b0246339c86e8165022e1c1ca1240538286307a028c5bd0175010e02182a0809f0694121404185820afc34286a3030e110cbb78b9901fa08aa015c2c1005609e201bcab1036609b201ac25f02d900ae164802b18aa26c4160402b80d60012014c07b00a5009620a8000803b0bfc35d4005805600a40208025000a04046f4840f064a092410e8059003900ae0028041020200946f48090805304040208005004a37a420785150082001408080251bd2103c19082fb05962dfc4f783250492) (ReplayFast.packedGroup 6 0x1b40d2826b0b4e0c9c0088247043a01c405e8093012e0914551830303da153469192511c0602d404240bd866a199c0388549036601b40d2826b0bc62f4438a87db117223748df86fb2406125434b8027250e02f40948302811f16ec091927f2d4e14dc09081d5004609dc04740cb84660002064c027017b01b400881b3048e28fc01b40978fc62162048c45b04d1020612381a3050901b6048806d002206cc1038081001e018c09081ed035e0a140b1822b004e0da43b6899f07e60e4c186833903aa571c0a0811d0805020604881b302f6153407d808100da02441038549074e024c0d9800301ea0ccc33194270be61c5464d8595017a231408c934b02c50206048820702f6020404981b319fe11941f187cd0bda009c33181db2c265ac468281c50c1e070ca32880e812302440e985bb2d1a03a4b4481eb002206cc03180f1045d024693296890122025c0df81c3030d025e04885bb12d200ccb4481eb0cce0cd40f18fe8812316ec3bd85db012225a41928097054202d428f81ed03a5025e3bd80910bb6341448082ed03a60f0c2ba801f056e2d32048c12103a5020600881b301f101b607b815101fa025c06480930102001451d80330cca0cd404880031fe2361c706908900da01c40b183d904c64eb44e88945186902460198665000a05443a681930122033c0f180cb07b2037a067ce0500da05dc2a3853520f5032e0c18597036613ac4a281c72a96274438a81af019e4202048c033066a19947f48d5f1bca078c03683d902ee168c2a381ab1fcd020607e80c901ee05440408091000611843a68033289a199419a83d91fd2357c0a94091812e02441518ff08123025c07e845f01ee054497a81ff174643743a495eb031e3fc419881d5144e016430e83550c6618bc5ae954b2d920b22040c0c90126025c07e808125ea250419c859300061a6c0578001058e39d2040c0c9012e03f407b81b30066513433283d90196000c04880df039201740e581b1010241ec01d8547019e559478b81190631037e3a6845f02a2168c61e96e302d9032e1ec9089033217ba064c0fd01922d8c06595312125032e22f815101bd032607e8b6308be054406f80fd0456009c007845f01ee054409b8339132e066c0cf97af0f2a176c06482fd05ea0bbc34a80cb131e212404040cb8e4e00cc33295930366032c8c8881514c225d40df838d1baa3d5a09bc0fd001e21945e28bd8819f151c2a4830d019e056a04bc0fd08be0e9c3ed9173012d03f60d9801101ee03e60d7828481ef054400881b30b763f248d692b726da497c013982305120534117890b0eda10441d385f106ca556c2a0809311da04dc45d803324de1abcab48228815315742e985d70152008a075c4f7004d039e31d8b8881c3038407c80e701d603dc0dd80fd052a370207cc0eb0a8e15042a4829703c203e475c41e1866e0ca418740f98dc63ab207bc0e101ee1b8c36a86db1d6a039c77240f781c23b9c37986e71d723bac073c3210575038607585410a920a5c2a380e901ce038407b8e2501f23ae4191832104aa087412d8e971dce1b9c3118eeb13b60abc0f040f781ce038437186d50db603dc7728eb70377096c19140f78db61b8c2a08549052e151c07480e701c206ec19180f71c3506ee10e82711d6a067412c81bb1d620afc747825f135d09c610e8321049e0954157825b03c23a547118e9f05ae09c214ac6d51b7d03a600880e881c336940708db68177060c05d4291808a1f5a112c63b04be0aca0cbd56903d65194327864d11d22d620bfc2c10a2e0afa0bec29d00220ba2091c123032d02461f88091291d056e27f829482a706c42d1413f80b20754b12401d8dd60072013c027036a06bc16e402782fe0894049813f02b60a4414d82a505ba06b43ee817d02a6498c01383d3298e4e520a9c17f027e056c15282dd035a05f40a9896a854b05fc11281a505490a460bf813f02b6054c15482dd00220694148817d057b19fc68242a982fe08940d682a583a605f202dc05b01090a8e19a8032827f05fc11287a7027d08960bf85bb0be207ac0bf85bb2426056c2f880f10a9a0892150c03f009214ca14fc4ab0a8616b42c1429b964206cc2da40a984ee02a2148caef03660a4214cc63d03d10a5e1f8853c852b0fc429c410d801e0432149c1210ed10a2e14d912c84ff0dcc640423585d608d20c6c1ed031906860d088e2811f003c04740218242008213cc7030f1509ce30a860884d35b6c2bc42638bc21e32063c0c70561098600782a283e3003c0f8421b8e06086a12fc00f05c90946007839c849b003c6264249801e2ff211ec00f14f508e60f6851c8463003c56b422d801e1ab20d3c00f034d08ae0078a58842f003c538420b801e10da0fdc1ed0f4107e6007898883ef003c5cd41f5801e2dea0f9c00f102507b600786aa810b12f404241e9897a129a0f1c4bd0ce902ee27c80ba83bf13c405d41dd893a02ea0e8c4a10175073627280ba8397137405d41c989b202ea0e3c4d7017506f633580ba837719b405d41b189be02ea0d5c4db0175067627480ba833313bc05d418b89ce02ea0c1c4b1017505fe16a81b313fd009e01382da82fb58fc1264177861a06cc502417385ce06cc589416385c206cc505415b845a06cc592415385a606cc491414d83920caa09bc00f111104be30888a8824f)))) (q (q (ReplayFast.packedGroup 6 0x7ac01681ed0036167c9f493b10e6a018c2a694650d8e0a7433180470b8e0194673404780c607b400782c50672011a032c8ab06ed00862d981eb003e07b400780212eee479c289913f058a0ce412b854d080e198c023c2292109008600881ed015e155c0f5801f005a003c00d863f0e3e56fc036829d00fa02cc28985c70ae604ac03a81470042011c04093ad28c9011e3ca801b025607b4057801f2b7e1c7c2ab8209040a05d402380648103004400f806d001e006c01681eb03da02bcadf829d00fa02cc2e385130ae604ac03a8264808f1d443dc812e8043051c0f6801b03f6008410a91a3008e020c329917480fb007c0f6800f058a0ce412a825700fa082c10b81f51ba652741d3850d205101f6008866303da02bc3ca816f028e05140a48c4702be08ec1d9904680db004400f81ed015e56fc0f5829d076e01b42b98513058a095c03cc663207501b600881ed015e5dc40988107053a0edc850929703d6007cadf806d0ade155c3318079262e0b1448d902b04ae035475f8df901b6398203cc1eb005a006cbc6801f0c7e198c031827319ce0e9c13c8215211101b694b90ce80d3041c09c404f83da007c5c0800f03de5e4c89f85ff27e61b1c027405583ea07b410f820b001e1ccc9d8863128664fcc87782ad0105010e0f685ce805b00440f6801b00c607ac2a6802d04c2069c0fc88830f4a0dbcb3185ed0cc6002c14e8055047a07a410c863300850156008829d06de043c3ba836b2b3a220c00780550bfe1b1c49b8421076e0adc31a807c80ab004414e800f0036027410a874f0b461954021804f856e0092021d0c3210d00b603183a703d6018c0f6801b0086155c2d98725005a04ec89095650222043c28282732dce09e410a815c805b004402185b30aae1c3c2a68063001e1ddc934804f2aca042cbd591ad00aa00b413a83f9080e08a406c838901ae3b5a02ac01b283a56fc4be8112809f07ac00786630a9a018c2a081ed092a144c282916f25c222e401682c5227e0c6c19c82290df1010e38280430c7a1cca021d10d001e00b402185010eea09f41ea4043802200b4382854d03d6018c0f6800f27620d54363804305924c5c331804f04ea0fe411491c907124262027c3550e0a2284890828d0026002c19c82eb010a05c2021c1ed001e142415680b701064b843ca836322410046074806913a201b4008802700c602f4049981706da16a41e281b303a6013a008c06d0022033c049401180da1e1405e805500da01a400881350f0a010c03c80fb0e6227449ae817c8023010c03c80110366020492480fc81031e1405e806d00a9010e0748043002206cc924809700c6024c03489d100da1cc40219249022e01e422d8275174e102c0c0957112f202049ae96dd285204e4069803b18dd020603681b32492013a021c06900f201b400881b3026a03a408b80630e622744049935d05d22d14021406981be01e40368011036603c4034820701ea598cab2964711c618f43829465185a045407d808081eb081c331806901e2037c05e85b30abe01e403681b301ee5b3cb4396a5094618fc943870f01ea0e9492490731eca06945218095060503d607b84a30b665b3c94396a50bfe081c331806901ea03c406f855700f201b494b889502320a3c216967701f1046622e87bb08ae05542d140f7840e198c034806d01e2045c2d980f7022a04643f6845701f1046607b811500d203c406f85b300da006caed88e30e5e44c43758c2d2d1a01b494b820700d203c406f85b30aae01e444a85a302aa115cb3b828f18b10456103866300d203c406f809300f201b400881b302b24924843913101fb069412380fb88b6290207bc2070aae01b4078811700d249a406f85b30036078ca3293ad11c6041c4be940280d3081c06f8093004e1dac2f280bd0b66157c33185ad00d2187cb6796872d4a128c31f80010e1e41cc7b2869918d212340db89c10e7e1cec2fe406980da037c0788117012616cc2ab801b00d2519432793ad0c9a182c4719647020e500c0ac816507ea39cc0778e0a80d316b433180df0126009c3b5806d01e202f400d81b301ee01a407c81910e820af40d2826c81f30d7c81d406981be03c407b806d022e596433180bd012606cc2a4907b0a6a06bc0d2824304821c5c0349131210d03de2d686630126009c3b5806d017a00440d9817d0e2e2a14843874122620a1c98c809681eb01b4078811701be02f42d983cb0cc64224b5280f3a36a5192078c0df0abe03d2074c06d0371037e03680cf80c606e2057d41d27ee084a03cc00f00da02f4049869b000207cca05800500d6081c2a486632e3e22e44178bd113a101b603c800f01261a6c0008331000a02bc03681b3035e06940c482410a2a392c192832f01e6093c1f48e6c80f301e410340c9855a0adc00f40bd8fb6024a04bc1a5048d01e60d28078811f554c867407980f216cc2ab81af00da00440d9824704820c9c2ba82d90e4604b46108093092a1ecc38785ad011e00cc2a487db13c651e443d88dd119a480c99c80c8811f075419c8059072e1874b9293ad0292050c5ab837080f301b40d981a5012e00cc008824706720754135808f012602f408a8ddf2c9e01e401240bd8fb601b40d983270022091c4459817070e2154013408f80da06bc0d981a50482025c0198011011e091a04bc5490366) (q (ReplayFast.packedGroup 6 0xbc19c82ef0066199c0f1842a805f027404995a500f9004e2a08037092a144428985050a9a2ef4109802f00660c8c333807105de0bb413b827501f6009c43a91cd18de00fca2680852ece004c0c2803f010a0174a2681470b7600cc33385f3035a0efc4b78387110e078c6bf402f806e14442898213177a153404987df0672012c01781b5022900be1b98339038616ec29b96a7024610940118c6f0296023412d824f019e3b2c74d8e1d1d224e2401793bf015d012e03c804b01de396203cc3dd01a1012e6f9825b00f100de24a81bf0c82012c074913f002e00dc0688093005a10242a0810303d21444289854d02161f7c19b808f02220954089806f022b05dc6218098822703d46f941119c96106c06e8de51d5a015c867408f86722bdc7f8841b01f2023c6f2410b812a02742d7806f0956133c43a887f178206a403e806906720b1408590cf0026554c5eb9402821713045b6410383d6102201bc0e9002e1904025804f227e089c10381e92d12153428885130a0a00dc51285f30006045c2ef8537037e04ac3b0891518de095416240378cc6190402581e9002e0344027913f044e06fc8ca935317ae3c4447185df28ca4d1444a875d2202009c0a2814920420d3404b81ad006d03a610381d503c603a207ec0330cce03f2074c0e903aa00cc333944d01fb01c470240fb89a215fc26a40e981d2190402581d5040e07a40428147244d03a60ea80330c82012c02780fb251a081c0388df307ca03a207dc12d043103e6375800281e71dc43f180f28023004408d40f780220a2a07ac011076d03c600883b281d3004413340df8022211a06cc01107450346008829c819f004406c40c980220e0a063c01106a102de008834a8163004487c40af802202c2051c01115d90276008831c8137004459c4099802227e204bc01105a1025600882ce81070044153408180222ab203ec011050501a6008828080cb0bbc17e8339069e3ee436d952680bf0764191405580be0342016c3d90b6607a2010c1030125005e0108017005a07b404d404384c25ddc971809c805b005c016802103da014411c92a90a024c9402193b10d964ee2021c24d03ba198c2a4907a802f0044016829d004207b400d804300aa014412b824d04724d0c00f86330ba614042819325051a005c0de81dd03a2298446986130e0201a479840178a92143400b40618c96032a02ac02d008e008410385491fcd011e008833706520a0a021c011005a0a7401081ed001e00cc1918b1707c2011c05994f3008615da023c02103da093489f82c8805b00840f6800f008e0ce4028824d04724c9401681ed0042011c028800f0672093489f801f05e24ee2028c00f0191011e01081ed0036011c0fc93ef00a205040c686330135014601081ed03f25ddc3ba809b24c2032a023c011053a00840f6804700660f8404d80438c6220a4021404780220a7401081ed001e006c2fb8047076e0ecc1ee9579034205240ff805109fe4aa405185190166244c31e855d0526044447983c10b3a4eaa028c011054e00840f6801b063a014428093e90a32077424a829e80a31b1c21c8631108a0d541e3404783da0084023851909fe1404028804300c64982028c1ed27de07ec3e6851909fe1c3c21c86af040e00443318c1d0b020cdc46288cd02f20c72023c1ed004243c40f6800f0bee004432f863d0b3e1254387829d004207b400d80430436192c0fd94651e6e1f340e6819d038e4fa4399858114c21c0446385a321c601a4b7f8337165616a42b4834110120c2a021d05f0132581c7eb402da42a078c0ee4021808e00b40108e552c4601940f540218022010c0168033053a011c387802103da003c02887cd0a9a0154164832304ea009c008854107c259b446688bb24de0cd403181eb070602541e683ba80ab00b40554051805a00cc19a854d03ea0e9c0fd87730baa011c01081ed001e01542b79317055a3fc2021c01100f900b6016854d03f61dcc2ea80470042509c02a402d8022010c14e802d001e018419c80630a9a014203ec29d005a184a030c047008600b40f6800f059217dc059850900221e5414e801b0c2642ac2ef88ab12fa5dc2028c229080e543a021c011008e010c64881ed0042003c15880510a3e13fc2ed935503ae18fc14e802d00c20edc03c81ea80c3006c03a80232b0604949d887332d5e1c040b2404383d6198c010800f05620aac028825103da147c280935503ae010c023863f0036018c2f68b6d00722efc0cb403980726072028c011001e075c01082b1008e18fc155829d0e1e00b42a081ed092a01440f581e90ad616b4031854d074e198c03e8061076e1604466887b09aa133403784ab02ed01860f6806080fb004400782ab053a006c648837720761a3c1db814f076501869a2816902860182028c0470a1a07aa027c0510b6e07a2023c021008e013c0d380c7227e08f2027c011005a277414e4047802207b43d287cd03f21d9c0d380272eee00b400781eb0a9a0a740368337079a0eec6218afb067201f2010c011005a07b4007801f03d6008402393251702013c0ec81e9047a0adc14e807d83f21d9cbbb854d00da0cdc1ee837880db004415383f30639013e0f68047264a07e43ba97770a9a013a023c1eb003e011cb118e5500cb0044019866702ce078c0fe903a808f004400f863f0042) (ReplayFast.packedGroup 6 0x17b400280190d4607b40f5801f289a003407c800900e6096401d4009803207b400286a303d6007c00680f9008e141c01080090cc63592004c0470bda15340f58045001200f4a5480c5030e45749f580cf0cc63ad2010c1ed000a1a8c0f5800d01f217b415c802100770114004803b217a0162010c005057207ac0f686a3001a03e42ab855b10ba3844026800900ad007e00c81ed0a9a07ac00f802100e7011c0dd8d5e803f011c2f6801903da0014351854d03d6007c03a807b00e6096412d81870756012c0a580cf1d5901ce0f5854d003207b4010c1d30cc6033c06b8eca803f011c01996210646199c1d58e5101f203744738eb52e96021200cc54d03d600140099355004200cc33383352c42006419194a91ca2037475a401983d60014009851f0ba601cc01080872c4216ec28093552462153400f87cd03d600cc33385bb000a004c28f85d3246201ac2a68541047a49fc38785ad00321dec04888e7010a00ec8d9807f011502462d68739011702b49b2809c80330b2408f8019010a4a6c1fe401f803e0eac08f80f911ce021200fc0330cce1dec00f842a810f4994039402180e64994039807b00ea00842dd80050026147c280935524621534033833907560b2401181d50286005c0b580f9004a5ae40b2406780f601d42e994a92592021c2038a1f0f72019c3464087a952010403c81ad01c60202039c00500264d542a681eb289a008403980170f92075433182c9067252a411484071dce0374743407383d65134010800d000a004c28f85010ba64d5405e815d0bda03e4022803b217a00f402cc71900ad010676780dd1ce1008612c825b0591003600a800d219d007e0698b59002a03e200cc017072a08f2002c0050042006400f8059008218ec073824b021a097c12483130622535c04f81950a9a034a020c021003201040b0895e803f14540104019827a00840fb8515003207ac3318fb90c5e519200cc021001e01cc00180590a22006401381f10a0e0bc4ba7859925c227740814019801e07c40f982eb05da0bc41778325043a0fb455980090032029400f842107ae10c4a2c86932af24494093945280e70084344823103e21d4a010c00f00410166190800500b2061c4d882c922061a2411f854d00e50166506800f012607ac198869b0cc6016428a900480e70cc41148c9480bb09d4048845b27e9016623f8225020900de01b83f680af007c13f803b01a20134aa987b0809b57d400f40418c5e08b412f80408093148401b82c8808b239c8674011808a0ce40248011009a081c00980370a9204440f4863300660f7c027c0570109013602281330672004c01b804d009e3a4c3328f7303c6067463f404f8266004402283390026013c0f1819d1c06088c63f8e9c809f1994008801302660882026c0bf00890046022801305ea0bcc0268549052e013cbb38010809f011417a8013009a152414b80cc802300440d680de809b011402682bb0672004c9dc86330ca219cc0098045009a0aec9dc81cd002617c2026c0450026012419c804d2d1253d2026c2f50099012601f80450672004c019839f03a101160098037008a01cc024803f014e3722024c01300e610e402280370116013c28b8048809f011403980590116083c10e8013015e01740c5804f010d01760098073015e011410e80590c1600dc045820d016e196432d85a302fe00dc4f48107021e017205bc0370aba27a40bf408b806e256202cc073008a00dc4ac8037002601cc0578059038210e408580fb074e0f0c25640738026011410e81e3039a17c2022c013015e00dc02c8073008a0c4418b8a4d006603b412e803f033a520c62b80b7021209bc04580d08213155c2b7808d1e6e238c084839681db01cc01b8034808b004c0578111008a00fcbf6404581da0114bf640ed802600dc16482bf056a0c1407641118026444a02ec39700b9042608793ad14c102de2b5856d003d01ce0098037014e042c03940a7808a00fc15f830101d901ce05380b70382004c057803700b200cc10182010c3a156c039811302fe09dc011811102124582089c03700b20704101861d0ab60b2415f827704ea0444bd2850a8223007c53086dd072e0342053c0b7006e029c085c2ff02fd029e01b810b008a00fc15f8301014d042e0e0890080e700dc385870300e6040e1cc80d0816f070400980af006e01642088103006607fc10180fb016e1b145a241038206080c01941038822070400980af006e016430e80fb006607fc100836104ea1014362836705220afa07dc6eb0dc102be31c8633087101de17b8076814305dc0da809c811f02c40da807980fa1ad404e405d8c260342009c01303d501564068054803b070c00e4049846a0afa00fc58b07420342009c037177a004c0f6831b0026150401b84950f92012403c83390066199c03880fb237221ec45c88cd074e1be404687a50f4617b42ea85ad003e153402e80c9010a0f9447387390ec5023614c8729002d01e600987c90636150424a854d04520e9cb3e85ad0cc622d445f88b910fe21f444d802f099a03ec0da984d095601ac0bb937b02e5012601b80450426012401f80130f920c6c2a08495002e15341d3866300ba0c8c114967d117224248b7405d85d60ce401981e3082d012e05094a8805f01f45e0809c802700dc5de854d002600dc28885130426))) (q (ReplayFast.packedGroup 6 0x3c0908017102a195c32a8013002a307419a803303aa00d200ac3d903bd004e0f68001001210e40908017000a205432b800f01d200d2002c00303da005c00780010a02001401540098006048400b800f0012192c009813f1029004e0f6812100021e8c2b8818c801300040f680ca800700040f6800300c2000c007800103da01240598121001215dc31a818c8013000c00a9465040d000e0f68121002e003c00084390006010c40a85010b7e00160748518800707b40008439001e012402380b3002e2f1409086530caa1f242038c1d21fe0f6402a80bb25fe168a000c0090156002428a8005016a000405e854d03d6004c33180030036025404e8b41172e06a443d808300d2233429a86ff012d006e19c8865066e06d401481ad1a0a0d1a001c001017a15340f580130006011c047967d116a21fc01781b5003d000e0238663000600a41148407202a42e403781bb1c31004e00980d103d615340008093017a15042d686630e2e006c023801d0b021d6c1ee8587013a036403c87f2803b006c023815703d6153400080bd118a233443f88bb005e59f400f82288037002400280130002006c2dd80b524ca000c08b880902de002400281eb0cc6000405e801301a2024c38b85410a9a4994001957901e21604466887b03a60ce42d68157016a02cc0358075246a49cc0698587003a05cc21480248027002400982d90b76000400280b50166048c29b890d004500062a68001002e002428a800503d61f2402380eb066e020c3b6806c8003001400b81d5001201441b98785043a145400980210a9a1f242038229004e3d4431681cf10461fc4000869d0cf23fb2013cff91e963fecb7b86270185008601080090a2a15340f587c9013a4cec0414021804200240288515000a005c0ea802b0242004cb9288150c860402010c0170012145400280eb00a207540158187024202d4059854d03d61f24930802700a6094c18b81b5005216ec01080750046157413793ad102900a60b1933b02ed009e23c82ff141d004e0028012804b0174013402187da0ee200cc357004d00361f6828c8013001400480130d524c5c00681eb005200940108019007207e40184039800a0024354800d03d600a4012802100320054018c0030a9a23d406b40258d5200c417782c90c6a0092018c2c504260ce431a81e5006601c4333804f1c0900a62ff8531085a266c17e82c480431804bce82c500be084a00cc1eb001200843188601001a0014354801903b2084c16483392f3a17fc4cd80130052153402580d71b7633ac114402180120014354801903b20b2419c801304a2024c01486431cea06ec077878680330014009800d00121aa40148033003218d464b40198592084c1778322802b1c9c00b400d800a004c00486a926aa147c2a681eb001a0b249188029002a00cc19c842d003200840da8115003e16ec93292c90452019c0678ed88043001400680090d521534164801500660ce421680790081006600280090d520034164801500660ce40dd8c6e802b07ac10e81e303d6199c215400d800a004c00486a903b218d40198015055607ac19186670596079c06e8edb1dca00347544015800a00240ec80330c6a07ac33383351fd1003601880f6801300340048005002a006419c841a803307ac037854d000a004c0148019003e08a401040298f9a094405e40218032011c2d686632cfa22e444d984d0042170416683ba804302649bd80a2803f018c3f081ad003a310c04c81d3010100760bb81d3077d0066023802f00f2025443f85bb116a4a3cb3e4015801a00242a681eb000a150400a865f003a03cc04980bd28ca194432580191be6007c04e85c100f9007e1f38c6f1c12035c0e980b0803316b419c86c116da009c05c8019013a12ac9398527141e034200ec54d000a0074930840706722bda00ec0050a9a007419c80290032032200ec2291c11005600680090a9a07ac002801500c602f43318dad0072385c06e83390bda36f406b81d30a6a00740478e14803b035c69a80c10f72383c8ba80c701aa09ec4534015801200540064019866e379200ac54d03d600143318039067208a42038e14801b00240f581e301f900260f58009001a4994a26400d801200640f680bd0d2e01ac2a681eb001a011c93285ad0cc621e4050400d801200640f680bd000a1a5c2a681eb06720eac049866324ca00340688b5b004e1dac00a83371fe1005604a806d03522324034400d81ea00ea004c00500321a8c0f681eb0bda0024006801d002a007c03d833907560f0c3319579007a048c010403d83da02f4049869701a203c401dc7170b025984463402196aa09dc011401f80d6007c0194015802a03e4473401f8a8207ac333869703da02f419a86fb1172226c45f887d0bda153400283c30b5a48d49269705095254540b9401d8032002400681ed017a1a5c035854d03d600142ab83c32a4616b4331801d0066588419a8d9710f2039404d401d8baa156c2cc86a300ea01ec19c83ab10ba54ec66780a91122007412c8236803b165c2cc865d2802016a006c0050d4607b40f5944d001a03e400f801d0b2e156c42e82030cba333c001401d83d651342f681ed000a1a8c00680f9008a00f419c8187003e0f0c00e8034803f00140f5944d067200342f68259030e09dc02b952b28ca011485e8e108013) (q (ReplayFast.packedGroup 3 0x40078017024207b4001831b00a200dc28e824d228a4aa410985010a06087c99284950c7a20543e6870f0e42001432f85890c9a0044191800d037a1524046850d22de002c00c8397117222f4b3e87cb045100160f680010006014428e93250a064aa4126800f006e00142a4808d0cc6001c01f8e831c26036c0388edf0066019406a4005802e07b4000800300a2147499281210a0220540c1824d03a218f4281800f006e084c95487c9005a02ec0028011064608a4a54821101c23b8482a80d9262a03fa002c2f1080d000e0f68017001e00040018009087200143d193ef01d201dc01a4005800a07b400080090872) (ReplayFast.packedGroup 0 0x96890002000c0bd80888007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38655 : (runProg 6 (evenMask 217) (s38655,get4 s38655 0) p38655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  intro h8 h16 h30 h56 h60 h78 h92 h94 h102 h112 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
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
  have good : Claims4 f s38655 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,Z7675,(R u1 Z8 1)⟩,⟨Z968,(R Z4911 u78 78),Z968,Z968⟩,⟨Z1509,Z5371,Z1509,Z1509⟩,⟨(R u113 Z2507 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3682,(R (R Z7785 u30 30) u94 94),(R Z188 u72 72)⟩,⟨Z1083,Z5003,Z1083,Z1083⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5541,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2700 49),Z7020,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4084,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1186,(R Z5117 u78 78),Z1186,Z1186⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5736,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2921 113),Z7236,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4362,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨(R u43 Z2213 43),(R (R Z6586 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),(R (R Z7513 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7700 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z991,Z4935,Z991,Z991⟩,⟨Z1580,Z5422,Z1580,Z1580⟩,⟨(R u49 Z2525 49),Z6895,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7817,(R u65 Z232 65)⟩,⟨Z1111,Z5041,Z1111,Z1111⟩,⟨(R u102 Z1770 102),Z5587,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2769,Z7091,Z2769,Z2769⟩⟩,⟨⟨Z485,(R Z4144 u78 78),Z485,Z485⟩,⟨(R u8 Z1207 8),(R Z5142 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R u102 Z1995 102) u110 110),Z5805,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2979,Z7269,Z2979,Z2979⟩⟩,⟨⟨(R Z776 u111 111),Z4444,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5261,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),Z6713,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7552,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R (R (R Z7739 u30 30) u92 92) u94 94),(R u65 Z66 65)⟩,⟨Z1007,Z4955,Z1007,Z1007⟩,⟨Z1600,Z5463,Z1600,Z1600⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3833,Z7851,Z320⟩,⟨(R Z1143 u94 94),(R Z5073 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1841,Z5616,Z1841,Z1841⟩,⟨Z2831,(R Z7133 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z531 43),Z4206,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1249 u120 120),(R Z5182 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2049,Z6094,Z2049,Z2049⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7411,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4532,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1407 u92 92),Z5301,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),Z6745,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3255,(R (R Z7603 u30 30) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3610,(R Z7768 u92 92),(R u65 Z126 65)⟩,⟨Z1038,Z4979,Z1038,Z1038⟩,⟨Z1616,Z5511,Z1616,Z1616⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6996 u92 92),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3878,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1166,(R Z5093 u78 78),Z1166,Z1166⟩,⟨Z1875,Z5671,Z1875,Z1875⟩,⟨(R u56 Z2849 56),Z7160,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z589,Z4264,Z589,Z589⟩,⟨Z1292,Z5212,Z1292,Z1292⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨(R u60 Z3076 60),(R (R Z7454 u30 30) u94 94),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨(R u60 Z1428 60),Z5339,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2335 45),Z6815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 (R u56 Z3282 56) 60),(R Z7651 u92 92),(R u60 (R u56 Z3282 56) 60),(R u60 (R u56 Z3282 56) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7680,(R u65 Z20 65)⟩,⟨Z972,(R Z4919 u78 78),Z972,Z972⟩,⟨(R Z1515 u94 94),Z5380,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3707,(R (R Z7790 u30 30) u94 94),(R Z192 u72 72)⟩,⟨Z1091,Z5011,Z1091,Z1091⟩,⟨(R (R Z1676 u80 80) u92 92),Z5549,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2714 113),Z7030,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1190,(R Z5125 u78 78),Z1190,Z1190⟩,⟨(R u102 Z1973 102),Z5752,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2934 113),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z696 u30 30),Z4378,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1329 u30 30),Z5241,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2223 43),Z6610,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3179,(R Z7523 u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R (R Z7704 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z995,Z4939,Z995,Z995⟩,⟨Z1584,Z5430,Z1584,Z1584⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3769,Z7834,Z244⟩,⟨(R Z1121 u30 30),(R Z5057 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1784,Z5592,Z1784,Z1784⟩,⟨(R u102 Z2779 102),Z7102,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z499,(R Z4152 u78 78),Z499,Z499⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5150 u78 78),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2020,Z5842,Z2020,Z2020⟩,⟨Z2991,Z7286,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4470,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1365,Z5268,Z1365,Z1365⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6724,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3232,Z7565,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R Z7744 u92 92),(R u65 Z70 65)⟩,⟨Z1016,Z4960,Z1016,Z1016⟩,⟨Z1604,Z5471,Z1604,Z1604⟩,⟨(R u49 Z2588 49),Z6968,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3860,Z343,Z343⟩,⟨(R Z1147 u94 94),(R Z5077 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1853,Z5624,Z1853,Z1853⟩,⟨(R Z2835 u120 120),(R (R Z7139 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4215,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5195,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6210,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u107 Z3041 107),(R (R Z7425 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z894,Z4554,Z894,Z894⟩,⟨(R Z1411 u92 92),Z5315,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2307 45),Z6779,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3262 u111 111),Z7631,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R (R Z7772 u30 30) u94 94),Z139⟩,⟨Z1042,Z4984,Z1042,Z1042⟩,⟨Z1620,Z5521,Z1620,Z1620⟩,⟨(R u60 Z2648 60),(R (R Z7002 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3882,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1173,(R Z5101 u78 78),Z1173,Z1173⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u56 Z2853 56),Z7165,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4274,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1301,Z5220,Z1301,Z1301⟩,⟨Z2179,Z6482,Z2179,Z2179⟩,⟨(R u45 Z3108 45),(R (R Z7458 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z930,Z4672,Z930,Z930⟩,⟨(R u60 Z1433 60),Z5343,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6824,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u112 Z3306 112),(R (R Z7655 u30 30) u94 94),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7684,(R u65 Z24 65)⟩,⟨Z982,Z4923,Z982,Z982⟩,⟨Z1572,Z5388,Z1572,Z1572⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R (R Z7795 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z1096,Z5019,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5557,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2725 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1196,(R Z5129 u78 78),Z1196,Z1196⟩,⟨(R u102 Z1981 102),Z5760,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u60 Z2949 60),(R Z7256 u92 92),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z761,Z4388,Z761,Z761⟩,⟨Z1342,Z5248,Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6642,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3183 u30 30),(R Z7530 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,Z7727,(R u1 Z42 1)⟩,⟨Z999,Z4943,Z999,Z999⟩,⟨Z1588,Z5442,Z1588,Z1588⟩,⟨(R u113 Z2550 113),Z6942,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3817,Z7843,(R Z272 u38 38)⟩,⟨Z1127,(R Z5061 u78 78),Z1127,Z1127⟩,⟨(R u107 Z1818 107),Z5599,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2795 56),Z7111,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4164 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5158 u78 78),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2032,(R Z5990 u92 92),Z2032,Z2032⟩,⟨(R Z2995 u124 124),Z7292,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4480,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1383,Z5276,Z1383,Z1383⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6730,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3237,(R (R (R Z7588 u30 30) u92 92) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7754 u92 92),(R u1 Z92 1)⟩,⟨Z1022,Z4967,Z1022,Z1022⟩,⟨Z1608,Z5480,Z1608,Z1608⟩,⟨(R u113 Z2605 113),Z6977,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3864,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1155,(R Z5082 u78 78),Z1155,Z1155⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u56 Z2841 56),(R (R Z7143 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1267,Z5199,Z1267,Z1267⟩,⟨(R u112 (R u102 Z2086 102) 112),Z6354,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R Z3047 u124 124),Z7431,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z907,Z4566,Z907,Z907⟩,⟨(R u60 Z1417 60),Z5321,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6788,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3266 56),Z7639,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3639,(R (R Z7776 u30 30) u94 94),(R u8 Z160 8)⟩,⟨Z1065,Z4991,Z1065,Z1065⟩,⟨Z1624,Z5526,Z1624,Z1624⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7006 u30 30) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4050 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1178,(R Z5105 u78 78),Z1178,Z1178⟩,⟨Z1884,Z5710,Z1884,Z1884⟩,⟨(R u56 Z2858 56),Z7172,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4318,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1306,Z5224,Z1306,Z1306⟩,⟨(R Z2202 u110 110),(R Z6542 u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3134 109),Z7473,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z934,Z4732,Z934,Z934⟩,⟨Z1481,Z5352,Z1481,Z1481⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6834,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨Z3328,(R (R Z7659 u30 30) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R (R Z7688 u30 30) u92 92) u94 94),(R u65 Z28 65)⟩,⟨Z986,Z4927,Z986,Z986⟩,⟨Z1576,Z5407,Z1576,Z1576⟩,⟨(R u113 Z2519 113),Z6882,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,Z7809,(R u65 Z225 65)⟩,⟨Z1102,Z5027,Z1102,Z1102⟩,⟨(R Z1754 u38 38),Z5571,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2736 56),Z7081,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z472,(R Z4132 u78 78),Z472,Z472⟩,⟨Z1200,(R Z5137 u78 78),Z1200,Z1200⟩,⟨(R (R u102 Z1990 102) u110 110),Z5777,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u60 Z2960 60),(R (R Z7261 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4428,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5256,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2233 107),Z6685,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3189,(R (R Z7534 u30 30) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R (R (R Z7735 u30 30) u92 92) u94 94),(R u65 Z62 65)⟩,⟨Z1003,Z4951,Z1003,Z1003⟩,⟨Z1592,Z5453,Z1592,Z1592⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3828,Z7847,Z300⟩,⟨Z1134,(R Z5066 u78 78),Z1134,Z1134⟩,⟨(R u107 Z1830 107),Z5608,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2827,Z7115,Z2827,Z2827⟩⟩,⟨⟨(R Z510 u78 78),(R Z4184 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1228,(R Z5172 u78 78),Z1228,Z1228⟩,⟨(R Z2044 u111 111),Z6022,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2999,(R (R Z7402 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1398,Z5284,Z1398,Z1398⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6740,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3242,(R (R Z7599 u30 30) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z7760 u92 92),(R u65 Z116 65)⟩,⟨Z1031,Z4972,Z1031,Z1031⟩,⟨Z1612,Z5498,Z1612,Z1612⟩,⟨(R u113 Z2616 113),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3874,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1162,(R Z5089 u78 78),Z1162,Z1162⟩,⟨Z1867,Z5663,Z1867,Z1867⟩,⟨(R u56 Z2845 56),Z7152,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4252,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1283,Z5208,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z3070 60),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u60 Z3070 60),(R u60 Z3070 60)⟩⟩,⟨⟨Z922,Z4586,Z922,Z922⟩,⟨(R u60 Z1423 60),Z5328,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),(R (R Z6797 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u56 Z3273 56),(R Z7647 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z177,Z3654,(R (R Z7780 u30 30) u94 94),Z177⟩,⟨Z1072,Z4996,Z1072,Z1072⟩,⟨(R u16 Z1633 16),Z5533,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2682 49),Z7011,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4070,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1182,(R Z5113 u78 78),Z1182,Z1182⟩,⟨Z1888,Z5719,Z1888,Z1888⟩,⟨(R u56 Z2865 56),(R (R Z7229 u30 30) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4330,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1311,Z5229,Z1311,Z1311⟩,⟨(R Z2206 u110 110),(R (R Z6570 u30 30) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3143 109),(R (R Z7492 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z958,(R Z4907 u78 78),Z958,Z958⟩,⟨Z1503,Z5362,Z1503,Z1503⟩,⟨(R u49 Z2492 49),(R Z6843 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7669,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7677,(R u1 Z9 1)⟩,⟨Z969,(R Z4912 u78 78),Z969,Z969⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R u113 Z2508 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3683,(R (R Z7787 u30 30) u94 94),(R Z189 u72 72)⟩,⟨Z1088,Z5005,Z1088,Z1088⟩,⟨(R (R Z1673 u92 92) u94 94),Z5542,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2708 113),Z7022,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z376 8),Z4088,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1187,(R Z5118 u78 78),Z1187,Z1187⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5737,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4364,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨(R u43 Z2214 43),(R (R Z6590 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3153,Z7517,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z7701 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z992,Z4936,Z992,Z992⟩,⟨Z1581,Z5424,Z1581,Z1581⟩,⟨(R u49 Z2526 49),Z6896,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7826,(R u65 Z233 65)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨(R u102 Z1774 102),Z5588,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2770 102),Z7094,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z488,(R Z4146 u78 78),Z488,Z488⟩,⟨(R u56 Z1208 56),(R Z5146 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,Z5806,Z1996,Z1996⟩,⟨Z2982,Z7277,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z778 16),Z4462,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R (R u107 Z2241 107) u111 111),Z6719,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7553,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R (R (R Z7740 u30 30) u92 92) u94 94),(R u65 Z67 65)⟩,⟨Z1008,Z4956,Z1008,Z1008⟩,⟨Z1601,Z5464,Z1601,Z1601⟩,⟨Z2574,Z6964,Z2574,Z2574⟩⟩,⟨⟨Z340,Z3854,Z7852,Z340⟩,⟨Z1144,(R Z5074 u78 78),Z1144,Z1144⟩,⟨Z1847,Z5618,Z1847,Z1847⟩,⟨Z2832,(R Z7136 u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z542 107),Z4208,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5192 u78 78),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u56 Z2055 56),Z6122,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 Z3011 43),(R (R Z7414 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1408 u92 92),Z5302,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6754 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u111 111),(R (R Z7604 u30 30) u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R (R Z7769 u30 30) u94 94),(R u65 Z127 65)⟩,⟨(R Z1039 u92 92),Z4980,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1617,Z5512,Z1617,Z1617⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6997 u92 92),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3879,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1167,(R Z5095 u78 78),Z1167,Z1167⟩,⟨Z1876,Z5678,Z1876,Z1876⟩,⟨(R u56 Z2850 56),Z7161,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z593,Z4268,Z593,Z593⟩,⟨Z1293,Z5213,Z1293,Z1293⟩,⟨Z2176,Z6470,Z2176,Z2176⟩,⟨(R u60 Z3077 60),(R (R Z7455 u30 30) u94 94),(R u60 Z3077 60),(R u60 Z3077 60)⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨(R u60 Z1429 60),Z5340,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2336 45),(R Z6819 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u112 Z3293 112),(R (R Z7652 u30 30) u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z7681,(R u65 Z21 65)⟩,⟨Z979,(R Z4920 u78 78),Z979,Z979⟩,⟨(R Z1516 u94 94),Z5381,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3708,(R (R Z7791 u30 30) u94 94),(R Z193 u72 72)⟩,⟨Z1093,Z5012,Z1093,Z1093⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5550,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2718 113),Z7032,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R Z5126 u78 78),Z1193,Z1193⟩,⟨(R u102 Z1975 102),Z5754,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2937 113),(R Z7249 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,Z4382,Z724,Z724⟩,⟨(R Z1330 u30 30),Z5245,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2224 43),Z6614,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3180 u30 30),(R Z7525 u92 92),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7709,(R u1 Z38 1)⟩,⟨Z996,Z4940,Z996,Z996⟩,⟨Z1585,Z5432,Z1585,Z1585⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3774,Z7836,Z247⟩,⟨Z1122,(R Z5058 u78 78),Z1122,Z1122⟩,⟨(R u43 Z1789 43),Z5596,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u102 Z2780 102),Z7104,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z500,(R Z4154 u78 78),Z500,Z500⟩,⟨(R u56 Z1214 56),(R Z5151 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2021,Z5852,Z2021,Z2021⟩,⟨Z2992,Z7287,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z783 16),Z4472,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1371,Z5270,Z1371,Z1371⟩,⟨(R u43 Z2246 43),Z6725,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3234,(R (R Z7569 u30 30) u94 94),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R Z7745 u92 92),(R u65 Z71 65)⟩,⟨Z1018,Z4964,Z1018,Z1018⟩,⟨Z1605,Z5472,Z1605,Z1605⟩,⟨(R u113 Z2602 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨Z1148,(R Z5078 u78 78),Z1148,Z1148⟩,⟨Z1856,Z5636,Z1856,Z1856⟩,⟨(R Z2836 u120 120),(R (R Z7140 u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1254,Z5196,Z1254,Z1254⟩,⟨(R u102 Z2076 102),Z6218,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3042 107),Z7427,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z904,Z4556,Z904,Z904⟩,⟨Z1412,Z5316,Z1412,Z1412⟩,⟨(R u45 Z2309 45),Z6781,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3263 u111 111),(R Z7633 u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R (R Z7773 u30 30) u94 94),Z141⟩,⟨Z1044,Z4985,Z1044,Z1044⟩,⟨Z1621,Z5522,Z1621,Z1621⟩,⟨Z2664,(R (R Z7003 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3883,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1175,(R Z5102 u78 78),Z1175,Z1175⟩,⟨Z1880,Z5697,Z1880,Z1880⟩,⟨(R u56 Z2855 56),Z7167,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4276,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1302,Z5221,Z1302,Z1302⟩,⟨Z2195,(R (R Z6498 u30 30) u94 94),Z2195,Z2195⟩,⟨(R u45 Z3115 45),(R (R Z7459 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z931,Z4688,Z931,Z931⟩,⟨Z1434,Z5345,Z1434,Z1434⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6825,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (R Z7656 u30 30) u94 94),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7685,(R u65 Z25 65)⟩,⟨Z983,Z4924,Z983,Z983⟩,⟨Z1573,Z5389,Z1573,Z1573⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R (R Z7796 u30 30) u94 94),(R u1 Z206 1)⟩,⟨Z1098,Z5020,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5558,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),Z7076,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R Z4126 u78 78),Z455,Z455⟩,⟨Z1197,(R Z5131 u78 78),Z1197,Z1197⟩,⟨(R u102 Z1982 102),Z5768,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u60 Z2950 60),(R (R Z7257 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z762,Z4396,Z762,Z762⟩,⟨Z1343,Z5249,Z1343,Z1343⟩,⟨(R u107 Z2229 107),Z6674,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3184 u30 30),(R (R Z7531 u30 30) u94 94),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7728,(R u1 Z43 1)⟩,⟨Z1000,Z4945,Z1000,Z1000⟩,⟨Z1589,Z5443,Z1589,Z1589⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3823,Z7844,(R u102 Z283 102)⟩,⟨Z1128,(R Z5062 u78 78),Z1128,Z1128⟩,⟨(R u107 Z1819 107),Z5601,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2796 56),Z7112,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4166 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1219 56),(R Z5159 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2035,(R (R Z5994 u30 30) u94 94),Z2035,Z2035⟩,⟨(R Z2996 u124 124),Z7398,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4488,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1384,Z5278,Z1384,Z1384⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6735,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3238,(R Z7592 u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z7755 u92 92),(R u1 Z100 1)⟩,⟨Z1025,Z4968,Z1025,Z1025⟩,⟨Z1609,Z5488,Z1609,Z1609⟩,⟨(R u113 Z2612 113),Z6978,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1159,(R Z5086 u78 78),Z1159,Z1159⟩,⟨Z1862,Z5653,Z1862,Z1862⟩,⟨(R u56 Z2842 56),(R (R Z7144 u30 30) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4248,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1275,Z5202,Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z3063 60),(R (R Z7435 u30 30) u94 94),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨Z908,Z4568,Z908,Z908⟩,⟨(R u60 Z1420 60),Z5325,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),Z6794,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3268,Z7640,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z165,Z3641,(R (R Z7777 u30 30) u94 94),Z165⟩,⟨Z1068,Z4992,Z1068,Z1068⟩,⟨Z1625,Z5530,Z1625,Z1625⟩,⟨(R Z2677 u120 120),(R (R Z7007 u30 30) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4052 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1179,(R Z5106 u78 78),Z1179,Z1179⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨(R u56 Z2859 56),(R (R Z7193 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z618,Z4322,Z618,Z618⟩,⟨Z1307,Z5225,Z1307,Z1307⟩,⟨(R Z2203 u110 110),(R Z6550 u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3137 109),Z7474,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z936,(R Z4904 u78 78),Z936,Z936⟩,⟨(R Z1489 u30 30),Z5353,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3337,Z7661,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7689 u92 92),(R u65 Z29 65)⟩,⟨Z988,Z4928,Z988,Z988⟩,⟨Z1577,Z5417,Z1577,Z1577⟩,⟨(R u113 Z2520 113),Z6889,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7810,(R u65 Z226 65)⟩,⟨Z1105,Z5028,Z1105,Z1105⟩,⟨(R Z1756 u38 38),Z5575,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u56 Z2749 56),(R (R Z7086 u30 30) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z475,(R Z4134 u78 78),Z475,Z475⟩,⟨Z1201,(R Z5138 u78 78),Z1201,Z1201⟩,⟨(R (R u102 Z1991 102) u110 110),Z5778,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u60 Z2962 60),(R (R Z7262 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4429,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5257,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z6690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3195,(R (R Z7535 u30 30) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R (R (R Z7736 u30 30) u92 92) u94 94),(R u65 Z63 65)⟩,⟨Z1004,Z4952,Z1004,Z1004⟩,⟨Z1593,Z5454,Z1593,Z1593⟩,⟨(R u113 Z2555 113),Z6959,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3829,Z7848,(R u8 Z308 8)⟩,⟨Z1137,(R Z5067 u78 78),Z1137,Z1137⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨Z2828,(R (R Z7119 u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z511 u78 78),(R Z4186 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1229,(R Z5176 u78 78),Z1229,Z1229⟩,⟨(R Z2046 u111 111),Z6034,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7405,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4514,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1399,Z5292,Z1399,Z1399⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6742,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3244,(R (R Z7600 u30 30) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7761 u92 92),(R u65 Z117 65)⟩,⟨Z1034,Z4973,Z1034,Z1034⟩,⟨Z1613,Z5508,Z1613,Z1613⟩,⟨(R u113 Z2617 113),(R Z6993 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3875,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1163,(R Z5090 u78 78),Z1163,Z1163⟩,⟨Z1869,Z5665,Z1869,Z1869⟩,⟨(R u56 Z2846 56),Z7153,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4254,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1284,Z5209,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6450,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z3073 60),(R Z7445 u92 92),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨Z923,Z4588,Z923,Z923⟩,⟨Z1425,Z5329,Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u56 Z3275 56) 60),(R Z7648 u92 92),(R u60 (R u56 Z3275 56) 60),(R u60 (R u56 Z3275 56) 60)⟩⟩⟩,⟨⟨⟨Z181,Z3656,(R (R Z7782 u30 30) u94 94),Z181⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R u16 Z1642 16),Z5535,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2688 49),Z7013,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4076,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1183,(R Z5114 u78 78),Z1183,Z1183⟩,⟨Z1889,Z5723,Z1889,Z1889⟩,⟨(R u56 Z2866 56),Z7233,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4332,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨(R u43 Z2210 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3145 109),(R Z7502 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z959,(R Z4908 u78 78),Z959,Z959⟩,⟨Z1504,Z5363,Z1504,Z1504⟩,⟨(R u49 Z2495 49),(R Z6844 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,Z7670,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7678,(R u1 Z18 1)⟩,⟨Z970,(R Z4914 u78 78),Z970,Z970⟩,⟨(R Z1513 u94 94),Z5373,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3684,(R (R Z7788 u30 30) u94 94),(R Z190 u72 72)⟩,⟨Z1089,Z5006,Z1089,Z1089⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5544,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,⟨Z1188,(R Z5120 u78 78),Z1188,Z1188⟩,⟨(R u102 Z1970 102),Z5741,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2928 113),Z7240,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4370,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1323,Z5238,Z1323,Z1323⟩,⟨(R u43 Z2220 43),(R (R Z6594 u30 30) u94 94),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z3158,Z7518,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7702 u30 30) u94 94),Z35⟩,⟨Z993,Z4937,Z993,Z993⟩,⟨Z1582,Z5425,Z1582,Z1582⟩,⟨(R u49 Z2528 49),Z6898,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7831,(R u65 Z237 65)⟩,⟨(R Z1117 u30 30),Z5046,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u102 Z1775 102),Z5589,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2777 102),(R (R Z7098 u30 30) u94 94),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z489,(R Z4148 u78 78),Z489,Z489⟩,⟨(R u8 Z1209 8),(R Z5147 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2017,Z5816,Z2017,Z2017⟩,⟨Z2989,Z7283,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4466,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1361,Z5266,Z1361,Z1361⟩,⟨Z2242,(R (R Z6722 u30 30) u94 94),Z2242,Z2242⟩,⟨(R (R Z3210 u94 94) u110 110),Z7555,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R Z7742 u92 92),(R u65 Z68 65)⟩,⟨Z1009,Z4957,Z1009,Z1009⟩,⟨Z1602,Z5466,Z1602,Z1602⟩,⟨Z2575,Z6966,Z2575,Z2575⟩⟩,⟨⟨Z341,Z3858,Z341,Z341⟩,⟨(R Z1145 u94 94),(R Z5075 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1849,Z5619,Z1849,Z1849⟩,⟨Z2833,(R (R Z7137 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z545 107),Z4212,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5193,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u8 Z2056 8),(R (R Z6134 u30 30) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u43 Z3018 43),Z7419,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4550,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1409 u92 92),Z5312,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6755 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3260 u111 111),Z7624,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R (R Z7770 u30 30) u94 94),(R u65 Z128 65)⟩,⟨(R Z1040 u92 92),Z4981,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1618,Z5519,Z1618,Z1618⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7000 u92 92),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3880,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1168,(R Z5096 u78 78),Z1168,Z1168⟩,⟨Z1877,Z5679,Z1877,Z1877⟩,⟨(R u56 Z2851 56),Z7163,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z606,Z4270,Z606,Z606⟩,⟨Z1296,Z5215,Z1296,Z1296⟩,⟨Z2177,Z6474,Z2177,Z2177⟩,⟨(R u60 Z3078 60),(R (R Z7456 u30 30) u94 94),(R u60 Z3078 60),(R u60 Z3078 60)⟩⟩,⟨⟨Z928,Z4652,Z928,Z928⟩,⟨(R u60 Z1431 60),Z5341,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2339 45),(R (R Z6820 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3294,(R (R Z7653 u30 30) u94 94),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7682,(R u65 Z22 65)⟩,⟨Z980,Z4921,Z980,Z980⟩,⟨(R Z1517 u94 94),Z5383,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2513 113),(R (R Z6855 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3710,(R (R Z7792 u30 30) u94 94),Z194⟩,⟨Z1094,Z5014,Z1094,Z1094⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5552,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7044 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,(R Z5127 u78 78),Z1194,Z1194⟩,⟨(R u102 Z1976 102),Z5755,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2942,(R Z7253 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z732 16),Z4384,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1333 u30 30),Z5246,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2225 43),Z6618,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3181 u30 30),(R Z7526 u92 92),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7723,(R u1 Z39 1)⟩,⟨Z997,Z4941,Z997,Z997⟩,⟨Z1586,Z5433,Z1586,Z1586⟩,⟨(R u49 Z2532 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3810,Z7837,(R u8 Z250 8)⟩,⟨Z1124,(R Z5059 u78 78),Z1124,Z1124⟩,⟨(R u43 Z1792 43),Z5597,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2782 u120 120),(R (R Z7109 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z501,(R Z4156 u78 78),Z501,Z501⟩,⟨(R u8 Z1215 8),(R Z5155 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2026,Z5862,Z2026,Z2026⟩,⟨(R Z2993 u124 124),Z7288,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4474,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6726,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3235,Z7574,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7748 u92 92),(R u1 Z89 1)⟩,⟨Z1019,Z4965,Z1019,Z1019⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z3862,Z345,Z345⟩,⟨Z1150,(R Z5079 u78 78),Z1150,Z1150⟩,⟨Z1858,Z5637,Z1858,Z1858⟩,⟨(R Z2837 u120 120),(R (R Z7141 u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1255,Z5197,Z1255,Z1255⟩,⟨(R u112 (R u102 Z2077 102) 112),(R (R Z6314 u30 30) u94 94),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨(R u107 Z3044 107),Z7429,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z905,Z4562,Z905,Z905⟩,⟨Z1414,Z5317,Z1414,Z1414⟩,⟨(R u45 Z2310 45),(R (R Z6784 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3264,(R (R Z7634 u30 30) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3632,(R (R Z7774 u30 30) u94 94),(R u8 Z158 8)⟩,⟨Z1051,Z4989,Z1051,Z1051⟩,⟨Z1622,Z5523,Z1622,Z1622⟩,⟨Z2670,(R (R Z7004 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z363 8),Z3884,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1176,(R Z5103 u78 78),Z1176,Z1176⟩,⟨Z1881,Z5707,Z1881,Z1881⟩,⟨(R u56 Z2856 56),Z7170,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z615 u92 92),Z4278,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨Z2196,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2196,Z2196⟩,⟨(R u45 Z3121 45),(R (R Z7460 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨Z1466,Z5350,Z1466,Z1466⟩,⟨(R u112 Z2478 112),Z6826,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3319,(R (R Z7657 u30 30) u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7686,(R u65 Z26 65)⟩,⟨Z984,Z4925,Z984,Z984⟩,⟨Z1574,Z5401,Z1574,Z1574⟩,⟨(R u113 Z2517 113),Z6875,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7803,(R u1 Z213 1)⟩,⟨Z1099,Z5022,Z1099,Z1099⟩,⟨Z1731,Z5566,Z1731,Z1731⟩,⟨Z2731,Z7077,Z2731,Z2731⟩⟩,⟨⟨Z459,(R Z4128 u78 78),Z459,Z459⟩,⟨Z1198,(R Z5132 u78 78),Z1198,Z1198⟩,⟨(R u102 Z1985 102),Z5772,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u60 Z2958 60),(R (R Z7259 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z764,Z4416,Z764,Z764⟩,⟨Z1353,Z5251,Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z6678,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3185,(R (R Z7532 u30 30) u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R (R (R Z7733 u30 30) u92 92) u94 94),(R u1 Z44 1)⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1590,Z5444,Z1590,Z1590⟩,⟨(R u113 Z2552 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3826,Z7845,(R u102 Z292 102)⟩,⟨Z1131,(R Z5063 u78 78),Z1131,Z1131⟩,⟨(R u107 Z1827 107),Z5606,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2797 56),Z7113,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4168 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5163 u78 78),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨Z2997,Z7399,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4492,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z6736,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3239,(R (R Z7597 u30 30) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R Z7756 u92 92),(R u1 Z104 1)⟩,⟨Z1027,Z4969,Z1027,Z1027⟩,⟨Z1610,Z5492,Z1610,Z1610⟩,⟨(R u113 Z2613 113),Z6979,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3868,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1160,(R Z5087 u78 78),Z1160,Z1160⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R u56 Z2843 56),Z7147,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z559,Z4249,Z559,Z559⟩,⟨Z1278,Z5206,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6366 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z3065 60),Z7436,(R u60 Z3065 60),(R u60 Z3065 60)⟩⟩,⟨⟨Z920,Z4582,Z920,Z920⟩,⟨Z1421,Z5326,Z1421,Z1421⟩,⟨(R u109 Z2323 109),Z6795,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u56 Z3269 56) 60),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u60 (R u56 Z3269 56) 60),(R u60 (R u56 Z3269 56) 60)⟩⟩⟩,⟨⟨⟨Z175,Z3652,(R (R Z7778 u30 30) u94 94),Z175⟩,⟨Z1070,Z4993,Z1070,Z1070⟩,⟨(R u16 Z1631 16),Z5531,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7008 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4056,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1180,(R Z5108 u78 78),Z1180,Z1180⟩,⟨Z1886,Z5715,Z1886,Z1886⟩,⟨(R u56 Z2861 56),Z7194,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4326,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1309,Z5226,Z1309,Z1309⟩,⟨(R Z2204 u110 110),(R Z6558 u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3139 109),Z7482,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z941,(R Z4905 u78 78),Z941,Z941⟩,⟨(R Z1490 u30 30),Z5357,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z6840 u92 92),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨Z3339,Z7664,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7693 u92 92),(R u65 Z30 65)⟩,⟨Z989,Z4930,Z989,Z989⟩,⟨Z1578,Z5419,Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7815,(R u65 Z227 65)⟩,⟨Z1107,Z5036,Z1107,Z1107⟩,⟨(R u102 Z1768 102),Z5576,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2759 u38 38),Z7089,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z478,(R Z4138 u78 78),Z478,Z478⟩,⟨Z1203,(R Z5139 u78 78),Z1203,Z1203⟩,⟨(R (R u102 Z1993 102) u110 110),Z5788,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2965,(R (R Z7263 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4430,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1357 u92 92),Z5258,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z6694,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3205 u110 110),(R (R Z7536 u30 30) u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R (R (R Z7737 u30 30) u92 92) u94 94),(R u65 Z64 65)⟩,⟨Z1005,Z4953,Z1005,Z1005⟩,⟨Z1597,Z5455,Z1597,Z1597⟩,⟨(R u113 Z2556 113),(R Z6961 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,Z7849,(R u8 Z309 8)⟩,⟨Z1140,(R Z5071 u78 78),Z1140,Z1140⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨Z2829,(R (R (R Z7128 u30 30) u92 92) u94 94),Z2829,Z2829⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨Z1232,(R Z5177 u78 78),Z1232,Z1232⟩,⟨(R Z2047 u111 111),(R (R Z6066 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7406,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨(R u107 Z2277 107),Z6743,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3246,(R (R Z7601 u30 30) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z7762 u92 92),(R u65 Z118 65)⟩,⟨(R Z1036 u92 92),Z4977,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1614,Z5509,Z1614,Z1614⟩,⟨Z2626,(R Z6994 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3876,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1164,(R Z5091 u78 78),Z1164,Z1164⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨(R u56 Z2847 56),Z7155,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z579,Z4256,Z579,Z579⟩,⟨Z1286,Z5210,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6454 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3074 60),(R Z7448 u92 92),(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨Z924,Z4596,Z924,Z924⟩,⟨(R u60 Z1426 60),Z5330,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2327 109),(R (R Z6809 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u60 Z3277 60),(R Z7649 u92 92),(R u60 Z3277 60),(R u60 Z3277 60)⟩⟩⟩,⟨⟨⟨Z183,Z3658,(R (R Z7783 u30 30) u94 94),Z183⟩,⟨Z1077,Z5001,Z1077,Z1077⟩,⟨(R Z1647 u30 30),Z5536,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u49 Z2694 49),Z7016,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4080,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1184,(R Z5115 u78 78),Z1184,Z1184⟩,⟨Z1890,Z5724,Z1890,Z1890⟩,⟨Z2893,Z7234,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z659 109),Z4334,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨(R u43 Z2211 43),(R (R Z6578 u30 30) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3147 109),(R (R Z7503 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z960,(R Z4909 u78 78),Z960,Z960⟩,⟨Z1506,Z5364,Z1506,Z1506⟩,⟨(R u49 Z2505 49),(R Z6847 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7679,(R u65 Z19 65)⟩,⟨Z971,(R Z4915 u78 78),Z971,Z971⟩,⟨(R Z1514 u94 94),Z5375,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3686,(R (R Z7789 u30 30) u94 94),Z191⟩,⟨Z1090,Z5010,Z1090,Z1090⟩,⟨(R (R Z1675 u80 80) u94 94),Z5545,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2713 113),Z7028,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1189,(R Z5121 u78 78),Z1189,Z1189⟩,⟨(R u102 Z1972 102),Z5742,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2930 113),Z7244,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4374,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1327,Z5240,Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R (R Z6598 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3169,(R (R (R Z7522 u30 30) u92 92) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7703 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z994,Z4938,Z994,Z994⟩,⟨Z1583,Z5429,Z1583,Z1583⟩,⟨(R u49 Z2529 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7833,(R u65 Z239 65)⟩,⟨(R Z1119 u30 30),Z5056,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1781,Z5591,Z1781,Z1781⟩,⟨Z2778,Z7101,Z2778,Z2778⟩⟩,⟨⟨Z495,(R Z4150 u78 78),Z495,Z495⟩,⟨(R u56 Z1210 56),(R Z5148 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2018,Z5841,Z2018,Z2018⟩,⟨Z2990,Z7284,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z780 16),Z4468,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1362,Z5267,Z1362,Z1362⟩,⟨(R u43 Z2244 43),Z6723,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R Z7743 u92 92),(R u65 Z69 65)⟩,⟨Z1014,Z4959,Z1014,Z1014⟩,⟨Z1603,Z5467,Z1603,Z1603⟩,⟨(R u49 Z2579 49),Z6967,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z342,Z3859,Z342,Z342⟩,⟨(R Z1146 u94 94),(R Z5076 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1850,Z5623,Z1850,Z1850⟩,⟨(R Z2834 u120 120),(R (R Z7138 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4214,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5194,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (R Z6198 u30 30) u94 94),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u107 Z3037 107),(R Z7424 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z883,Z4552,Z883,Z883⟩,⟨(R Z1410 u92 92),Z5314,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),Z6760,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u111 111),Z7625,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R (R Z7771 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R Z1041 u92 92),Z4982,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1619,Z5520,Z1619,Z1619⟩,⟨(R u56 Z2647 56),(R (R Z7001 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z360 8),Z3881,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1172,(R Z5100 u78 78),Z1172,Z1172⟩,⟨Z1878,Z5687,Z1878,Z1878⟩,⟨(R u56 Z2852 56),Z7164,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4272,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1299,Z5216,Z1299,Z1299⟩,⟨Z2178,Z6478,Z2178,Z2178⟩,⟨Z3105,(R (R Z7457 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z929,Z4668,Z929,Z929⟩,⟨(R u60 Z1432 60),Z5342,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6821,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u112 Z3300 112),(R (R Z7654 u30 30) u94 94),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7683,(R u65 Z23 65)⟩,⟨Z981,Z4922,Z981,Z981⟩,⟨Z1518,Z5384,Z1518,Z1518⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R (R Z7793 u30 30) u94 94),(R u1 Z195 1)⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5553,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2720 113),Z7070,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1195,(R Z5128 u78 78),Z1195,Z1195⟩,⟨(R u102 Z1979 102),Z5759,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2946,(R Z7255 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z750,Z4386,Z750,Z750⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6638,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3182 u30 30),(R Z7527 u92 92),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7724,(R u1 Z41 1)⟩,⟨Z998,Z4942,Z998,Z998⟩,⟨Z1587,Z5434,Z1587,Z1587⟩,⟨(R u113 Z2549 113),Z6939,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3813,Z7841,(R u8 Z261 8)⟩,⟨Z1125,(R Z5060 u78 78),Z1125,Z1125⟩,⟨(R u107 Z1815 107),Z5598,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2787,Z7110,Z2787,Z2787⟩⟩,⟨⟨Z505,(R Z4162 u78 78),Z505,Z505⟩,⟨(R u56 Z1216 56),(R Z5156 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2029,Z5962,Z2029,Z2029⟩,⟨(R Z2994 u124 124),Z7291,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4476,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1382,Z5275,Z1382,Z1382⟩,⟨(R u43 Z2251 43),Z6728,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3236,(R (R Z7579 u30 30) u94 94),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R Z7753 u92 92),(R u1 Z91 1)⟩,⟨Z1021,Z4966,Z1021,Z1021⟩,⟨Z1607,Z5479,Z1607,Z1607⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3863,Z346,Z346⟩,⟨Z1153,(R Z5081 u78 78),Z1153,Z1153⟩,⟨Z1859,Z5642,Z1859,Z1859⟩,⟨(R Z2838 u120 120),(R (R Z7142 u30 30) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4228,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1258,Z5198,Z1258,Z1258⟩,⟨(R u112 Z2080 112),Z6338,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3045 107),Z7430,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,Z4564,Z906,Z906⟩,⟨Z1416,Z5318,Z1416,Z1416⟩,⟨(R u45 Z2311 45),Z6786,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u60 Z3265 60),Z7638,(R u60 Z3265 60),(R u60 Z3265 60)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3633,(R (R Z7775 u30 30) u94 94),(R u8 Z159 8)⟩,⟨Z1057,Z4990,Z1057,Z1057⟩,⟨Z1623,Z5525,Z1623,Z1623⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7005 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3886,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1177,(R Z5104 u78 78),Z1177,Z1177⟩,⟨Z1882,Z5708,Z1882,Z1882⟩,⟨(R u56 Z2857 56),Z7171,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4288,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1305,Z5223,Z1305,Z1305⟩,⟨Z2201,(R Z6538 u92 92),Z2201,Z2201⟩,⟨(R u45 Z3125 45),Z7471,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z933,Z4730,Z933,Z933⟩,⟨Z1477,Z5351,Z1477,Z1477⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R Z6830 u30 30) u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3322,(R (R Z7658 u30 30) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7687,(R u65 Z27 65)⟩,⟨Z985,Z4926,Z985,Z985⟩,⟨Z1575,Z5402,Z1575,Z1575⟩,⟨(R u113 Z2518 113),Z6877,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,Z7806,(R u65 Z221 65)⟩,⟨Z1101,Z5023,Z1101,Z1101⟩,⟨Z1745,Z5570,Z1745,Z1745⟩,⟨Z2734,Z7079,Z2734,Z2734⟩⟩,⟨⟨Z471,(R Z4130 u78 78),Z471,Z471⟩,⟨Z1199,(R Z5136 u78 78),Z1199,Z1199⟩,⟨(R u102 Z1988 102),Z5773,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u60 Z2959 60),(R (R Z7260 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z767,Z4426,Z767,Z767⟩,⟨(R (R Z1354 u92 92) u94 94),Z5252,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2232 107),Z6682,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3186,(R (R Z7533 u30 30) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R (R (R Z7734 u30 30) u92 92) u94 94),(R u1 Z45 1)⟩,⟨Z1002,Z4950,Z1002,Z1002⟩,⟨Z1591,Z5447,Z1591,Z1591⟩,⟨(R u113 Z2553 113),Z6955,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3827,Z7846,(R (R Z294 u72 72) u78 78)⟩,⟨Z1133,(R Z5064 u78 78),Z1133,Z1133⟩,⟨(R u107 Z1828 107),Z5607,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2807,Z7114,Z2807,Z2807⟩⟩,⟨⟨Z509,(R Z4182 u78 78),Z509,Z509⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5164 u78 78),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z2043 u111 111),Z6018,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2998 u124 124),(R Z7401 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1397,Z5283,Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R (R Z6739 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3241,(R (R Z7598 u30 30) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7759 u92 92),(R u65 Z115 65)⟩,⟨Z1028,Z4970,Z1028,Z1028⟩,⟨Z1611,Z5493,Z1611,Z1611⟩,⟨(R u113 Z2614 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3873,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1161,(R Z5088 u78 78),Z1161,Z1161⟩,⟨Z1866,Z5662,Z1866,Z1866⟩,⟨(R u56 Z2844 56),Z7149,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z565,Z4251,Z565,Z565⟩,⟨Z1281,Z5207,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6390,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z3067 60),Z7441,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z921,Z4584,Z921,Z921⟩,⟨(R u60 Z1422 60),Z5327,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2324 109),(R Z6796 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3271 60),(R Z7646 u92 92),(R u60 Z3271 60),(R u60 Z3271 60)⟩⟩⟩,⟨⟨⟨Z176,Z3653,(R (R Z7779 u30 30) u94 94),Z176⟩,⟨Z1071,Z4995,Z1071,Z1071⟩,⟨Z1632,Z5532,Z1632,Z1632⟩,⟨(R (R Z2680 u120 120) u124 124),Z7010,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4068,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1181,(R Z5109 u78 78),Z1181,Z1181⟩,⟨Z1887,Z5716,Z1887,Z1887⟩,⟨(R u56 Z2864 56),(R (R Z7218 u30 30) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4328,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1310,Z5228,Z1310,Z1310⟩,⟨Z2205,(R Z6562 u92 92),Z2205,Z2205⟩,⟨(R u109 Z3141 109),Z7485,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z957,(R Z4906 u78 78),Z957,Z957⟩,⟨(R Z1491 u30 30),Z5361,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2491 49),(R Z6842 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7697 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z990,Z4931,Z990,Z990⟩,⟨Z1579,Z5421,Z1579,Z1579⟩,⟨Z2522,Z6893,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3739,Z7816,(R u65 Z231 65)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u102 Z1769 102),Z5586,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u102 Z2768 102),Z7090,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z480,(R Z4142 u78 78),Z480,Z480⟩,⟨(R u56 Z1205 56),(R Z5141 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R u102 Z1994 102) u110 110),Z5800,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2978,(R (R Z7264 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4431,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1358 u94 94),Z5259,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2239 107),Z6702,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7543,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R (R Z7738 u30 30) u92 92) u94 94),(R u65 Z65 65)⟩,⟨Z1006,Z4954,Z1006,Z1006⟩,⟨Z1599,Z5457,Z1599,Z1599⟩,⟨(R u113 Z2557 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3831,Z7850,(R u8 Z310 8)⟩,⟨(R Z1142 u94 94),(R Z5072 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1840,Z5615,Z1840,Z1840⟩,⟨Z2830,(R Z7132 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z522 43),Z4202,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1238,(R Z5181 u78 78),Z1238,Z1238⟩,⟨(R Z2048 u111 111),Z6074,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7410,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4528,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z6744,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3252,(R (R Z7602 u30 30) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R Z7763 u92 92),(R u65 Z125 65)⟩,⟨(R Z1037 u92 92),Z4978,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1615,Z5510,Z1615,Z1615⟩,⟨Z2628,(R Z6995 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z356 8),Z3877,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1165,(R Z5092 u78 78),Z1165,Z1165⟩,⟨Z1873,Z5670,Z1873,Z1873⟩,⟨(R u56 Z2848 56),Z7158,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4262,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨Z2155,(R (R Z6458 u30 30) u94 94),Z2155,Z2155⟩,⟨(R u60 Z3075 60),(R (R Z7453 u30 30) u94 94),(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨Z925,Z4600,Z925,Z925⟩,⟨Z1427,Z5331,Z1427,Z1427⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6810,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u56 Z3279 56),(R Z7650 u92 92),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z187,Z3680,(R (R Z7784 u30 30) u94 94),Z187⟩,⟨Z1082,Z5002,Z1082,Z1082⟩,⟨Z1660,Z5540,Z1660,Z1660⟩,⟨(R u49 Z2699 49),Z7019,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4082,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1185,(R Z5116 u78 78),Z1185,Z1185⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5732,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2916,Z7235,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z660 109),Z4336,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R (R Z6582 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),Z7507,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z967,(R Z4910 u78 78),Z967,Z967⟩,⟨Z1507,Z5367,Z1507,Z1507⟩,⟨(R u113 Z2506 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7674,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38655 ok38655)
