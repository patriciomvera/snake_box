import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s22969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567380201488) (lf 57349) (lf 57349)) (node (lf 11678343306) (lf 9150404799263056248856) (lf 11678343306) (lf 11678343306)) (node (lf 5302231115) (lf 116009483632676) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 882798994043469866) (lf 16040714415) (lf 16040714415))) (node (node (lf 900803497552822404) (lf 107214061174830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91880723694654925561987088) (lf 954849988058808350) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 7674593206973476683784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926621024313) (lf 9002947964452679057476) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282224791) (lf 86865311154192) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813337) (lf 1117009263874179116) (lf 31339772813337) (lf 31339772813337)) (node (lf 137453853360330) (lf 936842186350477332) (lf 137453853360330) (lf 137453853360330)) (lf 3522841)) (node (node (lf 88859811120682653817520134) (lf 123151745286160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575999) (lf 1144037459110920250) (lf 8657575999) (lf 8657575999)) (node (lf 16040927463) (lf 7010591500505180471332) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 1597575) (lf 109964249595920) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 9371846792941266337816) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1062972119015325738) (lf 15906480325) (lf 15906480325)) (node (lf 130857723298000) (lf 9002839867066505691184) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 43432789811215) (lf 113262784528442) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053122240658) (lf 1008898681950601256) (lf 133053122240658) (lf 133053122240658)) (node (lf 1728711) (lf 7010591485112017682440) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 3959676955) (lf 95660598984720) (lf 3959676955) (lf 3959676955)) (node (lf 94298575369917379513745432) (lf 954858784151830574) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709958062288) (lf 1098976173398310932) (lf 123709958062288) (lf 123709958062288)) (lf 3195179)) (node (node (lf 31339370061863) (lf 1117009263874179088) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 1117009263874179136) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 8560226089090658467876) (lf 15638257865) (lf 15638257865)) (lf 3490135))) (node (node (node (lf 1613957) (lf 107212584615960) (lf 1613957) (lf 1613957)) (node (lf 105015240155303) (lf 756691603112132638) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 1004407182856798264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306044981) (lf 828760196561436722) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 26939175854089) (lf 1008918479804039244) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716797751741415444) (lf 1008901980485435436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8120967257) (lf 738668406630416398) (lf 8120967257) (lf 8120967257)) (lf 115457138711701987074490430)) (node (node (lf 6509813777) (lf 954858784151683088) (lf 6509813777) (lf 6509813777)) (node (lf 35738356244535) (lf 113254932676660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 129750962896916) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 101716168335525) (lf 756688303771942936) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 950373879711924232) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 1122313) (lf 107212987383838) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 9371729702649489375262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206735) (lf 1062924286098046984) (lf 15101206735) (lf 15101206735)) (node (lf 8523800631) (lf 8707800052675719594040) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 83566373568528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 116553870213164) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 7674728318260832927758) (lf 778333) (lf 778333)) (lf 3318163)) (node (node (lf 55528894341157) (lf 918834384642424848) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 1144014369366425654) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906709733) (lf 765702105196740644) (lf 15906709733) (lf 15906709733)) (lf 3473723)) (node (node (lf 128104984289417) (lf 1143997876691894296) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 950356289404665892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 7674647268860702900266) (lf 1941733) (lf 1941733)) (lf 3424633)))) (node (node (node (node (lf 90119) (lf 92363473354768) (lf 90119) (lf 90119)) (node (lf 128654538793098) (lf 954846689523875864) (lf 128654538793098) (lf 128654538793098)) (node (lf 15772278987) (lf 1004403883113906214) (lf 15772278987) (lf 15772278987)) (node (lf 140203773255855) (lf 1044928580629102634) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2885804043) (lf 13086752820) (lf 2885804043) (lf 2885804043)) (node (lf 11879702697) (lf 8265042151815214858270) (lf 11879702697) (lf 11879702697)) (node (lf 778329) (lf 7231889363602151653384) (lf 778329) (lf 778329)) (node (lf 113643749955258445145505848) (lf 9003056057440805912656) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3825410069) (lf 927828389891653648) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023607) (lf 1144050653250650156) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 93467078639636) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 127005875314855) (lf 1008916274136809488) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 1008916274136809536) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 8707691955289546227748) (lf 16040911047) (lf 16040911047)) (lf 3408207))) (node (node (node (lf 873778601320824964) (lf 113262784528400) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 61026049810471) (lf 9371864807339775852568) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 116009886285866) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130857454665904) (lf 855780694814081072) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 81605370723237347941498886) (lf 139651063988282) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638579221) (lf 900812289283194920) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023647) (lf 9002839845076273135624) (lf 2023647) (lf 2023647)) (lf 2056427)) (node (node (lf 4228112399) (lf 4295327760) (lf 4228112399) (lf 4228112399)) (node (lf 136901614182553) (lf 8265069182209072152622) (lf 136901614182553) (lf 136901614182553)) (node (lf 843877) (lf 1044936275599491092) (lf 843877) (lf 843877)) (lf 3457325)) (node (node (lf 57728185999399) (lf 1144050653250650128) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 9150593976835685220424) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 9003056033251550101540) (lf 16712016101) (lf 16712016101)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 107212584779800) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 86865713922078) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 122609506189392) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087123332661300) (lf 9002866889763781591090) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5435957257) (lf 1008919579315667022) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930791) (lf 109955995041836) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 7010501416418004992014) (lf 8120901657) (lf 8120901657)) (lf 1148555359906676926)) (node (node (lf 6510092313) (lf 3892740112) (lf 6510092313) (lf 6510092313)) (node (lf 35738356211759) (lf 139646432968756) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 6789149506826970382372) (lf 1990851) (lf 1990851)) (lf 3506485)) (node (node (lf 128104984289447) (lf 8264898033328603856920) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 1004392886386851854) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 9002947947960004640806) (lf 16846282987) (lf 16846282987)) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 954870333990141982) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 1116979577059967006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229322191048) (lf 6493992579054663139336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 9003074058645175894072) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 900803493189845008) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 918844280247222316) (lf 105015642841239) (lf 105015642841239)) (node (lf 680011) (lf 801730896981164052) (lf 680011) (lf 680011)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 1116992771199516688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96114251527134608856825886) (lf 1008906378532094006) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16443613413) (lf 7674638258362913259556) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 8560118005452542083208) (lf 8264925054926368129048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 950360687451242532) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324303) (lf 801734200750653482) (lf 69826438324303) (lf 69826438324303)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 100060054863888) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 927825091357048856) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1004399485335765034) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960177) (lf 6789203556619568693296) (lf 16040960177) (lf 16040960177))) (node (node (lf 11476787339) (lf 918841538581725238) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 9371954882630858309662) (lf 32439284424723) (lf 32439284424723)) (node (lf 581655) (lf 765686712033951752) (lf 581655) (lf 581655)) (node (lf 136905641107641) (lf 1099008060041363564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462601) (lf 1144001175226662928) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023605) (lf 819750793585803310) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 1062946276330831892) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 1035923583082487942) (lf 1008918473160097808) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 954875276826345536) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 7231979450987862016036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 123151745048592) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 8265096191712208519192) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 1062972119417978928) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 1062946277673500720) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124955783) (lf 116561319460928) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 9150593959243499175976) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023575) (lf 9002866866674037407752) (lf 2023575) (lf 2023575)) (lf 2056429)) (node (node (lf 122058542669974) (lf 116553870049296) (lf 122058542669974) (lf 122058542669974)) (node (lf 1116994424628641944) (lf 100059853537332) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942183) (lf 1044939574134423572) (lf 942183) (lf 942183)) (lf 3506479)) (node (node (lf 57727649128485) (lf 711652308303462424) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 9003083054849314373668) (lf 16712016073) (lf 16712016073)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 954849988058644510) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412305) (lf 134155384914036) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 9002947954557074407474) (lf 16712114389) (lf 16712114389))) (node (node (lf 1204243) (lf 1117009268907638868) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 139646432870444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 6494019603950962294798) (lf 14564368537) (lf 14564368537)) (lf 70927023808577)) (node (node (lf 352291) (lf 113254932578320) (lf 352291) (lf 352291)) (node (lf 69823350956079) (lf 1008919572671742004) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852597349) (lf 747687706687225892) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 101716705222821) (lf 819738698689380376) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 122606552645652) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 7010555475006696325162) (lf 15772246187) (lf 15772246187)) (lf 3342703))) (node (node (node (lf 79791760605869320014209030) (lf 107213658521640) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416622125) (lf 8264961087021922041886) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 7231862342004387381256) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 8560226103384309628990) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175943) (lf 1008889885857349648) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 1144024264971190316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 1062939679260966932) (lf 614427) (lf 614427)) (lf 3457297)) (node (node (lf 125355601207428) (lf 113254932627472) (lf 125355601207428) (lf 125355601207428)) (node (lf 140200551768223) (lf 9371954895824997842998) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443547813) (lf 6789203550022498926628) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 32438747504683) (lf 900803493190074392) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 950367284521107492) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 8707691958588081111082) (lf 17114718443) (lf 17114718443)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 4295254032) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1143997876692058136) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 950367284923760682) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906709713) (lf 9002812845468741419056) (lf 15906709713) (lf 15906709713))) (node (node (lf 1679493) (lf 1116999922186387510) (lf 1679493) (lf 1679493)) (node (lf 92487031319405306755432466) (lf 783718697629237288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827033) (lf 792708309798223880) (lf 1827033) (lf 1827033)) (lf 1121531563521802424)) (node (node (lf 118759605084310) (lf 954855485616750608) (lf 118759605084310) (lf 118759605084310)) (node (lf 35737953443865) (lf 1144009971319914542) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 855781789896425492) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 26940786663461) (lf 1008919572671741968) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734143692805) (lf 954876376337989696) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282196222757368004648) (lf 9002866882067200196644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539285))) (node (node (node (lf 1122437) (lf 136352529055760) (lf 1122437) (lf 1122437)) (node (lf 97318524510375) (lf 9371954879332323426328) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717199) (lf 950360688390766642) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 7674674294856513683506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927837190347636870) (lf 918844288233209928) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64324987297813) (lf 900815587817930796) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 8707800026287440527368) (lf 5973385289) (lf 5973385289)) (lf 70927023726655)) (node (node (lf 2080579601) (lf 95661001654288) (lf 2080579601) (lf 2080579601)) (node (lf 11585104751532957909034) (lf 112155286782004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925349) (lf 1062963868517138452) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 57727649128457) (lf 7822131139562495524888) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1004392885984198664) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 765703204708368422) (lf 1925227) (lf 1925227)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 878294296917508126) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 6715398556030482104350) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 765686706262409224) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 1062947377185128498) (lf 8523817079) (lf 8523817079))) (node (node (lf 115460667523219) (lf 711652306021711888) (lf 115460667523219) (lf 115460667523219)) (node (lf 101717107957911) (lf 123151745237036) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 7674674275065304383502) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 24741763391493) (lf 139646432870416) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823216705591) (lf 1144037459110920244) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693605) (lf 7010528450110397169700) (lf 7315693605) (lf 7315693605)) (lf 3211577)) (node (node (lf 128105521160357) (lf 927825091356885016) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 950350791846445092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639370194860933164) (lf 792727001495896106) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3309941))) (node (node (node (lf 92919001325701) (lf 13086752812) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416605737) (lf 1144001175226892318) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 9002749773083725561864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621139049) (lf 1062953974254895166) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 12282175639) (lf 86864371630096) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1008919572671741996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 792726996127137812) (lf 2056415) (lf 2056415)) (lf 3293461)) (node (node (lf 30239724216359) (lf 109955995140112) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650795946142) (lf 123151745286202) (lf 139650795946142) (lf 139650795946142)) (node (lf 7449944167) (lf 8560090981101837107236) (lf 7449944167) (lf 7449944167)) (lf 3408201)) (node (node (lf 90068884532267570048622626) (lf 1116976278525083672) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262138234951729288) (lf 1062965521542905892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911055) (lf 8707718980185845383210) (lf 16040911055) (lf 16040911055)) (lf 3473791))))) (node (node (node (node (node (lf 90117) (lf 107212584452112) (lf 90117) (lf 90117)) (node (lf 15704899755) (lf 83567179153432) (lf 15704899755) (lf 15704899755)) (node (lf 13893214411) (lf 122606553399332) (lf 13893214411) (lf 13893214411)) (node (lf 140203773485231) (lf 8560226092389193351210) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900812293645844612) (lf 1008913530592428078) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11215908654132681343016) (lf 1008893184392560670) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 118761551708356) (lf 8560036922513145774088) (lf 118761551708356) (lf 118761551708356)) (node (lf 113643749955258445950943320) (lf 936856483223175236) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 86865713807376) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 1144030862041055276) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1044928579017981972) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 88859811120685952352403462) (lf 136347495432208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 918844280247222336) (lf 8657575993) (lf 8657575993)) (node (lf 16577798375) (lf 7231952429390097743908) (lf 16577798375) (lf 16577798375)) (lf 3440973))) (node (node (node (lf 1204363) (lf 112155286855696) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 7822338305145354944536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697860) (lf 1071972721200316458) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130857723297968) (lf 828759097049808944) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 43433863553039) (lf 116561319460922) (lf 43433863553039) (lf 43433863553039)) (node (lf 16241811602) (lf 1116985074618105896) (lf 16241811602) (lf 16241811602)) (node (lf 2023635) (lf 7674674271766769500168) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 3959644179) (lf 3490021392) (lf 3959644179) (lf 3959644179)) (node (lf 101717107875993) (lf 1008901980485582894) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101313240) (lf 97865125216276) (lf 15101313240) (lf 15101313240)) (lf 3244331)) (node (node (lf 26940786663433) (lf 1144030862041055248) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1144030862041055296) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257833) (lf 8707800041680603316260) (lf 15638257833) (lf 15638257833)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 8264898036627138740254) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1098994319904112696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 7231979458684443410482) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3288473615) (lf 1117004870861127756) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 1116988373152940076) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 78073915670542) (lf 6510288921) (lf 6510288921)) (lf 115457101795695841518534718)) (node (node (lf 6510092319) (lf 1008901980485435408) (lf 6510092319) (lf 6510092319)) (node (lf 35738356244527) (lf 116553870213172) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892547) (lf 134149009473556) (lf 1892547) (lf 1892547)) (lf 3391797)) (node (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 7674701309857208188966) (lf 16846266603) (lf 16846266603)) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 107212987432990) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 819741997224329246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1098953083653881864) (lf 14027432137) (lf 14027432137)) (node (lf 16712130803) (lf 9002947957855609290808) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 819738698689216528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 123151745286188) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 747687700647411732) (lf 761931) (lf 761931)) (lf 3326211)) (node (node (lf 88253503491431971867082756) (lf 927841584031383568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672799) (lf 900819985864589366) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 6567833613938326896676) (lf 16443580645) (lf 16443580645)) (lf 3162431)) (node (node (lf 128105521160329) (lf 783709901536215064) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1004399484933111844) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 8560090984400371990570) (lf 15906676941) (lf 15906676941)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 95662008287248) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 1008889885857628184) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1044957720237375526) (lf 13893197963) (lf 13893197963)) (node (lf 9372022478413690945710) (lf 9003074050948594499626) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171595) (lf 113262784528436) (lf 1171595) (lf 1171595)) (node (lf 11879694504) (lf 8265069173412979130398) (lf 11879694504) (lf 11879694504)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 113643749955257345633878072) (lf 1044949471350030416) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 954849988058529808) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 95661807009838) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 801737494051029012) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 127005875364007) (lf 1117002666804314128) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 1117002666804314176) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8781478931584518651940) (lf 16040911015) (lf 16040911015)) (lf 3440975))) (node (node (node (lf 1089541) (lf 116553869975568) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 8265069170114444247064) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 122606956052522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 129757943038128) (lf 7674728336952530599984) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 96217938911371) (lf 109964249595968) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864371) (lf 1008898681950699560) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826967) (lf 828737106817253384) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 86441664369572064459407374) (lf 109955994976272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717040758936) (lf 9150593962542034059310) (lf 101717040758936) (lf 101717040758936)) (node (lf 876645) (lf 1062950674377408532) (lf 876645) (lf 876645)) (lf 3359023)) (node (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 9371954905720602493000) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 1044925282094219300) (lf 15638241481) (lf 15638241481)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 900827138058944536) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 900806791724892190) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 129757338402924) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114419) (lf 855781794325708850) (lf 16712114419) (lf 16712114419))) (node (node (lf 44533509398537) (lf 1117005970372755534) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638307680295) (lf 113254932578348) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 7674584203072756809742) (lf 15101272277) (lf 15101272277)) (lf 1148553160883421374)) (node (node (lf 6510092305) (lf 4295393296) (lf 6510092305) (lf 6510092305)) (node (lf 35738356211743) (lf 1008916274136809524) (lf 35738356211743) (lf 35738356211743)) (node (lf 1089999768121016514) (lf 7010510435711887654948) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522869)) (node (node (lf 101716168335497) (lf 9150341748868272947224) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 950352989393338382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 936839990548758566) (lf 16040943819) (lf 16040943819)) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 1008913529518686238) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959233624260750) (lf 1144001175226843166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 696403) (lf 6567779555349635563528) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 1062950675720011832) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691192343) (lf 918817891967762448) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322675) (lf 927851479636181036) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007699) (lf 828752495148040212) (lf 1007699) (lf 1007699)) (lf 3293449)) (node (node (lf 88255274414894044026257412) (lf 4295442448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015642808479) (lf 1116992771199598646) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906676933) (lf 8560081973902582349860) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 8560118009301034123400) (lf 819738698689445912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 1004403882979688484) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 7231952432688632627242) (lf 69826438094895) (lf 69826438094895)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 954846689523925016) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 100344827939109294114947140) (lf 950357389318963242) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927441) (lf 7010564485504485965872) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 92362466754600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974871) (lf 6789194527430081380360) (lf 974871) (lf 974871)) (lf 136904835801273)) (node (node (lf 119309428007049) (lf 92361929850896) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339638497305) (lf 819750793988456494) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 1098975073886666772) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 1035927981128999046) (lf 1117004865827602448) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1613893) (lf 1008918473160097856) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7674701308757696561188) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 123151745310736) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 9150539907251877609496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300559) (lf 1099000916437008432) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 1098975074692530224) (lf 16443662515) (lf 16443662515))) (node (node (lf 113811198828687) (lf 123158389325888) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 9371954888128416448552) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002143725928598) (lf 7674728314962298044424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2007277)) (node (node (lf 122058542669966) (lf 123151745122320) (lf 122058542669966) (lf 122058542669966)) (node (lf 136351858360472) (lf 1008906378532012084) (lf 136351858360472) (lf 136351858360472)) (node (lf 942187) (lf 1098982770468175892) (lf 942187) (lf 942187)) (lf 3522863)) (node (node (lf 31338833158153) (lf 7379409281792660979736) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 9372062998708729348180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016041) (lf 1098968477622763556) (lf 16712016041) (lf 16712016041)) (lf 3195235))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 105015105904783) (lf 1008893184392396830) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750395977) (lf 6051171642093026263048) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547861) (lf 9003056040948131495986) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 100059853537324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 6789167509130851991566) (lf 15101272265) (lf 15101272265)) (lf 70927023611969)) (node (node (lf 417827) (lf 116553870114832) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 1008922871206674484) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 6494019616045590200356) (lf 7047258181) (lf 7047258181)) (lf 3473719)) (node (node (lf 97318121808009) (lf 83567179038744) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 116009885581332) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 7674638261661448142890) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023))) (node (node (node (lf 79791760605869320014209028) (lf 1008913530189774888) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941189365777) (lf 9371765731446508404766) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728659) (lf 7674584199774221926408) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 8707800055974254477374) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 1116976278524854288) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 1008918473160097836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 1098968476816801812) (lf 1007643) (lf 1007643)) (lf 3490065)) (node (node (lf 125355601207428) (lf 116553870163984) (lf 125355601207428) (lf 125355601207428)) (node (lf 105015575691422) (lf 109955995140154) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369543845) (lf 7010564478907416199204) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 58827831877675) (lf 918817891967991832) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560262142083443769540) (lf 1004417077119418404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943823) (lf 9002839863767970807850) (lf 16040943823) (lf 16040943823)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 4496818192) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 7822320290746845429784) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980293) (lf 950373881993625642) (lf 13758980293) (lf 13758980293)) (node (lf 15906709681) (lf 801737499285536816) (lf 15906709681) (lf 15906709681))) (node (node (lf 13691338884) (lf 1144021519950659638) (lf 13691338884) (lf 13691338884)) (node (lf 133602945163411) (lf 92362869473320) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777863) (lf 7674647250169005228040) (lf 1777863) (lf 1777863)) (lf 9187586568371679461560)) (node (node (lf 972878684850667656) (lf 1008898681950502928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524816023593) (lf 900815587818078254) (lf 66524816023593) (lf 66524816023593)) (node (lf 8657838161) (lf 936846584397053972) (lf 8657838161) (lf 8657838161)) (lf 3326247)) (node (node (lf 31338833174565) (lf 1117005965339246608) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1008919572671742016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 855774097744314404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 139646432993296) (lf 11074084997) (lf 11074084997)) (node (lf 105015240155307) (lf 756691601769955358) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 1098994319501459506) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8560118010396182773810) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354310794) (lf 927851487487967304) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363446580124630417428) (lf 918829986595848236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8120901717) (lf 8781587002582412951560) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634747998)) (node (node (lf 4362330137) (lf 819750793317302288) (lf 4362330137) (lf 4362330137)) (node (lf 11585104751532957909018) (lf 123151745237044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 1098992666072973332) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 57728185999369) (lf 8264852997332330070040) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 950352988990685192) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 6789194543922755797030) (lf 7449976939) (lf 7449976939)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 107212987269150) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 783713200473751582) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858317001) (lf 801715503818244104) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 1098976174204158002) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 756688302966505488) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669491) (lf 109955995140140) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564270233) (lf 8707691943194918322190) (lf 14564270233) (lf 14564270233)) (lf 3219847)) (node (node (lf 55528357437477) (lf 100059450884112) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576082975) (lf 1144050653250650164) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852564549) (lf 7674611236765148987428) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 128104447385737) (lf 954846689523761176) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 1004393987374891044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 6789203553321033809962) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 123151745122339) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055115281) (lf 900806791725056030) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 738665114269679624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926621122665) (lf 1098982771273924670) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10671546515) (lf 783713199668314128) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 1117005965339246636) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 801734195516096532) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 88858040197222780681601030) (lf 112155286831120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 136347495432250) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 8707664933691781955620) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 90068884478223274941366282) (lf 1143997876691959832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 1062972118612672548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911023) (lf 9002866885365735079978) (lf 16040911023) (lf 16040911023)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 86865915133968) (lf 155653) (lf 155653)) (node (lf 128654538793098) (lf 900803493190123544) (lf 128654538793098) (lf 128654538793098)) (node (lf 15772262603) (lf 950352991003951142) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452495) (lf 936842189572014122) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 900812294652502150) (lf 1116999921649516590) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11215841098488869093392) (lf 1116979577060065310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154915848402) (lf 6494019600652427411464) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445950812216) (lf 1044942874280263748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 900806791724777488) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 1117015860944044076) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 1062942977795899412) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 100617059377319) (lf 139646432968720) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575985) (lf 927851479636181056) (lf 8657575985) (lf 8657575985)) (node (lf 15638257863) (lf 7674674287159932289060) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 1597579) (lf 112163272884240) (lf 1597579) (lf 1597579)) (node (lf 34637770743847) (lf 8265060162915189489688) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 1098994318964588586) (lf 61028331806735) (lf 61028331806735)) (node (lf 1071986469257216176) (lf 8707718983484380266544) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 43433863536651) (lf 123158389325882) (lf 43433863536651) (lf 43433863536651)) (node (lf 133053122240658) (lf 819747495453573160) (lf 133053122240658) (lf 133053122240658)) (node (lf 1728663) (lf 8707691939896383438856) (lf 1728663) (lf 1728663)) (lf 2089211)) (node (node (lf 3959644171) (lf 100059182366736) (lf 3959644171) (lf 3959644171)) (node (lf 136901614297257) (lf 1116988373153087534) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101313232) (lf 855785088431357972) (lf 15101313232) (lf 15101313232)) (lf 3260715)) (node (node (lf 57727649128487) (lf 1117015860944044048) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 1117015860944044096) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 9002947946860493013028) (lf 136904835915977) (lf 136904835915977)) (lf 3318163))) (node (node (node (lf 1105927) (lf 878301993096364056) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 9371702681051725103134) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 122607895576632) (lf 1712209) (lf 1712209)) (node (lf 64328208916533) (lf 8560145031993947045938) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 5435957263) (lf 1144026468625399884) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930803) (lf 3892740140) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 6567779558648170446862) (lf 8120901705) (lf 8120901705)) (lf 1148555360443678942)) (node (node (lf 4362280977) (lf 1116988373152940048) (lf 4362280977) (lf 4362280977)) (node (lf 35738356244511) (lf 123151745286196) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 101716705222823) (lf 756688304577249304) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 1044957718224109576) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 8707718977986822127654) (lf 15906726091) (lf 15906726091)) (lf 3195245))) (node (node (node (lf 40133852274697) (lf 900827138461597726) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781442908838841073806) (lf 86865713987614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206733) (lf 6125057697579801018376) (lf 15101206733) (lf 15101206733)) (node (lf 17114800375) (lf 936849886153408568) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981059645083369476) (lf 83566776221712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 136347495432236) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 765702099425329172) (lf 1007709) (lf 1007709)) (lf 3547567)) (node (node (lf 88255274414894044227608610) (lf 954863182198259728) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216607263) (lf 918834384642506806) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241477) (lf 6789194542823244169252) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 6715398552731947221016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 950357388916310052) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941709) (lf 8707664936990316838954) (lf 1941709) (lf 1941709)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 4496719888) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 900803493190172696) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 122606687617062) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960233) (lf 1062942979138617386) (lf 16040960233) (lf 16040960233))) (node (node (lf 1400971) (lf 123158389325876) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 8265096195010743402526) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 8560054936911655288840) (lf 729111) (lf 729111)) (node (lf 136905775456441) (lf 9003083079038570184784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410057) (lf 1008893184392282128) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542185) (lf 900815587817979950) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 828759092217905172) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 819750800968704134) (lf 1144024264971190288) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1614019) (lf 1144024264971190336) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 9002839860469435924516) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 116553870237712) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 9150512885654113337368) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 1004403883784994864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 9003056039848619868208) (lf 1990771) (lf 1990771))) (node (node (lf 113810124955787) (lf 112163272884288) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 1116985074618204200) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 7674701293364533772296) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 105014031999119) (lf 112155286667280) (lf 105014031999119) (lf 105014031999119)) (node (lf 136351858475176) (lf 9371954891426951331886) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 1098979471933243412) (lf 942181) (lf 942181)) (lf 3408175)) (node (node (lf 31339370061861) (lf 711652306961285144) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 8265096220299510841420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241449) (lf 9003074047650059616292) (lf 15638241449) (lf 15638241449)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 2617368583) (lf 2617368583)) (node (lf 105015105904807) (lf 918821190502809630) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412361) (lf 130856850030702) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 8560172053591711318066) (lf 16443662549) (lf 16443662549))) (node (node (lf 5436219409) (lf 1144027568137027662) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 123151745187884) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 9002749776382260445198) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 109955995041808) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 1117002666804314164) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 128105521160359) (lf 783709901133545496) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 122605077004302) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 6567833617236861780010) (lf 16040943787) (lf 16040943787)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 1116999920575774750) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 819741997492781086) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 6789140484234552836104) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 1098979472739041336) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 927825091356721168) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 1008916274136809516) (lf 105015642742935) (lf 105015642742935)) (node (lf 679963) (lf 855774093314916372) (lf 679963) (lf 679963)) (lf 3326217)) (node (node (lf 11275640964) (lf 109955995090960) (lf 11275640964) (lf 11275640964)) (node (lf 140200551833775) (lf 1144014369366474806) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676901) (lf 9002803831672416895012) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 8560118009301034107016) (lf 83566776451096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 950363985986175012) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538450182190) (lf 7674674290458467172394) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 4496769040) (lf 1106053) (lf 1106053)) (node (lf 1351139265060642858) (lf 1008889885857677336) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 12249052440094493458500) (lf 950360687853895722) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040927409) (lf 7674647272159237783600) (lf 16040927409) (lf 16040927409))) (node (node (lf 13624500363) (lf 954870335600754742) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 92363272060968) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521933528)) (node (node (lf 101165338640520) (lf 92363272028176) (lf 101165338640520) (lf 101165338640520)) (node (lf 66524279119913) (lf 95661807058990) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089183) (lf 96765613572116) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 1035927981531652230) (lf 1144026463994478608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734412161093) (lf 1117004865827602496) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 8560145024297365651492) (lf 66527500738633) (lf 66527500738633)) (lf 3473749))) (node (node (node (lf 4630683653) (lf 123158389325840) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 9371900836136794882072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 116010288939056) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 7010591508201761865778) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 136352529055808) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 95661001654316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 8560172030501967134728) (lf 1777753) (lf 1777753)) (lf 16779215084)) (node (node (lf 999903581552427150) (lf 136347495268368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576115755) (lf 1116992771199516724) (lf 34638576115755) (lf 34638576115755)) (node (lf 106994141370981130044981282) (lf 104462195081236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 57727112224777) (lf 7526983234382605828120) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9372063005305799114848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638012073) (lf 6567806593440074252326) (lf 15638012073) (lf 15638012073)) (lf 3228003))) (node (node (node (lf 13355786375) (lf 1116999920173121560) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746027) (lf 1116979577059901470) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388905489) (lf 7674485120582419595272) (lf 44535388905489) (lf 44535388905489)) (node (lf 1117027414004498644) (lf 1044932978675613746) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 1144037463741677664) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 1008906378532012076) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 7674611224670521081870) (lf 16711950553) (lf 16711950553)) (lf 70926620958785)) (node (node (lf 1351717) (lf 123151745187856) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 1117009263874179124) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258149) (lf 6567806592340562624548) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 128104984289445) (lf 900803493190008856) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 14161018900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 8560081977201117233194) (lf 1941613) (lf 1941613)) (lf 3195253))) (node (node (node (lf 92919001325703) (lf 4295327779) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622121) (lf 86865714036766) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 9003056047545201262654) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 1143997876691730448) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 1117004865827602476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 90168543707156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178773)) (node (node (lf 15302172804) (lf 123151745237008) (lf 15302172804) (lf 15302172804)) (node (lf 139650796011694) (lf 112155286831162) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003074085041038983332) (lf 7231925407792333471780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 32438747488267) (lf 954846689523826712) (lf 32438747488267) (lf 32438747488267)) (node (lf 7969930299079227113608) (lf 1044951123033391140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943791) (lf 828755798514925610) (lf 16040943791) (lf 16040943791)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 13086752784) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 8265042148516679974936) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906480331) (lf 1044951123436044330) (lf 15906480331) (lf 15906480331)) (node (lf 15906513073) (lf 8560118009296671146032) (lf 15906513073) (lf 15906513073))) (node (node (lf 1171471) (lf 13086752826) (lf 1171471) (lf 1171471)) (node (lf 12215279762) (lf 92363272126504) (lf 12215279762) (lf 12215279762)) (node (lf 2023641) (lf 8707664918298619166728) (lf 2023641) (lf 2023641)) (lf 1121531562716496056)) (node (node (lf 972878684850667656) (lf 1116985074618007568) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524816023577) (lf 918829986595995694) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537232) (lf 1044932977064558612) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3457321)) (node (node (lf 22542605918217) (lf 1144027563506122768) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1117005965339246656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 7674728330355460833316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 139651063988240) (lf 13221568645) (lf 13221568645)) (node (lf 97318524510351) (lf 756691602306826270) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 116010423156786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306159669) (lf 8707691962986127622194) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 927837191354310790) (lf 1008916280780783688) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11363716797751741530148) (lf 927837185984806956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5973385241) (lf 9002947931467330224136) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186634616894)) (node (node (lf 6509813785) (lf 95661404307472) (lf 6509813785) (lf 6509813785)) (node (lf 11585104751532957843482) (lf 109955995140148) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 1099005860212703252) (lf 1876163) (lf 1876163)) (lf 3195187)) (node (node (lf 89464347826477860678565896) (lf 9150296712871999160344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13490512007) (lf 1004399483054063624) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 8560081975002093977638) (lf 7315742763) (lf 7315742763)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 107212987334686) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 783713200876404766) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 828737101985120264) (lf 14027448525) (lf 14027448525)) (node (lf 8523800691) (lf 9002866893062316474424) (lf 8523800691) (lf 8523800691))) (node (node (lf 46732801155093) (lf 83565836697616) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 112155286831148) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711884953) (lf 9002839848374808018958) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 55528894308389) (lf 100059853537296) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 100059853570102) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564517) (lf 8560054952304818077732) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 101716705222793) (lf 1008889885857513496) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 950352990869733412) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194458083372) (lf 7010564482205951082538) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 123151745310764) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416605713) (lf 918821190502973470) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 6272640657369000624136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621122617) (lf 8560226106682844512324) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12282159251) (lf 86864908501008) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 1144027563506122796) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 828755793682972692) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 88859811120685952419553314) (lf 113254932676624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 139646432968762) (lf 4362592305) (lf 4362592305)) (node (lf 7449927751) (lf 9002812838871671652388) (lf 7449927751) (lf 7449927751)) (lf 3457353)) (node (node (lf 90068884532267569981440010) (lf 819738699360550936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 1098994318561935396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718415) (lf 855777396279197738) (lf 17114718415) (lf 17114718415)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 107212987154448) (lf 548869) (lf 548869)) (node (lf 15704875146) (lf 918817891968040984) (lf 15704875146) (lf 15704875146)) (node (lf 13758980235) (lf 1004399485067329574) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 9003056036550084984874) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900812294652502148) (lf 13086703668) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11215908654132681342992) (lf 1144001175226941470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497220) (lf 6789167505832317108232) (lf 134154714497220) (lf 134154714497220)) (node (lf 113643491687329514818043960) (lf 8707908152260916215888) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1677893641) (lf 918821190502694928) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 1144037459110920236) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 1098971775351734292) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 100616656707719) (lf 954873077803057168) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806492703664705568816) (lf 954873077803057216) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638257831) (lf 8560118002699601379364) (lf 15638257831) (lf 15638257831)) (lf 3359055))) (node (node (node (lf 1597587) (lf 113254932701200) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 9150503878454858579992) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1099000916034355242) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723101360) (lf 9002866888664269963312) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 43433863667727) (lf 136352529055802) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579237) (lf 92363272175656) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827015) (lf 8781478916191355863048) (lf 1827015) (lf 1827015)) (lf 2056435)) (node (node (lf 1302559) (lf 3892674576) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 1144009971319963694) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709958062288) (lf 936849882931986452) (lf 123709958062288) (lf 123709958062288)) (lf 3391789)) (node (node (lf 31338833174537) (lf 1144037459110920208) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 1144037459110920256) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 936838891037130788) (lf 136904835915945) (lf 136904835915945)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 107212584730648) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 86864908615710) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 1099000917376532542) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 8707718984583891894322) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3288473609) (lf 954876383787122766) (lf 3288473609) (lf 3288473609)) (node (lf 31339772796967) (lf 4295393324) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 6789140487533087719438) (lf 5973286937) (lf 5973286937)) (lf 1148555360443547838)) (node (node (lf 6509764625) (lf 100059182432272) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956091) (lf 136347495432244) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925315) (lf 6567788577942053109796) (lf 1925315) (lf 1925315)) (lf 3473717)) (node (node (lf 97318121824393) (lf 7822176175558769311768) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 950349690858405902) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 9002893904764476096550) (lf 15906726059) (lf 15906726059)) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 927848736225869854) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715651726) (lf 1008893184392462366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 6272631650169745866760) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 9003056044246666379320) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 83567178874896) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 139646432968748) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 792723697592205332) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 1008906378532012048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96111964126363120197550110) (lf 954863182198341686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638241445) (lf 7010555471708161441828) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 8560081976655523119240) (lf 7379481339386699038744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1004400584444756004) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 9002812842170206535722) (lf 1957999) (lf 1957999)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 13086654480) (lf 548875) (lf 548875)) (node (lf 59926403964965) (lf 918817891968090136) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 950356289807319082) (lf 1679437) (lf 1679437)) (node (lf 16040960209) (lf 1098971776157646890) (lf 16040960209) (lf 16040960209))) (node (node (lf 1663115) (lf 107214598045750) (lf 1663115) (lf 1663115)) (node (lf 32439284441139) (lf 9150593953745941037086) (lf 32439284441139) (lf 32439284441139)) (node (lf 974919) (lf 9002776794681489833992) (lf 974919) (lf 974919)) (node (lf 136905641238713) (lf 9003074085033454960744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054252196339615170568) (lf 1116979577059786768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 1008901980485484590) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 936845484885409812) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 1035927981531660455) (lf 954875276826345488) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630403) (lf 927853678659469376) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 828752499980042276) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 116561319460880) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 9371873814539030609944) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 1044957720908464176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 9003074054247129382960) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911367) (lf 113262784528448) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 1144006672785080360) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 8707718961494147710984) (lf 1630359) (lf 1630359)) (lf 2056437)) (node (node (lf 122056462221454) (lf 113254932512784) (lf 122056462221454) (lf 122056462221454)) (node (lf 136351858475160) (lf 9372062977818008420398) (lf 136351858475160) (lf 136351858475160)) (node (lf 876647) (lf 101163660148756) (lf 876647) (lf 876647)) (lf 3457327)) (node (node (lf 26940786647049) (lf 711652307498156056) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899561) (lf 1062939680603734052) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 927828389891768350) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523123217) (lf 134154579607668) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114405) (lf 8707800049377184710706) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035389090457605750792) (lf 1008922877850550356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93694038668630720082395158) (lf 136347495333932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885013) (lf 738668412804562958) (lf 16711885013) (lf 16711885013)) (lf 70927023808609)) (node (node (lf 319523) (lf 112155286732816) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 1008918473160097844) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315726437) (lf 9002758795676143108132) (lf 7315726437) (lf 7315726437)) (lf 3408183)) (node (node (lf 128104447402121) (lf 83566373732376) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 116009482878996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 6789194546121779052586) (lf 16846250155) (lf 16846250155)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 1144021518340046878) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189365801) (lf 819741997895434270) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 7010501413119470108680) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 882809989159747646) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 954846689523597328) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 1117002666804314156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 936838887815544852) (lf 1007691) (lf 1007691)) (lf 3326223)) (node (node (lf 15302197413) (lf 112155286781968) (lf 15302197413) (lf 15302197413)) (node (lf 140200551833759) (lf 9150593966940080570422) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547845) (lf 792723702961012772) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 1400875) (lf 83567179104280) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1004407181514620964) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503516619794991923246) (lf 8560118005998136262698) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 13086703632) (lf 1138821) (lf 1138821)) (node (lf 1351139265060642852) (lf 1116976278525181976) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14027432139) (lf 950363986388828202) (lf 14027432139) (lf 14027432139)) (node (lf 16040730801) (lf 8707664940288851722288) (lf 16040730801) (lf 16040730801))) (node (node (lf 1679499) (lf 1008913531129298998) (lf 1679499) (lf 1679499)) (node (lf 92487031301390908245950482) (lf 1008898681950535720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777875) (lf 8560081958509419560968) (lf 1777875) (lf 1777875)) (lf 1121531563521933496)) (node (node (lf 118757524684936) (lf 900812289282998288) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279119897) (lf 1008901980485533742) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826975) (lf 828760191729549332) (lf 1826975) (lf 1826975)) (lf 3227943)) (node (node (lf 1384489) (lf 954876376337989648) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1144026463994478656) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 8707718976887310499876) (lf 66527500509225) (lf 66527500509225)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 136347495456784) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 9150593950447406153752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 122607358705712) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 7231952437086679138354) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 139651063988288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 95661806960684) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981)) (lf 2089087)) (node (node (lf 999903581552427150) (lf 139646432804880) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11584834533905444192282) (lf 4295442484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892581) (lf 1044942872669356052) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 31339370061833) (lf 7600770210677578252312) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 950349690455752712) (lf 5302198343) (lf 5302198343)) (node (lf 9150634525732254580904) (lf 9002776811174164250662) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 1144001175226777630) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 738665108095533064) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 9003074055346641010738) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1144050657881211000) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 4295442476) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 801718807587864590) (lf 15101272217) (lf 15101272217)) (lf 3162371)) (node (node (lf 29140078370853) (lf 136347495333904) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 1117015860944044084) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693637) (lf 6789167521225479897124) (lf 7315693637) (lf 7315693637)) (lf 3522871)) (node (node (lf 101716168319113) (lf 918817891967926296) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 14966325268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639370194860933196) (lf 9002803834970951778346) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 4496818220) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622097) (lf 1008893184392511518) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 8707601867903835865096) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 9003074061943710777406) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 756691601501437968) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 1144026463994478636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 882796790993436692) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 1368103) (lf 136347495383056) (lf 1368103) (lf 1368103)) (node (lf 139650796011678) (lf 116553870213178) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 7674647265562168016932) (lf 1892455) (lf 1892455)) (lf 3375433)) (node (node (lf 90067113590792198824411146) (lf 1008889885857579032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 1044957720103157796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718439) (lf 7674701312056231444522) (lf 17114718439) (lf 17114718439)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 109955995164688) (lf 1204359) (lf 1204359)) (node (lf 61026184060971) (lf 9150485864056349065240) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432133) (lf 1062965521945559082) (lf 14027432133) (lf 14027432133)) (node (lf 15638077617) (lf 8707691961886615994416) (lf 15638077617) (lf 15638077617))) (node (node (lf 25840603766799) (lf 109964249595962) (lf 25840603766799) (lf 25840603766799)) (node (lf 16241836211) (lf 900812289283096616) (lf 16241836211) (lf 16241836211)) (node (lf 1777815) (lf 9002812823478508863496) (lf 1777815) (lf 1777815)) (lf 1121530463204868280)) (node (node (lf 118759605084296) (lf 1144006672784883728) (lf 118759605084296) (lf 118759605084296)) (node (lf 66524279021593) (lf 927837185984954414) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709958062288) (lf 1062947375842476052) (lf 123709958062288) (lf 123709958062288)) (lf 3162411)) (node (node (lf 57727112241189) (lf 1008922871206674448) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 1008922871206674496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 882795695508586532) (lf 16712016103) (lf 16712016103)) (lf 3473751))) (node (node (node (lf 1351813) (lf 878288798956634136) (lf 1351813) (lf 1351813)) (node (lf 131403519221931) (lf 756691602709479454) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125297806) (lf 122607492923442) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 64329148440629) (lf 9002839868166017318962) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1140973577) (lf 927853686511222860) (lf 1140973577) (lf 1140973577)) (node (lf 11363716797751741530132) (lf 954858784151683116) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510288969) (lf 936823497874341896) (lf 6510288969) (lf 6510288969)) (lf 115457138711704186097745982)) (node (node (lf 4362330129) (lf 95661806960656) (lf 4362330129) (lf 4362330129)) (node (lf 1564735) (lf 112155286831156) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1099008059235991572) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 97318121824421) (lf 756688303235072024) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 1004403881100640264) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 7674674288259443916838) (lf 7449960491) (lf 7449960491)) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 878301993499017246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 8264925058224903012382) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 936823494652624904) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 882806690624864312) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 783709901133381648) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 113254932676652) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187708924056) (lf 8707718964792682594318) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3293443)) (node (node (lf 29140078338053) (lf 900819985864507408) (lf 29140078338053) (lf 29140078338053)) (node (lf 69823216705567) (lf 1008906378532044854) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778560549) (lf 9002776810074652622884) (lf 6778560549) (lf 6778560549)) (lf 3440955)) (node (node (lf 128105521225897) (lf 1116976278525018136) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 1004396186398179364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 7231925411090868355114) (lf 1941739) (lf 1941739)) (lf 3408249))) (node (node (node (lf 756688309476966532) (lf 123158389325868) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416572945) (lf 927828389891932190) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974708232082422267924) (lf 6494001586253917896712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306077753) (lf 8707800059272789360708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546503) (lf 819741997224149008) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813353) (lf 1008922871206674476) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 855777391849848852) (lf 2056395) (lf 2056395)) (lf 3490073)) (node (node (lf 88859811084653856798556166) (lf 116553870213136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 70922862583857) (lf 1117015860944044090) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449927719) (lf 801730902215770148) (lf 7449927719) (lf 7449927719)) (lf 3375437)) (node (node (lf 129204361715851) (lf 8264961083723387158552) (lf 129204361715851) (lf 129204361715851)) (node (lf 1663051) (lf 1099000915631702052) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7674728333653995716650) (lf 17114718383) (lf 17114718383)) (lf 107212584542232))))))
set_option maxRecDepth 524288 in
private def p22969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240268cbb18aa176c0fd85b88bb7000c639820b0b733c546454419853a32540018c73029a008c00c802701a2317c01985b9053e14ec2a2862d0c6e18cc65e855d057205a4385870d0fb61f3c3e386f70fae1f640018c730572157420c8cb91e0a176a20cc00318e60ae40198bc11786039423a8477196610641da47d9800631cc1058207191516e60018c730e3e1c4c640814d0a5e05f40bf8009009a16e462a41f7829a082c0fb45b98b72000c6398c5f01ae008c64a8bc3053e18dc31a8633197a0ae43ec8cb914d6079c54c8a9b040e322c2df8cbb04be32b41ab813114791f662dc85bd0fb22ad61048c8a94d7000c63982b90b7229ac1048c8b0b7e183465d4a6b800631cc0a685b91786081c64585bf041632ec0fb825f195a0d5c1ac86c7026229aa3ecc5bd0b76322c12b8cba8db7000c639814d05860b5c640819902f91b6600f829c8d3f0b6406b82a08d2f0f7425985850b6d15b626684b285db000c6398285855a317a0e1c633053d06a604580b4823f1a5c24e869e80071f6400181c1194606a464a811f195a0dec7888ec9158d047e2b6828500060bb43ec81c3196e07046518f111d9232fc3408acf023e3a5c4e7456d80061f640e18f111d9206a455a825b1e2d003e0fd800f0a690a16001856d191606a464a821f043a32ec62a858b00ae3a82001c7d9032e3c442b68c8b190206a475b8f2103b232dc2bd8ee91e4a1b6439a8c950506000c790828505aa3b12142c1a9192a0df46564003993632043ec81970ada322c0a881a91d6e3c840ec8cb70af6000c39086db0e2a05fc00580010e3e1b6439a86f51e223b2464a8283050a05140708c5e800732043ec8f2103b232dc2bd856d03523adc64581511e22065c7648f29066a3b1c6568f2b0e261b6437a8ee903f6000c006803f02ea317c2b9857101ca3c9c6594ee98ada322c2de8ee89e5732043ec8f2103b232dc2bd856d03523adc64581511e22065c0bf80bd001231540fd825f1e393ca60a881f903ee14cc004800d02fe1cf414c4f2788ee32f2792c1510e261c7c0bf800903f53c8e2a282a29e4300fc790432182720c82790c1a90fb207ac2b381749e3f1fcc3ee4f1d8b7e32ea36bc6d700253b1e7888ec9156915b62b686258ace3aba2b6c6250ada1f640d481eb04a218a2312c7d903523b1c64081c3011a08142e385cd0c493c6e0a782c7052915b62b68f198b9a3bba2b6c7d903b206a4312856d0b8e05d400b82069e2f3b843124f158b9a024412b82049d8f3c4476481a9192a3b1c55a4ee59dca317a789c14f043205f40bf82cb009a32b41298c549e2306a464a8eaf0a7215b465c820d1dde322a787c5cf0a013c363ed87c69e17030c62a4f0988ea11dc6598f07871a10841da439f8716156c23b839e8833106428047d9807e3c1a380c7eb0e751b9637287008dc3191c07286e10fb13c16323840f1e093c1e0d481730ace15b43154f0588ea11dc1da8cb29df70e341da4ef78f9e1f5a776c05703213b267738eed19463bdc64d8ec9197a0adc62f4eed9dbe32f477d8eed19353bbe04682069ddb3b147768eef0586076465b8cbd0aa20704640857b032e06a464a8c8b1d6e05f438986d90f8600fc0ba856d197208342ec4f038fd61c4a777c153193605447774f018ada05ba77fc571007e05ca77ec17f009a315277dc2b118bd1b7636e87169df31acc65e4ef78552317a77ac09104093bce2b8817488770e3c02c843b0b120f0a778c5bd03f1170e2e185c50a013bbe6458eed9d5e14e429d82a31dd7008c1034ee999723b8601f8ed69da315c4319817500320a820d4ced11946317c0d482b71dc106a60d481bf1dcf00fc0b64ee581aa0a4a771c6b319713a8e1128c8b043208bc1168ea2835306a4770ccbd1dbf15c4757c03f02e906a664081a9196e19260ea8eda83533b44651867f0aa206a42bd86490b311f561c680430ae60eca324ced1194619fc2a88c5f0f7a1b6c3ea864908ee3aba76ec5c7040d3abe65986f980863aba370c6e10df13b6e2b3816e9db31fac38f4ed78ada05d239ec7150fda1cf276ac7db0ee13b4e31982a29da300fc0e8816c9d9f010c2b981709d9b1f6c3854ecb8ba202541034ec98ae218cc151801902e93b1e110822384463a8e62a8cbb01223a8a762c29d053e006429d81748a43132c29040bd82a20134113817e817702ec00e80bc9d8701242bd817e9d8323cc470864311dd2d365c58a1f061e2d3275fc499092e02542804ebd8fc21f8c3b44ebb8922043a75cc68b07b61f943bec7d30ef93ade6408c950436322a75ac1a5033231d2759c51109aa148a63cceb318c60ab463c4eb385620abc62b4eb18a263a9a1eec3e907ba12ca1fec57b03010fde1fe849b07ed3abe2b981748b93172c2e485009d5b136c08e4eab8fde1e4a754c40108293a9e1dc84409d4b100c2114ea38b9a082208fc32709ba047208ac11f093e04522ecc5bd0bb13a8612e81949d3f0bf41a08e9d851e0b4a74dc07d07f13a6614782be966b2cd4547cb6b151e04fc4d24b6b8286052c4874b35950a2e940a0898289c313845428ba5027a285a270ce99151e04ec51b448988d61224270847c9403280459a8b6b06022d1a500ca1714020bf44fc4b35861e0c1c59a4e998292050c4de4e9798be04246514c9d98c20ab464e4e95811e1402749c14d02cd) (ReplayFast.packedGroup 6 0x32b410c800f1936000c639814d047e09141258c8b190231540ac82cb009a1c8c36e8182817b1acc65c8007195a08640078c9b000631cc0a680e50fda1c840ac8c8b047a08e462a8c81009a0b2c0c187170fb61f3405e4159829a0cd41078ef081cb001c65682190f9602f60728cbe8013060c00481fc800f08640018c73029a02f40cb81fb1916001c105820f02b6325465c8241048e09246408c551976066c0cf804d011216fc2bf8ca3196e05640fe87230fb61c5c3da8183058605940078c9b000631cc0a68cbd045618bc29a4159800631cc0fd8c8b000e083c65c820b192a02f41208c81033e32dc1248cbb0afe16fc1238c55011201340ad81590432003c64d814d0d6632f4317822b0a6a1ee43b2871b0dc6060c1488012845715845e08389071632cc210804107620ed41f4848483f702f40018c730476093464a81991901001e05e800318e6053400387db0e4607ec64a81991902096c12c83fc800f02f40cb8219001e326c0018c73029a1c2c38b87b50fae08ac12082470492320462a8cbb0336067c02685bf0afe328c65b81830586001c0b28cbc800f0534157862f000e05aa115c7d70e1602f40cb800318e632540d681990362328c6408cb7001e326c0018c73029a08ac65e82af053508ae16e81658d1e0cb205ec00318e6053405e8c810482093412d8259192a322c65d8c55041608ac39187db0e16171a05ec00f1936000c6398255191602f465c820f02c90a160a6870b0e2e059c000817a817b003c64d800318e602f40b2c28504aa322c0018c7302c605943838c550fd6097c1ee8cba817b0954645800f1936000c639814d04163254123824918aa32ec2df857f017a1c4c38a87eb0fda1c1c3d9862d0d6632f42ae862f02d2001e00385348c5b003c64d800318e60abc77c4255801e326c0018c730476095464a8cbb0afe3c4c2e6c7130fd61c1c2e382111479171e0078c9b05da058a048c091040111d62e38202801f003c23a8ca3197e3a5c08a838313dd07ee1248f1d000631cc0a68219048e07ec0448c5482c7000c639814d0db6058a2dcc5cd040514ae046820088eb003c651800318e60acc62f43dd8b7e0f7220cc57b0c2a32da1feccbb18aa08ae2df822b011207ea10fc2430b0e07247764165809a089c0a6841902fe14a42978165043e0ff220cc14d0e261c543f587ed0e0e1c840b2852b07fb022411381fa87bb08a42bf8f24877b186c65b42258a5e060a10fced90e0d03863d2877281a31074280400f877a000c639814d01c20b0c16a82d7195a320436d800f196e15542bd819f02ce1c1c3f587130c59003e07082db05b2003c5e08bc303be034465e86330d1e158c32a833309a21a5c24140d181a2000c10f8c7281a3038416b8c8105aa32b416183bd001e000c639814d01a20a8c7698cbd0aba089414dc5b902d508be20d8500844b15140018c73029a1c1c3f58713045e32dc2bd819f07fa05f40268219044a315477a8c8a845f1c1c3f587c90c2a186c65d8cb9197e15fc2dd822f01cb1ae42f640d181c20b5c64082d5195a0b6c16c82c3077a003c0018c73029a006401380d10536317c01983dd197a1064531847501ca1bdc3e7870d0fae05aa531c00318e619543478325196e067c5494419800631cc0a685390a9a158c0b58cb70e0e15ec0cf87eb0e2610621eec00318e600cc0a6855d02d61c1c38687eb0f9e1c4c37b80e508ea11dc65983dd0a72159465b857b033e106620c817d044a322a1eec00318e605345e08bc307660f7465b857b033e18b6751817c81c30ef4007800318e6053414f829d0a761524319801901a232f462f855d00660ae40b587090e1a1fb43e787bd0dee0394070847508ee0414659832f06560ecc33b819703be07141e28cb7190215ec2ce43bd800631cc36c8c8b041e32e43eb86b318be32f401982b914c60a7c14e853b0c5a03441de86e094c7000c63986d91916083c65c86b3197a317c15c8cbf0d622f0c16c82db05aa32b409886c707022d2459b835f14c91b665e08bc30bb73b2c0468f0f040d10660018c73029a1064104802301220a9462a82c3009a060220cc00318e6053410c823d1df90ef623b85da86630ef4014405d871611dc1ce400f992a000c639800f033232040cb82d7036232dc2c3819300b6017400f8bc117860a8429d863509661a4c19884db0b6d088e04481f6843f0ae462f400f84460b5c007821f0a821b640ca421f85ae0a7a10ec6b706e9003e11182d7043a1b64007421d84460b5c2a0829e801f325411182d7043a000c639814d1786064c0e68cb70aaa087c645820b053e0a74316863301ae32f462f80330572058c38387090fd61fb438f87b10e6e003c65d825b04ba32b409b8c55011207dc14183450682298a007c5bf0af2003a10fc223043e0b5c14f8545040d087e16b80230539087610c821d003a008c0ca85410549087610c821f032a007c02b82a518aa151410e8ab4843f086429f858b041232ec10f8c8a844732546408419043208841118eb6883332540018c73029a10643f5870715321f5c2dc81668faf000c639855d0fae32f254cc00318e629ae1058211191628f665c87d9811a3b723ebc00318e6156477146db800631cc2dcc03318bd10666408c950b7210622edccb300823c222dcc71f0e26000c639814d05861b6c0bd852f0afe)) (q (ReplayFast.packedGroup 6 0x4be28b812e8d8f145436346cb8a2a1b2a531c6a50e090a4e3358292947b00a451dc0f3022d1cee22a873a937f013c01e807e92271a6408f86670cc60c823f8c10106d604de28b81368263145c09847e7877612ca3ebc73907ad0a662228453089a2b7414c8ade8f9f13643e6c5b10d2904ce28b81328f97106434247c9807201fa240c46d0ca612023dcc6530c9a095a3dac6590cb62b9c56987ad8d4a00223cdc643158d1e5e2ef83e88f2712c408c478d8a260ee425943e387c612ca3b8cf0d0ee10d9e288836683f30edc75483d703f21e023c3cebd070d1dee0ad83868ef31aa4353854a8ee71f8c3bd476b8cc61a523aec5e10eb91d8e2f382628ebb177c2a547378c021cda3acc44715e51d5e352875186e21c5a3a6c6890fba1d063f9850d0fe21af239fc6a30a1a0d6433086bc8e7b19a4193869c8e77165c033839507b5002628b836f00111ce639187768e6f145c0598ea688f711ac23d47358a22148a242c4cf09091b7e33286988027004c3d286de87bb11b41ee4733822a045c07c832c8e5f12bc08b47258f5e1e5a391c7f30f0d1c86332825b0e3f1a54149816a8e2f145438b448588da1212143c46d050d004623680108e33165c2628067076e113c1ec47178bfe1b22389c5e50d69199e333859f0d291c2e2d485e10c4512061d184808e0b145433286c6890b194424246ff8c1a1a5237ec76d0e651bde3fc86e38fa61cba36ec6970d090bc6201850085df0bbc25882f08db719c414046d981f2134408c42818a2a0a02290c5110a411a5e75587de8cdf0c44316c6430d091736169833b0b8f1d3c2c7c7ef0eb914ce235839508f114be3f9874c8a5b145c290c4d70a45147e3428f1f0e99106611287dc87fb1fcc3cd849487d319ac337854a87bb134424243bd8a22119c269851e876b1db43b541fd952a07f451d813f12250df63fc829b8fa61e320fec1fd152e145c54a852309ae0a6c4df437b8cb60c0c74e43699d2a00a21b3c4650a3d0c862d4854b05db177c35486b485c71f8c3a842cb8cce0b16331854a85370514489415b82b61fc214cc4030bfa10f214ac6ad0d56152a149c4710d5618e2148c46d09090a1e1d08480850b11b424042838f5e1eb2043c51506e217fc3654085810a0054043416b8b5205aa12dc6650a2a192c32786a504b50a0635286c684b71b1412bc5f10bee152a12ac4dd0231094618082d282cf13740b3424f8eda1d5a11ec4d90b621a72115c7a7044b1fcc3f842238a1a19841a686bc83fb2a540a5891283f71e4c0fcc7ef0ef107de3c987ef0df9064607a811882d7199428a859f0a961ab42f886c482cf03e408c41658c96193c2a541638f5e1c120aec7ad0f5e1f9a0adc7f30ecd05662888520825300dc0b340bd899a120a008c3a1090500362c7858d0965002633886c6800f014c0c84005800a32540018c7314d600240028c950432003c64d800318e6053400880e5017a32040948cb70362058c38387eb0e3e1cec0038299001a07dc0ac400781ca001464a800318e604a465b81b102c61c243f687370e0e1fac3e4873b0e3e02f46408009000e32b410c800f19360534299853103f2322c1288cbb0bda0a0c1a68ee482b3322c1278f0a826b1ebc37f412981ca00440048005192a001c6568219001e326c0018c730252328c16281ad06f6058c38387090fd61fb43b1875906420d9a094c0e5017a32040e6858701ca02f46408011000a32540038cad178632fc0618c5504ba015c65d81930d720b943658ad081cb003c1768c9a8023001464a8007195a0df400840bd800a32540018c730332003c64d8007195a0b2c0048219029a058c38387eb0e261cec0bd800b052500460048005192a001c6568219001e326c0018c73029a004462a80bd190209741278cbb191616fc0fc87210fda1cdc14340bd8596066414087390fb6056414240118012001464a8007195a08640078c9b000631cc65f812900221cd43f5871f0ec60da41b386b9059632ec64082510446322a008c005192a08641434009800a001c656800f19360cd464587d9001209443134009800e32b40078c9b066a322c0028c950432000c639814d19020b2c0cc800918aa095c65d857f0b9a05f2004c005001e326c0038cad066a322c04e8f1904d100160038cad001e326c00283350db2322a002c00f193602f465e862f000631cc2ae82af043205340728c8b001232041228243026a32ec62a808903fa1c8c3ed870b0e7e1ed414c8005002205ac29a820f0af2056a004c0e51916003c64d80bd197a18bc0018c73055e001c6568219029a0b2c14a87410f9e1c64392815d18aa092c65d85bf0afe00220aec089009a08940fe40e5801e326c05e8cbd0c5e000c63982af000e32b410c814d047a08e411f8c55190232ec165804d0afe0a5439e8182817b039405e415b877a32e20acc52d0a52053438b873f02fa057414a40e58a5e056465d80e51dc505662dd8ee2826b08e41228f1d191502f60038cad001e326c05e813505860b2c1628c81194609140e28cbb0af2059465b4135826a32ec1228419190104d62988007195a08640078c9b000631cc0a68bc30afe15e46408cb70472090c0e48c8b18aa0cd404481fd0e461f6c39f8295054e328c347832d0c360b8c65c820f197e04d40948381149102f63598cb901ca02f465d40e5800e) (q (ReplayFast.packedGroup 6 0x59c569828f09ba2b8456d8add072a21e433386ff075e2b9c2ea86a306b2104c278833a801f2b8477e863b05da07f456d8ae101b62b742298ad70fda21e426e81670cce2b1c569828f1252019c1d785e10a961de433186390d2a0a7430c801f0032020c00743af8d6a1a9c3bc83211dce15d41ccc041075d036e56b8503096e1fb443b8875081e17944948459147a065c56f8ae50d9e2b9c28a86a50d6a18ec5638141149203d4549812f0eae00243da833f01162adc5698201051e3ad423c847d07260e641cb80db1d4a02e400f804500ea3b4c08b84970a02105c7278de10bba07d436b87c29d6b0a3c18187910f323aac297875b0e961f7c1bd82bf057a1a1c06980f101be155474987070dae04940fa833695bf137419487931d7928f62f2892908b2140c25b81fd00ce28f457286cf0b2e2b9c35286b50c762b1c1ed831507263a9456f87190efa1f9434381410f6a292251ec92908b21fb443c84dd02ce28f4325829f1d6a03d4097811701b2013c0458099005128f656b8ac70fda059c569828f09ba07f42f288790d6a199c27c86a70ef20c8449480991dce1a542ba8eb500ce12c4256841f025e003c0278a3c9e13137419489129e0b010477dc56f07653be62f385fd15be3bd61db87c09d7b13742d983290d39326e05580af00511eae7648adb15c62b8428184b70f562b7422983950a121ea475584791dfa2b847648adb0f562b741ca8ae30a0612dc22985090f523aac23c863b0f4e08943f684dd02ce2b4c56b873f15ce1bfe35286650d8a1bfc35a47ab9d922b6c57187ab08b224a23d5c5e51d922b6c5718ae10a0612dc3f685090f4e1ea43d582251d561ec43b98f0508f20e4c7528adf076e3be45728ef5022a01841ec859703fa01d449484b70a0614243d382250fda3af404b814114922a4c0978c9b01713be63f6887902ce3bec569825b1df13c165718ae1096e140c28487a7044a18ec77d8efd8f362b9277dc5e50fda059c35a8ad30d4a3be656b873f15cd3a9622e8ea49deb1fb417d868b0d0a165c32d81fd06462b4a778c061019d3bb63528ee98cca1b122d7c5af0a953b9632d8ad29dbb1374194811a8ae715cc77d4ec995c61fb4764807b00fa01dc76e89290fda3b9443c89290fda136c04b802901e6036408c832d05aa2a4c75a4edd8fda01ec03b807d0fda21e44948edd1dcb026c0458eb51dc703d40974edd8b621cf42f28463012e18843158029051603cc06c85fb0bea0a7c0b286350f9d3b66258811c9d931fb426d8ec7822e274e07a89d314913af63f680f51d6b05045244a3d82ce025c014847301b212cc331829e93a70504494460781ee28f2301c6070c060592221c4ad08851fb649489d31d7a3ad475983bd15ca2b6c39a852500ca132c222846515c22b74283879b0fd93b0e23685010906010420d8cb89d7b274c26184c915c63acc5724eb78dba11f275ac92913a6051c5714ea781d60c040874ea380820ec2215c42b0ff13a86058812e9d3b022c04d47ed88ca118456e8adf072a0edc3f684788313062433985909d2f013c040470385361c0a65fc7790a0132f62498684997713bc35d4cb99d2a026a659c54b081217cc21e442b853610aa1edc3db03f707ec23c4cad8dae1c1a248c49107ad10e62e484390819328e1db842899370dc41b58ae715a61cfc56b4c95888a1492640c37d084d31ce1ca847b0826317e3c2879497870dc453147eb8fd604ba27ac4f50ff52f062658522956b03ec0144a9b8ade0ec234bc69708f12a66201843c8a4f135429347f3880210a23f7c0fb01b11fb60fd83d68fd7027421447a380261e8a3f1c6a30d791f862b283b08fb7061417b46f58dae1bd23e9c5fd0fa31a9436247c58f721b123e0c401084d1ede1dc83f28f5f00f4241477f80aa12ca3b6c413084e1c8c3bf43218b3e0c8239dc4b90e75147617e8e988253157c094439b83463ad214bc1ab1d8505ee0a7817a82a7054c14b417f829e05fa0c1c14f030505f60a7817c87170e2c1cd439d87160e7223fc46b08fd10a6285842888fb11ac23e447988d611e2284c5090a391af628686bc8257143c09546bf8a1a1afa35dc50d0d751b0e28686c2885f142c217442d8a1610b2213c50b084d10ae285842a82d305340b4474b8eda1d2a27ac7af09e91e863d787a08de71ebc37946e98fb61ba23cfc7ed0f3d1dbe3f6876e8e131fb438447b38fda1f123c2c7d30f091ca63e987288de31f4c378471d8fa61c723cec7e30f391ec63f187e08e8b1f8c3a247818fde1e023a1c7ef0e851c9e3f787268eb71fcc3ad472b8fe61caa3b2c7650fa11e963b287c08eeb1d943ba46eb8f4a1baa29ac7eb0a691b5e3f586d68a6b1ec429a47a38f6e14d23cfc7b30a6913d63d184f4892b1e7c24a479d8f3a12523d0c7a109292a5e2bd8181829e060254ac02305451a7e319869e850f13341434a9381ea04c2360c50d0d811cf626e873c8e6f117c39b47178d4a1c5a0b3c32702cd02f623680bc8a471454291439f806a0e7a1d6c38d07590ece1c683b28c7311c431c40d988e60362292c5110a49121e2368486890711b4241440d872210321d7c38d075d0ec61c683b08a4f144429343c3871e0f0a21fc513087d10f6289843c8883144c22044438a26110a366c5150d991b1628a86c48d9314543644a6b800631ca007c00f1935) (ReplayFast.packedGroup 6 0x30c609e89c49823174c2a5429797c630c41078c10829f053c14b4bb98956126408b41b5977206d24d5c149135530b609d8a5297ef1b4451c4bc5978a26b40a48a52978b04ec0a189dc8f07158c2db41db898a1e0a0b8c56703b600ec0b84bbf839e3d025dec4a90a2a12ac28b8f3297732ee45e281af17ed2ee60d88f3e836f2efc0db8be303662ef20dbc1b7035a2ee25dfcc2d17d606bc5df43f187e2020a79ac4ab09320462617c4f909ee17d42e941b597c62ef40da8c2e98132a041ca8a7a980f3cd45434bdb86be2d720d0c1a1185a2f8c0cd8c06834306845ed81ad181106860d0819917d53d062c3805303253cfe0dc8bb89817015c0c6436586ca2df258fcb1f014224fa0d2cf3f034a2f6c0d88c0a834b06940cc8bf69e7f2f8c617819f180d3cf61a9834d068e29b279dc35f155d3ce61a38a449e6f0d8c1ac8a749e6b0d5c5be4f3386f20ddc12082f49e6301240c04f2f87a6166a249c04f016d0b4626e869c859f0b4424982ce9d2700bc7494f2d8eea1bb2795c5eb0d7d39861db844d085138e67308d271b0a0ab471c4f2985660aa46b14e619cc2346c1598d769cc30a9c1548cee9cab395415982a91af539566c482ad1c7934e669c8da305663982727c4cf0ca20a1271fc5f9077e10f26a2c40308ba178c1d38422807b0fb42b2803d076531fe25f844d0a11122e3fc87fb05360a0c213848b0a111e0e229878298cb31fc0d881a50372319263fcd45036a067c63f4d459a8a31a2714c54f0bad09be0f8826e9abf357c6d6820d1ad9385e1578d429b9b1acc7064d539bfa38a4105820d1b363b8473c4d4583563512137c26f1aa535f60e9816c96df2d5c5bf828f16dd355609086fb06ae3ca2690ce4f1bc2083c6bb4d179a2e348470b820b1af53486106820f1ac5345e6f28dcd04223552674cd171a4235f415b8ce89a430ad41598d209a2f38fc68b82b91ae138ee71d8e411cb619fc72a4e3b9e56394c33e8e3a9e571a0433d8e3e9e531d3c2c783369e4f178432986b48fc719643f14f258a0a1422790c0b1015a00a278fc62b086a188a78ec04309053c5e23185e50c553c5614086c90be20fa2789c4cb0e693c460598cac9e1f0a7c31b86350d8d102e20580288023133400845c58b8a1032754c041090532062f583b7080232043614c85990a041c67c449588520a6c24a40ff82623b9424f80ff0266120c045804100511ea604580b88f070e541db85030dfe3aa43c187810ee61ea41ea867b0a113c3635187409e1713fc2114f09893e12bc1fc4efd8422356277cc5450ca93b9607d81309d9319841694e9986ae03bc37d81210eaa058c0954e279c4e031c658472588fa1c9474c406d8b3601b43dfc6eb0f7d3b1e27f86c8956b03fc55a4dd58976131450d46fb81de1bea656c40d0a011c0e053870302551fa60258cac8df70d5c1bd42bf88fa1c9415f4489893e1cd21e5cdd71bb219ec6ea43c788d60f1c3c887991d560ff437287df021e0f2c343447f88be18a21e4c6c108321a221e3c46b091211fc1e4810f0df61b941fe87e9078d0f261e483d107fa1f7434345858a0e11f22c1c5850b0612ca75cc5710ca93ad614789669c9b179404d47418e821422639c0eb06f5317e32185071d6d11ee1ca847a82bb1a140ae85088e931184292424f849e1ff2392c7250e912b9e232852495cb0d641bd4ae38772117c1fd43a580fa0c8c07c8eac817b0e9405e4ae18bca3a923a0c7410f4d0b163e7866705892b762f2842295b713642d883f28027004c3878e9295af005c0404ad3897231ca381c70308592b1e351835d0d792ade154833a9493014c3e44a3d8c36047a1e3c3c70d0d274e2fe843c852b0a5436249298cb21a1243cc56910ef17042a5487590ea276c2618afe90eb12f425b89dc8fdb16cc08f47b58cb60c0c34347ab815a04ba3cdc3c30965003e3f68521001d1e5e0508ca28dff141c7548c5f08f10eb6330879d0fed0e4e2b783ac85331a9426882910f721b1425883af022e04640f181dd0c45003e00787ed05321344571848515ca1b3c57385150d4a3b0a14cc7ed001e1344571829913a6046214cc00f0fda1344148863b09060e4c56b87ab15b62b8c43c879b0f2e2b942608ac705f60c8c37f8ad30fba1f9432d828f0a5e08943be873f15ce145435287b90d8a1b2425884ad067e045c14c82d300c212423d5c79b0fda01f4571800f09a23b1a3cdc7ed001e2b1c2688ae303fa1214241829115ca1ccc1c9863b09820c54030879b15b6165c49484591d711e6e00787ed09a2121439987af0522120c2368ae300220f9c56e892908ae31243578cb8876317942f083b08f2f1944784478586061a1237fc7ed05f60c8c77286848daf0ee421e45dd80ea03dc08b44138bfa1b121d7c5e10f2d003e3d58ec9001e2b8a06dc49d0962045a007cadb15c2140c25b87ed15ae036c56e8453072a003c56f8ae50d9e2b9c352879b08f21e443ca852f0e461df477c86c50d9212742588671067e045c5638ad300c212441bd400f95c22b6c06d8add072a140c25b81fd001e11e43ca877d075e2b9439d8928875f2b8456d80db15ba0e5428184b7001e11e43ca87850f221d6c29781fd08a62b5c3f6887902ce2b1c56982ff051e0ebc325864f04b60a7c0b783ad15ce38dc6ba83590cc21a3c168819f1c990ebe56b8ac70fda)))) (q (q (ReplayFast.packedGroup 6 0x103c48d84db022e01ec77389331972055c60040bd82b21a2c26d898109ea19dc148864d12aa0c4405e898912ce0cb44ba828f1f25262628a80f90ce23d5205ec1590d1613d441a8677074a01f405e8f591c5e181a345c98102b2103c4c48e4b12360c6c7a7899f0d16190c4aa4e4b931226040ac840f1e9e267c72589670cb60c2436e89549c970c8c4c08e4b06222552725c9551312267c1ca840f0c86397c1c98e6c978303e4191811a8f83183435a46f78c221ad2341c6a51eb60dcc36344f592aa05644c089a709ea0d4c188812712ea048421f83d50ffa3d5c1da83a512660e1c287c279123513d64d386590622103c4c486dd1e9e267a247c377084f392c69a82ad1b350566247815909e90cee37b823482b304fc213815914223c4c509833b0a0e112c20083950f2e1e243c0841486770ef45064159884e05620c7c65902420d7c351818f08161fd43fb858f0f621a0c155833a82b3103c1de8461141a056422a8a13072a0e6474144f5891e109c7d0874911da13d43528677077a23a447084c5088e0edc1888bc111de3b0428383950dba11e432b87910d8a1c8c3e044f5884e1d2447a88ed08023c4c477846b0a0e2394287812109e93e86247842711cd391622584288f2f1154200879698bf3c4c5094331871e0cc2185c31706162cc23e0c5e70f81109e09d8427062e04e44a5442798be2f0435281390e6a1d24292894b12fe12744be84450d8a179c2134c5f824e04e4722894b0cb2317c789897e8d9b19c41b686cc9f3f19c43624f9d8cb60c243424f9b8ca60a427c9c29f1c8116163528f5b075e1ad2247c1271f26123a27ac6a309ea10fa247ca1502722602213c4010992317c32180dd091e16142138f9985361e527cbcf9716f20d4c5c04f97868a0d7c5d34f95824e3e4e09d89ba9f2304ec51c41eb8b1607aa0c9c00d03253e3e2a185490cea39d275bc4bb1d6d3e3600a809a987f022c02780b48ae7300c5eb82ad187d010e02185729f170e547c4c1f11c01183e30786c49f0f0e54504418f8cb21a8c1af874c831b1aa4103405b831a063c02d800c9e4b3b2c2804c6198c23c923f0c49d093e0bd21f2c3e50fc13e1621985009f0702842144f81809e01fa7bfca35072a2882630c109021a318207ec2ef05ee03f41514f7d9caa34ac67882eb854e347a174c2eb05d212ca7bdc4990a0115ae2b4856b090d3c9669581071949122e20084490bd6122c360457188923c920b9c57102e53de674a8e4c8adb144c1dc856c8d17165c28383950d153dde229845711d13dd6229845712993dce06e86430b093dc61af87e29edf115c22489968b23062c2c847858cb61e127b6c585156f2adc316451f8606147a7b5c63b07b93da6321847c9ecf07c419e45338c8614ca7b2c7af022d3cf6188831d13e12d861a5834516c13cde79e8f3714f13a3e1b686da9ceb0e3c23784b2995b008c2398cac9c8b2a1c50c8139130938be28a846d0d4a3a5251dc4d114751a2e25d868a9a63391469882b11ce9382e7a284d115372a6c1484607893e181a6ebc497094a045a6afcd5f1bae08441058e0a9baf38bc1078dd69c0f38b4747820d1c0d3d8e07980d89e03125c25281188f2712743c9416f9e0205bc2b886b49ec3128c23882a305e91cbe24d872e9e6f0d1479b4f4f89a23d3a7afcb530296254a7aec04f0072020a7adc6a50bfe1b127acc4db022e046403e832c9eaf3d5c0a1814b11fd3d5e4b3813f14e13d561ef856c951b3d5409f814b15193d564858143133d18b625d862c94cf3d5409f814b14cd3d564aa814311f93d4e26d8f4507ce045a1efc4db1e8a0f7c08b43d5887e1a8c14781fb8fea163c19d407383f60f52038c071000201ca34bc7dd044a10fa345c6970d15147e32d851f0df51f6e1b6867101f20c8c3ed485f90be00a27a8c0f700ee045a7a7cf450522194c75146dd898a141c1ca86430db93d3639a849d010d3be629c8ef898bf132406e8c5e9e9704041b581309e93237409f89ac9e8f09f41c344eb89d6102a23dc50708f53cde1a0834714e526ee4dd813f028623c24ddc9bb029623626aac28f1aa937561a68f3681f703ec097443f8da210fa6a6c5151a9913ce28184f29493071c5244d7d807635f20a6c4c91ba904a60a6812889031334240443f8d460d1c205c6590d790f06220843f0782102a2b6c46d0ad91b7636e84789e1b11341db84269d37140421cc09308711db6200876c9c3f10047304d4d88de0e3c26e8665096533562658284990719647864c6599d234b41538cf2873707c466a419d98ca06741cd8d4d035e320a6f8cadb1be208446e74adb8416083c70f48bf89b60e341c785b51d351ede33887b69177117456e48b9888a2b6c56e88b90892114c45d48b9917e113445c4add871a0e4456e4f4589a2120a7a1c6a50a2a36f61c8846f0a0135ae6b586d50da6235a6b5c8b50d9e22da64bc391071e274a0cecc65192e35ac0ce8dbc95b70e341c78ada915b1374237838f0cd21ede07c84b28b5f22b41ca88b089e712dc284433988be1eda19bc33909e60cda2d3c5a70b5d3d0626b852295d7144c2888f4115d62be42278aec95d7114422c8aea9e83144c2888933125e11344954f3f802a007404d4f07808215ac7834f3388aa2e222fdc14111cd17d62fd85f50a952c965918b270d9e2c92594c0a11651) (q (ReplayFast.packedGroup 6 0x1fe427547379d6626840808f4b02621eb44a0833f134625cc21f86d10ffa0ed429088ef063a0e1c307c2711261123635286650c1e096c35a44078a42137441786650a2a2a3407a812f0f5a02947de8fa10e41082612f862882b7267c20380a5131e056c7b78453130e1adc0a1890b15261cdc1ba415b92ca198436980a5131e14144b986a30e7e1d043fb848d05c63a7c4a9407781ee01dc75640d386761b0a052c15b014a268c4b9897f068e254c2f2893115ce267c06986d3134208244778adf1232350c0b7830d02ae0e1c6c78767064e089439f8964841305244bf415b92fe2b9c4cf84070d5e02944d189310bca25cc4a9897f15ce034c4d086a7105e0c8408f82fb133e1b4c1a38adf0e7a350c4b2838701c7056c39f40d3933e1b4c1a386a309820c4421f81490e9a2a343fe88ef0b2603d4549812f076a0e1c13682710c46097c4a040a5905e02947a889a0814b02944b287ad12fe2b9c54640a5926225fc1048ea312a6250413883090692179c415882d178217f431d8973132e07c414783370ebe1d843a282e30dc6147415e837b046a034c01980eb01e202940714ea392fe3a8c4858371152623bc7a68149133d3a8e0a1899f0c63148409d88ee880f052447742098d4a08244bf87d10d9212741b885231519082610483678d4a14543e884a30a0108264a086a5080a101c4bf8bc11dd225cc10487d112a6268424e86710c6224c41b38965053e07c44cf828f0daa37a21f4c3e90fa130462b0811e8ad70404098442186ba3bd2148c56b090e0a4421084cd1d451596237847109f613f460843b38aca0eca208c411079e0e2a5adcb5b16921b545ac4f339e6626027e8cb89089e2e6a7e7c01d002e01fa7e6c51b13013f2e7c0804f152602da7e4c55d057200cc0b44fc78aaa05a27e2c19b02d104de0808136852b17f41f482948663136c198802900ee0fd2558cab1139624740a28aac9f8719840778fc182421a8c14785cc9f7f013c3d44ab1923a2ab40a58ab08f0302cc3f844158f021052558c52115613ef63528e9b0d893eee16a829c9e933d240a2813b11f13ee67dc82b3055a39027dccd2f054e348a7dbca6714ca252c0a08b449d6b27dc470814b13dd26ee0078145029224ca4d8c9751d6a25522fdc9bb136217ec50a4fb5803e008c05c4fb3853a035c08b4f2d8aa60f440388f2d07153ec65998b0f02f22a827b2c4d11ec910561ca84149e5f153c2bd8f2e9f5f022c03f8f63005136f628b8dbc9f5b3e8461e4fab8bfa3bb27d4c4dd0d313dfe67582b11b19350e3de82791231173e23c8a008407173c10146f58bea188a071c6f501c52afe33086d30e812af67bf8a288d83350c73682b31b6510be360837d085d2aee1e8838a9573132455d89210e6a0ef42658ab90e922afc1ca8065157a141c0fc45d18cca3af2102c5d104093d4612d8bc09e6f118c2d885e50c412d865b08f3688f712e423d4c8189b63d421e3c4c7078d1b2e2238c8087b712e41ed41f9888e07e2221c4430d95178e2f1862a9f4f15842c0854a9f4b17fc7744fa38b4e07b27d0c47308e20a827ccc6650dbe1a542d9832a9ea713047a9430b861627bc18189fc9f270c4418e89f29f0f122c4be45a18b5616825aec35b16b916862d0854a9edb25e47b4c45117091f1635287c49eaf1164226897c8847179423184229eab190c3c24f538a063da23dec27d04fe07f21f9c5b507e50bc628982f087530ea4241476f8ede1ef222dc40308b61b5a7a7c1f10469274e201845d13a50cf619e87f486d3129407b83689e4f0efc259448b8a0a122a3dcc6a51e4e1ee412bc29304ad3bd6351874c9db3127476c4ec18f161dcc5934e838d4a3c9c78a4e4b8c7624a219ec58f06790c7e18f89c5062a27ba18fc317063e2a72717c02f0ab205a23f3c34b0fcd32f607c837695372a6c241474d8cb21d32503cf87140d0c6e188831b063a27025edc4190c592d861a98b608f97190c32c87cb087d2f063528712964f0edc22383d696230d6c59349eb809e00a24c4c41f07311f9e1a78b108f5f3a5420643df872a0f7c345c4471de914ce290832e8a3f075c773415d8982057227ac48d197911e61848311063a27aa1b1c36317b50f7e7cc83de82b30e541ef40bd82b2148405e441392960c0c4ae412b8802391205ec0bd027e04aa1efc4bb0a0e11e20c7c3231541058e33987e6825705640c784db168a04ac28a86a502c63b0c5cf416382b2063c26d8b4502c62de425d83df0a3e2da21efcb45025605640c783a5168a02f4555800f02ae09ec33886a50d8e05bc1b6828b1add04ae0ac818f09b6058c5bc8ba71f2e04aa0b1c63b0c860a445cf412b8d46102c3fb87b10fea3aac2c786590242063c05e815902562e7c25d8f6c82571a8c20587f705c61bec5b480f90ff6058c3d886590242136c459829109020e943268aab062a1a14246812b013a027c05083df1ea62c8c5cd85f50881063e5a2818f0d4a02f45c484c516f213d45cf8507072a190c23c87910a5e1c8c37d879716d22e6c338841289eb05642078f4e831f2e9c5c484c502b2103c5bc8f970d46063c20585970fea1fdc5558eab05c61bec5b484f5173e141c29944f589a2382c3d78bc0817b255427a896713020c2432d80bd133e18b43ee852f0df625d227ac95502b203e434583a509ea1a94345851502b2) (ReplayFast.packedGroup 6 0x20b47ac8b3116162cf41b387890f161e3c2c786fd001e07c419b894b0ee60edc32d850b11121c6454e8299168611ac139879d059a08ca1b3c44d076e398421683ff0bce0d9a0c7c78d014a148407a812f013a2a4c19f818f105a3d2c7ac83c915822d621e4c73b07922aec49c86f1089a106c730829b0ff2052c21f89488837130432c84ef09c61d021e4c73b16ae25545998b3b06121cfc3fe83b51e8e2b320edc5eb076e1004217418f8a42029407a812f031e1ea4027811709a23d7a0c7c41b03b61adc3c680a50a422a4c07a812f0f52013c08a811705f612d44a38b5116ae2c3c5a583c90b2e063c1ba494785f6148439d86b7014a2a4c19f850306ea052c4a4832312a2255c536843e8837029407a8931025d076e20d81db014a03d409786f1126332043d441db8836052c54981db06de25620edc41b0f1a029407a812f12a21ea44ac8957128e113402786d50cb60c2408b84d112a6140c0ed815d129e20ae31d8bc0883714845ac89550a421e345ab80f50f5a3d645a58b33061204bc0458b0f014a2d4413b844f14b22a843d48015009e375c20d882b08d1106e5a58b3b161e145c04d86a5159a080428081f10836374c49881df1c052a8605280f5025e2a7e7df811494b33d645a58b57065a302c5508fb11b7e165c6dd861f1b811e36052852101ea04bc26e8117009e1e3452c8b59105a1ea252cc78d153e20b452c8958953f03d409784dd022e013c05287a881ef2a4c35b80f706e929b63fd87fd05060ed463f8387161a09d454f49398296254207bc0f5025e2a4c12f82550652137408b816701ee122a407c6630f9d1e3635b80f504aa0ca426e811702ce04bc54983750916097c07bcf371eb902b60598374814b02943c686b701ea04bc0598375152502960528a9301ea04bc05680f70a2e064408b82d505c23d8c73a803900510296407878d0a421374052873b8da61b445ab40a589ba203c29080a515762d5a052c4db101e14840528b4b0de3052c4a640a5901e1e3429080a50d4625240a58b3a814b1e3426d84d10936203c07a812f0166148404e8a93067e102c3fc87fb0dc60a0c37889551292029449c84f3088a3dd44a78a991246179c1388f4e8de31fe437184d10936203c54980f5025e02b40598521013a0cfc0a58b0f16762d4c13b8a6d0de22b8c5a746f18a421fe437887f70ee603d4097809d0e76063c778811495c72cec587845d159a08040f88e0494db111422a8b4f15322b342f38f4e901f2a4c3c68521067e2d144a58b370d46059c5a386cf08161fec141880f09a2136c5a18b3d08b213ca407c78d152614845a280f5025e02b407b888902ce2d1c36784c1166e1a8c19f8191022e0bec19182d50e9a2a747b18597005201ec59e478d95c62d243d68ae314da136c07a812f101e02b407b878d16912b8e53684db01ea04bc40780ad01ee14845718b590f5a1e3608b8f5900f6199401484730f192b8e53683b909b603d4097880f015a03dc54985170322045c03d802908e63d8c25982d51eb21994560c14b12b129b6536880f8a422234407814b111129b65368ab908752aee0a5895688771eb407a812f015a03dc28b86a50876125c24e82f11f792ae607a812f09ba095408b83291eb929b64ac852116b229660a58b48934703d47a58f58934304bc28b8021004a3e3c7a580b8933f013c01c8fae932f31fc2f587a70e46089465d8f0c931f1e44391868a8b4f1a5434c85a70655110e7638442930f113c651497f80760452301c6031dd9172e2e5840c92e70d742f586a30d851b961ca845308f61e543cc877d0dca3aec1eb49658aa62aea4a0cc5507a23382498cdff07a2322a1e4c3510bd61b4432c83c88d57326c1298ee48877045c01c802908e6036414f8f590d5619ac259843b0d8903de07b8ea09233190c18b8eb69217045c0ee811891df03d40c881dd022d20be2838eb6905b0dc4549482b8a2a105c35285008fd7240c05e897a8fcf024c05c47af8f5e1f9c536834314b11f9e1a0834914b51ede28a87b68eff03dc3bf47af868a1f9a209c41313050f0e3d7850080ab0f8402a83c28e8b2c5452e835716251c0e07c80f506e50da607983688c5b1964316463195822b9c318852115722732318ceb31585183e10185b90d89149e2f986d6873b00b42a883d108ee0e743b7859c89d713ac6d185571b3913ae2af85591cfd10ae2f580a308561aea245c0f5025e02ac04d8039022e045426e832c88430edc38141fb851e07ec39f4407875e18443e8415b92fe13ac4cf8a8d029223bc549833f12a6101c4d086d5062202944d183710f5a25cc4a08965051e056c1c387670eb60cdc0f8893082b713ac546899f029223bc54980a513460dc43078940814b13ac4cf814911de2a344a9840713420c4426086d515260cfc052898f0a4e056c32c8f4b12e62504351843f0842122c3a087fd0b26265c22983b5130e0e1c26d8ae300fa09d448c440789d62a344cf814911de2a4c19f84071346059c0ad452789d6267c282852689d713ac318890a8e7b16cc34a4527814a263a246c48d0a4d148e2888523092e127424f8fbd025d1cde1db84010fd513ae75989a1077a261c262873712ca196c28880a50e6a1d244c78497093a127c26b8997088e04c409788ef0a160edc200833f013a3ef4075842913461e2c14d86d10f3a))) (q (ReplayFast.packedGroup 6 0x1ce25c8395088e0edc039401381be004c00786d3029624da06fc00f05262b54009878d160e03b456682fd01be10b454981f4885b13740c883768527004c076800f02ce1e32132c62b10f218a2076c875001e004c36987be80ef133c32889128027003c00986d501da099435280df00ee004c12d86a51b7a050c42d426580261b5477680ec8027004c5828eed0d4a09940048ad5001e2b6443f851501be2b3417e828f085a30e42e489391dda1a9408f86b505263e9a216c0df04ca1a940048013160a3bb40e180778f82047a009c265001e037c352800915aa0c244dd89dd10fe1db457f8acd070a03d456c828f0eae18c433b834110f621f428a843b025e2be4216809d038630e47088501012624cc05c828b00ee013c0cb801315d910b6352851505da2f0435a8cad080e0a74708426584ca003a210c03112c908a62d585e283f33d2400741f7872a07e206fc1f70452037c776866509ba0c9c35284210d2a19947ad86a514c60dcc6de825a88431a3c3e040df83ee08a475986a501be00245e2800e81bf037c195422984523acc0fb422983ee037c00789bb08421b4c4f083270452050c52b44219376037c00781f705f62c1c4ee8327159a2b5411481f594a607d456c422989ba03d4549812f022e0dd42108229091616c478b442181ea04bc7ae811683ef07dc06f832c87cb117c36b43db8a8216da162cf1302b507de06f833303ee003c36a85210f1a1eb4132ca53027e24ca0fbc00f03ee277c290878d160a1a9400487ba83ef037c0828332821f07dc087421d8b2e0f6a094c5211e91037e06f8129064a003c10e86db04ca1b442b58a5684cb15ac52a421d81be04a41918325001e087436d813b13c1087600786d10ddd04a610e8521025108761978eb3025107d633080ef06963f02094c0df032e003c0fa821d0d4a1b1c3388ad50e2e18c41a4887f1d060ebc78a8a630cd61b245828aff159a190c2a68ad51e1e2b642dc828f1bba391c72485d91d7215bc3e38d731c863b34094421d83ea037c35286c70ce2298c00786d5065e2a4c3dd41f5801e0bec3c68325065209940a4800f0f1a09940cb887d10f62c1c56a8acd12621434330834d01d60b1456c8e9f051e1a8c3a787550b9a1d0c09a84ed0246049428e82bb1d4e1e842ae802f0fd23a4a0e6c6b30c45037e06f821d0a66037c007821d039a0c8c16a82e103ea1b441f289cf108227841de87d30fa227544ec85e70f72276c32183df15ce275a1f2cf13001e0f94581836f027629421f2c00f0a4a11141f280dd027615e41b787d10bce17f41de8465149e292c20d8a4c87cb0cfc568836f0fa20ef43e98ac5148e179c5648acb024203a421041f5801e2b3c4ef8f13160203741f28b09077a2bbc0fa852487cb0dbc1f241f588c2119457d8af50bd6106a06fc00f043a1e3435280df064600243c783e513bd037e10e800f01be1b54076c14b1269037e10e832f001e1e340e6833f0a0a2b643b68aff160a2b3419780f515aa21fc007812f0876037c5768af9013a21ec43e8219032e0bec499801300ea1ea206fc0f51eb1004e2858643097611ac147865b076e113c06d87d10bce10b43c4878b0e86163c3d8879d0a3a0af419b87b501da03c406f81f50b2a004a3b6c6a50a2a1d662688ec28a0b08641b9421d86520c9410e8eb304cb210400789dd0da627847a886a51dda199412d89d70bce17f47cc87cf0a0a276426789d50eb2276c1db83950eda175435a421d864a073410c821d064a0ca47598265001e22247d589469113003c444814915f122264a98eed0bce22224a9c00f128f05245834889801e251c5e08888928f052449cc87f04b52226332800f1f321f3c4444759927211343ac493995da11245744889911205245764889899e05244988af308362bfa132c00f1d66052456641cd839a3acc0e68329001e0994444887593762772162c9dd098e21d45768e4f0ca20e8c17682c4926303742428afe858b277443f84b5098e21d457686510589222600786d3084a1efe0a489e0884b17fc77642658c6205244e641cd839a18c456186d5001d073621287bf001e1e3436a836d06e22b3443f8ad514a62b6414485ff1eb63a641d78d55013a188c0f781cd04c91efe0078b050f1a0dc43ddc14314a91e3e36a8c2d13b91e363c68b090daa2c1a3c6c6d10da62c123bac145126915e60a28936884b003c21286d10af2295429086ef8276277a2bcc36b0a5a0cba212c521065e0dac1b689e10276295a1f2c13b14a90b9620f83e48453116c145419389660b940c9414f8af2166c3dd8f030452053a054c57f084a02a42f787650ddd08be020822f19710a1626882848e3f1abc37eccb90de3105c280445b8072022c7ae824b0de2116c04d405d806a0172028c051022201fa378c2471f951bb63ba86ed00dd16762ce87bf00dd1b860e8811e8a1318dc15140d588ee00d406a862f05621b82272c50909ca28a2284c5211762052c4ca44e5828a2652217c0390101106e4c7847a8793051405289f686cf2ad425942cd876e113c2164233811639320c7c6650e3d0296052852101ea04bc04e8a93067e1e340c78b41168a2d1c1198299167a268c49842998d9e1304226841b1cc21c8c14d87a70ff21424272840a846714840c78b450f1a2d1c26080a5168203d4097809d15260cfc5a48b370f5a) (q (ReplayFast.packedGroup 6 0x14b4459881d023a0a94012802101ea20b42dd452d885621c401388b5071a150c29e83bd0e6a22ac2db85d90996165c2d78e84854b218c40e82a50a5a2072215c42b1039138e1c684f31e8a22c209bc36f026d10ae01381f51e86138c215452d8272148442444e3803600942ec809a885722d445b8659116613046b588b7085622fc08e442b8a8e0094103800f08a21a8c1c6801b0a7a0084455852d09c6140c21588b111023d141448849010205d40328c7b1932082c648452d8d461d0463f8997067e0d643d38881111e089414481850ec61aea1f9c38d071e134c23383f2810f1cd424e849f010e16ea1c4c71f1781097612e80b8823b051c4244027823a3acc01388b2823b04740138849028e0e221cbc59519d20aac1578f7e8713009c40e411d89ba3acc013801b004a008440e82a510c6145c07a8e75025e2a4c05c824704be122c26e801b00421a342d985b101060472152c1411165009e759802684573d1446740278456009c1c4813f1069009e115852d03ea0e5c28b88ad1d66225c0138549054a1b6c07a801b0a7a2a4c0978375111a094c123828f0a6623042f2887f02ea345a299ceb301ea04bc28b88ad0db62a4c1ba8835048e097c2258dbd071a3d144678507080203d4097809d0a6a10a43c484150a6514d66de83b70a6722f42d886b10c450e5e7598852871308ac759886a84570e341c483970286393c29a8869117214cc11584f28a67006c0138025004214cc43786a3068e1af439f865710be3af4456832710b23114186885c8a671374237838f0a6514d626e846f071e1b4c43785338cca1edc3414397871214b40a1883e87133d0c36b852d03ea0e341c48e4f0dde1ffc42b88510d460d1c25b8503117213cc55f87410f4e211432f865d044a14cc35f8f2b09b217a4421884b06d639bc1ca8397109a14d42f287c30bae39e2377c38d1c9e1b5c28b81f509ba22b407a8e750cae2a4c6de833f0d421bbc38b87398296056a38bc4b70a06052c41e88b9157d1bbe44d8895102612dc28184510e811b5e7a186d68db703d46a646d78da6052c41e46cb8202178e01280211e9616ee05c812e8b57051441a441b872a12f420d868b020e3b022bcc1450276201a296ceb3028a052441a43ad81d60eb439f451186de298a24ac0650929135614783411c6907d62d58579109e22bc2f185bb0af2213c45788a1068e135444981f51115135636584d50fba16ec2bc884f115e0e34080851111960c7432c84c90d0a18ec66a88c70c5a222a288c6690a21135636585bb115e089436b886711421a8c1a3843f0e7e1af446588930cae135429646d78af2213c09d88ae8d9715e442786cb115d16ee2bc884f115e16ec365c149119116ee4578f43119a1b442dd45e38276219a2ecc46515b915e62bc8521119116ee75988ca8af316ac45785d90af2232c32c85bb071a3d1446388af152636f419f86a111161af41888bda8af30e347a288c70a0612dc45788b91e8623342bc88670a2e2a4c6de88ad067e1a8455f88928bb3050c43345bb915e1b4c2d5cf43119916566748c6505520ab46c645118a22135473a4579828220a2299c6690a5b145c0808e748a3b13f427c84b28a0b2cb41a18b8089db387433e8e2c89731a0471040a98b7602a202ec55107a20172087c4b9021e11ea267c08b1f1a1ea224ac3b7072a100459387390851122e7268622885b3954695429386021c92127c09d025d07e61ac81f58cc2093c39f41db814a273a06fc1f901be003c2968eb303b6237449a873501d6196c264849f025e0274789815b08d6149422281f50e922b9c497892d0a160edc200849483b714b47598519052618c41a4814513be2b9c29681db0a462782149ceb30a5a0a4c183830913bd0a4e7a6829303ea14b45738f13085a05144ef442d802605144eb89db0dba273a149c6610cb62c2206fc0df001e24940a2852113a107e629081f881bf037c1498f410d4a00240fc4293801e148449b814513c1037e21685210526037c149813b001d0a4e2908f4b03ea3acc4d684c70e6a132c528874915ce0a4c5278a4d00ca07de28381f6885b10b424585211d66277a245c48b001d037e57380de8917148428c863106a223740edc5210cb2004c1de89d50e922b9c4ec89d70146076a149c51911f22b9c149442d885a003a21dc6690b660c9434e442d8a3218c41a881f51d6605143a48ae7126a249c497892d0cb21a8c365424f849e0946075828f04a10f561a683d48527004c49680bd126907d629083bd13aa003c0a2892a81db092c124813281bf146400989d71d6602f44ef401381be0a4c00981f501da0ef457841f5802607d40768525085a118457e442d8526037a0fac0df01da004c290842d03ea0a4c4f0442d992a004a0fac42d03ea003a216c13900ca0edc06f84c508761e2c3b983d700263c4c06f80ed085a0e541498b0288770edc06f80ed08760a4c52b443b80261cd424f812f013a10a4200842d81be03b40098ae715ee0a4e368800e83eb037c07686d1126d037e0fa80130a5a037c4ef8775001d07d606f801314aa07d47898b0083eb24d400985210e6a277c1de87490a4a12d45738aef15f6111457a8065076e1e5c1ca87d682b304fc007412987fa1e440ac40ed801e004c352851101da1cd429184970a02105c29240ed8252004a06fceb30025) (ReplayFast.packedGroup 6 0x9b40f2861317763064250849718360fd41e780cb122d05ee0be8c0f044205ec02682c884430884164417d83c20a2c10c824902fa15fc611435b983a15ec54b8f31009a2eec164c51d179500f62388473054500be38887a50e1e1bac0cd846d00820b2460e803d07662eec1e2802f0092043403742c988da01042bd859b0b320f1433f8efb1849002e005846d045900062368001045b157c2ac8c191e0e307a000c0010e2a1c2425182fb094a05dc17b815300173f140198bd28003128c17d84a502ee0bdc0a98c170592066c236800b0e021c1c0008a97030230742948fc5006e00bc60c803d177500060cd846d000201247e28fc71776157c60e803d1831054e1538fa11825002e60b82c9033613f427d800b02fa3cc410c822d17762f2c1528c3e8017305c16484a305f612940bb82f7033613f427d85310a4e304c0a98f1b001605ec1ae835b0d8e0a94539452789460bec252817705ee3e82150c4730541147601c846f08e6022c4f544ef892e3dea274c0d90051138e2728b9689af0f5c280431986322a8a25fc2df05c2147221bc513094210dc280449586e63e7c1bc40b5803e008c05a44898ac6195221ac325053d0976045843500ae0972233c7af0e8911960188f2c86af0d5c7e140d58ab60352039c50700e5110e338860e88730fcc7a844118aae10421ebc47307ad10ae16a829e88171024293420589f610e204ac09504090ff664b802687e722ec01343d984ee09cc00743d7894a3d821bec50715a50c7e25d8f5486370c6c18f436386a60d8a166c37d05990eb6085806e871b363c6c3867b1b190e260ab8c6d1b0e06ac6a4436b855a0ac46d942a58a2e14042528130849f0ac41568da48457394415c8d7683eb32a463182a9193d04de7bb88f108aa2872094cc9d18ed01ee26d807b022d03061b886090166110a043c6a50d9101fe25d846b0a160edc0944027804e021c03f88a5113a148409b407f845636f4352802701822294244822b004e0304452807f03ea211c44e831d11521b446de86a102620cfc20587f70f620e3426486590d0a18ec66a88a30c5a221a0fac22b0182009c4528f410a8601fc33b80f50a2e135c73a85490cea03d42f1411d8cb603ac1fe40c1804e227408e8027045601fc0fa80f5152604bc19f809d0182227c14c8f431151030611584db00fe19dc36580c08457009c43041378276211a03fc07f010e009c452407f9d6601fa08ec149108d021e0138087004e205a043c14b113901fe4538027823a009c03f86cb045501fe0138087023a0ef441a813f0d9621aa013c087023a009c09b807f09b60ef441a846501830094010851701ea2a4c09780c11f1d01fe03f85ab10a504de08e81370292052c4014137810e047401380250042136c11580f5152604bc4d080c186e202e203fc38d00360e3c01084d307e6119c03f4087823a030409b824f1e82021c2bc8803027e20fa043c0250042021a127cae7004e07d41528521076e1464401884d10aa215c22784010da210fc05e87f9107e0a6c39a8429093e093a152c579098e009c0fa86cb0e6a1494789849f088a04bc04e82a5118620e424a88d0854b131c1db850b054a10a42748401118a224436883ac854b0a6c3fc843f028a20f209bc821004e030408e813f028a219442584d71e8203d44d040c1823a030445e814b10410306060813703ea0a9408e8027097e15c43d387231c3e08941b5843f02963d0c41e436b813a20e4051842b110a3d0c46b873f0fe2226209bc0c1023a04dc0a588248457050c0a58806826f04740608137004e07d40a48143029620e44018807107a03d40978347013a0a6209bcadd003611bc28a838881830a9406088c1004e234c26281f5076e047441a844f026e08ac1b587670ed21d6c39182250f621dcc214843f0e3213c427788d510e60f5c3ed889710563e721ebc88306863d9c43f436b906a009c469802500420dac44180b906860f64184889701f204fc097886a86d7119446983d7068e0dac44b830907b33d1c43f436b86d62a4a115c09d01423b8c4354137828a214a060c02711a607d41db811d071a103c223883508d2138c09b822b00ca0f4442983d90146030444182891c550f6641a81f50802009c469838d004a00847228ce1053602dc05c87f9087e0f5e41688d4845707d401388d3081e11a422384e3026e20d41c6801b004a00841158081000a220c05c80a3128108ae2238401076e08ac7c183d910d508ae262838d0f161dcc1eb839504550f6607a8269888e1cda09bc835088e100426283b70a5a14cc1ec87770e46089434584291f0610fc2f3809d014621ac46a8883026e0a241b88005177e09a2299c835071a01944298f45119e141c0398643111914b641a838d1cfa0e54467852d00ca3d14429452d871a39f41ca88cf0036008465b8f450101138e41a88d30036150c29e80210b6e21cc041859700ce32da152c11d004e0a9436a86d11e862352232c13f10d510ae469814110d90a9627188d2823b009c0fa838d0036150c29e8021116a10ac438881d023a0a9445580830b6e113c2cb8067196e32d423288b309c73d0c6b5446588ca3c4c2d742a59e860a9203fc07f07e90a9608e80271ad60ef4459411d854a207401388b503ea14b445984510a6622dc08e84e30f4e08943f1833f1525047608e881c8a67))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a29ec467096514d61db84470e461fca10dc52f0eb6086a13bc53504ee09f45614535928a09c449a416b86e203047728027073903ce193802709ba199428a85b10d1e05ac0c78471053a007c079879a8a6727dc17e89fe8a63256c1a1893a84370b3c10d833681631eac0588028881310242e942cd92e617ac05182cc8a530c9c3348fa889b314a426c86cf174114b61078e308a531b4c26c422988c608a226ccba30daa2eca26acb9109aa1ce45d644d58a42288c0ad8145172112862e3833688cf01642508501086e1f9a040c4d901010c6626a8318887b2ac421e84668a4f2d6c39d8b450d9e2d1a180c301061e0bf44e14301954a0c044e244fd9a4a36041568e3489f3343471082b11c21135618d830f061a272a23bce671ca60aa469e446f88de1b543698b2e88df2cb43688b2a86330c6c4fc8319168d119e5568aab0d9e2aba21ec6d50da22aca1f4cb7d16f21b3c5bd425784ae0fa21edc2b91c3101b629d83da809301242bd806c87231034277438f871e0e4421e8026885b28c45128a2b00e62872208ca0714090fee31385810c550fe630080270be90fd627f8e3f0ef10b261648ce687af082c71043c59bb2084470643ad9ac20bcc6b742eb8d661ac4175426f82ae09ba175c6390eb906c617581b0873b326c09942f78c8628220d8c1b11ac9096e01f8396830b03e40c2879305ed07660ec825a81230244097437f8d4607c41ae833d158d0d861b08cfd1be60ac46ed436186c2341c1548de686c30adc1558cfa86b71fb435981da85e7082c1068dae84b7096c6b342eb9be2355c1068d88859306bc1068cf0858f0bac21640e19f72038467a42a18d4e2a540c642678b0616da12ec25d04ce34341568e1084cf0acc1538d0a84bb35947948ce684b738941078dd084a70aac5f2422d807a1402110c2b91a1a082c67e421f8d8207b60f682b5056e33d20f6cd2f0572363a0f2ce5d1a4a0ae46c041db8c96193c2d986f483b307646cb820b1bf107661068efc839f129425182f280bb073c02e8d18839f0a9c1548cec83833b8473541bf807605b20ddc29f053a151477541b989f21ad20d9c20f1a2106c656d8dce835f341467c821119c906b67708d40834f13043c2419f853e070c31a8fa882eb096c0ba419b81ea045a0ccc2fd09a9046e2fd811b0332051c09c8a82833317ec0a2811a82fb1ebc233817d06aa0d8453a417d96ba29ba0bdcdf31bea19ec6f7417589b219943e641698c6610aa08dc5fb0236052409d890c8237260409e89028217146c0838a1c8213192c31c40e19b1e0aa46bf40cb851e2da2038c4e70b9901ae18b80dd0c8634b202ec2b31ae5011e00c808280871d6c3b3400784a60242000c00117ba001c0b8800117ba001c01d8ef3184a01ac60c8c1d08da128c24b8ee703ae2f4c60a869b08ee0adc33f8b54800f00045ee8043182a001c017c1d91dcd001e60e802f181e2eec0dc800117ba010c60a803f000e3b9c0ba8ef30df207045e9854d184a3064602805d0af61dbc2cd4043977600045ee84a5092e0bec5e9811b0216011c60e803f0086001c77989f1056e3092023c0010c4a2f72021c46d0942125c1fc83fb083e010a017c00117ba00bc77f8047177600045ee802f17a600b40cb81bf03a207546028c15183a01242bd806b18320f441d686e71e06060416182c71da2304a035c0010df22f72017cc2500022f740178c1503a201ac76d8c1c80d72f4c0008bdd005e30540e88ecf183211dc02384a5092e045c2508497008e164c1fc8bbb18320f442368107143500be0238bbb17a600b40008bdd08da129424b82fb0216046c0178197037e07546028c1d009215ec2a8867f073a30643ea83c50b3900be0238bbb021600045ee846d1d9e306423b89c7034e06ec6028c1d0ace161c0174047800235f45ee400b8aaa067c005402f8c3618542b2400b8af6166a003c46d001500060038001182a11c42398bd3005e0a8c60982ad094a3edc09880a5025e3ad41238107051607745dd403388e211b42b1868f0ca900be24b8734800f303c0038c250d66307c108802e800f303c0008c15005e084460f8033032e06c40cc81af183a30145dd8587177e001c28e804705ba099a019c06b006615740008c1502d21c3477b846d1e0e30642388bd308ee191c5a1862f182630a4215837f182d01ae2388473055e0a8c609404788e211bc2b08876806711b401b8f071831002e1e283d107a630644c48c1a80032f4c08482fb1e0200046028033177629240058001180a00cc5dd8c0f035a27040e780470d66307c10889ce80672f4c0058001180a0bec23684a5092e01840d9810b023627044fa8033184a3f2423b870f18321bac02381c9181e11b402083b305ca0f1460d80cb00e1011e61282fb0946125c60e869b0cfe27e2019c00b092e0bec252806102362f4c08581b3138200cc0008c0502aa1acc60f8e2f0e1e0384375817b1796011c05f806a82f7307c03084fd09f611bc23984a1092e015c0458029008230642088c1b04ba174c0bd821f183a0fe41e889f082f711c4237846d03da3e8c24441538292050c0ed8a46805f004c614400b85662f4a000c2fb02ee00041eb8152800311b41168001058e304c23882c305410006005802f0e0e3c0c000819b02ee0bec0aa835b02f62eec798857f184605f430a8c0e82fb) (q (ReplayFast.packedGroup 6 0x2b9c032810f0256264c4c183bd13160b144ab852111e6037432f847b0a4a1cd43c88461093e1c8c134899a82572b9c032810f0a42264c4d488f312ee1c0406f89830276243c39a8f4b0202132c2698399128a02440ad8f8b1315043e57380650256043c7898521029a244447a813b130905360ad85210a1a1964368894b1206239c36486f5077a03a406e83c712f1043e29085190e0e16bc3f58f1309920c5c0ad83c101ba190c32c882f021d04ae39a849f025e0274098833f09a62b9c26584b50a4a1484032815b0256138c47a8959131a1b043c88723080e1d244ce412b82b604ac368894b11ce25ec4bc86c108c21e4429a897c825704ac37a8418825719640ad810f025623843a088e88257056c2838659088a16544a4894d08c210fc3458950821f253c4b78f930f9501962908f130256043c50b83bd171601945738b95174212f40fb87491739043e095810f077a283462f8ae7141e115425d839513de190c37f87491421043e78984c902562b9c0a68b9717462d2418b86c101ba1e543be83bd171a019422a83950922043a0a6c12b15ce19640a683bd044a11541648b77168604e439a87491502127c5cc8131025e10041db82cd067e02742148b210f163d2c171825116cd0b26573812b029a0ef4112845500ca196428684c9072a07dc16483170d82190c06e8795078e1df424842c98e922d02112c65909922cf45c38b73062e1b0432180dd0a0e1e44392822516c604e43a48a7b170a3d2c4b98b1a829b19642868b75167e1c3c26a864301ba0ef45c183c701d603a45b28a7d1e96149458e8461059a2e3a095cae7029a051433a8a270a4a1cd4222849f0996134c0978a33143e02742308a2d08020edc20a812a829b2b9c0a280df029a1b4427283bd0e76131422a8f130e921afc51a8abd0dfe28ba0a6c14d09ca149439a8445096a132c26986bf146a2af437f8461145d053613e85190cb204fc78983bd029a1c24164831d13721b744d9414d8e6a127c78983bd029a04c40978399067e001c21782f708f20c442998f4b13da27d41ca8f8913c50bde32c83870ece1da411287b1087e0bdc342442f9f2610bc26a474186221b7232fc3c10da2197a39dca210da2287a36bcb610dad0b3632c82cc8e6f164c31044d79d96093426b4719813632e404584a5025d1c5e20f8f448cb703e41918118885f0e1c3b38769044a1ec421f862d1671008632d8021085d196e217865b002a013c2ad427f84fe0c1618283868e230ca412a470f967e0c5c5ca46f58dea239a386c13914c91c264d780bd13e51c1e4a780bd11f91c064bb896903f2255a185c30b14011bd64a5831713051bbe55a81308dd70d7c1ae8a5c8dcf290479d8aa6883326144b5894b1306056c3f184190c591b2e06386ca8dcb1fac4c1433d8d460cf236dca0306b227f236bc363180e2db2364c98302b6190c4a5468d8d1a240a1b1c3630d911b2e0838d0c873b3b941ce46c99baa29ba0d9c35303651b062648f7285ef0bdc4f646bf93f6190c51a46bb85be0cba349c62d02b50f0609d891087470e8c1e0468d86be25aa20ac4150f111a2e20084150fe919d633a8145027e26f233ac8f30cbf04ec48745af8b5e236232ec0c919951126098811a888f2e4c223845308922e1206bc0d70539191e32384e30da21b4c5d7465b803a2b5a31cc6390cb61b4436a89a68cb726a436989a4846700fc11944479712111c5cd45698ad230421f1c3af0fa1014e1ae8ba6807700ec0b940518d1a1a4c02883e300a5191e5cb8b930d9e2e5231cc983130a1b3c4c0463581923f32317c1ab0005184e0868eb48c1f0f4400546098a2e046a2fdc16b0235015e02b87a88beb0c6c18c8313142d17a605f80c50009163626e832a8af3080c362455f84061b22237c46f16490d9e28b83668ab72ad4097438b95560504520419389761bfa029c083010a13743bf403780a600e40c9400b8abe00dc1c5876f001506562c6819487df1c543d985d687c31dc41c5419380a2020c1f083ef03250fc601c83f0863b0c742ad45339e7a2d32287c7bd0a1e24ca183c533060e15e22f1cb93173e0e545c445d980723e022acc55917020d045b845d391ce283403389c48b8f26d422a89b28b7716ec58f809f014e25f22ddc90314fe028c52e40cb81962de22dbc0bd132116be47980bd11d5061e5bf8187165516064da89b9072a26ca164c907028a26d20d9c347120106be16481af041606ca298cc0914f901a60df811480c7018c48a806912f1018e032806315510f0622f85810ad90d2670d82ad1add0c261a485308437086c3ee423186121e1c7ce40a9846202a20fdc6a303f50e3e1c783c08b5706ac79741098cc604221d4c4d107510b9602082e48817117c205420589ee08122ceceed0be217dc7d5802702c9105628384148b3714547de40a9809a02a20a7c1ab029d166625b86e486d312ac1b445478a263e120fdc35903f50476264811c8a0b151c282459581ba246218ec311063a26ba2c0c4ad0cda32ca1a4c341069224f22b3c5130ce63c9a203c4010acd0ff6203861d07f9061e0f88b048207040c0c382f48af30c3c5994567888e328a2b0c5fd1dd115765c08b2d03e22c1a2adca69061e26f22acc34d068e2d7a058c0f5016204ba2aacb71156605e45964551893e12c434a4549864a1fb22a3c351068e) (ReplayFast.packedGroup 6 0x1941838099008200e423485b11e110c1e00d8f4b073a3b9414e80d509fe1ad4327810907f218ec5e180ff152601943138621013219242c9868f0b6200841838e39000a184c75a81071a4d0c1e203834f06860c1c2168145136238d21a7c5590687146c0a5814901c22382127cd931ce6083c6fb422b867a041c127822b1d690cf6680820f19dd093e083824f1d69096e12d83059df20264206425b89fe1ad42e180d10819035609884b1093e2a4c03282a50d4a1aa435386af05f20c2c197804104b6149c72f8e6d1c82035469742f98036169a164c6650cd20dd2162c0f905f1095e36883110ef610fa111c36b1c2e33d20d2ce331c1e082c6d9418b85aa1fba0a9ce231bea083473540e381c60c1206fc1af1a2e0ac46af40259ac635b41588ce680370fcc00d8025013502260448a5b16320d4c58a408981120d3c1b2408994f20d4453a4013868a0d0c530400f8026037c0d281530316145c007822302962a4c77180f5126e0dbc1b88927124a0a3c044893509ba199412b408981be003c0a5818b034a24dc1118a9306e224841b78925124e0cfc28b815300261304352821b0eb2022210dc2fd051e190c18f821b0461054e007815301bd09fe2608c82834b003c06f81490296050c46e88f9034a02240fec3dd09a2145c3578ec28317062c00782c501bd06960d281fd126a003c0a580de83fb07f400780df096e004c21f814b0fee1ec40b989228447003c06f8149029623720fec00f01be052c49341a5801e037c0a58927001e037c0a5814911ba003c06f814b031623e435180df001e052c25b86b700262a4c77181a50586088c1ba87fb04be02cc141892f0ae22ae479b892c834b003c06f814b02ce24920c5c00f0286037a0b9c6590cdd056632c86a302420d7c7b887f50fee163c75587b1156e3d4a06fc0df12662b340b98159031626ec4ee882d0c620f643d68ad5001e2b6400982fd051e0e1c3b387690a5e1ec4167817903fa06942e88b0484af3eb4352853c834b004c1bd831f09ea3dac044418b801e2b641a08ad502e61eb40ac417382e6003a0acc00f02e62c1c56c801302b22b5439f87fd076a003c1a389bb13ba3b8c07a8a93013a0dd40598af904fe062c0fe87111609062e5668b0715b2004c0ac8ad50e7e1fe414d800f0cee3d641ea82c915d9056656c800f160e0d1c009815914a63d2c0d28631087e062c1ec877a834b21d40b38b0483170c445664173827e294a054c35f067a1f8a044c08901be2bfa044c739001d003600683bb0a82150c29f85a1011213440d2853709060e940b980a907ce1cca0b9c6730c22164414540a98c420fe41454089801a19cc2688651083100362a08447001a110c151400d888e069407c8673001a0be40c5828a801b123400683b11e8900360d284470516091c11d85410a6e0fe429f85430ce6095c00682dd064e05cc24684d100ca3d141ee8e0b0d5e107c7618491011210f4293863902ae2fcc0628bc8811330ac6068c49189a2f3462580c5011202a2248c01315d6312212bc7c504ad00360d2867301f2134423682f5177a0032223c4d10cb506961ee80f908da134433981a5096616242c181cc834b1b641918173064e150c2a0853f091a13441ee86b3088e06941fd85a10e2e2a6a0d2c51500ca069421e8c4b186e300c10881fc888f162c2c3862288330c9c20c4407880e111a246c0f91ec911fe6508c930d72185c653447d856635b223dcf630661027e04f8b28850b13b433d84b882e713447678f1d02e60a1223cc5030b2905c663988f08077137401d811f0d3205c476c44678b6e2432230c5b108fd114e32c86868897372c0d58e8a8887011c51d442f897a11f2214c62b083e15d220cc5a50d35011e00f8046807700ec08a44159e6e16c41258f1681e713742ce86651f561b7c0798694880f3d5c7b643df88be0fda1e3c2fb1c950f0650b86cf143106ce0d9868c877b043436541cb832e17d201bc1cb006d0c2e2e7830a8677194c19d40578486015a084c6a7021103ce2cf80f2809306ac024418586460612110c2b504410ede2538466804f02cc0138c9a87571acc2f085df04ad0e6625887030d8d0896221837304490cee1d58486863b114c4bc430584f20c12043c6a5092a021a17bc13f12e90b262788986858b052c47c4201829624420fbc3470dd5064e2f5833b1e5505361a0834313c904e626e8190823b0194270410f814e08d2074c5b9012212c42bc407f80ca046a039c20104063afa032cf13021e019457385230a4214643a483bd1d6601cc50789ef11ce285c5068a11142612ec22a8395032501ce08e897912f625f4481815b0dca1b244c180e900fe01ca08ec1f70272047453f8a7b150a2a04298844b098e064a08ec13914f9043e789806515ce047408785230d4a14843a483bd02b623a440188e111d623b424688f30c860f7c03985e70b26165c043849507c6188c14488da821f04740328ae70a4614843a483bd1d66043c09f814c8327190c37f414d937a26dc4dc85c70b0226bc3218192823b05141de806515ce148c3a4815b029a3acc352813b08d6243c484890511fa190c360850b076e0f7c3c8811d0bce3e7c47f42699986335c1568cce80ff19e403f41f783ee252a112c5b90abd07de38689ee80cb3acc032414d8276241a095c1571add043e09f89b480cb))) (q (ReplayFast.packedGroup 6 0x7a2016ce9d0f5a0cfc144851709d2065401681dd1d2e074c7df839707722b841f582e8805b145c144833f001e1eb40ca8e9d0586022c29584e90baa072435486a7005a1be420f8621033207a4037842b021e083c0934199838a0b9c1cb406f832e13a403281e908561fbc25c80290c1601142bb806f03021c6c3d2822b019216ac31c8e09041e36aa037c059041e36dc1578db480b3353c67182b11a8d00b635384ff081e0b0c144852b032e13a403285d515c2121c78584231f6a1ea402b84df0c2e0a8c0228059097e06241b084070b7a15342eb87c30f8e3c0c76a86e9033e00b40dd84211a5211dc1558d1c805b041c016819900de11dc1e88a971b8d07263898e9c837734dc54b8cf6833f07d40cc8c5d0556316a0ccc2b705620e7c71b4195801e3a74207852b09d201942ea826d1dbe1abc38f82f1045e3ed47df80571da60fdc0cc820f033e18e423781950a363484156833c833f32446dc8e090c1e38020ccc3f70332367c6a88c7b19ea36ac6d38035019201220ccc0650c7211bc0ca851b028e052c6ad81f1140506562748065032a05145058a3904ae28da0cacb9b16f205565d38ba5059a2e22054c13f0a56145c27483750d4a1ad476f859d03860cbc18587ef058e2fa4117815509721bf47df83f70151055600a8039013207a40ca859a827f145c0978133093e1294258810101ae0dd435283d90fa63b0c74a85010d6a0c14253413b99fe0ab46ee4127991e0ae462c411d841e33fc15c8dfa821f31e4635410b83be078408a81c90c92003c2ea807f0a2e0a2430a85a30b6a187c2d985ad0a560f9c2b286b50a0208bc74a810f01520474080810a823b18cc76983d508123ed2085c2f50fc219b476186548153045427480650616070c05482c71c72042c63683cf1b05043e09784a7093e12bc7548441060903fe07f813281df256c0f8893a8153038427440878286021c0328f94814f0c941ad408781de01940cc8167001e13a40dd831101de019408e80a905a604ec1388087027e049c4b3863911e219c411287d3133202ec0538cd119a60c8c145408782aa0d1427482570622049c032813f070e067c2338767010e12b439585e7021e2662054c11d02aa06ec17b813f0242019431c80a9134d04760aa81f109d206ec18880ef00ca0b4c17b811d04fa143c4b38639134e04ec7b888f10fee0c8c3d886d90d25047617b815509d206ec1a2806504ae047217bc0ef00ca3a3c0cc42d380ca04fc4a141bb80ca049c5474199827e259a0aac14305a503be0078143033206ec07784e905fa0b0c093806505a60a3c09f8b3502361bec6aa874f03de17fc341842d0e860f8c24e84b10c76070c15e815502ae345c485891a837714840cfc06502390666077852100ca109408ec13f134d03be29082c3024e0dcc274812700ca03bc0cc8a63023a04ec4f4831b141506660328f9081df03bc1a582c300ca067c17b819914c62cac138818716de37440dd8e12833301945968bb504e2066217bc19f06960b0c274806505a60a3c6aa81ef0aba354c78783851c250b4e03282f6833f0a2c1a580ef04da06642748065033e2ed45c0855d1aa9067e35283990d8e1274485419989d20bf4161806514c62e042ae828f066e1d7c17182d3059e195c2aa819f0652035c0cc4521827e13a417e835700ca25d21adc28906b513a627480650a42299c5a2452180ca13a45a280a513ee05144aa450b88661882256c9d3095a1f4a27aceff0c92047a164c4b1059204c2274c4e909db029427689ef09da051c4a544ed814a01940a48eb489d301947db41eb8b4607aa024c55307a20122272cd151c360ac471944e3807200a2270c4dd0a2e03d45498ee306ea02ac05781191572045c194807b0a3a00a402880d90d2a198c21544d59dbe345a0cfc4dd06523b740cf869d03c23842269c34d1d91132e14f81c30ed513267e784a6898f09ec6b3447588ea080c35a44c5872e0c1c357850088f70484054401b803611ea25cc01b1e410eae00d83aa8747006c1d143e380360f8a1b3c01b06cd129e00d855a8163006c05843f580360fd2175c01b05d5076e00d81da8597006c165435b80360d6a0bac01b02e9125600d84e880ef006c03b426580360992248c01b0d55063e00d818e86d3006c1b444478036267a198c01b06610a5600d82948887006c2d0442d8036161220cc01b0c0d101e00d8cbe87e7006c30143af80360eba1f3c01b0ef10f6600d87208643006c1904165803605921eac01b0a9500a600d8028863707c46aa430186020bfc186831313f90c660fb8b11150d0a9e18d83191559094e1298be918860abc61c4253854e094c5fe42a7854e0ad461d43bb812e02641ce43b1986a082c600439d80361bba1bdc49909521a62085cc6d19d604540854137826e28921b5c36b06f638f41588e6886f70dac15b82a91cad0dae69f8d1f055634aa1b2c2b71abd0d4e01e809b1972008c2844351856a0ae4695434f8c6e1ad21a1cbdf17f608345f142c7858e0ab41598e55041e376a163c2c7041e33f41538cfa860f2fac5f382a917a10be64bf8ed684b702fc32e400b838a074463e800b18cd03fe00d8a93016602ac28b8f4b1dca0e7409880ff053a127c25284b101aa096c08483070b861acc17c430780363b947a5829d0a2e02ac059839d01fe04c425280d504b6) (q (ReplayFast.packedGroup 6 0xaec19b8ea70d86057c2df804b0afa1e8a052c8e7130217542f085e50bbe1ac44bd82cb0f9e25e4016837d0b320ffc03184ef0e79010e40d804302860b9a021c81b014a209c17380ad00861b5441b8eed087205d407984850bce208c40f88010836056a021c0ad10360b9c40287ad0eae003c11a881110160c2440a828f05fa07c4138833700860e1a056c81b05ce0ba441d881b100a0304056883681830b9c41d881b0da62b7c404816710222054071800e814b2014052883702f220ec40d80c110160bd440087ad102a20441738a93067e1b5426081fd02b6086c4064179814a20dc402881b05ea2004056c815087e1fdc3d882e7098207f40ad81731019029640d82e7100a02b417480c110162a4c77180a502ce0cfc04e8815102204e417e828f0652202413a8179059e1d4c37182370bce3bb2056c80505ea20045498ee302ce02b217ac14905cd0ba60a4880085cf019441942d380163b9a168cc0118061402166cbeb17d21402164c38d059236cc3408da8859319fc33e8daa858f344c1058d06840737cc1eb8d8c8147082c613409f813e297c0518a8a80630f4421080310dd9025604a82030a010a9e0118019013509fe01c811484fb17f41f1426787f2188a12bc06512aa0f247db42538bf217cc0b2423589da14645334231881611b4266856d0ace19b41d18443067108ae1d0828708461204326840507a9089679f87c883771ab40dd41598d9e0562111c6cf04fd038e1a080e282e71b440b9418f868e095a0c0c6a50e0a16740c786650d2a1b7c16a80f3030101460f1805083b70a240ed40178bf2005a0f5c1eb0c15018e03185d283133ac4023838e802f0efc2d18188802b005c00a80b70172097c54941f789b22e7a0fac4310b95072e0e582a683d3051c5d241e18dea0c4447941d38ac6099a0e4c37307e60dda02ec05d09f906ee28a85c91dd1067e67f8dfb057235620ccc131032b040406b4187823e163434a4181865616cc197412782b625e41ca897a8153049c47b408992d626141ae893e8027022418c81f70025009601280a91a160abc68940a9855a0f6a03cc0a900f105f627486b300dd05ee6b08d090572383a09fc42b1dca0a8a09dc69f0c6610ac098412d9ade345415c8e32824f021c48a411d98da317415c8ca8821700f4129410785ae0b541314103820633bc6d282b71b09040e0818d3b056a349a081c2b30572398a077c3491a29035636b848e819f35a470a82ad1a1d02ee0438c3080df088c6bf806f1cb502a60548d99056235ca054c2b9055a392203ccd1919da0abc69940779cf6366c15c8d3480af015c6d28d77056233ba02bc0571ca20ab469d406f8572348a030c517007a0a740118f1101f5015e15782b91a3500d601384a6805b3ccc22b831c8057019452180871555002e005810b00ca046c016802b022a3c043c982d103a6019408d800f09d22cd42ed805707ba00d4321804880af019459a81d3023601f403c800f0d5e1c7c74a8cb905e2124c02b805f00c225ac4be8979089a0a242dd839b127d0186274808706221b544848905089a399202fc065121a021c4c0405789d2019402b805f010e0c445448a8b089e36141078dec80bf2a0c5c48b9b0142113c66c8ccb05660cf202bc141029629d453d8459051216ec1cd8a5c806b176c01a4049951a056c5408141173d00d62748035009236346d48681043d012610782b31be500d6683820f19e500ae01a800b00ca046c19481dd1bae1cbc19181c503a200b408585d500560a7c0e186a70d6900ae0328b350236003c0248057002a00aa02bce951ec60da465c802905e2017c14480ba809313a435286af06ee1b5c213811d1b3219ec698402b801e13a4015804105120dcc0be81a90092083c09d40499b2231bc6ca8d4b199202fc024402d893200b201ac00b00ca046c0ee8dd7011a063476585db09de00b6255890a8017145c0858197001e13a403285d504da0a24295813f005a041454981fd11de2b7c19f84970936127425a84db00ae3a7420780611f6a3efc08a81d106463eec1ba86a5178208bc37e863b006a002c03b806f067a37841568d5a80df032403740779aba340c1568de280df0f4c232895f12da0a3c6ef400b9912322c64683cd001500d610785bd00de01dc6388a6b18ae31d42ab8035079a0f8471440778b7a083c03b80c901de26c4147851b12ee08c44b540778baa13ac6ce8da10bae1dc4210406f98d635d46bb8d7901921192030c33f013a13a403287d315c212e422e83750df23bec3f78a9906460a342f38115043e018431c846f00de083c0f883e902960e0c1c6818680df019411a872d0e62163c3798337019e0fa428d838302f62dfa02bc01500721ea408a87d306460dd2016c5d5051204fc045810b005a04c41dd839d0202035c26780d5040a142a016c5d5001e0a2409f852b0a2e042c2748065025a02a40168015008200e404c803f0f52015c03784870aea06640f483df064a0b8426f84b30ace0f9c21b406f8a2e1abc74d85470c41015e24b846d00020ce41078bf5176e2f3c5f8810707a210440f889e6805b1754007810b051202a4161813f011614ac0cb8e9d081e01bc01684a308e600f400084b90052083c2de8057008a040c0e88bd917ea15ec0c0854f07dd01be14482c9064a01dc11e85491e0a008476f8ae100ae) (ReplayFast.packedGroup 6 0x52c0a2802b0112272204ac38b1556051c4e280899526091c7714037806e116c1354073930a2e9c0a3814114322a4c54340718bfe1a943668fa50659013e473800711ea1a9403288f1009e050c3a888d8809f239c02788f300ca23c436a800711ea003c46f88e103c2021c47288d90f5a07c419780e91be9013e4738087009e2362028c7ad0235013e4708007001e23d447388e50a222f0c35288e3029a237c147827103e20cdc3b08729042a17542ce86b48087013c014400789d2012c00380510086048404381fb12b9010e0038071008601cc471814912b901ce003804311fe3b8c549807109d2012c35b81fd12ba0dd40ad80b304be140c25b896301121fdc3fd80730f620a0c200817318fe25844b48f3712bd022635b8007008623fc7718a9306ea091c12f895d067e0144351804b087e1af44b48657157216c40e687ce80e701c425b809d09d2012c3fb87f90ff61ec414d828302e639842b8896912be10544b04043801e010c02884e9051e0d64025873f0fea163c19b81f111f607e446c81ef0ffa0ed43fb82e3000e01c435b837712060bf407184d3070e0b3c05480e704da05dc56f82611eb2098c5b5809d120a180414c890880870144025873f0ff60a0c3fb87b1000e01c427486b700e6010c07a8a931dc60dd405981fd02b63d6418f84f3131611344cd404380e60144274828f06b2012c39f87f50b1e0cdc00781f103e605443fb82e30f6207e43308071008623cc260830315ca1a240d382cf01e215ec320863d0f3e239c38a80e302fd01ce02884e9051e0d64025873f0fea163c19b800f03e207e400380f711be1ff41da87fb05061fdc1718071090a239c0ad82fd01c6134c1c384f311b6039c1368445026204bc2d9820880a301cc472800700e21adc044890101ea2a4c7718051067e02744bb8375016625c47ac829912d90226043896a80a301cc47284dd000e1adc28b80f515263b8c1ba825f048e02ac55c8255022e01ec28e80510915001e038800712d602240a488e48113059c003896b010e240403884e9009625dc2608311001e022447281fd15263d2c0ad833f127a05cc13887868113001c039c071029225aa003c00700e6012c003808900e205240b3800f02023d2c04888df04e207c46ec828b001637342a44089800e12140398517001e13a4025815b02ce239c06e80891e9624fc04a81f11a1102260258bd480e70194010c1670235001e010815b00e213a402580071306003c32c815908f2240c4738a931e960cfc49f87e303e21fd43fb858f1d561ec419b8f53055218b2003c0710042056c25b84e9000e1a5c0b9400789d200840388149068e021c351804b11e6243c00780f915263b8c7a5809d000e251413b81f10326266c3d58073064609fc74e8e4d1d4a0e943ea8f0502f501ce4a284e9123a3b9c145826e804301c403981fd0042260c0a488f28043022437a800f0cb201c426081010a2e11b43518065009604c47a5812f067e025449f809d0fc61d340f8837f0fee1fe427384f10f620a6c11189290c76008414382311f0e25ea010c44508da25e4010802d1cc20f4c1e6897b12fa32241d383f505e1022603884e90292063c0078f4b04e2237a039c07109d206cc0398903121e05240c7800f11b209e4268865b015101ce038804b010e260c26087e3027a1fdc47387b107ba0f1c36c407180ca01cc03889a480e70194025898112ea0d1c02f800f09d20c443f1818f0fee09c43d882e3128618b47a5815b12ce07f40b8407180ca1adc025897500be003c274807100e63d2c4b384e103f223c2039c98112ea0d1c02586b7128611d413881f11bfa37641ba8549051501c6032804b12ea017c4c0800f09d201c44a181f100e62b7c478830f03f2259c0808325012237d2039c0651302250c13884e912363bfc145812a80e31acc032804b12ea017c4c0800f1e96076c4b380e31235012e35b804300ca18e404486d3106201cc4b3834d09d2017c00789b105fa25d4242815b009623c47718a9315be138400383751dfe1acc0e182471a2d012e3518661097a03ac038804a80e71adc032863901121b4c242815b04ae25d4007816711e20c3c06e80a5064a10ec0538073128607c467e40a5890a056c12b80dd0a1e017c08089751e96250c048828b03e233e2044c6b700ca18e404481670d6e01940448639014a3b8c54980f506ea02bc05581391572138409d807b092902964ae89030d6e019431c808912962b7c48a82ff06ae25aa044c0650d6e18e424288e712961adc032863902b6037405680890fda047c48a85a90b3e0c4c1f380a50d69022605688e71296056c06e80651302140c26186b70c7218ec357842f0f221d6c391807f001e25ac351851b01822574334823d12d63d2c49f81f10202024447380210112049c1c98deb021a3222060c0dd052502264bc896b02023d2c097893f011214ac04e8f6703e2000427882f1194625f2056c8e71296056c06e80651302140c26186b70c7202b431d842f0f321d2c17d800f057e0b044b5828f02ae25741928914815b019435b863902b6239c4a580dd05f602944c085030986206402186b5001e25ac350804b12ba19a419287cf122a021403181571dce315a025c0dd08d614343308359051e03ac39282510b9a191431f874f0eaa0b8c09181250e86163c09a87a10fee)))) (q (q (ReplayFast.packedGroup 6 0x1414540038096240c4ae80551306104c07886a512d60a3c00786831aaa19ac1d781ef03e20a7c35a893f00061352025c055130625740328063130203c40fe882d1dc6012c364896b127e0a7414786a50a2a003c07481f11bd200046f3851b0a023be46f084170866023c2064063930203c4352804f001e25ac09e828f12061d4449f835503e212846394055890a056c0788eed0bce10e47d5817501e625ec4be89790836013a026c46d08ba100c6a28e3f080d012e02580fb0032008c00f804d017205ac078404d9dca03ec23980b306ea1a9417882a680971eb40784037807e3a72016c157009900860258984801b18e422b8455005a2ea43688baa800b00142748289001a02247a58300801b0014053807101e213a40328289021a0bfc010811b02ce0032010c4e9062a01940e5808916690036537814116d1001600180a700e203c403282890112003430f802106560ccc3c085b1008e0012010c00d0c3e049c053807101e213a4032800f051202540ab8d851b1e18d40628c6d08b6331a006c0030042003401b812709d203b431086b30bca1ac42ef8061072d00de7a580028043000c0448289015a000c04480210c3a049c03880a709d2003c144826d010a018c6528cab18da083c0ab8c87155e08ec23f402180060224093800f014e01c407884e900ca0a242318095044a03ac1c48f09048604ba006c089051202b2002c08500c60012001c0a700e203c4274800f05120034122824b0c2e185401b8157004201540628da7089606fc00140559dce333a010c00f09d20a24053807101e20034300803702ae0924125806500422a0c5cd80a100ca3b9c04d40218512029c03880f1001a180401b86150c2e0924122823f0c2201940078141150e29fc3678451150a015401086d680ab093c7388dc3037e18ba01bc0650715003601b800d024e029c03880f109d201940078289012a046c59a8049017e055c321812b01c6111409c80a700ca2a0c30f861d01f213a4321800f02ae01c4078828900aa1abc05e806709de1ccc01c845b026a02942cb8bf50a01019e22284e90c8603c403284fb09ee105c38f864700f6141c5c485e300ce087205ec2d1017a105c5c941398cb2140c367815c826b2a0c5c480a508be1bf45cd80a1178d015607c82c91b5236cc5fe8bff1b621ad42cb86cf0d7213fc5c48d9907ca136c0b184bf00aa1cca071c065014e01c4078800d009200dc59a80bf09d2190c25d800f051202540ab812704da04d40718139057a0a340a185930c421acc0be86b91b61050e22987df0fca1c9c38e8213037a0cd406483e91b4d04e63a387430e521f7c10b84530baa1cda09ac00f09d20a24053807101e2019404a8157017e00dc59a8127048e04e4367825b026904e66d380c5199d04d61238065051201c40938037001e13a405380f1012a055c0068049166a04ac321811b1506029409a85e9014200e40c48b9a826b03e46668cc7178e314c35986af05aa044c01c86211d2a08bc7b1833103a504ae19683770dae360201bc127014e01c407884e900ca003c1448037012a046c05f815702ce0d8c1bb80e39b26366c31a80c518de116c66440378c3e049c053807101e201940078289012a046c0b38036817f2e9c0a08a86814b144c5e480a1173500de27481570dae0ddc5f68d9517de3604052803718de02fc0d58cc90486352a052cbef17da176a026cdab1aa206ac63d40479fa211647b4400d890a029c03880f109d2003c144800d02ae0292006c289001e029c0388127001a011c07880650432362c6ab85bf01c63604120824706ee352466382c30afe01340c1871b0eca17b42f780a115062a143678d8e81c7019436b86d90235011e23684e900ca07bc11d8239008e055c5f58d810dae0bbc1508f24808f10f45568aaf148211ec553400d85120ccc1ee82890666134419680471e8a15bc00686b30d5e19341ea8c2f1d85011e11c823b051204ac19984d1065a11b47cd800d0c9a0f540ff804701c612a42ed409b9f2e3322023c64d06661344196800d05461ccc04d822b008d04ae199848d0659049e1448ee6824b3a247408dc91d1a0f440a741239cb20ac46a041219bd234241588e0e81e3001c4c240e3865a0b1419940718eae038c258849d051201c4078410d814e0a24052891481ef001c48840e797d213a476582cd05421312053c0a70512039c03880e3093a12c4078c0650232046a071c5ff0d4a1b3434140a7814e1d5c07140eb89d2055c5f480890a2e03ac3f8822f01f613fc14e84c481d7090c4df838881cf029c071c0e30292052c003808911e9038e071814b000d038e0438200815b3d2c19540a780ca021c05680e31522003c35285ff0d9a29c4144807109d2029c18681570d8a29dc335828f053e05bc6b840e380ca02b408d86b7010e003c27480a702ae0a241368a77068e063c59a816700ca29dc08d84e906ee29c414780c11ae619240df8eff01b6061a060c4dd1f660a7414f81c3101e011a056c4e9014e0c34007815700ca0a241368757015e05147a580ad011203fc19589ff1416091c147818f025e28dc0ca84f51ae102be0328007134d02b60448a38814f019414480a7014a246a053c0a7048e02b45498289014a052402740a7815a04cc0568371014d02b614480a50151029e14480a5000e247a052c065012a) (q (ReplayFast.packedGroup 6 0x1ac4027841d01821ac402784e900de007405382d905ae0b6c03b81310d8e004c0168107040a0982016c00309d2019430d8067005a0312048c00b1d2102160e88ee1010902363578ef90721021627484e500560834091404f89d202342808085189d000e007804f0006001c025800b009e000c04e84e91b5e0acc6a04003809e000c04884e8813b013c001801d09d237d46c7820f1cd60246359821e809f000c00e800f1afa3b840a9800f1dc235f476f802b09d20adc048804f1afa3452048c4e9001e3b846be8edf00560adc6a0404f89d2003c7708d7d1dbe00ac15b801d041a3422015c01d1c1e3a441068e32800f00741d6809d0789000e07380650056000c09d811a8007019401586090a3e00e427480f30176046c0ee87ef01de010c0698133025e129c06182df1d2a001c02780030d4a0242015c0e70a3e00e42748113022200ac2ee8323038615cc07980d901f600a2015c0e70a3e007427480b100961acc015800e81f71abc74a40438072022c02140b1827602c2073c00f0a3e00e407484e900de00740bd812d076202741058c0301ab1ac4068835281a709a427440bb80ca046c7c084c881570cac01d832c80c3005400e84e900c202ac7068dd904220eb476f8eaf1c1e14ec0908d09027e0adc6fa40ab89d2027476f8eaf0a7602ac1068e911a82048c15b813f1cd502ae2748e3309ca345409f82b71c45027600e83ad05e614b2030c01500c2145c2748a931dc21acc037821f014e04fc01e8637053a00647bc4061802a0182048c149134d018677086b309d201bc10f832f05aa15aa00ac0650c7200540308069828a052c5fb8a3680c3019400a863909d202fc030831703d101860328015017e18e40f48065002a003c1f480bf0c72051c5d386590d46018431185e700d204047a5812f08de014c04e827303e2034a034c01d065e01a40d8406180ca0fa42ef85e50d661ac4055846f1e96018419780908157007413981f10795024e757853701f901a676f801d09d20cbc7628088802b003c03480650c72024c5498ee3002a09cc13d846f087a097c05582590c4603ec726409380d22a4c7718ee704660c8c311825f06e900567718a9309d2022c00a80251f7610ac00c86a71c9a1ad200acee3001e145c00e86b30d5e04ec311862b1e3e345c00a80010df901a60498edf15263b8c03482f905da188c78f825f1f7e07aa049c51715263b8c04986231e3e097c54f40938bca1acc35880a10a023a6c04985c5086618a200ec01d001d029e274821f05aa01ba046c4e918a20b4415c8bd6803b0074002852a80cf0c8c08d405d9e961214197401d811a063400e87d90d6900760538edf011a063427486b31dde3c642958ef90c46189c77681db00761a3c00e824d00ba3df412e821101ce0c1c26b830080bb029c7778ef9007614ac76f808d031a3b4c08c801900ce068405d401d8a563b2c046818d01fe017408c801d07e206dc05d405d89d23df412e805d0422073c26240a78d6602340c68ecb1e3213bc311862705ca120a048c0cb1c75018e06a868f020219a428b800f0d66192c357864f1dfe018c048804b0276029c68b40fd8c4604040978f4b1e3e182a079c4e9187a30041568bd4814f000405384b281ab19a434a81010642042416a8130815318cc07e81c2810f038c6d68d3f05aa043203cc1d50dc1016e0b6816f00321422015c3ad02ae00aa01dc0790076059c0e1403b80f200ec56f8efe8077003c03c8adf0076012c19380a900b6021c058c4471dc5021e27481570392298c02a86d7098d016e054808700f2192c32786b315be00ec025868f064e13740da819d00c6016a054cadf09ba02a40cd802a815300e40158ee30fde02c40138fbe80570194015408795be00ec19382fb00f213a46eb851d1dc6072453186d701aa021c0ab8bec805702a4015814b071503c60008d16810f13a401580f1010e1b4c52240f1955e2a945538357148100062748001035e0ab4078403b95be00ec07984dd09d206440b3805c8247048c274407989ba060429484e109ba199c56f80790bca1c4c77383e7009616a4214407989ba14a4176866709ba060456f8377009601e438583d502120306153829c80b302b402c81a3004901e60958f1902ce2b7c77384e9001e03040ec86b300f104ae5498a6302ce1b5a093c64d0ca60f5208ccecb04590226044836a821f043c15b82b519cd043e23e8d12821b0d441598e68821734fc1a88cf081f700e40f340f9998233141588ccc81ef1ea409740cb89d2019406540f197f208345f040538a0a2c8c0298b7881130224106836081db007c7a587a901f503ae005804a81d3077402540e381c603a472b82ad1a7d03a615c82af1a3d038e6d68cf1056235ea06bcbb903ae3cd205dc02b017626ac52040c58dce021c79c8a3e817f0f0450a405d8dae0ddc02e405180ca014419740bd823203e406b40b989d20de4009800b03ca39dc15a8d96803b007400f8f23040d025604a84e8815b043c63c8c9f0572316a04ac0950361029e1db812e814b13a41bc801317de310415a8c468143042c274409b81ea32f2044c08909f102561b281ae811f08346ad408981120adc1548e188113344c1558d0a810b140416882b917a901ee27480f100061eb4481407181ba013a033c49101f5018e002826680ab03c404380f68097) (ReplayFast.packedGroup 6 0x4bc17082d51d3a133c020833b002e121c175812707ce1724204404380fe00e600083dd17721abc3ac4011800200e40088009000e000c032863900fe01a428b805d017e0fa4026846f028e05545cd4039812e0ea423680db0e5e2ee42688419096500c6038815a80570a5c1a182110416308200dc37504a60a9428581328003001c07480070056019400180090062000401c801b03c6005408d8111064601d404b81c30929006e001803100ca002431c800f0002007401586b300721abc00384e9066610f40ab827b06862f8438f8e950c560fec03583ed003618cc76981c3003e0c8c041801104521952000c00f000e019400180090062000419981e3002a046a000c01d00561acc0d780070d5e000409d81690085000600e803909d2345c00082ad068632e2021c003003a00ac032800900621acc0ec80390d5e13a400986d7030a10f40ab801d068632e41a9800117c900c60038039007600ac0328031012e046c253813b0fde010a018c039007600ac032811b0a2e1abc38c402b800e03a40048003006200ac003804f002a078c02280aa809f13a40328b350c86046c1ee80488063003c0278031007200ec00e84e901be014405d404f80760194358811b0072145c0274051800e078c192829d0996007c00c80808057007401585170062003c6af80390d62013e38c809701a214742534047826604bc2a88076808b040409781310316010a018c0e9000d00ae00380e9007200740078d5f005600c401e80d480632ffc0518c3280570074015800909d20194012803100aa046c06180f91ec6010a018c01d09d2082c1568de68053002400382d506ed0026007804f000e0024338832f0052128c352851501b600e437e4029808e00a4003804f001219c419780ab0cd6128c258849d0d4a145414f8e9500f6177406c84e28053001c02780090ce212c424e80668013018435286c50bee3d6c140804700b6013c0038003003a13a403286b502d200242078097013201440828f63005201146408f0500d6065c191807500f6185407580310a3604a406489b112ea250c0f88de480633a1c07280311cfd01ee00e84e9035e345c156807b1b46023c067407b8006019428d80cb13620e140648c6880d7012c3c1862a8013001c35280470d6a018436285f10bee1f4c02786a50a2a0f0c24b84a508e200cc13280670012012c32d807e80cf02ac485832e80c31a943628281008e1454003801d0c2e1ad40b48d1700023a5428086f103e9011e1d7800705021acc352871307560b54023405b8d4a013c28a80070eb20142027c00714c61a9402d804f00bf05a435a404f80be0074027805b001e1a94774851509d2037c68b800103763a5428085cb0c0a059202fc01d009e016c007800714c61a94332803b00ca025c04c811b0bf6129c1db86b50d2205a4078836680b7001c35286b31dd2170453185150ac21c4c1d58cad1f75013e2ce86a50dee3ba2023c515053e0a7429d85410a8a18dc14a8cac800f001c007402d80ca047c0308b34800f00b40238007003a025427483970142000c032804f00b6017c03380bf028e04f403d406784fe3cd406a405f800e00740238095009e016c2f286b1005a0a44050805f00cd00b62748047000e000c00e8385070600b2033c00309d201940fb8ba500d6285202fc27f1e6a32e202dc04f000e007402380950d6213a4050803b0ad2047c1bd80d11d2a14042e1860d0b8a0b2c23086990fda186424d810308821764001851b09d201940578137077a0334087811c809f001c00e8047012a1ac4050851501a23a54280827d0b89011e003801d09d2011c35981b1035e0aa468b82a71da5011e04c8007003a13a403286b30d5e06c40d782a91a2e00f40e186331da60bc4076811b00761b6479a86550e3e158c315402d9aca0884101402b858e33ca003c065005a046c0258007005a13a4005802b032a04bc0988005008e1a94357804f06e9011e01e80650d6a3b4c02d81c2805b001c016800509d204540258f351e021e4c13f81c700ea002c0158353017a127c0238a9301ee0dd417886af009f042c043810d056e3622023c00706f202a405c402d8076001c00184e900ca145435286b5022a012c780879304fe01d403e800b005603ec280828106a61bf40148d390386100c1b6836f016a146c59a805f013e011c1888cda8057001c274800b1ef9001e1fe86b3147a001430e861b000e145c05240078d66028403280030bca191c35884e91ef208bc01c810307ee0032001c00f009e00740158003000e1acc0d24003809600b4359804f000600ac2748065001636bc6a082ad1cb2070c09d8066805b013c001802b003a383c6d9820f005a3a42001c04f001e000c015cedf1dce3b84048802a8007000c2748065043e03840e18ed30d5e00f40118019022a016c253807e80b7006474e811b05e203b2027c4e9009e003c04281ed00b6027415b8e23041a070204ec4e903da021468a820d0359016e27481ed013a029c15b82ab1a463504005805a814f0b4c735409d89d23b840f64085803a13a46fa82b71a11013e007804f0c760074274809d1dce0214090409d809e0194762805b05aa0c8c192806f0235013e027800e80ef03d435d406f82622a4c080832e809f18ec274806f005a1ad400386a50d4e10ac09f8077000a004a016c4e900de))) (q (ReplayFast.packedGroup 5 0x35f400180651dbe002c08a807918c218e403480be800b1a9476f86b48003003c006803b000e019400280090d66000402581df0aa21122000c0090d660014006803b00ca00040cc811a80130014006803b0012000c00e84e900ca121400881d9035e0e0408d803100e615ac07f86db028e014a008c04b001a001c274800b00221abc353843501c50046006800700960c940ef80050076002403286b5023603fc1dd81330036133a002c009001a001c008804b064a00141ba40118022004c35980018002002400184e9004a02b41c280c70041004e0038029007a3eec28b801901a90046006803b000e019408d801102760d3c09f4011803a003400384e901be019401d811b00220c9400481db06e90046003801d09d202ac16a80df0d22018a006c0010012001c001801d09d2003c008800d0bca004c0378017002a00ac05583330e660b5426d804101bd00ae00480130006005c00a800d0132001c03785170bca025c00885a30b6a16b41d983e715c21ad402f8ef900661fbc38f80350c16189a00bc00d001e004c003806f00ca000c00485e50c72004400e84e900960014005846f06ea0c8c03483e903ee02fc0f880dd1a09004e0068065000600242f28639001e000400e80130d5e005c03f8dd7177200ac0ec804b00161bc465780c9049d00ae0328b350086000a00bc00900261abc00685e5001e0004003801d06ee0de416f800500fe00ac6eb8323022e1bc426d83fb00d5004e00680090bca003c00e84e9002600a41bc800501bd004e00680090bca003c00e804f1abe012c002800b002639da006c00f00020024003800309d2019431c8647002e375c01c806f00ee04bc0cd84db054e00347dd8045016611bc1ba82730646012c01280cf0d5e151a022c00700ca000c004803900de0a9c7dd8647002e00040cd84db001a01dc097808b002213a4234808d00ad00e600b806500060024008800f0002001c274803906ee026c014837905ba0c8c08b8005087a136c0ab819d00b201060368488807301940018009002213a40208005166a0124321803900870e041f480730d9e0d7c5414039801e007401c81d88083019400180090022003c003801d09d211bc0098b350092190c01c81d91e7e012c0e2800b035237146fc822719bd00e600780650006002431c80110002001c00e84e90d66067c7138cb11b32186c02581c50c22187478380c902c2049200bc07f000e0cbc19980650006002431c8011001e000400e84e900de01dc7a5812f05c20b5423784cf04e6005c1758069017e0fa40fb81f101ba32140758d048023001c00e846d002200e4199832f0086145c037807700ba) (q (ReplayFast.packedGroup 3 0x46a003c0050002000c773851f0646375c0008ee701ae00ec0038edf0df2121c01f84e900ca00dc65c8ee30d4a012459a805506ee190c0054005800600047738007005e188c315851f1dbe1be4274806508ba121c002811b009200ec06b8dd706462cd437886430d4a01541bb800b8dae389a002c09700023abc29d85390a6e00fc76f813f094e1fbc0138bc10c15000e00380011dbe019400180051dce1fb40dc8eaf0a721894315803f09d2007404486b50a123b1400f8023012618e40168353009e0a1422e8e07018602dc3408cdc800b00140004007800e0ff40008005000f001c004cee10001001e000804b03a2) (ReplayFast.packedGroup 0 0x4800f000a0004001802f1dbe01940038037008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22969 : (runProg 6 (evenMask 217) (s22969,get4 s22969 0) p22969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h70 h72 h78 h81 h90 h94 h120 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s22969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3975 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),Z4999,(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u45 Z1892 45),(R Z6346 u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2823 120),(R Z7617 u128 128),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4384 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1222,(R Z5271 u96 96),Z1222,Z1222⟩,⟨(R Z2202 u110 110),Z6800,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3070,Z7821,Z3070,Z3070⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4773 u72 72) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1416,(R Z5496 u86 86),Z1416,Z1416⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7221 u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3439⟩,⟨⟨Z960,(R (R Z4863 u72 72) u96 96),Z960,Z960⟩,⟨(R u16 Z1635 16),(R Z5746 u93 93),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2602 113),Z7445,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4016 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z5028,Z1154,Z1154⟩,⟨(R u70 Z1988 70),Z6436,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7650,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z309,(R Z4528 u93 93),Z309,Z309⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5347 u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2232 107),Z6840,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R u45 Z634 45),(R (R Z4799 u72 72) u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1434,(R Z5545 u96 96),Z1434,Z1434⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7246 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3519⟩,⟨⟨Z994,(R Z4891 u72 72),Z994,Z994⟩,⟨Z1768,(R Z5776 u96 96),Z1768,Z1768⟩,⟨(R u120 Z2660 120),Z7474,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4064 u86 86),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1179,(R Z5198 u96 96),Z1179,Z1179⟩,⟨Z2047,Z6540,Z2047,Z2047⟩,⟨Z2961,(R Z7696 u128 128),Z2961,Z2961⟩⟩,⟨⟨Z359,Z4632,Z359,Z359⟩,⟨(R Z1333 u30 30),(R Z5426 u86 86),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2248 43),(R Z7038 u74 74),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3236⟩,⟨⟨(R u16 Z786 16),(R Z4820 u72 72),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1573,(R (R Z5610 u90 90) u96 96),Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R (R Z7289 u74 74) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3559⟩,⟨⟨Z1017,(R Z4939 u90 90),Z1017,Z1017⟩,⟨(R u107 Z1828 107),Z6006,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),Z7526,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4212 u93 93),Z141,Z141⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨(R u120 Z2083 120),(R Z6760 u74 74),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u43 Z3018 43),Z7755,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4738 u72 72) u90 90),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1393,(R (R Z5467 u86 86) u96 96),Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z7152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3326⟩,⟨⟨Z901,(R Z4841 u72 72),Z901,Z901⟩,⟨Z1589,(R Z5662 u93 93),Z1589,Z1589⟩,⟨(R u113 Z2549 113),(R Z7422 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3594⟩,⟨⟨Z1034,(R Z4965 u86 86),Z1034,Z1034⟩,⟨Z1870,Z6302,Z1870,Z1870⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7582,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3987 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5006 u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u109 Z1930 109),Z6364,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2833,(R Z7626 u128 128),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4432 u90 90) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 Z1234 120),Z5280,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u43 Z2211 43),Z6811,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3077,Z7835,Z3077,Z3077⟩⟩,⟨⟨(R u16 Z577 16),(R Z4777 u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1420,(R Z5507 u86 86),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7226 u74 74) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3489⟩,⟨⟨Z971,(R Z4871 u72 72),Z971,Z971⟩,⟨Z1678,(R Z5756 u96 96),Z1678,Z1678⟩,⟨(R u113 Z2613 113),Z7449,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3682⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4024 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1161,Z5035,Z1161,Z1161⟩,⟨Z2018,(R Z6446 u128 128),Z2018,Z2018⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7666 u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z323,(R Z4552 u93 93),Z323,Z323⟩,⟨Z1310,(R Z5373 u96 96),Z1310,Z1310⟩,⟨(R u107 Z2236 107),Z6846,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4803 u72 72) u86 86) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1459,Z5567,Z1459,Z1459⟩,⟨(R u49 Z2490 49),(R Z7252 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩,⟨⟨Z998,(R Z4902 u72 72),Z998,Z998⟩,⟨Z1775,Z5808,Z1775,Z1775⟩,⟨(R u120 Z2665 120),Z7481,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R (R Z5212 u86 86) u96 96),Z1183,Z1183⟩,⟨Z2051,(R Z6672 u128 128),Z2051,Z2051⟩,⟨(R Z2972 u62 62),Z7710,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u16 Z371 16),Z4656,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1365,(R (R Z5434 u86 86) u90 90),Z1365,Z1365⟩,⟨(R u43 Z2252 43),Z7074,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4827 u72 72) u90 90) u93 93),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1577,(R (R Z5616 u90 90) u96 96),Z1577,Z1577⟩,⟨(R u113 Z2518 113),Z7401,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩,⟨⟨Z1022,Z4947,Z1022,Z1022⟩,⟨Z1841,Z6112,Z1841,Z1841⟩,⟨(R u113 Z2718 113),Z7555,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3818⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z1199,(R Z5244 u90 90),Z1199,Z1199⟩,⟨(R Z2097 u72 72),Z6781,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u107 Z3035 107),Z7764,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4742 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,(R Z5473 u86 86),Z1398,Z1398⟩,⟨(R u45 Z2306 45),(R Z7191 u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3353⟩,⟨⟨Z907,(R Z4846 u72 72),Z907,Z907⟩,⟨Z1596,(R Z5667 u96 96),Z1596,Z1596⟩,⟨(R u113 Z2553 113),Z7428,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨Z1039,Z4974,Z1039,Z1039⟩,⟨Z1877,Z6310,Z1877,Z1877⟩,⟨Z2801,(R Z7587 u128 128),Z2801,Z2801⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4003 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5014 u96 96),Z1108,Z1108⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨(R u120 Z2870 120),Z7633,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,Z5306,Z1266,Z1266⟩,⟨(R u43 Z2223 43),(R Z6817 u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3094,(R Z7851 u128 128),Z3094,Z3094⟩⟩,⟨⟨Z599,(R Z4783 u72 72),Z599,Z599⟩,⟨Z1426,(R Z5521 u93 93),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7234 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨(R Z985 u81 81),(R Z4878 u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5762 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7461,Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4029 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z2025,Z6480,Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R Z7684 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z344,(R Z4568 u96 96),Z344,Z344⟩,⟨Z1317,Z5409,Z1317,Z1317⟩,⟨(R u107 Z2240 107),Z6861,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4807 u72 72) u86 86),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1463 u90 90),(R (R Z5588 u90 90) u96 96),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u49 Z2496 49),(R Z7267 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3542⟩,⟨⟨Z1002,(R Z4927 u96 96),Z1002,Z1002⟩,⟨Z1780,Z5831,Z1780,Z1780⟩,⟨(R u120 Z2671 120),Z7486,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5216 u86 86),Z1187,Z1187⟩,⟨Z2058,(R Z6712 u128 128),Z2058,Z2058⟩,⟨(R u126 Z2984 126),Z7721,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z406,Z4684,Z406,Z406⟩,⟨Z1382,(R (R Z5442 u86 86) u90 90),Z1382,Z1382⟩,⟨(R u107 Z2272 107),Z7095,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3271⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4831 u72 72) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,(R Z5633 u90 90),Z1581,Z1581⟩,⟨(R u49 Z2524 49),(R Z7410 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨Z1026,(R Z4954 u86 86),Z1026,Z1026⟩,⟨Z1853,(R Z6176 u74 74),Z1853,Z1853⟩,⟨(R u113 Z2726 113),Z7570,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3825⟩⟩,⟨⟨⟨Z166,(R Z4276 u96 96),Z166,Z166⟩,⟨Z1203,Z5253,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6786,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3044 107),Z7803,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4746 u72 72),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1408,(R Z5480 u86 86),Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R Z7198 u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3395⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z4852 u72 72) u93 93),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1618,Z5701,Z1618,Z1618⟩,⟨(R u113 Z2557 113),Z7434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨Z1044,(R Z4982 u90 90),Z1044,Z1044⟩,⟨Z1882,Z6322,Z1882,Z1882⟩,⟨(R u120 Z2815 120),Z7593,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4009 u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R Z5020 u96 96),Z1148,Z1148⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨(R u120 Z2878 120),Z7641,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4504,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1279,(R Z5327 u90 90),Z1279,Z1279⟩,⟨(R u107 Z2227 107),(R Z6828 u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z4793 u72 72),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1430,(R Z5541 u93 93),Z1430,Z1430⟩,⟨Z2435,(R Z7240 u74 74),Z2435,Z2435⟩,Z3503⟩,⟨⟨Z990,(R Z4884 u72 72),Z990,Z990⟩,⟨Z1746,(R Z5768 u96 96),Z1746,Z1746⟩,⟨(R Z2650 u56 56),Z7466,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4040 u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1175,Z5050,Z1175,Z1175⟩,⟨Z2038,Z6494,Z2038,Z2038⟩,⟨Z2942,Z7691,Z2942,Z2942⟩⟩,⟨⟨(R Z349 u72 72),Z4592,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1327,(R Z5422 u86 86),Z1327,Z1327⟩,⟨(R u43 Z2244 43),Z6870,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3220⟩,⟨⟨(R u16 Z782 16),(R (R Z4813 u72 72) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1488 u30 30),(R (R Z5600 u90 90) u93 93),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2507 113),(R Z7279 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩,⟨⟨Z1008,Z4931,Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z5972,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R Z7500 u128 128),Z2681,Z2681⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,Z5223,Z1191,Z1191⟩,⟨Z2067,(R Z6751 u74 74),Z2067,Z2067⟩,⟨(R u43 Z3005 43),(R Z7729 u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4734 u72 72),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1389,(R (R Z5459 u86 86) u93 93),Z1389,Z1389⟩,⟨(R u107 Z2276 107),Z7131,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3318⟩,⟨⟨Z895,(R (R Z4837 u72 72) u90 90),Z895,Z895⟩,⟨Z1585,(R Z5646 u90 90),Z1585,Z1585⟩,⟨(R u49 Z2529 49),Z7415,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3582⟩,⟨⟨Z1030,(R Z4959 u86 86),Z1030,Z1030⟩,⟨Z1862,Z6294,Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7577 u128 128),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3848⟩⟩,⟨⟨⟨Z181,(R (R Z4332 u86 86) u96 96),Z181,Z181⟩,⟨Z1212,(R Z5267 u93 93),Z1212,Z1212⟩,⟨Z2176,Z6791,Z2176,Z2176⟩,⟨Z3057,(R Z7814 u128 128),Z3057,Z3057⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4769 u72 72) u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R Z5489 u86 86),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z7215 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3418⟩,⟨⟨Z941,(R (R Z4859 u72 72) u96 96),Z941,Z941⟩,⟨(R (R Z1622 u93 93) u96 96),(R (R Z5712 u93 93) u96 96),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u49 Z2576 49),Z7439,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3653⟩,⟨⟨Z1064,(R Z4988 u90 90),Z1064,Z1064⟩,⟨Z1887,Z6334,Z1887,Z1887⟩,⟨(R u120 Z2819 120),Z7608,(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z5002 u93 93) u96 96),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1918 109),(R Z6348 u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2828,Z7618,Z2828,Z2828⟩⟩,⟨⟨(R Z190 u72 72),Z4404,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1223 u56 56),(R Z5272 u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6801,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z3073,(R Z7822 u128 128),Z3073,Z3073⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4774 u72 72) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1417,(R Z5498 u86 86),Z1417,Z1417⟩,⟨(R u45 Z2330 45),(R Z7222 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨Z962,(R (R Z4865 u72 72) u96 96),Z962,Z962⟩,⟨(R u16 Z1644 16),(R Z5753 u96 96),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2603 113),Z7446,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4019 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5030,Z1155,Z1155⟩,⟨(R Z1990 u110 110),Z6438,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7651 u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z310,(R Z4532 u93 93),Z310,Z310⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z5349 u90 90),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨(R u107 Z2233 107),Z6842,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4800 u72 72) u86 86) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1447,(R Z5546 u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z7247 u74 74) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,Z3521⟩,⟨⟨Z995,(R Z4893 u72 72),Z995,Z995⟩,⟨Z1771,(R Z5778 u96 96),Z1771,Z1771⟩,⟨(R u120 Z2661 120),Z7475,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨Z2048,Z6562,Z2048,Z2048⟩,⟨Z2962,Z7705,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z361 16),Z4640,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1360,(R Z5428 u86 86),Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R (R Z7052 u74 74) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3237⟩,⟨⟨(R u16 Z787 16),(R Z4821 u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1574,(R (R Z5611 u90 90) u96 96),Z1574,Z1574⟩,⟨(R u113 Z2513 113),(R (R Z7292 u74 74) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3564⟩,⟨⟨Z1019,Z4940,Z1019,Z1019⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2712 113),Z7540,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩⟩,⟨⟨⟨Z158,(R Z4216 u96 96),Z158,Z158⟩,⟨Z1196,(R Z5235 u90 90),Z1196,Z1196⟩,⟨(R u120 Z2087 120),(R Z6762 u74 74),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3028 107),Z7757,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4739 u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1394,(R (R Z5468 u86 86) u96 96),Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7188 u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3327⟩,⟨⟨Z904,(R Z4842 u72 72),Z904,Z904⟩,⟨Z1591,(R Z5663 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2550 113),Z7423,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3606⟩,⟨⟨Z1035,(R Z4966 u90 90),Z1035,Z1035⟩,⟨Z1873,Z6304,Z1873,Z1873⟩,⟨(R u120 Z2772 120),Z7583,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3995 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,(R Z5007 u93 93),Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z6384,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2839,Z7628,Z2839,Z2839⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4444 u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),Z5293,(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R (R Z1248 u72 72) u86 86) u96 96)⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3078,(R Z7836 u128 128),Z3078,Z3078⟩⟩,⟨⟨Z579,(R Z4778 u72 72),Z579,Z579⟩,⟨Z1423,(R (R Z5511 u90 90) u96 96),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7227 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨Z980,(R Z4873 u72 72),Z980,Z980⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5758 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7450,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩⟩,⟨⟨⟨Z35,(R Z4025 u72 72),Z35,Z35⟩,⟨Z1164,Z5037,Z1164,Z1164⟩,⟨Z2020,(R Z6448 u128 128),Z2020,Z2020⟩,⟨(R (R u120 Z2892 120) u128 128),Z7667,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z340,(R Z4556 u96 96),Z340,Z340⟩,⟨Z1311,(R Z5377 u96 96),Z1311,Z1311⟩,⟨(R u107 Z2237 107),(R Z6847 u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z750,(R (R Z4804 u72 72) u86 86),Z750,Z750⟩,⟨(R (R Z1460 u90 90) u96 96),Z5578,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u49 Z2491 49),(R Z7253 u74 74),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3536⟩,⟨⟨Z999,Z4921,Z999,Z999⟩,⟨Z1777,Z5810,Z1777,Z1777⟩,⟨(R u120 Z2666 120),(R Z7482 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R Z5213 u86 86),Z1184,Z1184⟩,⟨Z2053,(R Z6700 u128 128),Z2053,Z2053⟩,⟨(R u126 Z2973 126),(R Z7711 u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z372,Z4664,Z372,Z372⟩,⟨Z1371,(R (R Z5436 u86 86) u90 90),Z1371,Z1371⟩,⟨(R u107 Z2269 107),Z7076,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4828 u72 72) u90 90) u96 96),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1578,(R Z5620 u90 90),Z1578,Z1578⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7403,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3570⟩,⟨⟨Z1023,Z4949,Z1023,Z1023⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7556 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3820⟩⟩,⟨⟨⟨Z162,Z4236,Z162,Z162⟩,⟨Z1200,(R Z5246 u90 90),Z1200,Z1200⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6782,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),(R Z7765 u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4743 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1399,(R Z5474 u86 86),Z1399,Z1399⟩,⟨(R u45 Z2307 45),(R Z7192 u74 74),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3357⟩,⟨⟨Z908,(R (R (R Z4849 u72 72) u93 93) u96 96),Z908,Z908⟩,⟨Z1615,(R Z5669 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2554 113),Z7429,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨Z1040,(R Z4979 u90 90),Z1040,Z1040⟩,⟨Z1878,Z6312,Z1878,Z1878⟩,⟨Z2807,Z7590,Z2807,Z2807⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4004 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1116 u6 6) u30 30),(R Z5015 u96 96),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨Z1964,Z6406,Z1964,Z1964⟩,⟨(R u120 Z2872 120),Z7635,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1275,(R (R Z5314 u86 86) u90 90),Z1275,Z1275⟩,⟨(R u43 Z2224 43),Z6819,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3098⟩,⟨⟨Z611,(R (R Z4784 u72 72) u86 86),Z611,Z611⟩,⟨Z1427,(R Z5522 u96 96),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7236 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨(R Z986 u81 81),(R Z4880 u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1731,(R Z5763 u96 96),Z1731,Z1731⟩,⟨Z2628,Z7462,Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1169,Z5044,Z1169,Z1169⟩,⟨Z2026,Z6488,Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R Z7687 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z346,(R Z4572 u96 96),Z346,Z346⟩,⟨Z1321,Z5411,Z1321,Z1321⟩,⟨(R u107 Z2241 107),Z6863,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u94 Z3202 94) 126)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4808 u72 72) u86 86),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1465 u90 90) u96 96),(R Z5593 u90 90),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u49 Z2499 49),(R Z7270 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3543⟩,⟨⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1781,Z5861,Z1781,Z1781⟩,⟨(R u120 Z2672 120),(R Z7488 u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1188,(R Z5217 u86 86),Z1188,Z1188⟩,⟨Z2060,Z6733,Z2060,Z2060⟩,⟨(R u126 Z2989 126),Z7725,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4700,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R (R Z5444 u86 86) u96 96),Z1383,Z1383⟩,⟨(R u107 Z2273 107),Z7097,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3274⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4832 u72 72) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,(R Z5638 u90 90),Z1582,Z1582⟩,⟨(R u49 Z2525 49),Z7411,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3577⟩,⟨⟨Z1027,(R (R Z4956 u86 86) u96 96),Z1027,Z1027⟩,⟨Z1856,(R Z6182 u74 74),Z1856,Z1856⟩,⟨Z2731,Z7572,Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨Z167,Z4296,Z167,Z167⟩,⟨Z1204,Z5257,Z1204,Z1204⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6787,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),Z7804,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4748 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,(R Z5483 u86 86),Z1409,Z1409⟩,⟨(R u45 Z2311 45),(R Z7200 u74 74),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3397⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4853 u72 72) u93 93),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1619 u93 93) u96 96),(R (R Z5708 u93 93) u96 96),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u113 Z2558 113),Z7436,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z1051,(R Z4983 u90 90),Z1051,Z1051⟩,⟨Z1884,Z6328,Z1884,Z1884⟩,⟨(R u120 Z2816 120),Z7595,(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4011 u72 72) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1149,Z5023,Z1149,Z1149⟩,⟨(R u70 Z1976 70),Z6426,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2879 120),(R Z7642 u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z4512,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1296,(R (R Z5341 u90 90) u93 93),Z1296,Z1296⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3102⟩,⟨⟨(R Z615 u74 74),(R Z4794 u72 72),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1431,(R Z5542 u96 96),Z1431,Z1431⟩,⟨(R u16 Z2455 16),(R Z7242 u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3506⟩,⟨⟨Z991,(R Z4886 u72 72),Z991,Z991⟩,⟨Z1754,(R Z5769 u96 96),Z1754,Z1754⟩,⟨(R Z2651 u56 56),(R Z7467 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4047 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1176,(R Z5193 u86 86),Z1176,Z1176⟩,⟨Z2041,Z6526,Z2041,Z2041⟩,⟨Z2946,Z7692,Z2946,Z2946⟩⟩,⟨⟨(R Z350 u72 72),Z4596,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1328 u30 30),(R Z5423 u86 86),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2245 43),Z6871,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3232⟩,⟨⟨(R u16 Z783 16),(R Z4814 u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1489 u30 30),(R (R Z5603 u90 90) u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2508 113),(R Z7281 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3553⟩,⟨⟨Z1009,Z4932,Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z5978,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),Z7502,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4196 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R Z5224 u93 93),Z1192,Z1192⟩,⟨Z2076,(R Z6753 u74 74),Z2076,Z2076⟩,⟨(R u43 Z3009 43),(R Z7732 u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z469,(R Z4735 u72 72),Z469,Z469⟩,⟨Z1390,(R (R Z5464 u86 86) u96 96),Z1390,Z1390⟩,⟨(R u107 Z2277 107),Z7133,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3320⟩,⟨⟨Z896,(R (R Z4838 u72 72) u93 93),Z896,Z896⟩,⟨Z1586,(R Z5651 u90 90),Z1586,Z1586⟩,⟨(R u49 Z2530 49),Z7417,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨Z1031,(R Z4960 u86 86),Z1031,Z1031⟩,⟨Z1863,Z6296,Z1863,Z1863⟩,⟨(R Z2759 u62 62),Z7578,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3854⟩⟩,⟨⟨⟨Z182,(R Z4349 u86 86),Z182,Z182⟩,⟨Z1213,(R Z5268 u96 96),Z1213,Z1213⟩,⟨Z2177,(R Z6792 u128 128),Z2177,Z2177⟩,⟨Z3063,(R Z7817 u128 128),Z3063,Z3063⟩⟩,⟨⟨(R u107 Z551 107),(R Z4770 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R Z5491 u86 86),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7216 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨Z957,(R (R Z4860 u72 72) u96 96),Z957,Z957⟩,⟨Z1630,(R (R Z5714 u93 93) u96 96),Z1630,Z1630⟩,⟨(R u49 Z2579 49),Z7440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩,⟨⟨Z1065,(R Z4990 u90 90),Z1065,Z1065⟩,⟨Z1888,Z6336,Z1888,Z1888⟩,⟨(R u120 Z2820 120),Z7610,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1091 u81 81) u86 86),(R Z5003 u93 93),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u109 Z1924 109),Z6350,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2830,(R Z7622 u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z192 u72 72),Z4412,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1224 u56 56),(R Z5274 u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6806,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z3075,(R Z7826 u128 128),Z3075,Z3075⟩⟩,⟨⟨Z565,(R Z4775 u72 72),Z565,Z565⟩,⟨Z1418,(R Z5500 u86 86),Z1418,Z1418⟩,⟨(R u45 Z2331 45),(R Z7223 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩,⟨⟨Z967,(R (R Z4867 u72 72) u96 96),Z967,Z967⟩,⟨(R u16 Z1645 16),(R Z5754 u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2604 113),Z7447,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1159,Z5031,Z1159,Z1159⟩,⟨Z2006,Z6442,Z2006,Z2006⟩,⟨(R u120 Z2889 120),Z7663,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z316,(R Z4536 u93 93),Z316,Z316⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5353 u96 96),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u107 Z2234 107),Z6844,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u45 Z638 45),(R (R Z4801 u72 72) u86 86),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1448,(R Z5548 u96 96),Z1448,Z1448⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z7249 u74 74),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3522⟩,⟨⟨Z996,(R Z4895 u72 72),Z996,Z996⟩,⟨Z1772,(R Z5780 u96 96),Z1772,Z1772⟩,⟨Z2662,Z7477,Z2662,Z2662⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨Z2049,(R Z6568 u128 128),Z2049,Z2049⟩,⟨Z2966,Z7707,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z362 16),Z4648,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1361,(R (R (R Z5432 u86 86) u90 90) u93 93),Z1361,Z1361⟩,⟨(R u43 Z2250 43),Z7071,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z794 16),(R Z4823 u72 72),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1575,(R (R Z5612 u90 90) u96 96),Z1575,Z1575⟩,⟨(R u113 Z2515 113),Z7399,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨Z1020,(R Z4942 u96 96),Z1020,Z1020⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7542,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩⟩,⟨⟨⟨Z159,Z4220,Z159,Z159⟩,⟨Z1197,(R (R Z5237 u90 90) u96 96),Z1197,Z1197⟩,⟨(R u120 Z2089 120),Z6779,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 Z3031 107),(R Z7758 u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4740 u72 72) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1395,(R (R Z5470 u86 86) u96 96),Z1395,Z1395⟩,⟨(R u45 Z2300 45),(R Z7189 u74 74),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩,⟨⟨Z905,(R Z4843 u72 72),Z905,Z905⟩,⟨Z1592,(R Z5664 u96 96),Z1592,Z1592⟩,⟨(R u113 Z2551 113),Z7424,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z1036,Z4967,Z1036,Z1036⟩,⟨Z1875,Z6306,Z1875,Z1875⟩,⟨(R u126 (R u120 Z2774 120) 126),Z7584,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3999 u72 72) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R Z5012 u96 96),Z1099,Z1099⟩,⟨Z1939,(R Z6400 u128 128),Z1939,Z1939⟩,⟨(R u120 Z2867 120),(R Z7629 u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4452 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6813,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3087,Z7840,Z3087,Z3087⟩⟩,⟨⟨(R u16 Z582 16),(R Z4779 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1424,(R Z5512 u90 90),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7228 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3493⟩,⟨⟨(R Z983 u81 81),(R Z4875 u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5760 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7451,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4027 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,Z5039,Z1165,Z1165⟩,⟨Z2021,Z6456,Z2021,Z2021⟩,⟨Z2893,Z7680,Z2893,Z2893⟩⟩,⟨⟨Z341,(R Z4560 u96 96),Z341,Z341⟩,⟨Z1315,(R Z5379 u96 96),Z1315,Z1315⟩,⟨(R u107 Z2238 107),Z6857,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z767,(R (R Z4805 u72 72) u86 86),Z767,Z767⟩,⟨(R (R Z1461 u90 90) u96 96),Z5580,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u49 Z2492 49),(R Z7255 u74 74),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3538⟩,⟨⟨Z1000,(R Z4922 u86 86),Z1000,Z1000⟩,⟨Z1778,Z5823,Z1778,Z1778⟩,⟨(R u120 Z2667 120),Z7484,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1185,(R Z5214 u86 86),Z1185,Z1185⟩,⟨Z2054,(R Z6708 u128 128),Z2054,Z2054⟩,⟨(R u126 Z2978 126),Z7713,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z373 16),Z4672,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1374,(R (R Z5438 u86 86) u90 90),Z1374,Z1374⟩,⟨(R u107 Z2270 107),Z7080,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4829 u72 72) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R Z5622 u90 90),Z1579,Z1579⟩,⟨Z2522,Z7406,Z2522,Z2522⟩,Z3572⟩,⟨⟨Z1024,(R Z4952 u86 86),Z1024,Z1024⟩,⟨Z1849,(R Z6168 u128 128),Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z7567,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3821⟩⟩,⟨⟨⟨Z164,Z4244,Z164,Z164⟩,⟨Z1201,(R Z5247 u93 93),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6783,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7768 u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4744 u72 72),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1403,(R Z5476 u86 86),Z1403,Z1403⟩,⟨(R u45 Z2308 45),(R Z7194 u74 74),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3359⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R (R Z4850 u72 72) u93 93),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨Z1616,(R Z5671 u96 96),Z1616,Z1616⟩,⟨(R u113 Z2555 113),Z7432,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨Z1041,(R (R Z4980 u90 90) u93 93),Z1041,Z1041⟩,⟨Z1879,Z6318,Z1879,Z1879⟩,⟨(R Z2809 u56 56),Z7591,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4007 u72 72) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1119 u6 6) u30 30),(R Z5016 u96 96),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R Z1965 u6 6),Z6410,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2873 120),Z7637,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4492,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1276,(R (R Z5317 u86 86) u96 96),Z1276,Z1276⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4789 u72 72) u96 96),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1428,(R (R Z5532 u93 93) u96 96),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7237 u74 74) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩,⟨⟨(R Z988 u81 81),(R Z4882 u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1742,(R Z5765 u96 96),Z1742,Z1742⟩,⟨Z2642,Z7463,Z2642,Z2642⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5046,Z1172,Z1172⟩,⟨Z2032,(R Z6490 u128 128),Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z7689,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4580 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R (R Z5418 u86 86) u90 90),Z1322,Z1322⟩,⟨Z2242,Z6864,Z2242,Z2242⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨(R Z775 u80 80),(R (R Z4810 u72 72) u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1477,(R Z5595 u90 90),Z1477,Z1477⟩,⟨(R u49 Z2505 49),(R (R Z7271 u74 74) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩,⟨⟨Z1005,Z4929,Z1005,Z1005⟩,⟨Z1782,Z5867,Z1782,Z1782⟩,⟨(R u120 Z2673 120),Z7490,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1189,(R Z5219 u86 86),Z1189,Z1189⟩,⟨Z2062,Z6742,Z2062,Z2062⟩,⟨(R Z2996 u90 90),(R Z7726 u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5449 u86 86),Z1387,Z1387⟩,⟨(R u107 Z2274 107),Z7101,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3283⟩,⟨⟨Z883,(R (R Z4833 u72 72) u90 90),Z883,Z883⟩,⟨Z1583,(R Z5640 u90 90),Z1583,Z1583⟩,⟨(R u49 Z2526 49),Z7412,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3578⟩,⟨⟨Z1028,(R Z4957 u86 86),Z1028,Z1028⟩,⟨Z1858,(R (R Z6230 u74 74) u128 128),Z1858,Z1858⟩,⟨Z2734,Z7573,Z2734,Z2734⟩,Z3843⟩⟩,⟨⟨⟨Z175,(R (R Z4329 u86 86) u96 96),Z175,Z175⟩,⟨Z1206,(R (R Z5258 u93 93) u96 96),Z1206,Z1206⟩,⟨Z2155,Z6788,Z2155,Z2155⟩,⟨Z3047,Z7810,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),(R Z4750 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,(R Z5485 u86 86),Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R (R Z7201 u74 74) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3412⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R (R Z4854 u72 72) u93 93),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨(R (R Z1620 u93 93) u96 96),(R (R Z5709 u93 93) u96 96),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨Z2574,Z7437,Z2574,Z2574⟩,Z3641⟩,⟨⟨Z1056,(R Z4985 u90 90),Z1056,Z1056⟩,⟨Z1885,Z6330,Z1885,Z1885⟩,⟨(R u120 Z2817 120),(R Z7596 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,Z5024,Z1151,Z1151⟩,⟨(R u70 Z1979 70),Z6430,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2882 120),Z7647,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z300,(R (R Z4516 u93 93) u96 96),Z300,Z300⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R Z5342 u90 90) u96 96),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨(R u107 Z2229 107),Z6835,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z616 u80 80),(R Z4796 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1432,(R Z5543 u96 96),Z1432,Z1432⟩,⟨Z2456,(R Z7243 u74 74),Z2456,Z2456⟩,Z3512⟩,⟨⟨Z992,(R Z4888 u72 72),Z992,Z992⟩,⟨Z1755,(R Z5771 u96 96),Z1755,Z1755⟩,⟨Z2652,Z7468,Z2652,Z2652⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1177,(R Z5195 u90 90),Z1177,Z1177⟩,⟨Z2043,(R Z6530 u128 128),Z2043,Z2043⟩,⟨Z2950,Z7693,Z2950,Z2950⟩⟩,⟨⟨(R Z351 u72 72),Z4604,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1329 u30 30),(R Z5424 u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2246 43),Z6872,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3234⟩,⟨⟨(R u16 Z784 16),(R (R Z4815 u72 72) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1490 u30 30),(R (R Z5608 u90 90) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2509 113),(R Z7285 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3555⟩,⟨⟨Z1015,Z4934,Z1015,Z1015⟩,⟨(R u107 Z1819 107),Z5984,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2688 49),Z7507,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4204 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R Z5225 u96 96),Z1193,Z1193⟩,⟨(R u120 Z2078 120),(R Z6754 u74 74),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u43 Z3011 43),Z7746,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z475,(R (R Z4736 u72 72) u86 86),Z475,Z475⟩,⟨Z1391,(R (R Z5465 u86 86) u96 96),Z1391,Z1391⟩,⟨(R u107 Z2278 107),Z7135,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3322⟩,⟨⟨Z898,(R (R Z4839 u72 72) u96 96),Z898,Z898⟩,⟨Z1587,(R (R Z5653 u93 93) u96 96),Z1587,Z1587⟩,⟨(R u49 Z2531 49),Z7418,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨Z1032,(R Z4961 u86 86),Z1032,Z1032⟩,⟨Z1866,Z6298,Z1866,Z1866⟩,⟨(R (R Z2760 u56 56) u62 62),Z7580,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,Z3858⟩⟩,⟨⟨⟨Z187,(R Z4351 u86 86),Z187,Z187⟩,⟨Z1215,(R Z5269 u96 96),Z1215,Z1215⟩,⟨Z2178,Z6793,Z2178,Z2178⟩,⟨Z3065,Z7818,Z3065,Z3065⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4771 u72 72) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1414,(R Z5493 u86 86),Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z7217 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z958,(R (R Z4861 u72 72) u96 96),Z958,Z958⟩,⟨(R u16 Z1633 16),(R (R Z5716 u93 93) u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2587 49),Z7442,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3656⟩,⟨⟨Z1068,(R Z4992 u96 96),Z1068,Z1068⟩,⟨Z1889,Z6342,Z1889,Z1889⟩,⟨(R u120 Z2821 120),(R Z7611 u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3984 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5004 u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1925 109),Z6356,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2831,Z7625,Z2831,Z2831⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4428 u90 90) u93 93),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1225 u56 56),(R Z5276 u96 96),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6808,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z3076,Z7833,Z3076,Z3076⟩⟩,⟨⟨(R u16 Z576 16),(R Z4776 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1419,(R Z5502 u86 86),Z1419,Z1419⟩,⟨(R u45 Z2334 45),(R Z7225 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨Z970,(R Z4870 u72 72),Z970,Z970⟩,⟨(R Z1647 u30 30),(R Z5755 u96 96),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2605 113),Z7448,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4023 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,Z5033,Z1160,Z1160⟩,⟨Z2017,Z6444,Z2017,Z2017⟩,⟨(R (R u120 Z2890 120) u128 128),Z7665,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z320,(R Z4544 u93 93),Z320,Z320⟩,⟨Z1309,(R (R Z5363 u93 93) u96 96),Z1309,Z1309⟩,⟨(R u107 Z2235 107),Z6845,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z724,(R (R (R Z4802 u72 72) u86 86) u93 93),Z724,Z724⟩,⟨Z1449,(R Z5550 u96 96),Z1449,Z1449⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7251 u74 74),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3528⟩,⟨⟨Z997,(R Z4897 u72 72),Z997,Z997⟩,⟨Z1774,(R Z5782 u96 96),Z1774,Z1774⟩,⟨Z2663,(R Z7478 u128 128),Z2663,Z2663⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4080 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,(R (R Z5209 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2050,Z6624,Z2050,Z2050⟩,⟨(R Z2971 u62 62),Z7708,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z370 16),Z4652,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1362,(R (R (R Z5433 u86 86) u90 90) u96 96),Z1362,Z1362⟩,⟨(R u43 Z2251 43),Z7072,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 Z795 16),(R (R Z4826 u72 72) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1576,(R (R Z5614 u90 90) u96 96),Z1576,Z1576⟩,⟨(R u113 Z2516 113),Z7400,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3568⟩,⟨⟨Z1021,Z4946,Z1021,Z1021⟩,⟨Z1840,Z6110,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7550,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩⟩,⟨⟨⟨Z160,Z4228,Z160,Z160⟩,⟨Z1198,(R Z5242 u90 90),Z1198,Z1198⟩,⟨(R u120 Z2092 120),Z6780,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3033 107),Z7761,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,(R (R Z4741 u72 72) u96 96),Z512,Z512⟩,⟨Z1397,(R (R Z5472 u86 86) u96 96),Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R Z7190 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨Z906,(R Z4844 u72 72),Z906,Z906⟩,⟨Z1593,(R Z5666 u96 96),Z1593,Z1593⟩,⟨(R u113 Z2552 113),Z7426,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z1038,Z4970,Z1038,Z1038⟩,⟨Z1876,Z6308,Z1876,Z1876⟩,⟨Z2787,Z7586,Z2787,Z2787⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4000 u72 72) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1102,(R Z5013 u96 96),Z1102,Z1102⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨(R u120 Z2869 120),(R Z7632 u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4476 u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1255,Z5304,Z1255,Z1255⟩,⟨(R u43 Z2222 43),Z6816,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3093,Z7844,Z3093,Z3093⟩⟩,⟨⟨Z589,(R Z4781 u72 72),Z589,Z589⟩,⟨Z1425,(R Z5516 u90 90),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7232 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨(R Z984 u81 81),(R Z4877 u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5761 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7452 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4028 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,Z5041,Z1166,Z1166⟩,⟨Z2022,Z6476,Z2022,Z2022⟩,⟨(R u49 Z2902 49),Z7683,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z343,(R Z4564 u96 96),Z343,Z343⟩,⟨Z1316,(R Z5381 u96 96),Z1316,Z1316⟩,⟨(R u107 Z2239 107),Z6859,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R u94 Z3191 94) 126)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4806 u72 72) u86 86),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5585,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u49 Z2495 49),(R (R Z7256 u74 74) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3540⟩,⟨⟨Z1001,(R Z4924 u90 90),Z1001,Z1001⟩,⟨Z1779,Z5829,Z1779,Z1779⟩,⟨Z2669,(R Z7485 u128 128),Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R Z5215 u86 86),Z1186,Z1186⟩,⟨Z2056,(R Z6710 u128 128),Z2056,Z2056⟩,⟨(R u126 Z2983 126),Z7719,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z376 u6 6),Z4676,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1381,(R (R Z5440 u86 86) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2271 107),(R Z7081 u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3270⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4830 u72 72) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,(R Z5627 u90 90),Z1580,Z1580⟩,⟨(R u49 Z2523 49),Z7409,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3574⟩,⟨⟨Z1025,(R (R Z4953 u86 86) u90 90),Z1025,Z1025⟩,⟨Z1850,(R Z6174 u74 74),Z1850,Z1850⟩,⟨(R u113 Z2725 113),Z7568,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩⟩,⟨⟨⟨Z165,Z4252,Z165,Z165⟩,⟨Z1202,(R Z5248 u96 96),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6785,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7802 u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4745 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1407,(R Z5478 u86 86),Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R Z7196 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3390⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (R Z4851 u72 72) u93 93),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1617,Z5699,Z1617,Z1617⟩,⟨(R u113 Z2556 113),(R Z7433 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨Z1042,(R (R Z4981 u90 90) u96 96),Z1042,Z1042⟩,⟨Z1881,Z6320,Z1881,Z1881⟩,⟨(R Z2810 u56 56),Z7592,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4008 u72 72) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1121 u6 6) u30 30),(R Z5018 u96 96),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u70 Z1973 70),Z6418,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2876 120),Z7639,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4496,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1278,(R Z5322 u86 86),Z1278,Z1278⟩,⟨(R u107 Z2226 107),Z6824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R Z4790 u72 72),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1429,(R Z5537 u93 93),Z1429,Z1429⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7238 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3501⟩,⟨⟨Z989,(R Z4883 u72 72),Z989,Z989⟩,⟨Z1745,(R Z5767 u96 96),Z1745,Z1745⟩,⟨Z2648,Z7464,Z2648,Z2648⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4039 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,Z5048,Z1173,Z1173⟩,⟨Z2035,(R Z6492 u128 128),Z2035,Z2035⟩,⟨(R u113 Z2937 113),Z7690,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4588 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1323,(R (R Z5421 u86 86) u96 96),Z1323,Z1323⟩,⟨(R u43 Z2243 43),Z6869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3211⟩,⟨⟨(R Z776 u77 77),(R (R Z4812 u72 72) u86 86),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1487 u30 30),(R (R (R Z5598 u90 90) u93 93) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2506 113),(R Z7273 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩,⟨⟨Z1006,Z4930,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z5970,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2678,Z7499,Z2678,Z2678⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R Z5221 u86 86),Z1190,Z1190⟩,⟨Z2064,(R Z6749 u74 74),Z2064,Z2064⟩,⟨Z2999,Z7728,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4728,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1388,Z1388⟩,⟨(R u107 Z2275 107),(R Z7127 u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3317⟩,⟨⟨Z894,(R (R Z4835 u72 72) u90 90),Z894,Z894⟩,⟨Z1584,(R Z5644 u90 90),Z1584,Z1584⟩,⟨(R u49 Z2528 49),Z7413,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3579⟩,⟨⟨Z1029,(R Z4958 u86 86),Z1029,Z1029⟩,⟨Z1859,(R (R Z6232 u74 74) u128 128),Z1859,Z1859⟩,⟨(R (R Z2755 u56 56) u62 62),Z7576,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z3847⟩⟩,⟨⟨⟨Z176,(R (R Z4331 u86 86) u96 96),Z176,Z176⟩,⟨Z1209,(R Z5263 u93 93),Z1209,Z1209⟩,⟨Z2175,Z6789,Z2175,Z2175⟩,⟨Z3052,Z7813,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),(R Z4768 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,(R Z5487 u86 86),Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z7208 u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨Z936,(R (R Z4856 u72 72) u93 93),Z936,Z936⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5711 u93 93) u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2575,Z7438,Z2575,Z2575⟩,Z3652⟩,⟨⟨Z1063,(R Z4986 u90 90),Z1063,Z1063⟩,⟨Z1886,Z6332,Z1886,Z1886⟩,⟨(R u120 Z2818 120),Z7606,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4015 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1152,Z5026,Z1152,Z1152⟩,⟨(R u70 Z1982 70),Z6434,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2885 120),Z7648,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z308,(R Z4520 u93 93),Z308,Z308⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z5343 u90 90),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨(R u107 Z2230 107),Z6837,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z4798 u72 72),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1433,(R Z5544 u96 96),Z1433,Z1433⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7244 u74 74),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3517⟩,⟨⟨Z993,(R Z4889 u72 72),Z993,Z993⟩,⟨Z1756,(R Z5774 u96 96),Z1756,Z1756⟩,⟨(R u120 Z2659 120),(R Z7473 u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4056,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1178,(R Z5197 u93 93),Z1178,Z1178⟩,⟨Z2046,(R Z6532 u128 128),Z2046,Z2046⟩,⟨Z2956,Z7695,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z358 16),Z4624,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1330 u30 30),(R Z5425 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2247 43),(R Z6873 u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3235⟩,⟨⟨(R u16 Z785 16),(R (R Z4816 u72 72) u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1572,(R (R Z5609 u90 90) u96 96),Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R Z7288 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3557⟩,⟨⟨Z1016,(R Z4937 u86 86),Z1016,Z1016⟩,⟨(R u107 Z1827 107),Z5992,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2694 49),Z7525,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3799⟩⟩,⟨⟨⟨Z139,Z4208,Z139,Z139⟩,⟨Z1194,Z5230,Z1194,Z1194⟩,⟨(R u120 Z2081 120),(R Z6758 u74 74),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u43 Z3016 43),(R Z7753 u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z479,(R Z4737 u72 72),Z479,Z479⟩,⟨Z1392,(R (R Z5466 u86 86) u96 96),Z1392,Z1392⟩,⟨Z2294,Z7148,Z2294,Z2294⟩,Z3325⟩,⟨⟨Z900,(R Z4840 u72 72),Z900,Z900⟩,⟨Z1588,(R Z5658 u93 93),Z1588,Z1588⟩,⟨(R u49 Z2532 49),Z7421,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3593⟩,⟨⟨Z1033,(R Z4963 u86 86),Z1033,Z1033⟩,⟨Z1867,Z6300,Z1867,Z1867⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7581,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4352 u86 86),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1218,(R Z5270 u96 96),Z1218,Z1218⟩,⟨Z2179,Z6794,Z2179,Z2179⟩,⟨Z3067,Z7819,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z556 107),(R Z4772 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1415,(R Z5494 u86 86),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R Z7219 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3437⟩,⟨⟨Z959,(R (R Z4862 u72 72) u96 96),Z959,Z959⟩,⟨Z1634,(R Z5744 u93 93),Z1634,Z1634⟩,⟨(R u49 Z2588 49),(R Z7443 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩,⟨⟨Z1084,Z4997,Z1084,Z1084⟩,⟨Z1890,Z6344,Z1890,Z1890⟩,⟨(R u120 Z2822 120),Z7612,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22969 ok22969)
