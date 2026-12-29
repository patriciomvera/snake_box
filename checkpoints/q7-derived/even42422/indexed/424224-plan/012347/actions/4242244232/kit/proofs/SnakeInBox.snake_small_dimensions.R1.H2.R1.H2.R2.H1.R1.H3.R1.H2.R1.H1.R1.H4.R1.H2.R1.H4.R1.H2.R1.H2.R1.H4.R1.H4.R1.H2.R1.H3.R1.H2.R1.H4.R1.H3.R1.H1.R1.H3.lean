import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33366 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203659) (lf 15967641956364) (lf 3589)) (node (lf 10280714513697314) (lf 26886312000) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17062723127) (lf 14041353328680) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 29978869816) (lf 113357) (lf 113357))) (node (node (lf 27015844487) (lf 214327) (lf 22053681188) (lf 27015844487)) (node (lf 31321313929) (lf 7470651104317456) (lf 31321313929) (lf 31321313929)) (node (lf 14112033289) (lf 8880230121902134) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 16797529073712) (lf 29151847) (lf 29151847))) (node (node (lf 10876099081) (lf 199021) (lf 12254094320676) (lf 10876099081)) (node (lf 62740111) (lf 8878301950007320) (lf 62740111) (lf 62740111)) (node (lf 8389164252632206) (lf 17484844941376) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25166254492750) (lf 16236078438408) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 24872563351) (lf 14044985595928) (lf 12255704933424) (lf 24872563351)) (node (lf 5586648824694721558) (lf 14039999610910) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108231) (lf 14311929716744) (lf 108231) (lf 108231)) (node (lf 16271600233) (lf 21512068108) (lf 16271600233) (lf 16271600233)))) (node (node (node (lf 99975) (lf 208143) (lf 15970863194124) (lf 99975)) (node (lf 10351222038742022) (lf 34134096960) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17480431529118) (lf 8878991829134380) (lf 17480431529118) (lf 17480431529118)) (node (lf 15491736383648) (lf 16797525927972) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 71179) (lf 219457) (lf 12668048011312) (lf 71179)) (node (lf 61699755) (lf 13763241607184) (lf 61699755) (lf 61699755)) (node (lf 8177644761352328) (lf 14593515618362) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408839208) (lf 15971286831160) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 14315164081288) (lf 205173) (lf 8177090014781476) (lf 14315164081288)) (node (lf 20899323729960) (lf 14176633782296) (lf 20899323729960) (lf 20899323729960)) (node (lf 54894285) (lf 8881881805275208) (lf 54894285) (lf 54894285)) (node (lf 62773937) (lf 6203737748031496) (lf 62773937) (lf 62773937))) (node (node (lf 79507) (lf 15419376713758) (lf 7331842055243824) (lf 79507)) (node (lf 94777) (lf 8951007962242078) (lf 94777) (lf 94777)) (node (lf 31769177) (lf 29976715276) (lf 31769177) (lf 31769177)) (node (lf 66975467) (lf 24738033676) (lf 66975467) (lf 66975467)))) (node (node (node (lf 18098693) (lf 213279) (lf 11426507803662) (lf 18098693)) (node (lf 14105727527) (lf 17482170301516) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 8950597524426796) (lf 100933) (lf 100933)) (node (lf 120551) (lf 14523476500522) (lf 120551) (lf 120551))) (node (node (lf 9434640309819908) (lf 210255) (lf 26348652604) (lf 9434640309819908)) (node (lf 14642600485) (lf 8950868644239376) (lf 14642600485) (lf 14642600485)) (node (lf 14649952781) (lf 8951011720338490) (lf 14649952781) (lf 14649952781)) (node (lf 62773995) (lf 31999188028) (lf 62773995) (lf 62773995))) (node (node (lf 76435) (lf 13420736819216) (lf 15965226039334) (lf 76435)) (node (lf 7933290003) (lf 8951007156935704) (lf 7933290003) (lf 7933290003)) (node (lf 43603) (lf 17482160599116) (lf 43603) (lf 43603)) (node (lf 64875251) (lf 11700580406280) (lf 64875251) (lf 64875251))) (node (node (lf 10069198377858062) (lf 23103045676) (lf 8599305167347768) (lf 10069198377858062)) (node (lf 95803) (lf 11842330056744) (lf 95803) (lf 95803)) (node (lf 42523) (lf 31730751500) (lf 42523) (lf 42523)) (node (lf 34022746348) (lf 16377276024844) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 43848327) (lf 197931) (lf 11427313110036) (lf 43848327)) (node (lf 22726658697) (lf 17488621141116) (lf 22726658697) (lf 22726658697)) (node (lf 20746823) (lf 8954170937243692) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 14523746509872) (lf 28625477) (lf 28625477))) (node (node (lf 41754251) (lf 212315) (lf 8314941286140964) (lf 41754251)) (node (lf 31721609892) (lf 7469964983286808) (lf 31721609892) (lf 31721609892)) (node (lf 16247379040964) (lf 14595931543616) (lf 16247379040964) (lf 16247379040964)) (node (lf 66444011) (lf 16248990390376) (lf 66444011) (lf 66444011))) (node (node (lf 48050839) (lf 15412515341840) (lf 12667216490538) (lf 48050839)) (node (lf 64317093) (lf 8948396622106654) (lf 64317093) (lf 64317093)) (node (lf 8599858840176788) (lf 8954177916565600) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66448101) (lf 13487288907784) (lf 66448101) (lf 66448101))) (node (node (lf 42283665) (lf 26220199990) (lf 16798721298492) (lf 42283665)) (node (lf 17205419660442) (lf 8879266170172456) (lf 17205419660442) (lf 17205419660442)) (node (lf 128667) (lf 16246153730062) (lf 128667) (lf 128667)) (node (lf 8989227831901374) (lf 16378081334284) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 9735) (lf 209815) (lf 25517651980) (lf 9735)) (node (lf 45437605) (lf 27691621440) (lf 45437605) (lf 45437605)) (node (lf 17062196767) (lf 14178792283176) (lf 17062196767) (lf 17062196767)) (node (lf 65119) (lf 32002359406) (lf 65119) (lf 65119))) (node (node (lf 22720877189) (lf 205113) (lf 11704633152550) (lf 22720877189)) (node (lf 8175442375036040) (lf 8948394743058448) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 5912387943877872648) (lf 8950873744513078) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62771943) (lf 15349991373874) (lf 62771943) (lf 62771943))) (node (node (lf 9575653213215756) (lf 207213) (lf 8175440747327524) (lf 9575653213215756)) (node (lf 62750351) (lf 7049401782529048) (lf 62750351) (lf 62750351)) (node (lf 10892384841) (lf 7473132521691208) (lf 10892384841) (lf 10892384841)) (node (lf 62772943) (lf 7328125834763272) (lf 62772943) (lf 62772943))) (node (node (lf 24872563337) (lf 26212364312) (lf 8175442357940272) (lf 24872563337)) (node (lf 25684176563) (lf 21237891102) (lf 25684176563) (lf 25684176563)) (node (lf 126687) (lf 16795907975176) (lf 126687) (lf 126687)) (node (lf 31779385) (lf 12663457324044) (lf 31779385) (lf 31779385)))) (node (node (node (lf 83603) (lf 220433) (lf 16798721298444) (lf 83603)) (node (lf 31052354215) (lf 14183106911304) (lf 31052354215) (lf 31052354215)) (node (lf 8740696625) (lf 8879266707043372) (lf 8740696625) (lf 8740696625)) (node (lf 54885) (lf 14523743888422) (lf 54885) (lf 54885))) (node (node (lf 40705675) (lf 202053) (lf 15966582919216) (lf 40705675)) (node (lf 6588487205) (lf 15412515340304) (lf 6588487205) (lf 6588487205)) (node (lf 20748875) (lf 17479744651322) (lf 20748875) (lf 20748875)) (node (lf 12674634408300584) (lf 16385214307384) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 14317315498632) (lf 215971) (lf 8600951750447140) (lf 14317315498632)) (node (lf 10700453749739536) (lf 17337741770776) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 59089615) (lf 8954174695340104) (lf 59089615) (lf 59089615)) (node (lf 62247633) (lf 8174062599686152) (lf 62247633) (lf 62247633))) (node (node (lf 49100435) (lf 12529536101416) (lf 16241715607602) (lf 49100435)) (node (lf 7664849433) (lf 15414400696350) (lf 7664849433) (lf 7664849433)) (node (lf 31765017) (lf 29978816524) (lf 31765017) (lf 31765017)) (node (lf 129661) (lf 31180509196) (lf 129661) (lf 129661)))) (node (node (node (lf 51712645) (lf 220447) (lf 12113702576142) (lf 51712645)) (node (lf 7663276581) (lf 17345008171086) (lf 7663276581) (lf 7663276581)) (node (lf 5840188786643076100) (lf 8950872402335788) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120515) (lf 15349183967274) (lf 120515) (lf 120515))) (node (node (lf 10611334667) (lf 221519) (lf 31985818684) (lf 10611334667)) (node (lf 8199096845) (lf 8951006083193872) (lf 8199096845) (lf 8199096845)) (node (lf 5984586550283113484) (lf 8952248670928954) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65920747) (lf 15350799829054) (lf 65920747) (lf 65920747))) (node (node (lf 40184453) (lf 11839094937616) (lf 8177090283216934) (lf 40184453)) (node (lf 10774259140674578) (lf 8881875362824216) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 124627) (lf 8881882610581582) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 12112897269768) (lf 65922739) (lf 65922739))) (node (node (lf 25677872795) (lf 14044990838828) (lf 16793084132412) (lf 25677872795)) (node (lf 8202774043) (lf 12529510149160) (lf 8202774043) (lf 8202774043)) (node (lf 113363) (lf 32807643148) (lf 113363) (lf 113363)) (node (lf 34021169372) (lf 13078996995084) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 43855495) (lf 207147) (lf 8315626333429780) (lf 43855495)) (node (lf 31319216807) (lf 8876926486720528) (lf 31319216807) (lf 31319216807)) (node (lf 60658375) (lf 12806281786422) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 15349185540144) (lf 26511909) (lf 26511909))) (node (node (lf 27824823943) (lf 215393) (lf 11704338502692) (lf 27824823943)) (node (lf 62743211) (lf 6063277284020248) (lf 62743211) (lf 62743211)) (node (lf 14919441935) (lf 17482160576576) (lf 14919441935) (lf 14919441935)) (node (lf 34019333805) (lf 16386966215788) (lf 34019333805) (lf 34019333805))) (node (node (lf 48053911) (lf 26210267152) (lf 8597654020845610) (lf 48053911)) (node (lf 64320149) (lf 8948671500015646) (lf 64320149) (lf 64320149)) (node (lf 42567) (lf 14522125405192) (lf 42567) (lf 42567)) (node (lf 126583) (lf 16373517940744) (lf 126583) (lf 126583))) (node (node (lf 15414813339792) (lf 25007259706) (lf 7331843934292030) (lf 15414813339792)) (node (lf 16793237037) (lf 14178781265960) (lf 16793237037) (lf 16793237037)) (node (lf 32817757) (lf 15348104454164) (lf 32817757) (lf 32817757)) (node (lf 33354337) (lf 23638073356) (lf 33354337) (lf 33354337))))) (node (node (node (node (lf 69253) (lf 206089) (lf 31703726092) (lf 69253)) (node (lf 60119717) (lf 30107549760) (lf 60119717) (lf 60119717)) (node (lf 34275686071) (lf 15415742873640) (lf 34275686071) (lf 34275686071)) (node (lf 130783) (lf 14523474927652) (lf 130783) (lf 130783))) (node (node (lf 27022140041) (lf 199997) (lf 12117486886954) (lf 27022140041)) (node (lf 10492234943190562) (lf 8948669620967440) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31327621829) (lf 15417621921846) (lf 31327621829) (lf 31327621829)) (node (lf 64872167) (lf 16246163167282) (lf 64872167) (lf 64872167))) (node (node (lf 23794622089) (lf 203119) (lf 13491047004196) (lf 23794622089)) (node (lf 16380783053966) (lf 8878989144779800) (lf 16380783053966) (lf 16380783053966)) (node (lf 10892382737) (lf 8950876160432200) (lf 10892382737) (lf 10892382737)) (node (lf 122599) (lf 12116138418184) (lf 122599) (lf 122599))) (node (node (lf 7610840062175368) (lf 13423424854046) (lf 13492657616944) (lf 7610840062175368)) (node (lf 25683650215) (lf 8880226900676638) (lf 25683650215) (lf 25683650215)) (node (lf 126615) (lf 58540044) (lf 126615) (lf 126615)) (node (lf 128635) (lf 11702186289164) (lf 128635) (lf 128635)))) (node (node (node (lf 3412485) (lf 205077) (lf 12116139991054) (lf 3412485)) (node (lf 8104935117636742) (lf 26894725192) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17070649) (lf 14179318136876) (lf 17070649) (lf 17070649)) (node (lf 58983) (lf 29974100006) (lf 58983) (lf 58983))) (node (node (lf 53302923) (lf 213321) (lf 16241729263666) (lf 53302923)) (node (lf 8199099941) (lf 7191375148781584) (lf 8199099941) (lf 8199099941)) (node (lf 53843595) (lf 8950599403475002) (lf 53843595) (lf 53843595)) (node (lf 61196969) (lf 29980392508) (lf 61196969) (lf 61196969))) (node (node (lf 47003283) (lf 201607) (lf 12116923801638) (lf 47003283)) (node (lf 46486161) (lf 8880226095370264) (lf 46486161) (lf 46486161)) (node (lf 59089613) (lf 7895895282591820) (lf 59089613) (lf 59089613)) (node (lf 32005804240) (lf 6485350165793800) (lf 32005804240) (lf 32005804240))) (node (node (lf 29569922196) (lf 15419379335208) (lf 15967641958456) (lf 29569922196)) (node (lf 16257413673) (lf 8954169058195486) (lf 16257413673) (lf 16257413673)) (node (lf 59093705) (lf 28369779724) (lf 59093705) (lf 59093705)) (node (lf 32827965) (lf 12116652214284) (lf 32827965) (lf 32827965)))) (node (node (node (lf 69127) (lf 204069) (lf 14312731080718) (lf 69127)) (node (lf 14107824677) (lf 17345813477460) (lf 14107824677) (lf 14107824677)) (node (lf 30789702341) (lf 14591646017580) (lf 30789702341) (lf 30789702341)) (node (lf 100003) (lf 15349989276714) (lf 100003) (lf 100003))) (node (node (lf 21378702987) (lf 214357) (lf 16795511613520) (lf 21378702987)) (node (lf 23801976485) (lf 15412521648144) (lf 23801976485) (lf 23801976485)) (node (lf 29717011141) (lf 14045636759616) (lf 29717011141) (lf 29717011141)) (node (lf 61707947) (lf 16247776925758) (lf 61707947) (lf 61707947))) (node (node (lf 109205) (lf 19344949264) (lf 12117460672554) (lf 109205)) (node (lf 63794867) (lf 6063278089326622) (lf 63794867) (lf 63794867)) (node (lf 15725791765) (lf 8954175500646478) (lf 15725791765) (lf 15725791765)) (node (lf 13097123769017444) (lf 8315624722817032) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 7824008820896910) (lf 14594746656812) (lf 16381571008572) (lf 7824008820896910)) (node (lf 8471209515) (lf 8878991292263464) (lf 8471209515) (lf 8471209515)) (node (lf 114379) (lf 15348102881294) (lf 114379) (lf 114379)) (node (lf 33349183) (lf 12254897001484) (lf 33349183) (lf 33349183)))) (node (node (node (lf 9804452357) (lf 207153) (lf 14313536387092) (lf 9804452357)) (node (lf 24876765861) (lf 10877021469712) (lf 24876765861) (lf 24876765861)) (node (lf 60657287) (lf 14043220836406) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 15349990849584) (lf 61196965) (lf 61196965))) (node (node (lf 74257) (lf 200035) (lf 8315216164049956) (lf 74257)) (node (lf 50160271) (lf 7189177199251480) (lf 50160271) (lf 50160271)) (node (lf 6020685853485732878) (lf 17344989535296) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66443981) (lf 21510494216) (lf 66443981) (lf 66443981))) (node (node (lf 7656974857) (lf 17476662393872) (lf 15965762910250) (lf 7656974857)) (node (lf 32797451412) (lf 12528182651934) (lf 32797451412) (lf 32797451412)) (node (lf 36375) (lf 14524541333512) (lf 36375) (lf 36375)) (node (lf 33353271) (lf 7331836686534664) (lf 33353271) (lf 33353271))) (node (node (lf 26147) (lf 14043780519994) (lf 26147) (lf 26147)) (node (lf 21732014455354) (lf 17339889254440) (lf 21732014455354) (lf 21732014455354)) (node (lf 59095765) (lf 15972888006676) (lf 59095765) (lf 59095765)) (node (lf 32830017) (lf 15966568210444) (lf 32830017) (lf 32830017))))) (node (node (node (node (lf 99973) (lf 204045) (lf 15968447265804) (lf 99973)) (node (lf 10347921624810502) (lf 33855406115) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 50163359) (lf 17477328760872) (lf 50163359) (lf 50163359)) (node (lf 30257029793) (lf 28362962980) (lf 30257029793) (lf 30257029793))) (node (node (lf 7048438653193348) (lf 208189) (lf 13491876431914) (lf 7048438653193348)) (node (lf 49109675) (lf 7894100523119632) (lf 49109675) (lf 49109675)) (node (lf 31327621769) (lf 17479207809078) (lf 31327621769) (lf 31327621769)) (node (lf 8671741968485542) (lf 29978818616) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28093784713) (lf 218023) (lf 16377276037156) (lf 28093784713)) (node (lf 6588486161) (lf 8879264022688792) (lf 6588486161) (lf 6588486161)) (node (lf 13040392721) (lf 8951013599386696) (lf 13040392721) (lf 13040392721)) (node (lf 66969323) (lf 13490527963144) (lf 66969323) (lf 66969323))) (node (node (lf 79387) (lf 13765814292510) (lf 16378886649904) (lf 79387)) (node (lf 8668436978558102) (lf 8880501778585630) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374409) (lf 29974088716) (lf 23374409) (lf 23374409)) (node (lf 66451187) (lf 22053668876) (lf 66451187) (lf 66451187)))) (node (node (node (lf 5511685) (lf 214297) (lf 14315163262990) (lf 5511685)) (node (lf 5513169417) (lf 17481641819208) (lf 5513169417) (lf 5513169417)) (node (lf 35395) (lf 17340426125356) (lf 35395) (lf 35395)) (node (lf 120549) (lf 15972892725286) (lf 120549) (lf 120549))) (node (node (lf 9432437527680004) (lf 211277) (lf 14318389207096) (lf 9432437527680004)) (node (lf 14645746219) (lf 8950593766330384) (lf 14645746219) (lf 14645746219)) (node (lf 105037) (lf 8880505536682042) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 31193878588) (lf 29153899) (lf 29153899))) (node (node (lf 11415071237) (lf 219519) (lf 8175441015762982) (lf 11415071237)) (node (lf 46488233) (lf 8880500973279256) (lf 46488233) (lf 46488233)) (node (lf 30253879953) (lf 15420574711884) (lf 30253879953) (lf 30253879953)) (node (lf 32004743344) (lf 8314937528044552) (lf 32004743344) (lf 32004743344))) (node (node (lf 57753748) (lf 13424770706476) (lf 8316593237949496) (lf 57753748)) (node (lf 48590505) (lf 7048716735240232) (lf 48590505) (lf 48590505)) (node (lf 47699) (lf 28374507532) (lf 47699) (lf 47699)) (node (lf 16807942717) (lf 13491046991884) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 10231303) (lf 202023) (lf 16786641680398) (lf 10231303)) (node (lf 14105727497) (lf 17484863044704) (lf 14105727497) (lf 14105727497)) (node (lf 8036082504795268) (lf 8881878047178796) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30724709) (lf 15972893773866) (lf 30724709) (lf 30724709))) (node (node (lf 27821153927) (lf 214359) (lf 6485353923890212) (lf 27821153927)) (node (lf 23667758244) (lf 17474107535376) (lf 23667758244) (lf 23667758244)) (node (lf 15146256012484) (lf 26875039808) (lf 15146256012484) (lf 15146256012484)) (node (lf 12815647313020972) (lf 15971289976900) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 14433815) (lf 14178127485968) (lf 8174891796815914) (lf 14433815)) (node (lf 48588453) (lf 7259546749259806) (lf 48588453) (lf 48588453)) (node (lf 32939281045) (lf 17483234340948) (lf 32939281045) (lf 32939281045)) (node (lf 34021435093) (lf 6697693350490120) (lf 34021435093) (lf 34021435093))) (node (node (lf 42286737) (lf 23128240172) (lf 16383181627452) (lf 42286737)) (node (lf 33737762475) (lf 7260785042027560) (lf 33737762475) (lf 33737762475)) (node (lf 128723) (lf 29967808526) (lf 128723) (lf 128723)) (node (lf 17557085609182) (lf 13491852301324) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 9808654857) (lf 202035) (lf 11429486808100) (lf 9808654857)) (node (lf 31321313957) (lf 6063276210278416) (lf 31321313957) (lf 31321313957)) (node (lf 10890808841) (lf 17341768302646) (lf 10890808841) (lf 10890808841)) (node (lf 64342725) (lf 15972895346736) (lf 64342725) (lf 64342725))) (node (node (lf 6581132809) (lf 202089) (lf 6908253586874404) (lf 6581132809)) (node (lf 44912271) (lf 8948395816800280) (lf 44912271) (lf 44912271)) (node (lf 32132931215) (lf 17345794844736) (lf 32132931215) (lf 32132931215)) (node (lf 31869737645) (lf 12662652016648) (lf 31869737645) (lf 31869737645))) (node (node (lf 9857679021583368) (lf 11841667356696) (lf 8316591358901290) (lf 9857679021583368)) (node (lf 8470687283) (lf 12803060560926) (lf 8470687283) (lf 8470687283)) (node (lf 114393) (lf 15349980363784) (lf 114393) (lf 114393)) (node (lf 66973367) (lf 8388192490790920) (lf 66973367) (lf 66973367))) (node (node (lf 91811) (lf 26221277242) (lf 91811) (lf 91811)) (node (lf 8740697655) (lf 13766475419688) (lf 8740697655) (lf 8740697655)) (node (lf 58043085) (lf 29975199786) (lf 58043085) (lf 58043085)) (node (lf 199555) (lf 24711819276) (lf 199555) (lf 199555)))))) (node (node (node (node (node (lf 5637) (lf 204035) (lf 16242520911884) (lf 5637)) (node (lf 5263725831013024772) (lf 26894700608) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723103) (lf 8880503120762920) (lf 17062723103) (lf 17062723103)) (node (lf 129757) (lf 55394364) (lf 129757) (lf 129757))) (node (node (lf 22722974343) (lf 219447) (lf 14315704852516) (lf 22722974343)) (node (lf 6486041818646664) (lf 7892863572529168) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 14114132489) (lf 8950598866604086) (lf 14114132489) (lf 14114132489)) (node (lf 27577895) (lf 14524552343602) (lf 27577895) (lf 27577895))) (node (node (lf 10884489741) (lf 200045) (lf 12666411184164) (lf 10884489741)) (node (lf 50155151) (lf 8948670694709272) (lf 50155151) (lf 50155151)) (node (lf 8389164252630158) (lf 33855434816) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25168269071438) (lf 11014210853896) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 21649238665) (lf 14182424550424) (lf 12668021796912) (lf 21649238665)) (node (lf 5588619561984091174) (lf 14177439088670) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126675) (lf 15352396292104) (lf 126675) (lf 126675)) (node (lf 16271600185) (lf 11289062546444) (lf 16271600185) (lf 16271600185)))) (node (node (node (lf 75403) (lf 211217) (lf 16245742149644) (lf 75403)) (node (lf 48059047) (lf 34142485568) (lf 48059047) (lf 48059047)) (node (lf 8740698681) (lf 8949360573836332) (lf 8740698681) (lf 8740698681)) (node (lf 15491736379552) (lf 14522670142502) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 3938827) (lf 222127) (lf 23664293936) (lf 3938827)) (node (lf 61691531) (lf 14038120562704) (lf 61691531) (lf 61691531)) (node (lf 8177645701663880) (lf 15418152484922) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12673603213496360) (lf 15972897443896) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 14317311564936) (lf 207221) (lf 8317827504185380) (lf 14317311564936)) (node (lf 20897309151248) (lf 14588952215576) (lf 20897309151248) (lf 20897309151248)) (node (lf 30253883081) (lf 8952250549977160) (lf 30253883081) (lf 30253883081)) (node (lf 62771921) (lf 6485212726839304) (lf 62771921) (lf 62771921))) (node (node (lf 79499) (lf 26213937182) (lf 8317004481071152) (lf 79499)) (node (lf 8739122729) (lf 14589766969374) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 28366627852) (lf 25473561) (lf 25473561)) (node (lf 66975419) (lf 41973772) (lf 66975419) (lf 66975419)))) (node (node (node (lf 18106885) (lf 215327) (lf 11701385712654) (lf 18106885)) (node (lf 7661178377) (lf 17482178690124) (lf 7661178377) (lf 7661178377)) (node (lf 11428729413) (lf 7473128763594796) (lf 11428729413) (lf 11428729413)) (node (lf 124647) (lf 15348110221354) (lf 124647) (lf 124647))) (node (node (lf 73231) (lf 213327) (lf 27959271484) (lf 73231)) (node (lf 8200149517) (lf 7895474912664592) (lf 8200149517) (lf 8200149517)) (node (lf 5984586550283113540) (lf 8881055292500026) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65919723) (lf 32002333756) (lf 65919723) (lf 65919723))) (node (node (lf 40184453) (lf 13421542128656) (lf 16240104994854) (lf 40184453)) (node (lf 15450533427) (lf 7895888303269912) (lf 15450533427) (lf 15450533427)) (node (lf 42515) (lf 8954175232211020) (lf 42515) (lf 42515)) (node (lf 65923827) (lf 7330049980126216) (lf 65923827) (lf 65923827))) (node (node (lf 10069198377856014) (lf 26217578540) (lf 8319479455993912) (lf 10069198377856014)) (node (lf 8471737907) (lf 8878304097490984) (lf 8471737907) (lf 8471737907)) (node (lf 38427) (lf 31733897228) (lf 38427) (lf 38427)) (node (lf 34022746332) (lf 16789594458124) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 52236935) (lf 199979) (lf 6204151675507732) (lf 52236935)) (node (lf 31317118629) (lf 10464704606224) (lf 31317118629) (lf 31317118629)) (node (lf 27038279) (lf 12806267106358) (lf 27038279) (lf 27038279)) (node (lf 28625445) (lf 15348380230704) (lf 28625445) (lf 28625445))) (node (node (lf 27824823947) (lf 207763) (lf 8385310030842916) (lf 27824823947)) (node (lf 46487207) (lf 10878109891608) (lf 46487207) (lf 46487207)) (node (lf 106063) (lf 15420568410176) (lf 106063) (lf 106063)) (node (lf 62248653) (lf 16248993536104) (lf 62248653) (lf 62248653))) (node (node (lf 41758355) (lf 15419373043728) (lf 6697697913892906) (lf 41758355)) (node (lf 64317077) (lf 11840973199390) (lf 64317077) (lf 64317077)) (node (lf 8600133718083732) (lf 17488603052152) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66448085) (lf 14311925774344) (lf 66448085) (lf 66448085))) (node (node (lf 59064985) (lf 15419383005238) (lf 16386939738172) (lf 59064985)) (node (lf 17205014647962) (lf 8949634914874408) (lf 17205014647962) (lf 17205014647962)) (node (lf 8811378329097370) (lf 16385203297294) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33356409) (lf 16790399767564) (lf 33356409) (lf 33356409))))) (node (node (node (node (lf 9739) (lf 222127) (lf 26324531212) (lf 9739)) (node (lf 44386949) (lf 27700010048) (lf 44386949) (lf 44386949)) (node (lf 17062194719) (lf 8951009304419368) (lf 17062194719) (lf 17062194719)) (node (lf 48671) (lf 32807665780) (lf 48671) (lf 48671))) (node (node (lf 22722974341) (lf 208185) (lf 12116950016038) (lf 22722974341)) (node (lf 8175442375035016) (lf 11839094151184) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5912387943877871624) (lf 14180671331382) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64869095) (lf 14526162962482) (lf 64869095) (lf 64869095))) (node (node (lf 9575653213215752) (lf 209261) (lf 8316178236731428) (lf 9575653213215752)) (node (lf 13080367549582) (lf 7190139271932952) (lf 13080367549582) (lf 13080367549582)) (node (lf 13040393805) (lf 7895344989902920) (lf 13040393805) (lf 13040393805)) (node (lf 122603) (lf 10188751906824) (lf 122603) (lf 122603))) (node (node (lf 29167530633) (lf 17343520503832) (lf 8316179847344176) (lf 29167530633)) (node (lf 24878343847) (lf 17338547077150) (lf 24878343847) (lf 24878343847)) (node (lf 114327) (lf 28357172236) (lf 114327) (lf 114327)) (node (lf 16271069753) (lf 19074653196) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 99987) (lf 198933) (lf 16386939738124) (lf 99987)) (node (lf 48057991) (lf 15420049113160) (lf 48057991) (lf 48057991)) (node (lf 17071673) (lf 8949635451745324) (lf 17071673) (lf 17071673)) (node (lf 58981) (lf 14524549197862) (lf 58981) (lf 58981))) (node (node (lf 44899979) (lf 206149) (lf 16241460828208) (lf 44899979)) (node (lf 8200149547) (lf 19358842896) (lf 8200149547) (lf 8200149547)) (node (lf 20747787) (lf 7191380785926202) (lf 20747787) (lf 20747787)) (node (lf 61198025) (lf 16795920558136) (lf 61198025) (lf 61198025))) (node (node (lf 13380115) (lf 217465) (lf 8390120394250276) (lf 13380115)) (node (lf 46488233) (lf 17475181248536) (lf 46488233) (lf 46488233)) (node (lf 54894225) (lf 7895482965728332) (lf 54894225) (lf 54894225)) (node (lf 62247601) (lf 8314800089090056) (lf 62247601) (lf 62247601))) (node (node (lf 49100427) (lf 22591340584) (lf 13081412925496) (lf 49100427)) (node (lf 16255315497) (lf 8881876168130590) (lf 16255315497) (lf 16255315497)) (node (lf 59093717) (lf 21788684) (lf 59093717) (lf 59093717)) (node (lf 32831085) (lf 31717382156) (lf 32831085) (lf 32831085)))) (node (node (node (lf 43330181) (lf 198949) (lf 7330463102296078) (lf 43330181)) (node (lf 6587435529) (lf 17482447125582) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336398889988) (lf 14179329154092) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120483) (lf 28364535850) (lf 120483) (lf 120483))) (node (node (lf 10611334663) (lf 203089) (lf 32791128124) (lf 10611334663)) (node (lf 14645746213) (lf 14587887921168) (lf 14645746213) (lf 14645746213)) (node (lf 5984586550283110412) (lf 17342305202234) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 15352410447934) (lf 62772939) (lf 62772939))) (node (node (lf 55915157) (lf 13423421184016) (lf 8389845784776742) (lf 55915157)) (node (lf 10774259677545490) (lf 17337741799448) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108179) (lf 8952251355283534) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 6697143594672136) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25677872783) (lf 14179340426284) (lf 14319978842172) (lf 25677872783)) (node (lf 16524801587) (lf 7190141419416616) (lf 16524801587) (lf 16524801587)) (node (lf 113355) (lf 29972569102) (lf 113355) (lf 113355)) (node (lf 130687) (lf 14315952294924) (lf 130687) (lf 130687)))) (node (node (node (lf 6977933276680327) (lf 198961) (lf 12664263700500) (lf 6977933276680327)) (node (lf 24874667657) (lf 8947295231422480) (lf 24874667657) (lf 24874667657)) (node (lf 52792967) (lf 8879268049220662) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 23644108848) (lf 62247653) (lf 62247653))) (node (node (lf 54337159) (lf 217441) (lf 6696735035905060) (lf 54337159)) (node (lf 50160295) (lf 6415121007530008) (lf 50160295) (lf 50160295)) (node (lf 14918913551) (lf 14596199980096) (lf 14918913551) (lf 14918913551)) (node (lf 66444005) (lf 16799283079276) (lf 66444005) (lf 66444005))) (node (node (lf 48049799) (lf 17336668014096) (lf 13079533877290) (lf 48049799)) (node (lf 64309909) (lf 6556821374921758) (lf 64309909) (lf 64309909)) (node (lf 61011) (lf 14522662278152) (lf 61011) (lf 61011)) (node (lf 33354359) (lf 16785836374024) (lf 33354359) (lf 33354359))) (node (node (lf 18979) (lf 26221248570) (lf 8317831799152708) (lf 18979)) (node (lf 16794286637) (lf 14591099699240) (lf 16794286637) (lf 16794286637)) (node (lf 24422989) (lf 15349178200084) (lf 24422989) (lf 24422989)) (node (lf 33354305) (lf 13080339177484) (lf 33354305) (lf 33354305))))) (node (node (node (node (lf 71301) (lf 198925) (lf 31972685836) (lf 71301)) (node (lf 60115589) (lf 30115938368) (lf 60115589) (lf 60115589)) (node (lf 50165407) (lf 8881877510307880) (lf 50165407) (lf 50165407)) (node (lf 114335) (lf 15348108648484) (lf 114335) (lf 114335))) (node (node (lf 27022144137) (lf 203069) (lf 12254925841450) (lf 27022144137)) (node (lf 10492233063875594) (lf 12526288923664) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 28104297097) (lf 8881879389356086) (lf 28104297097) (lf 28104297097)) (node (lf 62770855) (lf 16383602121778) (lf 62770855) (lf 62770855))) (node (node (lf 28089589385) (lf 204143) (lf 14315683870756) (lf 28089589385)) (node (lf 16380781481102) (lf 12802240574488) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040393745) (lf 7895482428857416) (lf 13040393745) (lf 13040393745)) (node (lf 66969295) (lf 12665894236168) (lf 66969295) (lf 66969295))) (node (node (lf 7612490269928596) (lf 13425303909406) (lf 14317294483504) (lf 7612490269928596)) (node (lf 33201942195) (lf 8950595645378590) (lf 33201942195) (lf 33201942195)) (node (lf 8670640303869078) (lf 28362950668) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32831035) (lf 12114504722444) (lf 32831035) (lf 32831035)))) (node (node (node (lf 5509637) (lf 206101) (lf 12665895809038) (lf 5509637)) (node (lf 86569) (lf 17344194476104) (lf 86569) (lf 86569)) (node (lf 17070641) (lf 14591636570156) (lf 17070641) (lf 17070641)) (node (lf 58987) (lf 15349988228134) (lf 58987) (lf 58987))) (node (node (lf 13904191757451) (lf 214345) (lf 24738035768) (lf 13904191757451)) (node (lf 6051088909) (lf 7472850127589392) (lf 6051088909) (lf 6051088909)) (node (lf 61710027) (lf 7262024408537146) (lf 61710027) (lf 61710027)) (node (lf 61182633) (lf 28371355708) (lf 61182633) (lf 61182633))) (node (node (lf 7400970914441363) (lf 213919) (lf 8174891259944998) (lf 7400970914441363)) (node (lf 90793) (lf 8950594840072216) (lf 90793) (lf 90793)) (node (lf 30253882001) (lf 14595940984908) (lf 30253882001) (lf 30253882001)) (node (lf 32005804208) (lf 11425702497288) (lf 32005804208) (lf 32005804208))) (node (node (lf 29569922196) (lf 22591369256) (lf 16242520913976) (lf 29569922196)) (node (lf 16257413657) (lf 6415398032922664) (lf 16257413657) (lf 16257413657)) (node (lf 59093657) (lf 29980392460) (lf 59093657) (lf 59093657)) (node (lf 32823901) (lf 12666410125324) (lf 32823901) (lf 32823901)))) (node (node (node (lf 3936775) (lf 207141) (lf 15962004813838) (lf 3936775)) (node (lf 14103628297) (lf 30115950688) (lf 14103628297) (lf 14103628297)) (node (lf 30791801541) (lf 8881053413451820) (lf 30791801541) (lf 30791801541)) (node (lf 8530729332999330) (lf 14526160865322) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 38084235) (lf 217429) (lf 16798732839016) (lf 38084235)) (node (lf 31856089771) (lf 8881874289082384) (lf 31856089771) (lf 31856089771)) (node (lf 31864494789) (lf 14183076237376) (lf 31864494789) (lf 31864494789)) (node (lf 8812479994762410) (lf 16385215880254) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 77335) (lf 26210238480) (lf 6697148158074922) (lf 77335)) (node (lf 49112723) (lf 6555859302240286) (lf 49112723) (lf 49112723)) (node (lf 6128983214411523140) (lf 15421648453716) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13096848487663700) (lf 12250336224264) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 7824008820894862) (lf 15416291016748) (lf 16793889441852) (lf 7824008820894862)) (node (lf 5660817894048289818) (lf 8949360036965416) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128735) (lf 14523737596942) (lf 128735) (lf 128735)) (node (lf 6885977045520137278) (lf 12667215434764) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 5509489161) (lf 208177) (lf 15962810120212) (lf 5509489161)) (node (lf 23800924809) (lf 10877036149776) (lf 23800924809) (lf 23800924809)) (node (lf 8106588688450694) (lf 14180660314166) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64346853) (lf 14526162438192) (lf 64346853) (lf 64346853))) (node (node (lf 2285640201) (lf 202083) (lf 8385584908751908) (lf 2285640201)) (node (lf 62750385) (lf 7470652178059288) (lf 62750385) (lf 62750385)) (node (lf 6020685853485730830) (lf 17482429013056) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66443949) (lf 11288257239048) (lf 66443949) (lf 66443949))) (node (node (lf 9855475836790792) (lf 17474107508240) (lf 16240641865770) (lf 9855475836790792)) (node (lf 32795871380) (lf 8878989950086174) (lf 32795871380) (lf 32795871380)) (node (lf 60951) (lf 15349175054344) (lf 60951) (lf 60951)) (node (lf 66973427) (lf 8176261622958088) (lf 66973427) (lf 66973427))) (node (node (lf 84643) (lf 14182433463354) (lf 84643) (lf 84643)) (node (lf 21732013667372) (lf 17477328732200) (lf 21732013667372) (lf 21732013667372)) (node (lf 59095757) (lf 29973626916) (lf 59095757) (lf 59095757)) (node (lf 32817729) (lf 16241447165964) (lf 32817729) (lf 32817729))))) (node (node (node (node (lf 71303) (lf 206093) (lf 16243326221324) (lf 71303)) (node (lf 10351222039006754) (lf 33865660480) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 66944695) (lf 8954170400372776) (lf 66944695) (lf 66944695)) (node (lf 30255981217) (lf 29973575716) (lf 30255981217) (lf 30255981217))) (node (node (lf 7048439726935172) (lf 203071) (lf 15965777612842) (lf 7048439726935172)) (node (lf 45438603) (lf 12801181512720) (lf 45438603) (lf 45438603)) (node (lf 8177645701663940) (lf 13768878751802) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 15349992946744) (lf 119401) (lf 119401))) (node (node (lf 28097979017) (lf 199029) (lf 16789594470436) (lf 28097979017)) (node (lf 8737020433) (lf 8949632767390744) (lf 8737020433) (lf 8737020433)) (node (lf 13040390673) (lf 14595404113992) (lf 13040390673) (lf 13040390673)) (node (lf 66969295) (lf 14315161690120) (lf 66969295) (lf 66969295))) (node (node (lf 8140299) (lf 13770109259806) (lf 16791205083184) (lf 8140299)) (node (lf 8668024526163094) (lf 8950870523287582) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 31765077) (lf 28364526604) (lf 31765077) (lf 31765077)) (node (lf 66451179) (lf 22322105356) (lf 66451179) (lf 66451179)))) (node (node (node (lf 9705989) (lf 217369) (lf 6203738553337870) (lf 9705989)) (node (lf 14103629349) (lf 27423207500) (lf 14103629349) (lf 14103629349)) (node (lf 101059) (lf 17477865603116) (lf 101059) (lf 101059)) (node (lf 124645) (lf 16246160021542) (lf 124645) (lf 124645))) (node (node (lf 9434636550935556) (lf 212301) (lf 15967656661048) (lf 9434636550935556)) (node (lf 14641550861) (lf 7262018771392528) (lf 14641550861) (lf 14641550861)) (node (lf 14651005509) (lf 8950874281383994) (lf 14651005509) (lf 14651005509)) (node (lf 28628523) (lf 31197024316) (lf 28628523) (lf 28628523))) (node (node (lf 18969802318852) (lf 221567) (lf 8316178505166886) (lf 18969802318852)) (node (lf 46488209) (lf 8950869717981208) (lf 46488209) (lf 46488209)) (node (lf 54891153) (lf 8881882342146124) (lf 54891153) (lf 54891153)) (node (lf 31736307888) (lf 8385306272746504) (lf 31736307888) (lf 31736307888))) (node (node (lf 81439) (lf 13425307579436) (lf 7331843128985656) (lf 81439)) (node (lf 48590489) (lf 7189454224644136) (lf 48590489) (lf 48590489)) (node (lf 47691) (lf 29985120268) (lf 47691) (lf 47691)) (node (lf 34023009005) (lf 14315683858444) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 10235399) (lf 204071) (lf 7331837491841038) (lf 10235399)) (node (lf 14107824649) (lf 33865660536) (lf 14107824649) (lf 14107824649)) (node (lf 8036632260609156) (lf 8952246791880748) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576901) (lf 16246161070122) (lf 27576901) (lf 27576901))) (node (node (lf 41755279) (lf 217431) (lf 11429460593700) (lf 41755279)) (node (lf 16241464267940) (lf 8954167179147280) (lf 16241464267940) (lf 16241464267940)) (node (lf 16245767640260) (lf 17344184225856) (lf 16245767640260) (lf 16245767640260)) (node (lf 12814616116631596) (lf 16246167885892) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 40185491) (lf 14182422453264) (lf 8315629286219818) (lf 40185491)) (node (lf 48588437) (lf 7892865451577374) (lf 48588437) (lf 48588437)) (node (lf 8600134121530564) (lf 8954176305952852) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66448115) (lf 7331012052807688) (lf 66448115) (lf 66448115))) (node (node (lf 59064991) (lf 23116940844) (lf 16795500060732) (lf 59064991)) (node (lf 13081846043802) (lf 7471891276133416) (lf 13081846043802) (lf 13081846043802)) (node (lf 108187) (lf 15349981936654) (lf 108187) (lf 108187)) (node (lf 17557085600958) (lf 14316489167884) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 4758337232222555140) (lf 205107) (lf 11704364717092) (lf 4758337232222555140)) (node (lf 31317117577) (lf 6555857423192080) (lf 31317117577) (lf 31317117577)) (node (lf 14112034313) (lf 17479207780406) (lf 14112034313) (lf 14112034313)) (node (lf 64342693) (lf 16246162642992) (lf 64342693) (lf 64342693))) (node (node (lf 10876100105) (lf 204137) (lf 8174890991509540) (lf 10876100105)) (node (lf 62740135) (lf 11840167893016) (lf 62740135) (lf 62740135)) (node (lf 32132404879) (lf 17483234322496) (lf 32132404879) (lf 32132404879)) (node (lf 8882779749193900) (lf 18269345800) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 9857679021582344) (lf 13423423281176) (lf 7331841249937450) (lf 9857679021582344)) (node (lf 7664854567) (lf 8879264827995166) (lf 7664854567) (lf 7664854567)) (node (lf 111303) (lf 14526151952392) (lf 111303) (lf 111303)) (node (lf 64868023) (lf 8599298724896776) (lf 64868023) (lf 64868023))) (node (node (lf 84517) (lf 17342315427898) (lf 84517) (lf 84517)) (node (lf 8740697631) (lf 8880228242853928) (lf 8740697631) (lf 8740697631)) (node (lf 66435797) (lf 29976772656) (lf 66435797) (lf 66435797)) (node (lf 199939) (lf 13081412923404) (lf 199939) (lf 199939)))))) (node (node (node (node (node (lf 9733) (lf 205711) (lf 16379960389644) (lf 9733)) (node (lf 10280713976038404) (lf 27423184960) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8471211551) (lf 8950871865464872) (lf 8471211551) (lf 8471211551)) (node (lf 49759) (lf 58540092) (lf 49759) (lf 49759))) (node (node (lf 27022135943) (lf 198969) (lf 15964972306468) (lf 27022135943)) (node (lf 8175442375036068) (lf 11564230922256) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 5912387943877872708) (lf 14043232376886) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150759) (lf 15349186064434) (lf 29150759) (lf 29150759))) (node (node (lf 10884489737) (lf 203117) (lf 6697697108586532) (lf 10884489737)) (node (lf 62750375) (lf 6556820569615384) (lf 62750375) (lf 62750375)) (node (lf 8389164117101710) (lf 34124394560) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25168269069390) (lf 6202225919532040) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 24872563349) (lf 15419375140888) (lf 6697698719199280) (lf 24872563349)) (node (lf 5588619561984091158) (lf 14589757521950) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 15972884860936) (lf 108183) (lf 108183)) (node (lf 31780457) (lf 11701380979724) (lf 31780457) (lf 31780457)))) (node (node (node (lf 83595) (lf 215313) (lf 16383181627404) (lf 83595)) (node (lf 44387975) (lf 14045667956808) (lf 44387975) (lf 44387975)) (node (lf 8740698673) (lf 12804924929068) (lf 8740698673) (lf 8740698673)) (node (lf 15491735330976) (lf 14523475451942) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 11278859) (lf 198981) (lf 13080364874800) (lf 11278859)) (node (lf 8245948021818506) (lf 14175560040464) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177645701662856) (lf 24995987514) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489412817325690920) (lf 16246164740152) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14317315498638) (lf 203659) (lf 8319476771639332) (lf 14317315498638)) (node (lf 20899323729936) (lf 15413589082136) (lf 20899323729936) (lf 20899323729936)) (node (lf 54894281) (lf 17344184250440) (lf 54894281) (lf 54894281)) (node (lf 62771889) (lf 11288263542792) (lf 62771889) (lf 62771889))) (node (node (lf 95899) (lf 17343522076702) (lf 8601228238968880) (lf 95899)) (node (lf 8739122713) (lf 8881051534403614) (lf 8739122713) (lf 8739122713)) (node (lf 31765065) (lf 29977240588) (lf 31765065) (lf 31765065)) (node (lf 65922747) (lf 25543343116) (lf 65922747) (lf 65922747)))) (node (node (node (lf 39129733) (lf 217375) (lf 7330050785432590) (lf 39129733)) (node (lf 14107824679) (lf 15420862808142) (lf 14107824679) (lf 14107824679)) (node (lf 11427678725) (lf 14041890199596) (lf 11427678725) (lf 11427678725)) (node (lf 118467) (lf 14523744937002) (lf 118467) (lf 118467))) (node (node (lf 4165213707) (lf 215375) (lf 31180509244) (lf 4165213707)) (node (lf 14645748269) (lf 14175571057680) (lf 14645748269) (lf 14645748269)) (node (lf 5984022775292528652) (lf 15418158792762) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62248651) (lf 32804497468) (lf 62248651) (lf 62248651))) (node (node (lf 78485) (lf 11566787350544) (lf 16377544472614) (lf 78485)) (node (lf 10770410849977362) (lf 14588961663000) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109267) (lf 14596209420366) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 8315212405953544) (lf 64349875) (lf 64349875))) (node (node (lf 5155429569463331854) (lf 13767023562796) (lf 13494536666172) (lf 5155429569463331854)) (node (lf 8471737899) (lf 8948672842192936) (lf 8471737899) (lf 8471737899)) (node (lf 6237280849675981850) (lf 32002333708) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34022742236) (lf 12666678561804) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 39657095) (lf 203051) (lf 11702191019028) (lf 39657095)) (node (lf 24876765863) (lf 7469551592681488) (lf 24876765863) (lf 24876765863)) (node (lf 19172871) (lf 7190418176373814) (lf 19172871) (lf 19172871)) (node (lf 30722629) (lf 12668027826224) (lf 30722629) (lf 30722629))) (node (node (lf 54337163) (lf 211297) (lf 6204153822991396) (lf 54337163)) (node (lf 50160299) (lf 8877339877325848) (lf 50160299) (lf 50160299)) (node (lf 10892383815) (lf 27411912768) (lf 10892383815) (lf 10892383815)) (node (lf 62248621) (lf 16386432490600) (lf 62248621) (lf 62248621))) (node (node (lf 48049811) (lf 21915299856) (lf 8175441552633898) (lf 48049811)) (node (lf 48581269) (lf 11840987879454) (lf 48581269) (lf 48581269)) (node (lf 45639) (lf 28355598344) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 15961199507464) (lf 64342741) (lf 64342741))) (node (node (lf 59064977) (lf 26220228662) (lf 16799258171452) (lf 59064977)) (node (lf 8740173357) (lf 13766462832680) (lf 8740173357) (lf 8740173357)) (node (lf 25475669) (lf 29972572180) (lf 25475669) (lf 25475669)) (node (lf 33356385) (lf 12255702310924) (lf 33356385) (lf 33356385))))) (node (node (node (node (lf 34323) (lf 200969) (lf 27938289676) (lf 34323)) (node (lf 60117669) (lf 28496930880) (lf 60117669) (lf 60117669)) (node (lf 11197297584796726) (lf 14591109146664) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 115423) (lf 15346766466084) (lf 115423) (lf 115423))) (node (node (lf 27022135941) (lf 212283) (lf 12666705834022) (lf 27022135941)) (node (lf 87595) (lf 11839108831248) (lf 87595) (lf 87595)) (node (lf 31325523653) (lf 7895892329801782) (lf 31325523653) (lf 31325523653)) (node (lf 61198023) (lf 15971285258290) (lf 61198023) (lf 61198023))) (node (node (lf 9575653213214728) (lf 197999) (lf 8597653215539236) (lf 9575653213214728)) (node (lf 16380783056038) (lf 7893826718952472) (lf 16380783056038) (lf 16380783056038)) (node (lf 10892384785) (lf 14045648296008) (lf 10892384785) (lf 10892384785)) (node (lf 66969319) (lf 7328538151626760) (lf 66969319) (lf 66969319))) (node (node (lf 29173826201) (lf 17480959458328) (lf 8386548592046128) (lf 29173826201)) (node (lf 25684176551) (lf 17475986554910) (lf 25684176551) (lf 25684176551)) (node (lf 126663) (lf 29967784972) (lf 126663) (lf 126663)) (node (lf 31773241) (lf 14312731057164) (lf 31773241) (lf 31773241)))) (node (node (node (lf 6836920372497540) (lf 199957) (lf 16799258171404) (lf 6836920372497540)) (node (lf 60649127) (lf 15420057501768) (lf 60649127) (lf 60649127)) (node (lf 17071665) (lf 13766999703596) (lf 17071665) (lf 17071665)) (node (lf 51747) (lf 15349182918694) (lf 51747) (lf 51747))) (node (node (lf 53288587) (lf 209221) (lf 16378899782704) (lf 53288587)) (node (lf 6588487181) (lf 17336668028944) (lf 6588487181) (lf 6588487181)) (node (lf 54368971) (lf 13768891338810) (lf 54368971) (lf 54368971)) (node (lf 61197993) (lf 16797531170872) (lf 61197993) (lf 61197993))) (node (node (lf 47000211) (lf 221561) (lf 11704606938150) (lf 47000211)) (node (lf 46488209) (lf 7472851201331224) (lf 46488209) (lf 46488209)) (node (lf 30253882057) (lf 14183624121420) (lf 30253882057) (lf 30253882057)) (node (lf 62235313) (lf 8385168833792008) (lf 62235313) (lf 62235313))) (node (node (lf 42284693) (lf 26216529960) (lf 13493731358776) (lf 42284693)) (node (lf 16255315481) (lf 17338547105822) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 55343116) (lf 56994505) (lf 56994505)) (node (lf 32831037) (lf 11429454825484) (lf 32831037) (lf 32831037)))) (node (node (node (lf 51718789) (lf 199973) (lf 12663458394126) (lf 51718789)) (node (lf 14105727525) (lf 15421668114516) (lf 14105727525) (lf 14105727525)) (node (lf 5840189336935760900) (lf 8880641096588332) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124611) (lf 29975148586) (lf 124611) (lf 124611))) (node (node (lf 9501844199707654) (lf 211285) (lf 14319999819844) (lf 9501844199707654)) (node (lf 14641547789) (lf 8881049655355408) (lf 14641547789) (lf 14641547789)) (node (lf 28105348805) (lf 17479744679994) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 15972899016766) (lf 62772907) (lf 62772907))) (node (node (lf 76421) (lf 13425300239376) (lf 6274935689863210) (lf 76421)) (node (lf 49114803) (lf 17475181277208) (lf 49114803) (lf 49114803)) (node (lf 109141) (lf 17344989556814) (lf 109141) (lf 109141)) (node (lf 125557) (lf 7330462296989704) (lf 125557) (lf 125557))) (node (node (lf 7821947101064334) (lf 14182429793324) (lf 15969252575292) (lf 7821947101064334)) (node (lf 8202769947) (lf 7260510164118568) (lf 8202769947) (lf 8202769947)) (node (lf 128733) (lf 15346760698894) (lf 128733) (lf 128733)) (node (lf 33355375) (lf 16240104983564) (lf 33355375) (lf 33355375)))) (node (node (node (lf 70153) (lf 201009) (lf 7331013663420436) (lf 70153)) (node (lf 31321313959) (lf 6414432739015696) (lf 31321313959) (lf 31321313959)) (node (lf 60661447) (lf 8949636793922614) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 28366108720) (lf 64344805) (lf 64344805))) (node (node (lf 54345359) (lf 220075) (lf 7330053738222628) (lf 54345359)) (node (lf 46485135) (lf 6555858496933912) (lf 46485135) (lf 46485135)) (node (lf 6020685853485732934) (lf 15420836846656) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62245581) (lf 16799286225004) (lf 62245581) (lf 62245581))) (node (node (lf 78361) (lf 17336668030480) (lf 13491852310570) (lf 78361)) (node (lf 24742807700) (lf 12528167971870) (lf 24742807700) (lf 24742807700)) (node (lf 42519) (lf 15348101308424) (lf 42519) (lf 42519)) (node (lf 31780407) (lf 6909211901459464) (lf 31780407) (lf 31780407))) (node (node (lf 20003) (lf 13768902611002) (lf 8319482677219408) (lf 20003)) (node (lf 21723960603692) (lf 15415736565800) (lf 21723960603692) (lf 21723960603692)) (node (lf 32815701) (lf 28358768660) (lf 32815701) (lf 32815701)) (node (lf 33342017) (lf 13492657610764) (lf 33342017) (lf 33342017))))) (node (node (node (node (lf 75397) (lf 199949) (lf 32779565068) (lf 75397)) (node (lf 8033879178167428) (lf 42790976) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66944699) (lf 8952246255009832) (lf 66944699) (lf 66944699)) (node (lf 115297) (lf 14524548673572) (lf 115297) (lf 115297))) (node (node (lf 5921439234722948) (lf 205117) (lf 12667242704938) (lf 5921439234722948)) (node (lf 5372024290913567754) (lf 8878988071037968) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31329718981) (lf 8952248134058038) (lf 31329718981) (lf 31329718981)) (node (lf 64868007) (lf 16795918985266) (lf 64868007) (lf 64868007))) (node (node (lf 28093784719) (lf 205711) (lf 15964957603876) (lf 28093784719)) (node (lf 90673) (lf 7049676660438040) (lf 90673) (lf 90673)) (node (lf 13040392777) (lf 14183087250504) (lf 13040392777) (lf 13040392777)) (node (lf 130799) (lf 21510518792) (lf 130799) (lf 130799))) (node (node (lf 7612489329617032) (lf 21918941214) (lf 15966568216624) (lf 7612489329617032)) (node (lf 6697699689188502) (lf 7473126884546590) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111193) (lf 29973563404) (lf 111193) (lf 111193)) (node (lf 33355323) (lf 19879962636) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9703941) (lf 211225) (lf 21512091662) (lf 9703941)) (node (lf 6587436581) (lf 17344202864712) (lf 6587436581) (lf 6587436581)) (node (lf 17068593) (lf 15416273436716) (lf 17068593) (lf 17068593)) (node (lf 6381115388755739682) (lf 14526159816742) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10339228171) (lf 216393) (lf 13081438616632) (lf 10339228171)) (node (lf 14641550885) (lf 13763254194192) (lf 14641550885) (lf 14641550885)) (node (lf 54367883) (lf 7473130642643002) (lf 54367883) (lf 54367883)) (node (lf 16042568028328) (lf 29981968444) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 76309) (lf 210303) (lf 12254362756134) (lf 76309)) (node (lf 90769) (lf 7473126079240216) (lf 90769) (lf 90769)) (node (lf 54893201) (lf 8881057708419148) (lf 54893201) (lf 54893201)) (node (lf 16386971771056) (lf 7329775102217224) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 57753754) (lf 17480963652648) (lf 16379960391736) (lf 57753754)) (node (lf 16255308313) (lf 6556135522326568) (lf 16255308313) (lf 16255308313)) (node (lf 56988313) (lf 28371355660) (lf 56988313) (lf 56988313)) (node (lf 32823869) (lf 22027454476) (lf 32823869) (lf 32823869)))) (node (node (node (lf 10228231) (lf 197927) (lf 16236883769358) (lf 10228231)) (node (lf 7663276553) (lf 17347415701600) (lf 7663276553) (lf 7663276553)) (node (lf 8036632798268098) (lf 8951422158153772) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117349) (lf 14527771484202) (lf 117349) (lf 117349))) (node (node (lf 21378702983) (lf 221525) (lf 5992772710976548) (lf 21378702983)) (node (lf 31855040165) (lf 8952243033784336) (lf 31855040165) (lf 31855040165)) (node (lf 31867640517) (lf 14595394670656) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 16797532743742) (lf 121453) (lf 121453))) (node (node (lf 8139287) (lf 13770105589776) (lf 6908254392180778) (lf 8139287)) (node (lf 63796915) (lf 11566095290398) (lf 63796915) (lf 63796915)) (node (lf 6128138514200037396) (lf 8952252160589908) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13097123365570644) (lf 7330599735944200) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 7824008685366414) (lf 15419380383788) (lf 15970863194172) (lf 7824008685366414)) (node (lf 25684698795) (lf 12804388058152) (lf 25684698795) (lf 25684698795)) (node (lf 114331) (lf 15349176627214) (lf 114331) (lf 114331)) (node (lf 34291441343) (lf 22832763916) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 9804456457) (lf 197939) (lf 16237689075732) (lf 9804456457)) (node (lf 31319216805) (lf 8877338803584016) (lf 31319216805) (lf 31319216805)) (node (lf 102985) (lf 15417615614006) (lf 102985) (lf 102985)) (node (lf 62245573) (lf 15350796159024) (lf 62245573) (lf 62245573))) (node (node (lf 6581132813) (lf 199017) (lf 6486041118662692) (lf 6581132813)) (node (lf 62743183) (lf 11565304664088) (lf 62743183) (lf 62743183)) (node (lf 28105873039) (lf 15421642156096) (lf 28105873039) (lf 28105873039)) (node (lf 62233261) (lf 11700575672328) (lf 62233261) (lf 62233261))) (node (node (lf 9857674860046344) (lf 17480957361168) (lf 16378081343530) (lf 9857674860046344)) (node (lf 32797444244) (lf 8949358694788126) (lf 32797444244) (lf 32797444244)) (node (lf 6165082517612825622) (lf 28355622920) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874167) (lf 8177086256685064) (lf 64874167) (lf 64874167))) (node (node (lf 85667) (lf 15418170064954) (lf 85667) (lf 85667)) (node (lf 21732014455340) (lf 7472853348814888) (lf 21732014455340) (lf 21732014455340)) (node (lf 66437853) (lf 29974151206) (lf 66437853) (lf 66437853)) (node (lf 31769153) (lf 16791205077004) (lf 31769153) (lf 31769153))))) (node (node (node (node (lf 75399) (lf 208141) (lf 14319978842124) (lf 75399)) (node (lf 10351220159693830) (lf 33855407680) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 34275683999) (lf 12530047020076) (lf 34275683999) (lf 34275683999)) (node (lf 15491736383696) (lf 15349987703844) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 7048439728771718) (lf 209815) (lf 16240655521834) (lf 7048439728771718)) (node (lf 61692587) (lf 8879262948946960) (lf 61692587) (lf 61692587)) (node (lf 7614145052117128) (lf 14043757707322) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267921993) (lf 14526164535352) (lf 16267921993) (lf 16267921993))) (node (node (lf 28097987217) (lf 200053) (lf 8316590553594916) (lf 28097987217)) (node (lf 8737018385) (lf 13764315349016) (lf 8737018385) (lf 8737018385)) (node (lf 11827525788405776) (lf 8951425916250184) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 62773993) (lf 5851894024521736) (lf 62773993) (lf 62773993))) (node (node (lf 15482395) (lf 14044987168798) (lf 6909217270168624) (lf 15482395)) (node (lf 8668436978551958) (lf 14177450105886) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 23374361) (lf 29975139340) (lf 23374361) (lf 23374361)) (node (lf 66451131) (lf 22858978316) (lf 66451131) (lf 66451131)))) (node (node (node (lf 18094597) (lf 220441) (lf 11289068849166) (lf 18094597)) (node (lf 7663276583) (lf 27431596108) (lf 7663276583) (lf 7663276583)) (node (lf 102083) (lf 13767012290604) (lf 102083) (lf 102083)) (node (lf 117443) (lf 16795915839526) (lf 117443) (lf 117443))) (node (node (lf 9434640309819914) (lf 215373) (lf 16242534570040) (lf 9434640309819914)) (node (lf 8200149541) (lf 14038132103184) (lf 8200149541) (lf 8200149541)) (node (lf 10891856397) (lf 14181208202298) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 31730751548) (lf 29152811) (lf 29152811))) (node (node (lf 18977855382532) (lf 21915272720) (lf 13491315439654) (lf 18977855382532)) (node (lf 46486161) (lf 14176644799512) (lf 46486161) (lf 46486161)) (node (lf 59089553) (lf 8952251086848076) (lf 59089553) (lf 59089553)) (node (lf 124531) (lf 6204150064894984) (lf 124531) (lf 124531))) (node (node (lf 10069194215795726) (lf 23102248995) (lf 8317005554812984) (lf 10069194215795726)) (node (lf 48583321) (lf 7259822969346088) (lf 48583321) (lf 48583321)) (node (lf 47643) (lf 31193878540) (lf 47643) (lf 47643)) (node (lf 34021432029) (lf 15964957591564) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 37556871) (lf 207143) (lf 21513664532) (lf 37556871)) (node (lf 23800925861) (lf 33874049144) (lf 23800925861) (lf 23800925861)) (node (lf 8036632797480068) (lf 17340426154028) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576869) (lf 16385210637354) (lf 27576869) (lf 27576869))) (node (node (lf 27824824975) (lf 221527) (lf 7329778860313636) (lf 27824824975)) (node (lf 31721609898) (lf 10878095211544) (lf 31721609898) (lf 31721609898)) (node (lf 16247379040970) (lf 17481623703616) (lf 16247379040970) (lf 16247379040970)) (node (lf 6561611424266754092) (lf 16795923703876) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 41759383) (lf 14590444349456) (lf 8597104265027626) (lf 41759383)) (node (lf 64320179) (lf 11566109970462) (lf 64320179) (lf 64320179)) (node (lf 7755433910044820) (lf 17347405475936) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64349909) (lf 8175436989231112) (lf 64349909) (lf 64349909))) (node (node (lf 30241275545) (lf 26217607212) (lf 16248963387452) (lf 30241275545)) (node (lf 17205419664554) (lf 7894103744345128) (lf 17205419664554) (lf 17205419664554)) (node (lf 128715) (lf 14312731877390) (lf 128715) (lf 128715)) (node (lf 17557083503806) (lf 15965762901004) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 20573393543) (lf 210231) (lf 12116681580580) (lf 20573393543)) (node (lf 24876765833) (lf 11564216242192) (lf 24876765833) (lf 24876765833)) (node (lf 14114132549) (lf 7191380249055286) (lf 14114132549) (lf 14114132549)) (node (lf 60132005) (lf 16385212210224) (lf 60132005) (lf 60132005))) (node (node (lf 10884489743) (lf 207209) (lf 8315628480913444) (lf 10884489743)) (node (lf 50157199) (lf 7189452077160472) (lf 50157199) (lf 50157199)) (node (lf 8389164252632262) (lf 30096277568) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 122479) (lf 13074970449928) (lf 122479) (lf 122479))) (node (node (lf 20574972553) (lf 13425302336536) (lf 8317003675764778) (lf 20574972553)) (node (lf 8470687271) (lf 8949633572697118) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 14311926571016) (lf 126681) (lf 126681)) (node (lf 17487962426550) (lf 8389841758244872) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 13566757381) (lf 17343529416762) (lf 13566757381) (lf 13566757381)) (node (lf 17062723131) (lf 8950596987555880) (lf 17062723131) (lf 17062723131)) (node (lf 113365) (lf 29977296946) (lf 113365) (lf 113365)) (node (lf 201607) (lf 13493731356684) (lf 201607) (lf 201607)))))) (node (node (node (node (node (lf 5639) (lf 207763) (lf 16792278822924) (lf 5639)) (node (lf 10280714512909316) (lf 27431573568) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062196791) (lf 7895478133890088) (lf 17062196791) (lf 17062196791)) (node (lf 48719) (lf 29980442686) (lf 48719) (lf 48719))) (node (node (lf 20573393541) (lf 201017) (lf 16239850215460) (lf 20573393541)) (node (lf 8174891678910600) (lf 8878025998356496) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5911824443228325896) (lf 8880504999811126) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27037223) (lf 28366633010) (lf 27037223) (lf 27037223))) (node (node (lf 9575649051678728) (lf 204141) (lf 7331015810904100) (lf 9575649051678728)) (node (lf 62738063) (lf 12527362665496) (lf 62738063) (lf 62738063)) (node (lf 107089) (lf 17488603052096) (lf 107089) (lf 107089)) (node (lf 66969323) (lf 9776435043336) (lf 66969323) (lf 66969323))) (node (node (lf 24870464137) (lf 21917397016) (lf 6908804953305136) (lf 24870464137)) (node (lf 5588619561984085014) (lf 15414394388510) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114375) (lf 16246152157192) (lf 114375) (lf 114375)) (node (lf 31779433) (lf 12113699413004) (lf 31779433) (lf 31779433)))) (node (node (node (lf 99979) (lf 216337) (lf 16248963387404) (lf 99979)) (node (lf 60641959) (lf 14183098522696) (lf 60641959) (lf 60641959)) (node (lf 17071677) (lf 12804939609132) (lf 17071677) (lf 17071677)) (node (lf 52837) (lf 15348109172774) (lf 52837) (lf 52837))) (node (node (lf 11279883) (lf 200005) (lf 14317315465264) (lf 11279883)) (node (lf 88621) (lf 14587878473744) (lf 88621) (lf 88621)) (node (lf 104011) (lf 17342305173562) (lf 104011) (lf 104011)) (node (lf 12674634408824872) (lf 16383603694648) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7330465535302792) (lf 214393) (lf 8389845516341284) (lf 7330465535302792)) (node (lf 20899323727888) (lf 20432584728) (lf 20899323727888) (lf 20899323727888)) (node (lf 28105872017) (lf 17481623728200) (lf 28105872017) (lf 28105872017)) (node (lf 62759601) (lf 7329637663262728) (lf 62759601) (lf 62759601))) (node (node (lf 49102491) (lf 17480961031198) (lf 15966836652082) (lf 49102491)) (node (lf 16257413687) (lf 8951420279105566) (lf 16257413687) (lf 16257413687)) (node (lf 23368217) (lf 28368203788) (lf 23368217) (lf 23368217)) (node (lf 65918651) (lf 27959271436) (lf 65918651) (lf 65918651)))) (node (node (node (lf 43324037) (lf 218399) (lf 6486038165872654) (lf 43324037)) (node (lf 14103629321) (lf 27700031566) (lf 14103629321) (lf 14103629321)) (node (lf 13578312261) (lf 8880503657633836) (lf 13578312261) (lf 13578312261)) (node (lf 124651) (lf 14524550246442) (lf 124651) (lf 124651))) (node (node (lf 10611335695) (lf 216399) (lf 31717382204) (lf 10611335695)) (node (lf 14642600461) (lf 8880637338491920) (lf 14642600461) (lf 14642600461)) (node (lf 5984585725245949964) (lf 8881879926227002) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248619) (lf 32807643196) (lf 62248619) (lf 62248619))) (node (node (lf 55915157) (lf 11841665259536) (lf 16789862905894) (lf 55915157)) (node (lf 10774259678340642) (lf 15413595389976) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108227) (lf 15420843147342) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 6486037360566280) (lf 64874163) (lf 64874163))) (node (node (lf 21650814607) (lf 13770112929836) (lf 16243326221372) (lf 21650814607)) (node (lf 8202774059) (lf 6556822717099048) (lf 8202774059) (lf 8202774059)) (node (lf 114397) (lf 32804497420) (lf 114397) (lf 114397)) (node (lf 17419646130396) (lf 22295890956) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 43851399) (lf 204075) (lf 12114507882516) (lf 43851399)) (node (lf 23800925833) (lf 10464719286288) (lf 23800925833) (lf 23800925833)) (node (lf 54366919) (lf 7894105623393334) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 14524551819312) (lf 30722597) (lf 30722597))) (node (node (lf 41754247) (lf 213345) (lf 6485628801799204) (lf 41754247)) (node (lf 46487183) (lf 8947708622027800) (lf 46487183) (lf 46487183)) (node (lf 14919441991) (lf 17344721098816) (lf 14919441991) (lf 14919441991)) (node (lf 34019333837) (lf 16798746208360) (lf 34019333837) (lf 34019333837))) (node (node (lf 41758343) (lf 19358844432) (lf 8316179042037802) (lf 41758343)) (node (lf 64320165) (lf 8878302755313694) (lf 64320165) (lf 64320165)) (node (lf 45591) (lf 29966211080) (lf 45591) (lf 45591)) (node (lf 17350255036628) (lf 16236078462984) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 30241272465) (lf 17480967322678) (lf 16799526607932) (lf 30241272465)) (node (lf 16794286651) (lf 14041341788200) (lf 16794286651) (lf 16794286651)) (node (lf 25475661) (lf 15346762271764) (lf 25475661) (lf 25475661)) (node (lf 33356353) (lf 12668020744204) (lf 33356353) (lf 33356353))))) (node (node (node (node (lf 4650039322884967428) (lf 201993) (lf 31165806604) (lf 4650039322884967428)) (node (lf 45435525) (lf 28505319488) (lf 45435525) (lf 45435525)) (node (lf 50165431) (lf 8881052876580904) (lf 50165431) (lf 50165431)) (node (lf 114383) (lf 14522669618212) (lf 114383) (lf 114383))) (node (node (lf 27017945737) (lf 198973) (lf 22322116646) (lf 27017945737)) (node (lf 10488934528992266) (lf 8878300876265488) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 28104298121) (lf 8881054755629110) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 15972895871026) (lf 61197991) (lf 61197991))) (node (node (lf 21647138441) (lf 201071) (lf 13078728570916) (lf 21647138441)) (node (lf 16378902432910) (lf 12527377345560) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040393801) (lf 8880507415730248) (lf 13040393801) (lf 13040393801)) (node (lf 62770895) (lf 11703821554696) (lf 62770895) (lf 62770895))) (node (node (lf 6484940155332744) (lf 11841668929566) (lf 13080339183664) (lf 6484940155332744)) (node (lf 25684176535) (lf 13765133242398) (lf 25684176535) (lf 25684176535)) (node (lf 102039) (lf 29969360908) (lf 102039) (lf 102039)) (node (lf 6777679273082794040) (lf 16236883745804) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 68101) (lf 202005) (lf 11291506264078) (lf 68101)) (node (lf 60640903) (lf 26886336584) (lf 60640903) (lf 60640903)) (node (lf 8740172337) (lf 14041878659116) (lf 8740172337) (lf 8740172337)) (node (lf 54887) (lf 28363487270) (lf 54887) (lf 54887))) (node (node (lf 44906123) (lf 211273) (lf 23932729394) (lf 44906123)) (node (lf 14642600491) (lf 17474107506704) (lf 14642600491) (lf 14642600491)) (node (lf 61709003) (lf 8880230658773050) (lf 61709003) (lf 61709003)) (node (lf 61197001) (lf 28369779772) (lf 61197001) (lf 61197001))) (node (node (lf 47001235) (lf 199555) (lf 6486041387098150) (lf 47001235)) (node (lf 90797) (lf 13764327936024) (lf 90797) (lf 90797)) (node (lf 54893257) (lf 8951014136257612) (lf 54893257) (lf 54893257)) (node (lf 61186737) (lf 6203875186985992) (lf 61186737) (lf 61186737))) (node (node (lf 42022036) (lf 15415754145832) (lf 14318368225336) (lf 42022036)) (node (lf 8739115545) (lf 17475986583582) (lf 8739115545) (lf 8739115545)) (node (lf 56994457) (lf 58488844) (lf 56994457) (lf 56994457)) (node (lf 32828013) (lf 11704333781004) (lf 32828013) (lf 32828013)))) (node (node (node (lf 51726981) (lf 202021) (lf 8316175283941390) (lf 51726981)) (node (lf 7661177353) (lf 28505337940) (lf 7661177353) (lf 7661177353)) (node (lf 28642218693) (lf 8951009841290284) (lf 28642218693) (lf 28642218693)) (node (lf 124579) (lf 14525355555882) (lf 124579) (lf 124579))) (node (node (lf 9505142734590982) (lf 212309) (lf 15970877886544) (lf 9505142734590982)) (node (lf 14645746189) (lf 8951418400057360) (lf 14645746189) (lf 14645746189)) (node (lf 31863445189) (lf 8954172816291898) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 16246166313022) (lf 65918635) (lf 65918635))) (node (node (lf 55913093) (lf 21915271184) (lf 6486041923969066) (lf 55913093)) (node (lf 48064147) (lf 8954168252889112) (lf 48064147) (lf 48064147)) (node (lf 15727897109) (lf 17482429034574) (lf 15727897109) (lf 15727897109)) (node (lf 16808995413) (lf 8174887233413128) (lf 16808995413) (lf 16808995413))) (node (node (lf 7824008820896918) (lf 14591657289772) (lf 16244131530812) (lf 7824008820896918)) (node (lf 16524801579) (lf 12529524829224) (lf 16524801579) (lf 16524801579)) (node (lf 113307) (lf 14522663851022) (lf 113307) (lf 113307)) (node (lf 33353327) (lf 12117457523724) (lf 33353327) (lf 33353327)))) (node (node (node (lf 9802355207) (lf 203057) (lf 13076581087252) (lf 9802355207)) (node (lf 31317118601) (lf 6555170228419600) (lf 31317118601) (lf 31317118601)) (node (lf 54365831) (lf 13768341880886) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 29976721456) (lf 61196997) (lf 61196997))) (node (node (lf 7258857692533894) (lf 221537) (lf 8174478674646052) (lf 7258857692533894)) (node (lf 62743207) (lf 11565289984024) (lf 62743207) (lf 62743207)) (node (lf 6020121941324106766) (lf 27680349248) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62245549) (lf 9776422983688) (lf 62245549) (lf 62245549))) (node (node (lf 3361483273) (lf 17343518406672) (lf 14316489177130) (lf 3361483273)) (node (lf 32797451428) (lf 7893827524258846) (lf 32797451428) (lf 32797451428)) (node (lf 60999) (lf 14523736024072) (lf 60999) (lf 60999)) (node (lf 33353319) (lf 7331424369671176) (lf 33353319) (lf 33353319))) (node (node (lf 22051) (lf 13770116599866) (lf 22051) (lf 22051)) (node (lf 11126791401141292) (lf 22580068392) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 32815693) (lf 15349983509524) (lf 32815693) (lf 32815693)) (node (lf 32830049) (lf 14317294477324) (lf 32830049) (lf 32830049))))) (node (node (node (node (lf 83589) (lf 203021) (lf 14319173532684) (lf 83589)) (node (lf 85543) (lf 51179584) (lf 85543) (lf 85543)) (node (lf 34275686047) (lf 17339889283112) (lf 34275686047) (lf 34275686047)) (node (lf 12391577405141072) (lf 15349182394404) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 7047339141565572) (lf 207165) (lf 22858987562) (lf 7047339141565572)) (node (lf 10492234942923786) (lf 12801166832656) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31325522569) (lf 17341768331318) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 28368205880) (lf 60657319) (lf 60657319))) (node (node (lf 23798817417) (lf 209263) (lf 16239836559396) (lf 23798817417)) (node (lf 8737020457) (lf 12802255254552) (lf 8737020457) (lf 8737020457)) (node (lf 10891858449) (lf 8880644854684744) (lf 10891858449) (lf 10891858449)) (node (lf 122575) (lf 13078211099656) (lf 122575) (lf 122575))) (node (node (lf 7612490269927560) (lf 26213908510) (lf 16241447172144) (lf 7612490269927560)) (node (lf 8668436978558118) (lf 14040011151390) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473621) (lf 28363475980) (lf 25473621) (lf 25473621)) (node (lf 66976507) (lf 16237689055244) (lf 66976507) (lf 66976507)))) (node (node (node (lf 18092549) (lf 213273) (lf 13078212672526) (lf 18092549)) (node (lf 7661178405) (lf 17481633430600) (lf 7661178405) (lf 7661178405)) (node (lf 11263474171670576) (lf 23116939308) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118501) (lf 15350793537574) (lf 118501) (lf 118501))) (node (node (lf 10346570253) (lf 221513) (lf 13493755480120) (lf 10346570253)) (node (lf 8199099917) (lf 8880225021628432) (lf 8199099917) (lf 8199099917)) (node (lf 8247326714725514) (lf 14043769247802) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 28374507580) (lf 120427) (lf 120427))) (node (node (lf 11415071251) (lf 211867) (lf 12666679619622) (lf 11415071251)) (node (lf 23801975441) (lf 14039205845016) (lf 23801975441) (lf 23801975441)) (node (lf 59089609) (lf 8951426453121100) (lf 59089609) (lf 59089609)) (node (lf 32005791920) (lf 8174200038640648) (lf 32005791920) (lf 32005791920))) (node (node (lf 57750676) (lf 12530072972332) (lf 16792278825016) (lf 57750676)) (node (lf 10985779033828392) (lf 11842315376680) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 15422343712920) (lf 29981968396) (lf 15422343712920) (lf 15422343712920)) (node (lf 32815677) (lf 13078728558604) (lf 32815677) (lf 32815677)))) (node (node (node (lf 18616839) (lf 200999) (lf 16374323247118) (lf 18616839)) (node (lf 14107828777) (lf 17347424090208) (lf 14107828777) (lf 14107828777)) (node (lf 7473132551373956) (lf 15416279744556) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28627557) (lf 15971283161130) (lf 28627557) (lf 28627557))) (node (node (lf 38084231) (lf 210263) (lf 6203878945082404) (lf 38084231)) (node (lf 31856089765) (lf 17336668057616) (lf 31856089765) (lf 31856089765)) (node (lf 8318658068976836) (lf 15420031537216) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805829165) (lf 14527778299972) (lf 16805829165) (lf 16805829165))) (node (node (lf 14430743) (lf 14044983498768) (lf 7330466860392490) (lf 14430743)) (node (lf 8527424342803602) (lf 7189178004557854) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523092) (lf 17345794863188) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13097123769010260) (lf 12662653087752) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 42286745) (lf 23116929059) (lf 16245742149692) (lf 42286745)) (node (lf 25684698779) (lf 7190416297325608) (lf 25684698779) (lf 25684698779)) (node (lf 108235) (lf 28357195790) (lf 108235) (lf 108235)) (node (lf 34290392767) (lf 13079533868044) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 9808650761) (lf 199987) (lf 8599300335509524) (lf 9808650761)) (node (lf 24874666633) (lf 8947707548285968) (lf 24874666633) (lf 24874666633)) (node (lf 9816541705) (lf 24459116598) (lf 9816541705) (lf 9816541705)) (node (lf 62245541) (lf 14317295280176) (lf 62245541) (lf 62245541))) (node (node (lf 10876100109) (lf 201065) (lf 12116655366180) (lf 10876100109)) (node (lf 50157223) (lf 8878027072098328) (lf 50157223) (lf 50157223)) (node (lf 28105870991) (lf 28485658688) (lf 28105870991) (lf 28105870991)) (node (lf 34019330733) (lf 12112894105608) (lf 34019330733) (lf 34019330733))) (node (node (lf 9857679021583380) (lf 13421544225816) (lf 16790399776810) (lf 9857679021583380)) (node (lf 93751) (lf 12803045880862) (lf 93751) (lf 93751)) (node (lf 111315) (lf 29966235656) (lf 111315) (lf 111315)) (node (lf 66973415) (lf 8317823746088968) (lf 66973415) (lf 66973415))) (node (node (lf 87715) (lf 15419384053818) (lf 87715) (lf 87715)) (node (lf 97855) (lf 7895065817026600) (lf 97855) (lf 97855)) (node (lf 115421) (lf 28364587050) (lf 115421) (lf 115421)) (node (lf 197891) (lf 23906509836) (lf 197891) (lf 197891))))) (node (node (node (node (lf 83591) (lf 200975) (lf 16244131530764) (lf 83591)) (node (lf 5299825683971458054) (lf 33874049088) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66944671) (lf 12530061700140) (lf 66944671) (lf 66944671)) (node (lf 7931769028452512) (lf 15350793013284) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 7048439728771716) (lf 211265) (lf 16790411339818) (lf 7048439728771716)) (node (lf 49108619) (lf 8949631693648912) (lf 49108619) (lf 49108619)) (node (lf 8177095005538440) (lf 14181197185082) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 15350798256184) (lf 16267907625) (lf 16267907625))) (node (node (lf 12116140825736) (lf 202101) (lf 7331840444631076) (lf 12116140825736)) (node (lf 10700453749739536) (lf 14039194304536) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 30253883085) (lf 15420037840968) (lf 30253883085) (lf 30253883085)) (node (lf 62773969) (lf 5992631513925640) (lf 62773969) (lf 62773969))) (node (node (lf 81563) (lf 14182426123294) (lf 7331429738380336) (lf 81563)) (node (lf 8668436843023510) (lf 8880639217540126) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473609) (lf 28366102540) (lf 25473609) (lf 25473609)) (node (lf 66975475) (lf 23664287756) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9710085) (lf 210207) (lf 8314800894396430) (lf 9710085)) (node (lf 6587436553) (lf 17344739735628) (lf 6587436553) (lf 6587436553)) (node (lf 104131) (lf 8880228779724844) (lf 104131) (lf 104131)) (node (lf 117411) (lf 16797526452262) (lf 117411) (lf 117411))) (node (node (lf 9434640309031940) (lf 216397) (lf 16792290388024) (lf 9434640309031940)) (node (lf 6588484109) (lf 8880499899537424) (lf 6588484109) (lf 6588484109)) (node (lf 14651005453) (lf 8880642975636538) (lf 14651005453) (lf 14651005453)) (node (lf 28087851) (lf 31733897276) (lf 28087851) (lf 28087851))) (node (node (lf 40184467) (lf 11221713563664) (lf 14315952306214) (lf 40184467)) (node (lf 91699) (lf 8880638412233752) (lf 91699) (lf 91699)) (node (lf 7895689420968080) (lf 17344721121356) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 30729779) (lf 6485625043702792) (lf 30729779) (lf 30729779))) (node (node (lf 10069198377858070) (lf 23128211500) (lf 8317830188539960) (lf 10069198377858070)) (node (lf 24878076056) (lf 7893141671663656) (lf 24878076056) (lf 24878076056)) (node (lf 42571) (lf 31197024268) (lf 42571) (lf 42571)) (node (lf 17419646130396) (lf 16239836547084) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 39654023) (lf 208167) (lf 14315164835860) (lf 39654023)) (node (lf 24874667685) (lf 34142485624) (lf 24874667685) (lf 24874667685)) (node (lf 101959) (lf 17477865631788) (lf 101959) (lf 101959)) (node (lf 30726757) (lf 16795916888106) (lf 30726757) (lf 30726757))) (node (node (lf 54338191) (lf 210267) (lf 8174203796737060) (lf 54338191)) (node (lf 31720821924) (lf 7188490004479000) (lf 31720821924) (lf 31720821924)) (node (lf 16247378252996) (lf 14183613110336) (lf 16247378252996) (lf 16247378252996)) (node (lf 12815647311435820) (lf 16246171031632) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 40185479) (lf 14594739316752) (lf 12254899627050) (lf 40185479)) (node (lf 47008405) (lf 8878027877404702) (lf 47008405) (lf 47008405)) (node (lf 8600134121530516) (lf 17484844953696) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021427925) (lf 8316174478635016) (lf 34021427925) (lf 34021427925))) (node (node (lf 30241275537) (lf 24470388790) (lf 16386402865212) (lf 30241275537)) (node (lf 17205419664538) (lf 12804402738216) (lf 17205419664538) (lf 17205419664538)) (node (lf 104091) (lf 15972886433806) (lf 104091) (lf 104091)) (node (lf 17556546632894) (lf 16240641856524) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 22720877191) (lf 213303) (lf 12666437398564) (lf 22720877191)) (node (lf 31321318057) (lf 7189176125509648) (lf 31321318057) (lf 31321318057)) (node (lf 10890807817) (lf 13768354467894) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 16795918460976) (lf 118375) (lf 118375))) (node (node (lf 6581131785) (lf 209257) (lf 8597103459721252) (lf 6581131785)) (node (lf 62750379) (lf 11840182573080) (lf 62750379) (lf 62750379)) (node (lf 7825252091006094) (lf 17347405463616) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25168269071462) (lf 14311925749768) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 21649239689) (lf 26212335640) (lf 8319477576945706) (lf 21649239689)) (node (lf 8470160935) (lf 13765120655390) (lf 8470160935) (lf 8470160935)) (node (lf 111255) (lf 14527762571272) (lf 111255) (lf 111255)) (node (lf 31780469) (lf 8601222870259720) (lf 31780469) (lf 31780469))) (node (node (lf 10276865685341188) (lf 17480968371258) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740695583) (lf 7895340694935592) (lf 8740695583) (lf 8740695583)) (node (lf 66435789) (lf 28368257080) (lf 66435789) (lf 66435789)) (node (lf 201987) (lf 14318368223244) (lf 201987) (lf 201987)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b386c27ad9eaa21787867b785fa17b9e120919e6a07a847a53e64af49890d9917c6927a69e860f786ce1b09eb67aa9ec677f885e1e3a4ad480d20214952179178525404d01248564d349790a9933c43a02c9e11932d00242c64c735d8521930cd863628bc5484c6924849e9992fc64292ed0aa49790d591dc866190521377f814a156851d44dd0ae1f8d26243146931a487e21759edd1f8c69248491361f852130f78ea544dcea6252c78a7b147e32529e1a484869212ea4727b891367bd8aa2332a4767ad9ec621198863d887e2449900248f8eae3c5a4b33959ee944dc6922529e1a484a4767ad86c277f9eaa7b182561e186f2211868a43a8ff244787da15b8ea71719e851a4c6927b1481b09586891a4cea67b786927bd881a1e186c27aa481b4849e6a3a99ede92c9e8691d9eb621186fa0f685d21739ef27848d0a02c844242c900244d8fa220664b740290f592cd21291d9eb63a99ede2119e6a0f6878a77fa4af052856e1f6851e922d2364474ea77b18ea61729e8615b9dfd481c5e27845113199976d3a9d21291da44244486927bd9e6a484a4767ad86c27aa86f61e3983a20798491a4de6a2529e1a4848e9a3a99ec61a49eea13aa4727b88aa239598851a4dec63d8921291d9eb63c58cb21228d061a48d4147dc8760278cfa22c510f21d809e33e88b51a4d21291d9eb63c58cb21be9ede1a49eaa2529e1a0f991ee3fe9122481923a3ab8ea22a68aa23198e7a7b888760278cfa22e89727b1910e7bb8dba15c91131729e85443dec61bb9dfe91087e21fa878215b86ae7a1804636385493a9de6a2529e1a484a4767ad8ea611984ea7ba8cb23c58d064438a9a2a89ee221d809e33e88b623a8d4a47d900a444a4421db510f79a8ea613a9eea484a4767ad8f1632c84667b1a4421db910e3fe923a3d88ead3a9d21291d9eb691c9ee23328ea67ba8f16341848a922a4ab42a8ff2929d1ea350648b7ad848a34190670f68435403d00e4194ea72529e1a484a4727b88aa23a9588777f9ee26bf9eee26d898216798862fe8ac548dd25e4304ea77b19dfe7b88e9a3959eee26d8f72260859e62398862fe8f911a4c3da2529e1a484a4767ad825639f86f61a490ea3fc9236922a4727b88cca2a88f123a9648b484a4767ad86f60f68e7e2529e1a095869243b8ffa42b846613a9eea3418435252d2120f980969229eee33b842a13a86be1b59eea7b19eaa7bd8cb23d88949928d0ae926d26243b494b39f83e2484a4762529eb5922ddfe9229e86025921291d9eb61af86d67b19eaa7bd859e3dc83e239f8cbe926a472252c46612e84ea79a9eea1bd8f163a892363fc90aa43a894a927c0121a4649b7bd8daa484a4767ad83e67b889b6260a49a10a84ea7ba8f16622649b484a4767ad8ce21069eea5dd848a1719e69922c14a15da48a7b149c32bf873926dc9c22e589b5923c96226e6487906836d484e4867b88cfa16b9eee7b19dfe1689e86107814a35d854e9229e1a9239eaa1b09ef632f9ef63dc9e1a01c814a35d854e6bfa49a36e817e48490374719035926c87625c88b222ea4972d6a4932fe8abd923c07221d814a0f7878e095852a4308ff2409905605f827a25c8a9a22e648b35d83de1b286be1b59eb67aa9ef61e38cbe3dc8e7e14a90c24328ff2400911e48d90f21f78ea21d3868d921ddfe1689e8605285ae7bb8d760f79ec61538cc2260807a9219eaa1e3852a917e45e430648701e88721af86c27869ef62a8817e226a48340ba47b4929151917cff29176477138a4727b8a47a017809678686b21b39eaa7bd9ec60f8825639f8aa209ea476415647f052857605f647b138a4727b883e610a86ca1ac86ce32a8cee7869eaa7bd9ec67bb82562a883e239f8f723aa923691dcff243a86961e387867a185ca7b764730f9809e33e842991bd20a91ad24a4276467331807e10364633688162152645f409817d480cdb6430925e480645b2f88b5630f64570f780b210e6453411a44f49b907d912caea421925246c55d71d8874e1d995d5911c7561da960d910dec62189eb590fc0aa341843990ec1622f164373a28cda3b364333878ca590bcc1a30d8fb22ee89f990ac6760925257495a42748c9169908cc1a2d88a7230f41ab06a83996d8c48211a9e510e6c33e0e6492b307a3fd246c92a2468b253d3dcea7398b251ebdb626d98b251c9ce8e0fc87261ab87aa1eb81653d2cf4e3d28ca5252cd0610f493f2528af624f641f21d8ab233c88b9365ccb23c38d49364cd963648bc5906c3420d18059905d1ce354d2664674d4f3548c4e35364132548989903c96a282640b6d388626d664071de82960ca640314c87c18ffc8ce28163fb3d18fb9296cc1a2968be630e63f725689ad8fcde5e7a3848a7a75273301837137bc2f21eed07e49b90690cbd08e47692710c7c32e2bf831d1edc7ba2f087b5374cdd237b8ca58fbc34e0e7412704989418f9c7fe8f963eb0cf839d8f9c2b20df63e30f7878a14863df0f58405) (ReplayFast.packedGroup 6 0x32c8f161908d4240cd0de405d24a47c4ffb1828ff1252d20e7a1894a3fe500b4839e867aa878e3fec05e1a49e9a3fc84be7ad885e4839e860f7a45e119852293c90c10d5c3560d480593fcd00a1ac9e6a017900a13c9eea341920e7a183de1199eaa40c90c63fe90ae10da4561bf9e127b78ff235e86127bc4ff37aa9e6a01784664839e860f7869240284f27ba8d0640c90c63fe90ae10d86fe7b7a456784843a028921e4308ff243590169179e9a1849ef21918e0207889c693a81dd40cde6a017900a13c9eea341920e7a1a45e119a4fe0f785221478c66003801610ea4a21a5500b4839e6a7a183de917805e1199eb640290327aa86f610d90ae3fe90c643b9ec61e3a4ee319852140cc6927ad9e9a92f900a4839e6a7a1a45e01784667b186c27bd90327bb8d763dca49e3fc911e1fa503301786921448e3a7bc86927a6920e7ad805e40ca45e1199e8679a900a35ea4f2927c3de42a90c210e910b003852540cc69221a9e9940ad26240a500b7b19e6a3429ef2317920e7a183de917900a1488526252814e9419edd402c6927a69eb6217900a0179e6a4839e860f7846643090c63fc8ffa44290ae1db8432003a49e7aa86c23c49ef5402d20e7ad8c5e79a8d0a7bc86fa7b79e860f7a45e4028ff24308526053a505402deb679a86f67aa9ec61b09ef64479009405d0329399015402c6927a6885e917900940cc69294090c23fc911e7a69eb69399eaa7b1885e1b0a45e40c650394081424839e6a7a183de917805e119851e149894a3178d7a7b7a456942def2941c61278465039399eaa1a4a45e7a690aa3fc911e1ac86c27ad9ec62179031939c1424839e860f7a45e93990ae3fe90c6147a4ff1e39ec5939c142927920e79a9e860f7a45e017846610da4561bb86f61bf9e127ad9ede07086127bc8d7a14990c64328ffa400921e43c8dfe3e588421e0a4e5927d20e79a9e860f7a45e01784663178c6234185267ba90c643284f23fe90027ad90ae43c86f6927843193ecd7a7bc64f744787d94a4cf727bb4fef3fb801d483c6927a692927ad920e92fc85e7b1520f93d9ede48383da93d9ede4a49eb6917805e11986927a685fa784a4be49164f33fca4f193de4f63fc90aa4a49eb601784661a4923e79a84c617d8e7193de45e01784661a49e9a93cd0d619064ef0f686f61a3524748f80b27b7924610e64e342a925e435863d4a4e4e23669291938c05e13c86924a48d8e39a52937b1a4e21ac9eaa1e19ede1b29e1a095805e104878213c9eea12f9e6a34183da91784661a49e9a0f9854a93785fa05090ae784824677f8ffa02c81ea4a480723fdcff600764e3405a4e293964eb0e59e35939c05e12f9e6a0f686ce1b29ef67868e7e0958695938c05e11984be79a84f27ba8d0643b8ffa42ba4df0f6843610e86fe02c9ede935c5fa784645f1a4881b2069e99491cd0a17f9ef148fc3da1be843610c8d0a02c9ef21809e11483c5ee79a507b492920926ae4ba19348bb2a68279226c9aa2678bc5017c6927a6805e206ddfe1619ec5017dec62069ef622688ba017809e7b880967868f6241e513349790e941ecaa23329eb641e8dbe095901541ece7e405c6b27aa4eaf0bc8cbf405907922ec89a7ad9ec62069ef61a49e9a3ab9e1a4839eee32f8f7221986b27aa8e7e095923e77f80721fa8dbe44c901222e523f3388e75484cbba26e4dbf3aa827a403924522ed20e3ab9e1a2069ef62a68aa27b8887622e897236f520f3ab9e1a2269eb67b1881a7bd83e633b842a16a86b27a19eaa0f7878e39f82561a592123e0d0f249290c93abc89a1b29eb5316cf822e68f91226dec62069ef61a49e9a2179dfe2268eae3148c5a3329ee291c85aa7a1814a14990c23fc911e40cdec67bd900b3d887e93abdec62069ef63d8889a33b9dfe1a49e9a7b1885e2069ef64838eae91785aa1af9e8678683de05280721fa911e449912a3fc900240290c248f9032149817e31989723aa8a9a2a89ee2621c87622e4eaf1a49e9a7b1885e2069ef602780967b89e1a2a887ea449900248f8f123ab520f1d0881a7aa920e91780961b8520f0f8889a1a49e9a7b1885e16aa4de7a1489b226809e21d86927a69ec6217881a7bd9eee3dc98861088cbe483897222e91f62a68b5a93886be7aa8e7e9358ea9938dafe924520f1a49e9a7b1885e2069ef67bb8f7232f87ea483912936fc81a7bd9ec67bb8f7232f8dbd226dec62069ef67bb8f7232f9dfe7b88982226920f402920e36f489b7b89dfe7bb881a7bd8cbe1a49e9a7b1885e3dc889a78686be7aa8e7e4908f123a8489b260807a21c8f7232f8aa21fa889a91e9125621dec62069ef691ca45e7b880967868aa262164df1e3921292287dd936c60a7b764d748f900244987e9917c6920f9842a3388cee39d520335d83de0528982480481b7b19dfe91786927a686d61b386c27869eb67aa807221783e209587da44791224498ff23fe900243a90da417881a190875209d645f9179dfe1a49e9a)) (q (ReplayFast.packedGroup 6 0x79a881a36e909649790c242a80b67ad805e79384d27a684920f586fa48f843610c9e86317910992be4ae7b7881a36e909649790c20179e4e0f585ee18286062529e85206c4d220664af02d9eb61349e9a214a4c67a185f27849dfe02d9eb60179e4e1349e9a124a4ad931c0b67ad84d27a688520179e4e124855243f8db992fde1207a9dfd92bc57e07a8dba483c63e92b909936ec0b67ad805e79384d27a6849293344d37b18dba1344ea70578bc5134c4d21729e863a9a4ce425925e43084d23aac5e693e805e79383d6178a4c5134e4ea13445a71719afa7a144d31699ede1348eaa02d9eb67b1884660e976e1d5986d3aac69a93544d393587820179e4e0f5846692f9e861349e6a939920d134c46692f9e8693587820179e4e0f584d27ba8cba1778eaa7bc64d77b785a602d9eb693c84667b1884636ea4ce425925e42a984a1e2a4d593ce4f23a9c0b67ad805e79384a27ba8ea63959eed93cdede169a4f27a19ec636e878a5da64f392fa4eb36e9ec5939d25e425a4cd92fe4ce425925e42aa4bd936cb220ca4ea70179e4e33180b67ad83d611b9e6a1769e123a985c67a18d760538526432924a427879f1e7840d3a9c05e793856a3a964c79319e1192fc0b692f9eb5935e4be7a1649f35ea49d252def2784871735ea4c5169c71679a85da78485a67a1814e1c59e6a7b185d625264cf0179e4e0f5a4cd252c54e0179e4e0f59ede1e2851e430925e2529dfd1c5c5a67a1854e02d9eb60179e4e11b87161789e126c0c0b20f5a4d610e8c4e31784026c0a4c5935c3d642a90ae497926242590c61008c5293147170179e4e11b854e0f59ede1be9ec61c5925e425a4cf2a783fd90bcaf62bea42d44ad22a44a64c70538525927cd0a92764432f88abd169ddfe7b1854e1699eee3da805e79383d6331807602d9ec6103909e492912691087e992fc05e79385c61729e6a7b7846e48f64573018f858f8cbf63e1471742a90c21c55afb0179e4e15883d66be851e7bc814e17a9e116c1cc5e1105b0348d90956bfe4d242552930f5840d490cc062f1520b2348945481c47679a51f33e88dfd455c56677f4dbb017891a79340b70179e4e7b180b6246c59277f47ab02c84411c5c78a148851e317800e11040d335d8db902dc05e79383d61ae9ef633386b6786807e103909e492920a425925e4309ec602d87aa79a871611d80d27ba47ab02d85de17585c67bc9ede6be9e851c5c6b6786805e79383d61ae9ef6333807e103909649790aa02d87161ea8d0a1749ef11eac05e79383d6173a4cd1c5ddfe43090aa7b1805e79383d67a1814a149920e317878a91592067b740d30179e4e3338e4a395929102dc3f20179e4e0f59afe6c19e9a02d846611a849a79a9eea1c58d1e118803600e80d21ea86ae1ad86ba31d8c8e3a39e1a7bd91f201f8cce10390a635a91c623a891a4559ee221c8aa222547ab7a6805e79380b611a9e6a11987160fc849a7ba8d1e11880ce78480420f587821aa86b61ae9e1a7b19ef601f8cce1e6857a7a1840e15090964278ca6497924a33590c244987aa7bb479b0f58552053851e432924a427840d02dde9a02d879a7a680b60179e4e17b9ede7b1857a4904eab35e8522432924a42784011e6de867b1805e79385521e6909649790c23aa814e784860e1819ef27b79afb35ea3e1490c79a21290ff426a4ae1904eab0179e4e15e83d61498ff235e878a9369ef102dde9a02d925e425879a7b14d7f15f9dfd1e6c05e793857a1e686ba7bd4a9f0179e4e1e7c07677f479b0f58cce10040b779a9e9a1d0867e0179e4e0f590aa43086b61ae9e1a7b19ef615ea4be7a1920e1e7878a1e68f620179e4e0f5807e0ff90a248a92423339b026bea4c61498c5e3198d7e10d843a3a88eaa02d8eda2a7870a2e290fe49991c1931c14a77f52934a4a4c592fc05e79383d67a69ec615e807e0ff909e492902e42692624369dfe92f9ede2128641931deee7bc8d7236c64bf0179e4e7a69ec615e807e935a45f05181ea05c520f43090aa148851e317800e10e47ab1e0805e79383d69319e861ea9ede7b1884a3dc87dd47cc05e793854e154854a7a1500b427900349291261f64ff30f58552147494b052805e79380760f590962528526314840d252d0960179e4e01d9ede0f590ca40090f22529e6a10383fe3158cce11b9ef67ad9ec61e286ba7aa86fe1a3494b425805e79380767b7894a7ba8ff27aa8d1e0fa805e79383d61038caa3318cce3349eee7bd9ee23a288763fecdca3294ff32529eea34783ea425805e79380760f587a210383fe3158cc63338cd2119868e1a59eee7bd9ee21bb82561189e1a0088dea907494b425805e79380760f58cba1034693026a41d017dec61a49e9a0178ff212f9eb62178ff22528c5e314805e1319eea12f9eb691784661a49e9a19090de4008f1a47c8d41252c05e3fc84c67ba900a3409ef27b1894a3fe9edd402dec60178ff21319eea12f9eb691784661a49e9a217900a1b09ef6) (ReplayFast.packedGroup 6 0x2d88b6629e977204e95d21df94f203a9e258f8cf2e3ed5ef703a82f17bccec68f851e73068c165e08fe25e18bea4795eef38988ce25689f97b7cfd65e25e9b29e8c457a1d7823f5976d79ac2962af5b072a48bc56beca56281577b2f98a6230e577703a82e949ac88686652473708f363df523f2cf8a3630b52272a2a441424d14642452172f08f85440d25244051f347490734949071468cc0646851e730e8a0e29e8a622948a6e53c97765de9772254818e23089dd476cbea468cf3a3e1519f38989f9455c2ae20291413fccff241f51432d18c0a0ce90c20df510b3d08f3e32950ff2a48f3e3a550f73088f4620b8fc143cca8a2af50ef0ac8c5142cc2d242c4ab72a28ab543acc063df50c70f28c41430c7ba0bb50b70aa8c5142cc3b28fa413f308883e38a8fbd04ec13a008813d42acf2e427cbea3e147b71a687b5402cc063e250031a687bd386ce0e3868ca53fcd26e47241ab0b381a9227cb3a2a0889d3aad1da4504dbb49b926935fcf3a34bcbfe3788f89318c28a0d9401b208801909fc28609f8059313cc1a3134c572338945314cc161fd833a0df4c4f2fb8c412fcc9162a7d19e252d266458491b49491a1227caae0bb881b467926641b47ab3448fb11e8c2c20c9479f476908d1bccbea310469741f926e44f45a7306a45914bcb4630b44070218405134cb5a2fe8ab910dcbf22278ab9103c7662d482f10fecd2e34a8b25006cf46004cef23ed400b32c8f0e35040030179e4e0069e9a35f84360069e9a02d9eaa0179e4e0f580020049e6a0029eea126a4ce425925e43090ea0fe86960058ff210343fb0069e9a0179e4e0029eea126a4ce425925e430801279a800210d83d63198522103400b14b84d27ad84361699e1a0fe8009103de8617ca4bd002c0b67aa805e79383d61e78696002840e33386f11e7c0b67aa8e7e1bcc6d27bd43fb0069e9a0fe9ede7b1884a10d900243c45a714b84360fe9ede02d9eaa0179e4e0f5807e095a4661039eee3138c52315869643d922a4898e3a47c9ef114bc3fa7b7801a7a69ec6212843640244d30fe9ede0069e9a7b1884a0179e4e12490fe93340030069e9a0fe9ede2168001004c01a7a6805e793846a02d9eaa0fe9ede1bf84360f5a4ce425925e42a90ea10c80121a2400310d801a7a683fa7b780b67aa805e79383d61349e120009e6a18385f27bc9e8635e852243192624368649000c6fe11a863e437924a1e78001134c01a7a683fa7b780b67aa805e79383d61349e6a1bf846a02c863e92e8431134c4360069e9a0fe9ede02d9eaa0179e4e14b9ef217d9e860538ff2431926243684d114bc3d63e8864a43790d6492925e42790f2486852e103800a1a58c663188dfd14bcc4e3148dfd134c01a1929e9910dc3fa7b780b61ea9ea9006c3fa7b780b67aa87aa02d9eaa1349ef639f805e7938cce0f586f27a1843679a85de17685a67bc9e12053852e432924a42790f24798696002801a1038c6a15a8d021e844371bc9e8602d9eaa1349ef639f805e79383fa7b783d61bf868e43d922a42d90ce2069e1217a9ef235e8d0a10d481b05380b26c1852d1bcc0b67aa84d27bd8e7e0179e4e0fe9ede0f585ce17185d27849e6a7bc86fe02c8d0a1a3a4a211044d30179e4e1bc84d23318cba1e8e4b27bb479f31583d61e746f30fe9ede02d9eaa0179e4e0f58c5e1699e6a1bf86f27bc85d217a9e8678487a202c844242b92624319afa7b146f302d9eaa0fe9ede1bc87ab1e19ec51bcc05e79383d61699e6a31780b67aa83fa7b786fe35e9e861739e1202c844242b926243b8c661a345a717185de93e9e85134c3fa7b780b67aa805e79383d616987aa1bf86f279a9eb617185de1769e867bc9e121e88d020539eea14b90ca395924a7bb909e15a84d11eac7aa7bc85de79a8d063929ee91eacc620fe9ede02d9eaa0179e4e0f58d0a79a85c61769e8678487a2053852e432924a1e7d0f21a345a72a7805e7939ec624680b67aa805e79383fa7b787860f5840e425925e42a90c214885a67a19e6a17386fe1ea9e1110dc442003852d0fec05e79384367a191560fe443710d805e79385ca17b9e9a11a9e690fec4360179e4e0f583fa49290ca3aa9e9a11a9e6a182860625244d30179e4e0f5879d0fec3fa42784d11e7c6d29199e19134c05e79383d61e743fb43c80b67aa805e79383d631583fa786825693f86950fec05e7938cce7bd8cd27b884360fe8c520f5809a907897277f814a48544370179e4e0f5843679a85d617b860a1819e9a7a19ef278485521c590ca492909e93340030f5909e42c8406000843110dc4d210d9e860179e4e9339b024259e1249786129279ef1134c4367a1805e4559e4d10dc0b67aa805e79385ca17f9e9a7bc8d0a93790aa497909635fa4cd02dc05e79383d602d9eb61349e9a124881a36e909649790aa92b9e6a10d9ede4429e8617e9246784510b10d9ede92b9e6a2068dba425925e02d9eb60179e4e1349e9a124a49e6c0a50910de4ae))) (q (q (ReplayFast.packedGroup 6 0x21c8895100c3d610049df30389dd2abca822ab4aa72a08aa50e2cc160e2437b30583790e1cc160e14fa73048fa5279cc0e27949db30389d9278cc0e278440b0f584090ffc3d60ff4fff4928ffd417d24a417501f492901d31ad26231a4ff74988ff5471d26248e514f498914d448d262448505b4989059426d262426517f48c917d413d23241350074949005470d25249351b749991b545dd26645d4b8b49b8b8944ed13a48b51bf44e91fd456d13a45650234719021418d22a4184fef4978fed46ed25e4864c6b4788c692e2d1be2e251b74708b892bad1b62ba51b346e8ae9401d1b22ba401f401801d3ffcffe007443f0f6843d93fc2b20dfcc160df64eb2d18c2f3028c2d918c33e0eb82ba0e763e7305a3e51eacc221ea640f292a5295dbcf2e5db63fb0f1a4e9134ca8a13446f330886f11c5c3de1c541ab30981a90e6cc260e663ef308a3f97aacc1e90348ab21d88a922dc87622d4e972a48e95099ca96099442b0f98429118c3ea1184c473068c45310cc1a3104c3f3068c3d30ecc1a30e4ac72a28ac52aeca8a2ae4ac32a28ac125bc87e25b48af21d88ad22cc87622c49ff30789fd312cc1a31248e721e88e5152c3ee1524a033078a0127ecc1e27e4a073078a05282cc1e2824fc33088fc13eccc223ec4fbb3088fb9793c05e79340b702d9ea91abc3f21ab43a730983a58facc268fa58b7309a3ed0e7cc260e743a330983a13edcc223ed4fbf3088fbd43fcee643f51830fba461296cb62296516b41f95f679a8c1a2fb986e92b985a7a6951645a8c423118afe283a4fe2948a6262d915e618985e5b1926e30388c2254839a4608186277516b7a695162fba4ae61680f22d4876a30683b696096c641d98b648c8c3a45a8af62d597826199862964985e28ba511964cc1a2568e2e27e5e9b2fb8c1a0f29e99960c3b696082f1963c2d2962c8320eacc260ea578736a8882260978661765873088e2a20d8fbd960c2aa5b15e873089e8595fcb9a2f0836d0d8cc020d8657b0de8b862774a4f2338a4e25151f30ab852f2d18c0a0bc91f214b657725689b9450c2aa45065634df93863f498763088f2e3bca56142ccc2220e90b179ad86a61ba55a79a986d95cc2ae1c347ab3bb87a995bca1685c656b3af8eb238640133cb801179ade6a5a8937e4e18f2e301a5673e4a5563e25e6b79a96a24df93863cba5633ec8f2e3018f923e1a55f3ad8e19956cfde61c4abf2fe8a8a0a88abd955cdc290765533458d693e4cdd63b08f91454cf2e34b507b3f2987536dcdb641e91515decc1a5de654f230a412243894b2529175952ca9e242654761ca5433f7986994fcb1e251653b30582aa0df653741c82f194ccf363cc8ca5459d252459652f375a52d423cb4e0bc4eab4238eaa21b43bf2fa83bd94bcdc2329652b38ba3fd5dfcbea92b57735df977262b577f3fa977d949cf2e948c83e5db651f30686f10efcc1a0ef9e99946cc223898fb22c681be6be651736a8f89944cd3e03b888624554f32d794f1004cc2620e8011943d78a45763ff30981da8ff4aab2a08aa9942cde26176507360a41d940c8c224458b72838c1692b8a52298a4fe6169862617915e06388c2254926e62d64ff92b8a52616978261864fb230986193cc3e61b75e771b79e761b863f33cea3f153ccec653c64e70aa82ed8fcc82a5db5eef03982f1006cc220065e872838a2628c98627bb985d79dc09610a5e6b30896a1467cb4230b8fd228598766189147233919d414d1464145e5b7be9e5a11d9e7562dd182277578b49b91810bdcfd654842e70bd8ace0b9576f308976d5e1ca5e26d44372a284355e0cd3e2d280ee2308a22244577f3f598b55dccfda62f576f38a8fb95dacbc63df9246378896d5a8cfd261d55d343e91c953cca8a2fd9e69479e26612da3f1463cbfe3e250ef292892941fd77e5e197825db90ee5da83b60f283c65a894f257482aa314907e422926e48c906a463840e03a97722d891e543bd0ee7a1978a5df8c1a006472f2fd8f8d1cac72a2c8872d937c2aa22764d73bca3e3308a3e17b7cb9a2e787bd2afcec62af578793595d25e08b527b796a20aa976e1d997865da8c5241f926e41a82f25dfa4de2d8977203aa4e653c57870d297860da64df937977d7b7d77e306976e43b97820b4a3ea20e9edd93acb660b087760a28325939cc1a5e19e99937cc1a5e18c4192ccc1a92c64d75df8c1a5e1a4b15dfd76e5e08fea5df57875db97823fa8fe25df8bea5e164c73069e99043e41a0d840fb04380fa01664972a2a495446d26644664bf2a088862a950fb49b90f992ccb663104e3338ca41d924c8c246bd26e46b8ae9907cee63bb8ca55d9ca8a92450ef90797665e0976e1d38fea3f5977e5e28bee0f283c60ed94f2574877e5a882ae2d487fe92b977204e80ea0bc9eb241a926e41f882a43b976992bcc1a29b8b6230e649f3018365919d232463645b3008de2910ca6a26e641f5d997825db874e3fa8fe25df97863068bee1bc8c46) (ReplayFast.packedGroup 6 0x3788e750e9c8862aa8986043d17e46940af0438a7a02b439f2f588869528aa90a9c2a23b3424f242894a26141bb2fb90c502bc10e02b95f661a986e40691ca5e285a60a98ae20ab82aa60e96c63f4987620e8ef20e9839e06181ba2f098620938fc1169d5f661b986a2d1810e40691d241c85a60bb875a60ea56295142c70b18059169c0ae09a927223d424f37e89e5043c0ae04385a6619920e82f986e0938bea2f998726178e9e8688692866888661684ff2d88c49093c0ae311810f04380ae82f900e13f410f403986657d824e02b916a4df938609a82e278d80fe0448bfa04342671a78265867d1be35060db33c88b1403d86a57d8b46483986e0938bca30b91ce354900d483ca9a09380ae45a95f64df938609a82e278d80fe0448122906985a0d8920d49ac95a27e520f61788ae49a424f02b824e34ecbee311424f02b986a093a0be8e084ff0a89865093c24e61b80ae45a81e2119a17278d850213b84fa048a19e841a14e6168d3a01f920e8f7433725489dd093c0ae093833661982a282f42df2e189dd093c0ae09a824e5b188f60cfa49d093c0ae57da17201982de09a833661980da61a80ae078916a1198bfa438984a0938bce7d3825206084e213f902e841a0da86750e30d28365093d5f62d18c2e472a44e02b916a0ce837a0618662093433761a986e02b83365b1833e438a3832f295f62d1916a85c8c2e47490720bb82ae1dc9839438c26a927a5590cdd86a2f2986e57d8b4602b916a0aaa17230b90e247282ee91387720cd983983bca9e24360db32ea46a8f75cef2618daa31647971e58b896d8cf2e3ee5afb2d88c39498c81a0ba512f1118621448cbe22d58c39276cfde61b40af02b98663c089d9406e4ea2f38a6a6174f032fe82a23b18617485836d02bc0ae08e822a57d83b25b182aa0f2986a61b8b5245a8bca30b91ca474a44e41c8f0214b82ea1d6826a1854f0357d986e2d483ca61a8bca30b91ce3548f020b8900f3c48aad3c0d5f661b8b520f2986a2f28c2e4749072472a44e02b823a08a83b25b182aa45a82ee09a8336185d83a23d8c060db83322f0834a0d1837e1fb8fd261d84461858ef23f08d9a152433709a82aa3f79872301836e0cc834a0df880a61240af0f2986a57d986e2d480ae2fe83363c0912240691d2459900e0a88bfa61b90f22b18b5a220985a3c68915448d5f60ec96c60aa83ca61a986e2d4916a7ad852e0bc821e0488bd22f3907661c985e909926237889b53c0c0ae57d83ca61a986e3c082e240382a261b8f1283b4f030cd80ae57d83b25b182aa30583ca61a986e2d4916a0a8901a3c0900f3b1a5593c0d1d2459a0da2fe8a9a43ca3822b18afa2d68882616900e2b78f02242433757d83b25b182aa0f2986a61b8b521d090e20bc83360bb50e357d986e41c91d240648f761aa55a61b433702b826a0cd985a1d08bfa2a695f60ec96c60aa8c160f2986a61b8b5245a877260e8eda40691ca47488f64708f1e3a690f22b18afa220900d406e4ea2f48bce3f49872617915261d500f47291d245988f624288c23f48fde618987661c8e263c1cf2e3ec48f701981e211988f646b867a2a19cee09e865240390e10cdc3ca61a986e2d68335276d86e0f2a54523bc95227643372afa55902bd5f60ec96c60aa8c160f2986a61b8b52078916a11998666d88a822f280da30b91ca47391d235490720cd912e2aa8aae0bb888201b8e9e3c1875a46b983a22f80ae23b80f6616901a24f893a42691222be8afe0ff87ea889a0e21af84c61cd512f03698662f28a8257d8b5245a82e2019912e3a68aa62209afa61688ee46b8fde3b6987295898396becd6624f512f09a9866078a3823a78aa28dda35e1ba87ea901912e25c90360609ffd0cdd5f661b8b520f2986a6198bca30b91d241c91ca9138a826d883b25b182aa305916a1d082ee1dc983a3b691ae02b83362308fde6188fd261c98761f6cf2e946433757d80660aa81e245a84664e0937a6be80f60cd901a408837e44890e220287da18f86628c964471a6872990fc09a22c64330ba881a2aa640710684166215263220985a498890e26e88c225698616d8d5f60f2986a2d183b25b182aa45a93824de98662f2a4ea474916641c82ea09a826e09c9b6261780020878112048822e22b985a221890e8d0a03a82d88ca91781463ff902d6d8c1e2119937e4e189723009b6203f81129215b639339dfe42990360605afb019826e03d8ff6406526f2338935499cbe231051f31d491f1498d85a220809233a890e22c88be230899e27f9861497c08a0248ab9494c0c62c9524f0b28059492c986276978a45c523f303a57948ecd8290c520315d92011c9c0461c95147292914548ccc1e6be522f302923d101ccd210150c730690c548ac762911521b11f9b6147fc48e90f51e32d7a4050e0cc160e044330f684311a3c3e21a3468b0f8868910ec3da10e44430f68441149c3de149451f0f7851d14ac3de14a45230f78521224c8722244897)) (q (ReplayFast.packedGroup 6 0x57d937e4e1986a61c986e7a18afa2d6985a28d90ea0cc8bc20cf96c63f498763ec9e1a95a8bce9428f7d43ad86a02b951661c9e862d6985a28d95f603a8afa2bc986e0d880b64df93865a88a8a3018f2e3eca56a38990ea5da8e3e00d802604b9e357a1d8722af836161cd86a6198bca02b951657d83624e098720cc833e5b1986e3f498767868a367a19859786c2aa30b91ca913976e1fb837d61cc36230180b60da538357d8b5261b4bf32218bd62fc8aa941ec81294e49db30183690d8d8720d88a0e02d89da34e9869276c0ae41e95150d8c0b657d83622ca8b3a2d1986649998690d8d87202d83626198bfa276986a2d58c414dec2aa06382ea498d072046523f2fb83690d8d8724988bda02d937a48f985a0d88bee31185a72988a52617986222188c283b8aa50d8d87248f985a16996c60cf937a2f680b661a8c2e4738d522a98aae221826a0d8985d48fc0b648f45a74988bda2a080b602b951657d8c160aa937a276986a2fb84fe616986e3118a62294985e6188886230818e169811a3c290054dece9e61b526302d80ae54595f603a985a48fd38213fca6e13f4337230818e0cd8119244d2622ab4337459891102dde1a02d8336619937a48f98694dede1a02b8c2a0f4833e0cd9866301924f0a8836d0cdd5f60cd985a2d380ae54580ea02d8a0e493986a2988a520ed985e61896c622188c206382aa2439166046524f61b9e1a30195f60cd985a2d380ae54580ea02d8a0e30a8bca30b924e0f491ca474985e0cf978a45990723789379786d87257d83366168b4e02b951603a80b62839e1a6198bfa276986a30d8a520ed98625b188c206382aa046916641c890e0ba888209a8ab9786cbda61b8e9e95095f60cd985a2d380b628380ae5458a6229483b661798625b18886230818e0aa8aa6246811960ecbba26f433760e833661b80b629b983a301986a57d8b462838a5e6178bce30b91ce3549ee22ab8e9a7868f85114c4523bd8d317b8c0ae02d8a6e0f4983a301833e4035e1b3cb96a160ed87202d8a6e4e0c9da61a537b4288a4260e986278688c2061890e277888225389bd445e19e445523f30d8abd45ac0ba04b5127063923d23dcf463ed47eb3ed8fb21fb8dfa0e189e205ae46642240b702d88f644898668e0985e2f5977e616888602ba19a57d951603a8bea61b8b520ed96c60aaa4326169866617888657d80ae54580ea3d4916a11993824de826e09c8f9222a9ee28e587ea80e912605aa46a3ff83fe028a23e105812d8e0c0b623d8bea868cde24848d2d866cbea5df985a5458a2e288985e6188de295d481b20682e5612ceea1a88e952bacaea9098911384c96638489f923dd87202d80ae54595f62fb986e2d4a19a61680ea23d985e28b8bde30e8b566198e9e22185a62a98f1a46a8cbe96048f757d80ae545a19a61680ea02d8bee61b8b520ed96c60aa8c1661c8fc630e98762bd8b5623d98662a08bda3a7a1a260e801a6128f260ce837a4208d5246d8aa6253888226c61a32d482aa3058eda428906a46ba59293e48f706188f5866c0b682fcbee92b57870d383a92a7c08a04b48f706398622568e3628045a724582cb2a78aa5099c2ca099411b421918a48f40b702b951657d986a0f48b460cf88f6301811a61680ea28d85a66178bce48b91d241c924e02d986e428983a78680ba49cc12e022836d493c0ae5458bce48b91d241c91664738d5228d95f603a8b4622189162438aa661b8ae23c582f1169d86a02b811a61688f630183d20cf8c264df938637885a66198a8a61b8fd261d8f2e2f18f7e2578ebe95a8d939078fb1169cde202b951628d95f603a833e2d18bca48b91d2459907261b90a260e9e1a06185a634d8d9224551132b8890d046c8f604683376198b5a2af411b61a91126178bce57d8b4602b951628c8c2e477905247490724738d52472978a45a8d6661b88f60f4833e4df938649c893e036811a04290a260e82d20cd89362be9e1a0618396083924e2ab8aaa0b997861d08f161cc873a8f686a2114a52d786c2d20ea883a5a843370b48336061a589444d16a35988f61198de24448e75169cbca57d8b4630b91de41480ae545821618a85a5364c88226d49f736489f625b52736178bce30195f62d188824038aa9493cc064df938609aa485483e53234b433722f88ce0cd507b28d985a7a19079467c96226c50a30ab875a0bc40b7619916a11980b6793a4ce0a890a27869062095807e09e50c723089dd293cd4231a91ed0cdc33661848af02488ad02bde9a02b42d70b5924d252c9fa2bd8c3902bc0ae283916a61a867a252985e28a985a048825202b986a252985e28a985a283916a0488d66285986219e986e57d8b4624f88822938b5a6198fde61c8c1e6178bce30283b25b1824606190c646789f639c50c70aa8c0647291ce9138d520de8aaa406c332403c26a0db494b02b986a252985a287986261b8a0e2568c0226e8de2956494b45a867a61b986a02b8a0e35985a73f79872) (ReplayFast.packedGroup 6 0x6c78f8e6e4832a0b89b519bedb5e6ce8baa2e98c1a1f19b4a1e397b95ebca165eb42e33dc82e257b66f7472a4f99bccc22306982a3dfa44e472a6f22d098319bccc22306982a30798162898ba62e38c2e2f48f8a60d64fb2cba4f95adcc2630696b630896c22e98b8e3f28f8a5af66ef3078c265a9818e5ec66eb54494fa3f595099b9c43a9b8cd469b7d1be42f66db02e81dd1f8c5a26d0463f2c38b122c58af26d09b8a17987ad053c14e1f8863d2b9c28a0d7470701d83fd1c0c7062b987019b5c49a1299e8d9b4c6de2ac86d99b3c07a224a48205d66c7052a6c59b2c92647d66c735e86461f8c7e214966c302c8d0692ec64692e84399afc8c228789dd0bec0be0bea67d9aece1e23689f99adc92e337809222d66b30f184fd043cb3204366af300836d9aadfd287b859a8cb66a739fa4ed9a8c092337892e22c669f08c89b19a6c28e2ae66979a5a21286f848679466979a5846e1279e6d9a5deba11ca2719a4c3ee0f985b186bccea33c8c5945eca2a45e5e5f797849a12084b278e5e5f86b84a611d9e5d86be1ae790668f87f85927fa668b9a2a2e288a85528ca668b9a2855615ea1dd9a2e1f6158a2b19a1e68288aa01e15fa3299a0e6827f8857a7de6683164858687d667f022813599ee67a8898566806667b15b85627dd61db8b79fb6164a1d9993c6ea096c25a1ab456b99ea64e7ea856a7da664f15da64d99ee02288b85668b9667799d856e164a1e199ddfbe1589f7d99cc476120a1ed99bcf2e40262f399ba6728bc856e80d667315c859e7eb666f8e3a2d615da0118b1e2c68d5856e7fd666b0c18129999ccee9928429998cf2e301a5f92abcb2e2ab665f3c69ff1996d0524774ff32cb8ff1995ca3e30e66537ce85627cc664f166a1d1041c10601661af123a1ad014c052015a41d992c02e00ca41d991cb7630b664380a8f0e807663f3ee8fbe3bb910927cce7627c8e6598ec0960278ab998dcbfa2ad66333898a5639c662f1fb8dfa8fb4fb72908fb598ac34a0db65b396c91cd418d06209e4b7f422a4664218c1606388c24018b7e27766270d2836925ac96a01644372d684350dccd8a25b429f2fe829e0dc66230cf8369987ccd6143661b9078fbd985c1a606b8059984c3460d0a60f04480fe016435f0d78b9e0dc4fb7389895a39c89fa3568d622c6a49d38ccfb638c8fb9971ca36971660b2928e2639c517b22188c22f29179981cbba26b66032bf8b1e25065db048a5d997fcd4603d91fb40891f9278c95227865fb3798f8983bcb6283b65ab3ce87bd0b3c2ae96a42c70b382c5299cbe629965f72cd8b4a59665f337e8fb1924cc0e92463df38a8e6545ee4128f7917a97bd1663c38909968cbe69684aeb30388c22ba4a672998c4597acb5203690a1979c0da24e51070d0896e2f1479f1e79105043cbd6221810d970c8c297065e315286023d08fc1977dfee8c0857e88065db3598a7624f599f976999e3f4998d976cfc63f79991975cde617065cb972a5da975a2a21649f9d976c55215f857a7ea65d715885667f465cb972a1ee7d8856e87265cb9729f5e161a1d1974c552160857a8b965cf158856a8cb65cb15685567da62bb8cd9fea15ba2b9937cbca93765bb2d0a5b9430c2aa430a539971c0ea14b65c303a937996fc2b20ab95c596ecb362d49685345cd1a3458b2596dd68a2d19aa596cd176264656b336a56996bc8862aa65ab0aa96e1969ca5231165a32988c451f8c7e24365e077c09e0607fa061967cec2316659b3bca511868cbea298a1a1616cde261665973899269964cdfa3994ff33fca4f9962cbfe37889ad960ca6a091657b009812d0e9cb320e96577055805995accd631665632948e2e39c655b2e58c397bbc76a7bb655738ba54b2908a01951de1a950e55e3ec652b21f8bc5945ccf63b3651338a8fbd942ce2a8fb64ff95f8fb193ecbca30b64db38989f9933c8868e564a71158059927d10a3ec648f0d28f3a400646b3608ca590dc026300a485169c18e16989e179ac18e0de507b0ce907902bde6a02b8b6631380ae0f19e6990cccea22c623f3ec8fb637e87ee88f89e58fdc18e431410f2a9810e26563df2f5a4120438aa58f6cb8a45c63833c98b8988fd1924248381499d2660de619f9138381866ccf222a60ef3598a6e251603b4728c2d496d0924965ee33d18fc17a1c8ce27e5e1b375a55573bc9522e243232be8b220c858772ef89b961ccafa936586f063838161ac8c223b586722d8cea26e58630ea985f07081ce01651272309125616ca428fd576b3fba4a55b1caf62c783295a8ce9a46855f733e9885545ca3230b53873018de2297a48d4dfc6da90d86e92abd37e2ab53832aa937f35491ce30b52672b889dd458ca1623b50eb94589913dfc80a0cea4fd169cb860de43632d5926502dcf3a3e240af02d80ae54595f60d88c064e08f7e5df985a3108c4603a8b562838a62294986661798622f588862308952169890e3a6916245d9ced3dfc3624e08c0602b9516)))) (q (q (q (ReplayFast.packedGroup 6 0x4f59446204932d3d3cb0e2c48b162bc9c3e3d3849274f5d1353b87f654f5b970639b955adcc2230996b67449b926dbdb6e5c65d135ad8c2230996da63d9c6320498c5706dc167349c2611b9c4d705dc1670684927165c1711e846a70b520333092016f3dc666bc9b7734780c21185b4b6f5847a6f35b0b77284ae7545b033088c1a6c09ace6b18fda6ae5b033088c1a68399fe3f49a0544ac78e14aa48a1f947df1c590ce44a87de1e2878e73887227315ae76fa847a70057bb1ac87bd4dadd5a11e9c7d43cd36a43c9b094dac4b212a9d4543cc4ae12c9ae5400cbaa2e99001429dc36737846a71850971b4836d1c4dc0a3d89c151c1c7067638f5e75f47073da8f6277644037378f62740406b2e38af21af86c243c400f4da800e100865616c806a09685321dc96b5100cbaa2e984021fba4026d244034da854e01a865a9c79c0e6f985e217285d66e59bf26c09be901ac00e425936a01a854e3088c2616c8532100884217b85fe17e871274497ba1c1885e70d9bb242990d91c1dc266dd9afe1c157bb70b9baa71690a71c185076bf9b85100d0a6003425b1009cde2119cd1003d7ba42583f24da806a1538baa2e88b8e19585c216c853214da7069c781e2975836e0a682820a8825a142850638e821e04880fe9ad8622016a69e003941e501940e2219c3d096c3f2111844a0968c9a01665d72ea8b8e6e6c6b60db509742597ba4258c223069b9a680a5d667f8fc667e65d79c1a71e4da866e9755b9b4daa7069c7866e4258c226e6a70a9759a0d1e5c7921e5670b4258c226e68fde6825b9b3f2a7069c7866e425936a3f4a5d668150972ea8ba69c1a71e425a70a1ef865a42996b730996b65b5c80620087fa5b556b73088c265ad98da1fd96e95adcc2230987f21ff96f9429d6b673850979c1a71e196a7069c8877201aa71e078936a16c854e2c48b1614c9b4a4259c3a1cf9ce201d870617c90a66ed903691750971c685fe17e800e709886670d400f01d870642590a693490366dd8172917800e6e687e26f167234da8b122c587321cd85d617b85b19c7cbaa2e3a7120db671b4478f621f964bb92e90a59c5c8622199cd19c4cc1a309a70f0a283d19c2cbaa2e98c22309884214c87c59c1cb8e2ea83699bfc6ca0db536b4da8baa2e9a6fe1f186be9be67037029bf62179c019bfc5324da66f30108ca592ed03605c5d137619cfa2179d514dac4124da97bb30697da30897e63f497dd4dac412107936a5ee57c774c886a73740fb08780fa14d81654dac3e62ea8ba22c48c223068b162e3836e0a086ca1af87321cda47617b8456059805a4da8fda4d857bb5ee84126d28baa3088c262e38842758836e1b286be74d9d12217878e73885a272857bb1048c2230697ba3f697c56d2cc223099b4a3088c2692e96aa9bbc8125f964bb3088c261fd96c31fe96c191dcb123088b16309884218187356e4c81620396ed6e2d7e25f98fca5f65b7f02a87e16ddcc22309884217b86ee6e29c4d6dbc80a6545b3321085d61cd50671be90656c7c0aa10f5acf3088c1a3f59ac33fa8fe26b056b72199d61436dc6217b9d61426c7760f4463f3068c267039af274d83120f44403212885274c43ff35e85250b8ca322868a2e689407f3408d4501ac63e0b8854e6d7840201a909a0ff406b3339b9232e9b7e3349b6e01a807e6b396b66c744036d78402426d09a436a47518fcb0e2c48b162bc9b326d0863e17287ad18fc2e26d09b3218f9b764259236934854e6ce8d7a1c5852600387e292e85e21759b9992edbb61769c6536ccd7236c5b8702c87e16d4c0c20164db33da8db16cccbaa2e987ee90082e26d49b426dd90969349b8617185ce6cc9b1a02c84316e1c6ee1959b863088c26203880a1fc97196e2d06610c8d0a02c9cfa1809ba16e1cc2230996a69bb97c56d4db526d05b770f5854e10183fe100806a01f8cba3339b7e6db9ace6c796b66e45b533088c261959b3a6d7878a6d2d7aa5a997b320197c55adcab29ad54f702c84390b8c2e26ca47e334284390b8c54e30884126c89b5216a87e26d794f65ad82e26e285fe6d9884a5f942e33088c1e6058c265b09b866d78d725ec9b3217b85f26d99b1a1e1818e2749b4a5449b7608c82e15eccc2230996c23428dfe48891ba93290d6419a6f219156b715384126d487e216a9b8653d96b62c38b122c58af220487ae17e85ee17f9b1a6cc9b8a02c8d0a10e8d7242fa4ba44e818e38054f76d4841230694f614c97b953ddb521f885aa6c88412153853253d57af1b5836d53dd7ae5ec82e25ec9ace53d81e208a9b1a029a6fe17b85fe6cc9b8a342a4b99bfcc225f18c265a99b6620197a953dcc225f18c265a98b122c594f607c9b1a17c85fa1cf9b669bbc8165e357b33078c2608c94f69bb9b1a055a6d95ebcc1e5ec8ba22e39b7626e97ad6d4c4122ea8ba63089b3a6d79b529becbaa2e3836d6d4c6be1f19b4a9be878e5f18fd25ef42e36d79b866b38ba62c58b8e2bc86be1b086b2) (ReplayFast.packedGroup 6 0x5529d9607d863d667d36a1e2800e1a780ae5f185ce6ed85d276989d23969d954dac78a003869e4da80ad432c00e1a780ae1e28c26199866a5f1999e17385c66ed9c6643296aa06394f9667c00e1a780ae1e28c1e5f197d217190ca71947af15b87ad5f1dd62728856e6d950cb122846e1219d9a70e8b0e6bc50035f19bf11e2c69e3088c1e40099e6309971a1e2866a557a71e6b950031e29b1a1fb869e2ea8ba6309900243296b65b687be975999e19a8c2630683d26b6599f0a28b162bc832a0c9822e9c750cb1fb8baa2c48b162e390ca1ce50031fb869e30688126c890026675b2320587ee3078baa2e996b663987c217485ce19a95260638fa26f15b1b17785c63e89cb96b9db961739bf16b6dc021be9be91e2cbaa2e987ee14687c21a7800e2c48b1602b96b61e2873a1cf86b26b69c361599b5d6b6c56215b9b296b3d952667d9463f499491e2c00e1a780ae2ea8ba61fb851a1f085de176999e6b3878a761866a3e88c1e3088c265c699e6063955d6b3cc1e30996ee64f818e19a952d667dbb215b9b195f1db2215b9c094dadb66758859e76851ff0fc83ee1f151bb3698ca50f6c3da47f517b0308129324c3ee1528c9201650f33fa9991436c58673850d317e87c5432db9a1cf4f4f3d39b426d7857a6ca4f4f4329c261619c351a7cf4e1a750cb15f85927374f4f2ea8b8e0db8ba62e386d23d3469f1a7936940dd01e4324f833f698211a7c4022e98b8e9be869e1b18f4d1a7cbaa2e9869d3d3cf866b3469f1a785ca1f14ccf0cea5392e8cb4a45e4b0f33884f61f7c08e10a479b1379b751c8cba62ea85fe1f1469f2c48c222c58c266cc465b46e91e9100c402758886274d4403213885674c425b1b38f8503ec55a9b140772749549003e706003865a9c7406b14e8536772a6f2118400f0038c22309825a756806a01da70203e9ce221086ee100869e1f786c21b585ee1828ba11a7cc2630888427378c1a70685ee1c89c8616d9cc6379878e667994903ecb0e003825a756807603e806a1a79c1a17b86061c885b61b686de37a86923d3879a6f9469f2c3800e0969d5a01d80fa1bb806a1f785ee18287222e886d61a74ba31539c0a6f29bfa6fc9c12095878e35e8f821484b0f096806a70340fb3088c2621080fa77647df01a80766b9800d1e6c492334808674c9c926ea9d0a1e387991c4cfca67e407701a80761a7dd521c49b0101dc6ce01a8076756825a0038c22309869e1dd8842703469f119877e1a7871a703469f6fa846a6f940776fd806b01a80769be86d2100dd5210040771a7a6fa01a825a1538b0e2c48b162bc86ca1b4a71207885b217b85f270e9daa1eb9bb63338076051a4ba4a4469f01a800e9be86ca1b490a675487de11a869e71f47df710869f3d89b0101add5a096800e3088c269be806a1a7884203e9dda738406b01aa6fa309829a0a09d5a096800e2ea8ba230883ea1f79cde7389cd2210872217b86061159cc672181661e3805a4be875e4f547df01aa6fa3068c260f49d5a096800e2c48b1640d90f203e87de1cca47617b824639485b940dc54e003825a9be82a240d829a0a097c603083ea09690da14d85ee0169d3621790d1436cbaa2e88166016936a434cc223069b0940dc42e74c9d624369b5e12b84aa181860a7269d766bb9bb276187169ad90d275a903601ea45d01ad36a01a57c7087a71d4dae7165f147df1af872270e9d361279af11a7cb122c59c1a1af873503ec4663088c2621080fa738406b153800e0969d5a6b684663088c261f7806a21080fb74d847a12a9bcd01ac00e6d283f21a7936a74d849212a9c3a6bc806a1b086be03ea6b65079daa6f78aa27645b4b2c58af26d2828a0ca5b4b2c58b121cd83ea2ea8c22306830609980fa6c2d4465098fd250b536b0038b162bc83f21c8869e705806a1b086be4da832a6d2a6b66c29d3e11e9c6d1f7c54e003825a7569ada3088b163098af27379ce221087de0fc87221a79c1a01a86c21af9d020ca9bd29ad9cea6c2caa250780f91f7cc263089ce22108b123068b161cda47673185ee1829ba27219cfa1f7878e6518fca6545adb3088c266c29cde7389cd273c884212284b61bb9c4e6b6860617b860a1c883066e89c8673e9cc671c9bd16c2cc2230990f20c19dda21086ee716860617b860a1c89b0a6f584ae75d9d1e72c9be271c9bbd6f5dd326f59baa7249d0a71cc2561c5878e3e0cf821a25c5b71c9c5a1209d4571cc47a12b9c71776dd3612b9d9903ec0fa9c75ae76b99bf5772cc8a1178059763cd1e11844031009b01756cba62ea85321f1a6fa1af85b170fc0c202e861d6b3cc223069ace6c08fe63f39abd096cbaa2e987ee90096b670f825a1fb8c267639d5a7549dca20187fa4c95dcb3089ace52f5c3f5ad87ee2ea8b122c58b8e70f9d8e1ce87320fa84561a7836e1af829a016853616c5d8f2c48b169be86ca1ad829a0a085b21cf83ee14da4a5756c6d29be5d532e98b8e3e140fb2ea8ba203e5c3f3088c26)) (q (ReplayFast.packedGroup 6 0x2c18fb19bfcbee0f2a625942c82a94252272d592259bec4121df66f3294989d086ca2e08666d741182159b1c26a27d65cf94ca5cd504cf2e504941695966c33cb929e4a9a565661c88666165873bca5859ade452084642f3898a52969a42e30e4ad33058ad19a7cef23ec4ad3254818e2869da60de8ad29a6d1b6420667b45d88822614e6b3598e6999ac95273e6567301a565950de1a95066570a88ec91bac6ea3399c35993cf2e959e56674765f72ef836d950cf2e3018f92950a455957cec295765f31df937d3b2ceca5d965e319d85b9975cf2e97e65cf3e28f863ac8dd119bc66e16c65b7048894596ce466469599396c9946201999196cc7f62049a018e4ce268e443fb0fe846196bcc8a3268efa756658b2508e5224e64d72da8131532d5e603b94c957dc09e57d64cf38f8fb192ee1ae22a64a70d189d9925e64e1b7648f3358515922cef61cd60db2d5922683689f5497c92649788b1265cd8e152498f2638b7626564772be8afe1cd64470d28f461f0410b235810a250644302e812990ecc723238ecd908c4561ce64073bc8fbd2bccaf22f15ceb3059ce9900c45e06b861d6f8cc066f863932958a01796cbfa9259e598e0cce63b34d933898d918a5d08641c9c7d237c8de28262673cb8f89893cbfa2f161db38b81be28061c736a810d86fce2e28160df0558621418c1d60164ac72fe8ac5364c4069828bba2598d5e364492b2928929270cafa27042670d08265007d0620075feb3898f2e9598fb17c9cdae05b899173cca4a73c5efb1168d317bbc0c204c5e5f3088f4690e87c1796d1f62b15ddb0f986d9734cb5e7345dcb90689d9636cdaa3a68f8d5bac7fe1fd98d95b5d6d65ba96f976aced297c5da7254818e0de816a2775da31fd82aa33387ba1035d9b207a445706cbee2d59c19765c8369355d933568d624424abf2d58abd761e1fa716a2b575dc82a3d1834a9005d6b0a6835d758c3460da5d5b21e8a8e2c951070118a964415d539018515751db9a2d7a0da7345d3f7fa8aa27c95d370fc83ea1cd5c038c8a3362a8a0cd6f5e0de8e28aa28e4411f0479c026f556eb1fd96e974cc94624e8cde6215d1f3cb9d0b38a8fb1740c3420fc86ae326a41973eca822f591b5242cb4a2f788863a782cb0b2890973cce2e7a15ceb0cea381738c6ea1b68e8a1ab5cd30a3976562dc82662d492b38b8929731c81e9235cbb0b488328fa5cb32f5a5ad5bac7f21fe96e9728c4829b05c93055a5e171fcb527bb4bf32cc8bf10e7cb320e74f1f2d48f1d71cc3ea7725b932009b9171bc08a99a5c67128a6d52abcbca2ab5c5b154a5cd713e5ba96d50a3300a44133ccb524284ab333c8ab1710cbe69955c3b301a625467cb5297d5147300919d101cc2245143d70f584054e0cb2e2f293812c5cbee70e49f72d58b151a7c3c61a741ab0ec81a91aac6aa43f496b2818a022378969056cbc605689f570ec3ca908524b254924970dc6ea1b68e8a3b34f1f3b6875a3c751d728c8996475a4f9709c8762fe9c1b0a88ab9704dc123f99c173f7942d704d43e3fa94b9703e3667fc89828d65c0b3008369700cc8a31e9ada35a5bfb21d887e3008a6a26c521730192160da5bf78e9a3ca260a0296e6cbfa6e65bf32d58be22ad5b4b6d29e5a12384a68715beb2cc8b4a5275be713984296f8cde60da9bdf2f08f896d2defa8a584728935adb29d9b49486de5e6b6921a86f849679b5bd721d887a2da89416f4e67a8764dbb2548c1241a906e36e91ae45d8fa627389916f3ca6a6e85bcb2f0a4556f1c2b24f15bbf0fd856a165a675049cb6a21d887a35981256edcc222a3887a49bcef249b5bb3301887e2a390016eacf3a2f1586f204986d6e8c87621fa5896e6cb5e9a65b773cb8c2221f8a8e301833e2f15b672f38a16254a5b293e51d745f91d56d2c87621e811e6cccb6a24e5b2b6ca8fea3f694bd6cad42e3f494456c8c87621f8bfe37889bd6c6ca129335af321f887a9365ae729d81296b6de5e7a7a1f611ca265667c4ea79d57c70ce8ff15adcbfa2ae526f0b08b253fccff20df50db30190033ce834a2f14e1750388865074b8f292926d2c5cbe22ae4ab32ac88b51c1c82a23d469f2fba4b1003c63e1a7800e02b87063d34b1328b99ad1c1cbaa2e3a6fe1c1a6f91c8ce223858ca51c1d0021af8706003869e02b8baa2e98b122c587c61c887325ad97c51c8cb123088b16309884211187351c1c6d61af900210683e6003869e02b863e1c890da1528d8e1c150db2c48ba63a58c222c58c2601387063638ca6113873621096b675890da6d947231b587221c1cba62e38f8e1c147231af8ba62ea87be1c8a706400863e17b85fa9c4800e66782462c38e71667c23239485115f5c9d2639536b17e80d5432d9f667a8fd267b500300390ca10a8cee40050cb025a6f9400cb8e2e98f8a33d87071c19b011e2d7de5f58e9e5f8463f19a800e18f85ca1a780ae9c7900118fd0ca003869e02b878a30797c61739bb64da999e19a8e5a) (ReplayFast.packedGroup 6 0x272c27a0198fea9b049572f3951509ecfd23fa8fde09e9a0d229cca63d29b051e7cb7a30b44071c2879e0e1427b09e801a0198fea3f78b4230a837655683d270498f20ac84066738bce28c8c2e47289566788e269de44073d18c220d28c0210199e2256a7521854407300801a63c82b250d8f46308834a289818e25591ca1018c2e67c8b762a29b9a1fa8bc62298aad255c18e913978a0e1a62e16948a325487db06392651aae5123ee8b1a2ee8a091a0c95a73c46172568a42936452f297894509ec0663f48fea3f78b4230a837655683d2683994e09e99ce28c8bce30b91ca9138f7e14b427b3f78fd23fa9a0e09e852f96198f1101cbca93e922e28999b6678895a101427b0ce8fde3f48fea68394367048b4230582b23b68f7e2029086913828a472827a67c8b5e73484363b28eba66d8e1a48b8a362dc8b7e40199e222f8a4249a427b3058a823fc90062838a2622fa59667840673f48fea3f783c218587da70496526c0943668398f21d6852e6738c0229a80660d28f4609e8a8a2f1895e1a0a41e37688a626d46833f78fd23fa8706683427b3f78fd23fa9a0e50d9c122d099f22f28f46300a62a09aa4e6937906e3a68d522aa888226c89b62578dda90786a9019cfea3f78a6a63c8eda594875a9d98fd2683943250e94367048b426538f7e2029156421908a09a9072440a4660bc870a1c380da019868202a88a267c827a10d905666d8fee03c97e219e8fb609199e206189569af48a32d08fde3fa965263c875a9d9994e3df908641c82f20368eda20291021c390820ce8a6a3f49a0e50d9c123058a822f28ff240189ca23c88be94699b667889ce7428afa3b9a5b624e97e21df88a211f8e1a19aa31914bc6163f783c21f68fea63c8fd2683965214b8efe2fe82a298a4eff2f3994e3dfa44e472a7ba93a452f2f389721858fea3f787da63c8eda0f096521d6a7663f49a0e7048b4230599f22a08efe0d287062be8b1a48c836e2e591b66788a1693e852e47280da46b88c266d8a7674c893a96d8946027a5f148cd9f22f3897250d83c2594826a0a68282939906e41c8d524749cb293a99b62838a1674c99e20878e2625a51b7295a4d93bfd94e0ce880a9ee8ff12abc95e90747db9508f023bf8f2e2f38c063fa941a3e4a45697587da3e28e9a02b941236a8dc22548a1693e8aae47291ce09aa44e45d8d520dba72e261a7460d19d1e220a76a152a64a29da5da10a9bd13bfcf020f08fea3f4965618598f60aa94426ca8c0667d8f923bf8bba3cea532654833a2028ff22838a169ae99e53bfcfd23fa83c2595861663d875a67d8c063e4a4563e28e9a370a4de09aa72e3bf50a323692313bfce9a3f48fea59582aa67d94426ca99520ce880a3df8ff28a490824218a0e66e8d5241ca5ea9f04617185a58675449cb2a08d5229a8c0250d8f222ee8f423cf91b642889b237688823298aa69ae8efe67889ca40167ab97d89b1950dd52916cfea502cf2e3018d2e3e2940e502a541754cfd23fa8fde68399d29168bba34b46170f08fd23faa58659586163f78fd23fa9cc668346173f48fea3f79a0e3c08fde3f48fea6838c062f38b4267d9d5266e8a2a2218c2e4e091ce09a8d529d18e9a1855d533fa8fd267d8a82654833a0aa8fde6838c065109b2a2f38b4230a8c1629d9d529ea8f929f199e62548a1630b852e47291ce0368b8a3548f229158f8a370a7c19f1c8ce9e067c33a68eb69cf8ca6220a7bf355893d754c9721dc9d519eeca2a28599b6678a51a2ee84058a4cbce2d08a2a30b91ca473a44e354a7465918cce65062437baa24211ca2910cbc32e0e267b743f8e199dadd969da67b337ea69d9ebccea621541b3cb941e506a5659eac76a9e9d7da9e8cfd25f9679f1d38766586679b26f8ab30268ab19e5d13a42f57b31fd97b19e4c2b21ff83855bac8065ba678f29a8e6d9e2c7f62019961931cbea931678711f9b7d772dd6a772472f3b1872d9e0c1be38b92319dfc8c2284890d9dec82a8fb677703384611aacfb21aa8e199dcccea3398ab596dcb1a2be8d6696d676f2ef83690dec2aa37b8379754c122359a5da19e9d519dad8de3df99359d9c2aa0ac9621661d95e66199719d8d59a55b888655f675f1d8874e5e8675b069823d619d86626c645391482159ade6b60e047a31dd87a161bc33a61b4253048825196cc88696c98699d5e42e3898a522e58b9a27e8b1a3ec586b28498699d4cb022f1674f1d990c1150cca6371895e1508da59d2cdea26e619f38aa69d44fe19e44f66c7220a6c5718c81671865b396ca73d9d1c8869cf6743254a7059cfcb362f58aa59cecf2e95967372fe828e0db671706389529c548233bc88227b8673333a88a99cbcc0698a672b3b08eb6329672729491219c8e4ca40b439f230839d9c7ce2e28067170e1816a9c15e5f3d19e5e1f0a713368896d904ca1a9044adb06389522f78c160ce87f63c983822b490822b691b59c2e396260a0199c1ca1a27763f728b89528fd6703))) (q (q (ReplayFast.packedGroup 6 0x1d78deda03cafe9f7680b2c6893997ccc0697c68070fc83ea1ca61bba01a1ba123a241a01c3f6129a241a00c3ae0e664ab92a843982dc8060aaa715784de12240a0b502dcde602d67ff28aa4f93a9d1823638ea615267fb1ff87f663467f720fa4619fcdf3e0799e21920c1de1875f272f79f2505fe48205f66cf240a6cd49bcc2249b532b0cf932e4caa4199fbc88666c4153054833e07767eb0fa83ee18761d303a9da1716e1d29749c5a8a861d387ba22e157a1d137bc0e62ce8dee33367e700a86ad967cf1a96767e3127848686d659f3c4a3c1951cdd696750ab0ee8c493e4c31a0c08b250c3c30e02284fa088a4412bac8c22d48aea46c8f1a32f9ef51bccf2e2fa90aa3e28f92951415b3cb8c060cf8c260ed86f22bb8afa2bf8fb20568399566c3b206a9dc9553cdae80852bf4af954d565de1a3908f054afd59a4af9595566e7e2566650742a8bea3ce8f8a339a3e2941a3ed9f8cfe256567df2fba7dd20ec83a59667df0ed8c416f7c5e21848e71596c2d28fa42ef0ab875a0bb559f3019bdd4afd2ba3f5959d4aed2be4aea739559cdda32955034ec93ba98f98bd46eca8e2a48bae2ec91b9532d4ca54080f20399565532d4ca596646f33788b536fc97623f8891312cb663124a3b2748a3936cce7e0958dbd331ccc636c529335d852936cc59636ca46e4a467db704850750994ae3f894a5102c5061024b132c495519f5d9ae28899d9242c8c224267d300d802604c67cf16a8b0d9f2c1ee7cf5577274957599dc03600981297d7c3120c3835d15ac56a99d859e15c9f5d9f1e322888846a89e4e8f3a08e8e1b967c3009853610a67bb2f083a9957e55e42a679b389a41e9275ef72d39ef59dacbce28ca4e99d9c33e0ea481b2069cb1996c3c22b942770958275854e65a08460ff854a0fd23dc82e0d388f68fb8b2218083a92e8c16e2e8438b0ce82b220283899d2cc022568a429d26753029806207980f59cdccb60f6a6f7224914e42b66bf13e9f630c481295fadf625fa60df8378549419c47a41966ab36785495f1c2b25f16647309833e50e60ff83ea0fe12ba1090e8c33e0e85f637d8a64615e857e80866477d89fe6164a6a97d8c59616685827f457eb99197ea7d8859e9aa57eb16297e9991e1fa7df858688b6153854849a124a175854e152128a14198bcee21c3660330180b597ce57e3e247db5e2a44e1f665eb3bc8fc196dce7239b8cd635a479f472879d8fac3b68fa541350486e1965c33a1fd8381237c1d623764df3bc8e3620d8fbd2b3c8121fd99e51e7c3860e08ace1e74aab5e2a44e2aa45a7063a44e5e29dda1fb8fbe37e85a58a4e41e7475d038a48fe693756eb0d29d015b5d6ea5b55cb32cc9cb101ac3ea01a4b7f2888b7d449ca2244949132ce8911953ca1295359179619915959c13a000655739c89a63994ecb2cf8a360638ec9952e57e9156543289a5169bd50d343487bd94ac28a98a4ecb2308ec9945ca2677664e737a8a5e26e64df6818fda6b15ee320a9ee15fac58e7da550354080ea5fa64db7c681fe825645b54280ea5fc5feb19a9fe98a4da0a3f29a05237c95a2375feb985824547cc0f247c427303882720ba5ddb5e2a44e06382df0e183822b882dd754c2aa0e15d330a6836d636e73e6368985734cf7e4f05b6736a9b656c0cd5e6c05c932daa6020ca5b072bf873d549d5263df952d6c0cd563295517258816550eca8e94a543318d8211506c306144541394586d9502d542499ca26669523328d8a1e55249af3788a5e26b51ff307836d46dc3f2776506328999e5415cd6624d4fef256a5493edc95a9554eff7648dda3994df30729061307cc022ef89bd2aac18e16949e70b58739099c28209945a71698ae227949cb3008df21708cfa26f48cf724861909ec82a38c406709e8c060198fd23fa8b4230a837627283d26ca944255788ce3ce834a34b8f8a6748daa3798dd63708bce28c80ae30b816e4739176264898e253895222099e66e68c1e3bf99f5233cfea3f489ca019955e09e8aaa6798fb66748a322334fb73018de22568a4226e48cf3fa8fd22728aaa67980665579b2a0dd8c2a0f4827a2d099d22f38c2e4738d522338bba2f08fb673c99ba6748c5a3a6a7369d199f53edcbba2f3944236a8f763798dd673480ae94c99f605ba6ba4758eff2218a4a66e48cf2d08bce30b91ce45d8bce3018f8a3e18daa3798e9a02b816e264898e25388826e699f604399ba2da8a4a2339e8638e89352aac9ca3fa8fd2654833a019955e09e8c062d088a26748de22aa8d2d3b2d08a913a466472a6462774c1f307a6ba2294b779cb86c61f14b732908aaf38b8e6d2aacc5a273cbba26e8a5e2f08bba9e6836d272c27a3088f2e272834a6ec91fe95949cb09e8f2e3fa89ca4f493d695949cb27389ca09e8fea2d0940a2f38a3230b91ca9138f7e7478c063bc93c24ef9fea63949cf09e8fea27393d64f4a739273c9ca2d0833a27388a32898bce30b91ca913978a22849cf9168279) (ReplayFast.packedGroup 6 0x2e1cb8644f818e31a4b872e1913f4a5928e9ce4b877658b4a31a8a22230888e1a78f2e44f908a919a3f62778b8688f8afa3b4977a2df82aa57e513f9e4913d4e4cb665de403f00f804a077a7e90b2cb322218a1223082c94ddcbfe616479f0638eca945879d4dcde8e798846a791536f66786dd3fcca163fc532397b91894c7ce0e36952f79f89e65423c0f242352f3221a54d476c2ae7bd42cf0b3888d44fd3724dba739425ca4a7a143bf3368ece3218d690b3c3be0b38def1a7877d373c3c61df43bf37b80ae3f58fea42582ce1dd83be73180ae3d4907e5df8dce7659856620868603c9da25b443bf0ef977121bd13e21b4def37b877657f4def42582ce02b93ba4ec907e1d08f026288b3a47696ca0aa9cc661387f642d8dee421951a41c82f203c987a2c5a73a5dc51db42580ae46780125dc519f0ed9cb9425d09602b437b039833a0de50979618ae941dd89a3f898950b3c7720b34aeb2ba8fce3f598b90b3c88e1a782cd2bad8be3f898c1200d6ca3f896cd0b3c88e1d088020b38bee02b8fe23f5984258098c23b682ae2d49e9a92ba42e547987e62680ea7bd8c0e2308a222ba90762a0a4266298ec3243888270642cf200983e57f82ae3b098a202b8a822ce98ba3f398be22382ce1d08bee7a6a4ae90b951a61e98967bd8c0e230906a46b8ed29444ec320098ba4ee93b222382ce2d580ae3f3a81699598be3ae8e1a5404803223874202b8ec22af977e2008fd6467984658198aa62082ae7a695228689ef603a989241b90762218a2e354a4269cf8f0e245480322380ae3b098be60f95fe20091da2fa8f8a2f0909631651db223977e61e8abe62880ae0b38de29cc988a2219e9a546a38a03a88667b684fa8ce4ec32238bea0b3a3e23cb8afa3ee8c3a38f8f89373d60258192f24bd86f1343cc0e28880ea2ba488f02b8dce2238d0d373cfe63f898ad343d8b23fa98b922fcbce30b42cf22f82ce02b888f5dc888e4ec93ba9ce488f3fa83bf4ea93a69ce42cf22f87422fa877a1dc82ce22395fe60f96ca0ab883e62f8c123b8977e2af83be61e98a25468b4e2a09ef641a91ae0ed88c29699895223c0ae3f5888e9498c6b4c793229ce488f5b486872fa83b698842cf22f87722fa83760b391da3cb882a7bc86864e8939e9ce46873cb877a02ba4561a18e9a22346870dd8bea1a1a739223d2f64dd90b65df8d2e420938e4e48d529d1468700f83ea01283ee1998e2a90b9e9a92042cf305837622f87721de80ae2fa87ee11987424ec93b64ee93ae57f983e0b3985262f8f2e20a984e42d90824218d5241c91027bc98a22a08b3a0bca4563e2a55e3a68ec23c1a41e3b48d6e373870a1c39006622868602a8d0e2f5843a2a990ae2238c69614c7720dd8bea3e591db21091da1b4a62922fc77a22f513b9f796cd22fc74222f877202b8fe63f38fe257f98be62b983e199a50a38a883e96f984e5b28c52421907244e912239c98a23598b3a61e82f203a9e9a546513b29e8a6e5469ef661e48bf1d0960262e8b5202b8fea3f598b2630a50a20d883e61498425b382b23b68c527689086036907222f98a64488a7a29b913922fcc5242190723058a8240188be7a6a0ee44ed51e7bd987d410c0a624080f647e8d4d067c19e44e904184bc48e3418902330a6e20f6612b36a9e59849c47634180b29b95f3b5fe8fd65fc5e5b85d9f467ce85727d55e2b341a4a9787e0f685d9e5a644854e33b9be6787856e78a5be70239be5796de5a83d556325e820255860f7849a0f6164a12d849c56e159a101796e15e796a84684f5e5b8579e5a84aa1131b2835d796c54e6449e5a85da15e57da132395a13632d890233b84b63c5835e025842a1af84ba849a6de844615f79695f615ba846860856e153991285d8e5633b835e025a1a610aa19686286be1b2846612e8cca240a15e85fa11e9b7c6f63419b1e9b78d49796de5aa11c6d60d75e5b0a89e59869c54e025a17633b842a1b284ea85fa1a63c5a13e15ba195869e13615ba18985fe12a15ba16585de17684e856e8636177167857684b5a5f697a17e3c6a1a5697cf123c3a175644d9126978586156a12d697df461559f39644e1227cf856e85154833238df548ecaa20208db1449e846a1295823f89a86301a84e5cd977e1a79a2259d80ea0aaa852103997641aa602468a44e5e291266978a5230e8af66978ce63f89a86a13973652194823ad923a7319911a14e84e5cd8fe26a18fea7689a7a03a977e688684fa1383b6a11684f0cf8fe22769a85a12cfea7a69a79a11cfea69e5913697991228181869e468430f18c49291cb62291a55a7a142df46190820b7683f3e09831a0ee11683e8472788683703a8a22083662f3b89102401a62e22f842e34c68331ea8d69a0bc7f61d38eaa3df5c4b7339cc21bd9c49a0adcda3dc9cfda09cf326125dab302916276a9005a08c63a08543cf0f38c49045c1160ca681f1639ecd1a5c86e1a590b5a06c0ea7bd886a08568170a89765a04c2aa)) (q (ReplayFast.packedGroup 6 0x385836227d83ba09a92fe1da82e50f3c37a047838a0f3941621d803221e80422d88a6e42a88a304a89390f3d42e5119b2a3f194265df943d0ded32e0ce811e4a9942e491837a5098b4270488a24ec437b50b838a4d6811e4a9924606393b62d4876a0de411f5239b2a0e2924650b83ce4cb811e5019c122308b426f38f2e50388be472a44e5e28f7e458a7b24f0411f0f3932e4d6942e0478a764bf80661da9c126f3940e285a172765877d0f3e526704438b50b924621d838a4a9948a4bf83ce5098b4297694062879b2a7049bce5038bce80e9bce5038f2e21da5da50188c2913978a4588dfa9a793c29498f7e4cb43cf29e83cd522c38a4a99246522948f7a69425522c876976940650b8b522879bfa5038bce514932e3f48c2e51191ca913a58673454537049b766ca54176dd9c1250953e72f49b7650f53bb27d86d66fc532b2d59c250e2d42e4918032010838a6c290562fb94064ee932e4ca83b60da53bb28888c64edc69e4bf505721d887a415438b0e293b650950572d88a6e41553b750b92461a78bee4bfa4ae5018a224ed940e96883b6231932d4edd2462fba4ae5018a22230869e4bf8eca4cb93af9f78afa04f4ecb0ce82aa769438b49193ae0499406705943e3cb88c22898c2221f8a8e3019b762f1932e0cc818e3b2a23e0e28ef24f053af4ed887621e92fe4eb80da03a940635989422be9d1e70453b72f48bce50f93b36c8940d4ebd2fe4918a2650ba4ea474907233ca5864f053a74c580ea51a53a3062856b6ef85694e7ca124e74ad30aa8ad14e7cbde2a088862cc9cea4e3d17246689864cfcf5e2a95307909a77d22fca1622f48cb03a88c94adcc1a2fb834a50e524750592464e39489491d41649194963f5948d491cbee30692464c194165238fe25249bb26dd9e9a92b93e64cf92b687494514e6ca626e853970d28841491d246505938f3fa948d4e2cb5e2ae537b309834e50e528f3069bb1103cb5e10352471a79489457cc260b49d5944fcbb22e98b25382e15230b4e073ce913d317ce063178e0944ed13a7409abd44fdede3e2513b6b09a0e3f79a0141dcbf64918ab621d8ca52e1c2aa2e14ffb8038f1a8144c6b3778ff92e2cbea30e438730389522e283852bac1ea7784ac37f39f661549fa5232c8c222189529dfa50e277488f93c9e75200de4a11fa1b51a1ceb6a09440f0a58ac10e1d17226442f70aea8010b3c2ba62d418b06286862238c6a0bd82ce5df98810bdc2ce2ba88ca200838606282ce22380ae3f5989e9c998aa0ed82f65b480ea0aa9da2103985641b8d7e4688d524498e9a9d148cb0e1818a0b3888e31a8bea232818a0b3888e2d98c3a02b8fd69bc4c6b0b38aeb2ba80ad200c88e0e182ce2fb8c469bc8686062438706282ce223869e2008386232c68658148032238bee2838a220bd8c450e1c3860bd80ae06282ce2238aea3f5a4c654842f706282ce22383ca0bd80ad0e1c18a0b3888e23188020ed8385231c0ea2d282aa0cd8f1a498480303a88c20628b4a231918a459890e223836206282ce20088861a198a9231c8c206282ce0e1888e2fb8c422bf839a06189de254880306282ce223a5a262486873f580ad0e1c0ae3f596d1062c88e06283b6062888e0b380ae2ba8bea98842732df90062e09e69062c2ce22398be5b2818a6288be2448a4ae29e8a52298987a5469896622913e16980ad09bcb4e5dd418b22382ce02b8aea1a795fe062a1a2622418b22382ce02b8aea5df987a44e951a03a82aa2cc8bea62f88064eb93b62f5888628b85a66258a5230e8af60e19082421908a354916641c904e72c8aa624582f209ca81a09b8cb21d7818a24388ca23197690e1c386061a1bd169c8c282d42cf38a80ae1a1888e9d590764e5a4ae0b38c4630e8afa2d9939a44e938a31a987a28880ea0ed88020639262169886a9b5513b7a6888d31ac88e1a180ae4e5a4ae3f8987e0b38c3a2d9939a1d98c469d5907649883b65b342cf223868602b939692ba75641d8a0e29e8a624e2938e0b38c364578fe261f8c6a4e687664989139457c88e44f80ae1a1888e9d5907692b987a2308b4e03a915e22088866288aba09a937a9f78801457c0ea2d380ae1a1888e9d59076230890e457978a8fd83b620042cf02b8686223a75641d8a624e3895229e938a283939692b836292c8c422be8afe2ca9ee24e682ce62e98a261e984e22188c203a8ada2438802457839a5e281869c142cf22383624e380ae1a182ce3f887664a3539b02b868657f8fe258053972fb888d4a3d28e629888661f538f02b86866228fe2623538b02b86865468fe2547529746b919a9d152630638a2223082aa4989ef54a3e16e86688aa3379a5d44fc69e57f4c6b1a7888d2e1cb4e03a83351a1c0ae2239e9a22386862e1951a5b2913e31a987944fd77e2234c6b223869e57f82aa31a984e42d908641c9ef61d29d9660f4c6b22393ba4ec882a9414b872e1888e2faa42e4e5939a9ce4b872e1888e5df938e4e2a739) (ReplayFast.packedGroup 5 0x6b693c64d892c618e82ba4d0a82e3f585061f294b2301a5d64ea42bb30982ba918883e96b486f1e793c64c2a79e21b92c629d887621e8fe252b8fd652c9b764d09d1e7688afa979486f1fc8fe252b8fd652c9b7699893424ea833a06387ca18d886d1e7cb1621d803221e80422d8905629b88a10f3cfd652c438b0d88fea0474363047838a49182e652983ce4c48362527887621f9c126ca8c063cb8c226dd89ae50e934651e83321fd82aa3fc43cf0d8949e5298bca2cb8b6a6b692d22898c2e472a44e7049b2a6ed9b764f28f7e4d1438b82f82e50d8c3625298be292b43630d888766e6436321d887e4c48b467049b2a2fd89ae51e88be6dd91ca4d1a44e42d43371d29ef50b9c11e491803221f8a8e01380420b98c1a0e29e9a2fb83621a7812e4eb81de0cd939a9988f2e0628bc60cc83ce1e787662328a12277928603a863605b9dee77f8e5a99b49df28489522d38c1a21f8bee2a38f2e2f1833223088761fd8eca42da74e420826a45d8d5227d92ba2f5888663643cf4a092ee4c08a2218d87f6063816e9ad43371a78b424ca9bea00c80421a7812e21d83ce4b493461e78a2203a82aa0638a6278483350f3c7663f88032010869e04b88764b794a24e992624d283b69689e32221947d0d8cbee21d887e0d88a6226c43630d8869e2df93110d8d2460d8879e1d988ca28483cd232d2ae49893390f3c3ce2308eca3f5934d1e7c8c251e92d24d18a123b243632d38bee49183b672ea7de31183622bf8a0e0e681861e7947a4b488ca527479f2308e1627789521e74e171d9918a41c8fd64ba91da4f34b7f3f593192d0d3123f893152cfcde60624ac73f58fe2530479f3f594850f3cfd64ba438b0b9838a7a692a90e2d4620b9811e4918fd63f8947251a939a056a66251293360628a1a1fd833a063816e18da6b50e0c2d29d9437b0a88ac50b9c11e0de82e63fa8fd61419b7652c437b04792460e0837a491811e3038c9a3288c8a31e8fea3f58506516934252c8b4a230833a7659d1e4f18afa3b482b28f990864018a825268ec641d43830e28fea3f58506516934252c8f2e2d288c228887f60ce818e0e0a23e3b48ef26f18b7d0e2d4a64d1946228987f61e7437b52993464b494626ca9c122cf833a6f3947a22f91ca9139d968f993c90b9d452529411f491887600c8c8a31e804250b838a4d6811e4a9837a0f3940604c8d6a2888d3e03b97827ba9ee645b916632f91d20b994266ca93e648b42e721d8a62))))) (q (q (ReplayFast.packedGroup 4 0x52f94ba3f3942d0aec0124fc838a4d1834e0ae818620983aa2c882ce52e942e1c18fce52f42cf00493f20e293463099bb10aec38a4d18c260b3924600493f20d8931252992d228983ba1e782b921bc0e6a08479f209a3ed0eecdfa3099bb252e8bd293a91ca5e289e251e8c024de8f460ae438b0b3924600493f201380420dd81de4b494a60dd83d26e59bb270443636ec94b90b3d2d200493f249188760b39346063869e5298a266e6949e93e91ca9138aaa94583624f2a79250b436337e882252f880650b42cf00493f20b994a60ee82cd0b9c0124fc82e694294bd0b9cfda50b42bb3f294bd049d25a3c7411f2f08369004c11e0d88fea04983620b9811e0ae879e4c2801221d8a763f594b23bc90b24d09da2036850624f8f063018f2e38e8f89004c36204782ba0b9879e0f382e60ae879e049811e0e287f600493410e2c2e60ae879e049838a004c012141438b0b9838a2d6949a047930a4b183621d9924601380424d083d2077818ea04a0661dc93610e2c11e4c292c60d88766491804e0108fd652c8c223bc915e75693420f481de1fd818e819871e81b42bb04983620b9811e2a3887a2daa6b249b83cd049c3620b9811e491838a21b8b6a9ac8126) (ReplayFast.packedGroup 3 0x4a68a2223192f90eec2ba00483ba21d93ee1c18bee99193d626b8f2e22849af0ae80120ee93d63f593fd0eec3ba21d87063099bb214143bb1c1a80e0ee48cb3d189ad0eec7060ee882e8fa43bb1c1834e0ee82ba232943e26bcfc651148cb0ae87060d383ba2b148a33f893f921dd4521c1479f2ad86d62ae47070ae87064d08fea4cb4707004932630687066ec93491c1d32e3f882b90eecc1a21f8a8e2fa9ba90eacbea02d438b12b84a2790420f477905208342e732d8a4d0aec0124fc82ba9bf82e652943636ec8c226ca42cf0039bb10aec2ba30680124fc9bb24ad8f46)) (q (ReplayFast.packedGroup 2 0x482ba0ee83ce50f942623292b50f3c3ba0d885060d880120ae92b63d18ac50eedc120d8c7060ee80120d894250eec0123ce92b60ae83ba3fa83cd0eec3ba00447074a380110eecc226ec40130ee82ba00492464f588764fb8fe24fe977e7a6870521dc0124f58fea0ae47071a793de) (ReplayFast.packedGroup 0 0x4c362))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,27952979976),(2,24754742676520),(3,223),(4,105667),(6,66942647),(7,775953399111605554180),(15,8388060434480272),(20,17556679805075),(23,14315832778760),(25,21640823327),(26,1144918902398055750640772),(29,3716040281284419599),(31,12674015933009960),(43,45121580),(45,34014852781),(52,6561611423455139883),(62,3908838338076685),(65,1792384318899919327876),(66,8177644760814215),(67,2093475991198667276),(69,3897595636678731909),(70,7568867561991580686),(71,65910944),(73,10106245442727449),(78,13766483845257),(79,66972831),(83,978832084474884268047),(84,14177053777542),(86,17557482739871),(90,171807),(95,11440149518095364),(98,88108),(103,12918026827207686),(106,41755271),(110,59093137),(131,12425583190874120),(134,4902630614198654984),(147,261619953289292855430646852),(148,7332185676005521),(150,17419639812773),(153,93843),(155,9856644067895313),(156,1018473647945519507741355025),(157,18973426985476),(158,8989225404429986),(159,6836921314907270),(167,55918725),(169,17350255036565),(177,6836922120737924),(178,2093335735418264137),(179,66422459),(181,6838365632402564),(183,14642206966562318),(184,7895482424924689),(185,567737355584178609475618),(187,9859951067148820),(189,41759374),(190,13766483585673),(195,12736898866825),(199,12665898739848),(200,16995225774216),(203,13479879285156878),(205,5046604515971968017),(213,6838640511356036),(215,82068),(220,16314218419850),(222,64072388),(223,19662099985430),(224,25549422222),(225,577126495305366597022732),(226,3176313734648058376),(230,21516594318),(231,1876493624795238932),(232,25543392910),(233,997784500822728020500),(234,34016163501),(239,8883329366593704),(245,20075359784997),(246,39487557129),(254,2051487103507484191878),(255,20493313791498),(256,29980454977),(257,1089476767167578647566),(258,2003119425784651268),(259,32805062809),(266,15691170269828),(268,20210784423430),(269,28642218644),(270,20217226874374),(271,10351222039006726),(272,20217230544390),(276,8389854532038313),(280,15829951401606),(308,28641167508),(319,59085472),(327,20486200251914),(328,20492646373419),(329,20492642702858),(330,10492234943190538),(331,8177645299010696),(336,1182827972285276602594978),(338,16105367230090),(346,31720032301),(361,1172794100384710537745),(389,34279889606),(399,114353),(406,188265),(411,11911330875537),(416,54368969),(417,66447031),(418,21035958691346),(419,21043475934259),(420,32936921749),(421,600638190227451559449),(423,115353),(426,17555464748174),(427,16655125669522),(442,8882776784849044),(444,17557482734754),(448,10911423485731878),(452,15410241269824),(453,20493313791503),(456,16662251275426),(457,8704446922824843),(458,13081444705446),(459,34022742229),(482,8881052874735656),(485,3810949247288091113011),(486,31320526473),(487,15147331848357),(488,14868010840724),(490,34291176167),(491,1163697976692145187478059),(493,25550483114),(494,147225),(502,7442766772962079761),(503,15691170269833),(504,20218434833926),(506,1206513730503195102030862),(512,2996169743511343652),(518,1533938094001367048),(520,34288006839),(526,34284596895),(539,4902735616621683214),(547,8600679573182632),(548,11406618723912196),(549,11406619797654020),(550,4511953607518947994),(551,2092913038010362900),(553,566865534806481813436712090),(554,15696548434117),(555,14595962014345),(556,15695473642116),(557,15696547383940),(558,18995169469444),(559,24202298039885),(561,2182562408059122193),(563,1206476696777507248098447),(567,31998188167),(569,15833181032070),(571,11759150178277958),(573,34274629279),(578,1155104911853105224265),(580,2092913033848825864),(582,215893),(586,54366862),(591,15970888681608),(594,8389372021939914),(597,24202298038801),(602,2198916836179791387780),(603,16108059989642),(611,11688643994617868),(613,16311525660298),(618,20280848437264),(621,31730014916),(624,14937676148390),(626,15764327850157),(627,17281533982925),(630,66404506),(632,11759150178277902),(633,1163494918183321801921668),(636,16248989376655),(637,30254925972),(638,16383207118022),(639,14321487285390),(640,16383207117966),(641,16383207115918),(642,16383071587470),(654,6056748940984852495),(657,32002907849),(662,59087561),(665,30252810385),(679,7047339814490758),(681,11970670340647492),(682,14538715573272081),(683,31730015920),(684,32935873173),(685,16797136956100),(686,15147331848340),(687,66437845),(688,3320853479569775116),(691,8950997208299039),(692,1126911498020117295633),(694,2254584679219609105),(697,82073),(698,5638851964182024),(700,8811240487490714),(707,31317904009),(708,4042272049052555840),(719,66443820),(732,31729752752),(733,8918858940109978),(737,1876317633397928465),(738,34016178384),(739,15971963998916),(744,1117778409225667762705),(764,1876493624525727752),(775,31729223835),(782,30256771280),(783,15491466895520),(784,30256771232),(785,30256767136),(786,30253596825),(787,59093152),(788,19662509981206),(789,8177645703238280),(790,66447596),(791,49156775502),(792,29569922201),(794,8530935482505890),(804,3356741605425482884),(815,221977),(817,7642507659780),(819,19662107328025),(828,19257708261896),(835,1118156606040701152273),(837,8213862748890262),(843,66450637),(846,59089056),(851,24755145314344),(852,213845),(863,66427579),(868,8986266843046050),(869,12674428250394664),(876,2237908869945502212),(877,11442425605167148),(878,91270360705634554757042844217125900),(879,5840507096467247620),(883,15486760341665),(884,4566173758381447842),(891,30247578792),(892,7296518382493316),(897,17417752901298),(898,896327513966534466572),(900,31595798214),(902,8988677133927586),(908,8989225404431522),(922,8390126323720361),(931,33215563924),(933,17212950832818),(937,2310120247737564354731),(938,10102389892739120),(939,15240887951174664),(944,3029326768082325376008),(946,739295614445572338193),(959,1206522815011190120469154),(960,129749),(961,34291969262),(967,13237654558633497),(978,8847113526539938),(979,29976774701),(991,38401764895),(992,7892861297132072),(996,4439367421650092697),(1001,13449173917031486),(1004,34291182830),(1005,54368910),(1006,34291178686),(1007,34290130110),(1008,17557085609150),(1019,31998188174),(1021,7081983121665035268),(1022,8600954436118540),(1023,7154040715702963204),(1024,8916931445363899),(1025,7588219999861902358),(1026,66450668),(1027,57750549),(1028,208749),(1029,203625),(1030,57685525),(1031,203529),(1032,207625),(1034,201485),(1036,185137),(1037,153353),(1040,1108698586738673324548),(1043,217873),(1044,221969),(1046,201493),(1047,203541),(1048,4582913873753178129),(1049,10351223251427879),(1052,215833),(1054,19670831480345),(1055,23129511976),(1059,9856648233628182),(1060,221983),(1061,31998186697),(1062,7894037055224976),(1063,34022746337),(1064,16386294096526),(1065,7858231926880297),(1066,30253596313),(1069,19662509981209),(1072,1587452352362197524),(1073,11757088458445326),(1074,17484867479616),(1076,17205014639759),(1078,17415879103675),(1080,29577003156),(1082,1570163696784568648766476),(1083,31998186126),(1084,4583551319522181690),(1085,17556546614943),(1086,211767),(1087,34289608370),(1088,215863),(1089,4511848055745124499),(1090,8989294401258658),(1091,28506688165),(1092,5911824443227778568),(1093,11020968920664104),(1094,213819),(1096,59091664),(1097,8950866227009601),(1098,2237519157361923594),(1099,8386961865790094),(1100,199475),(1101,153383),(1102,34157478014),(1103,17281662946454),(1104,1749582148462719508),(1105,27971127435),(1107,201541),(1108,66976461),(1109,1749476389053805076),(1110,208709),(1113,215881),(1114,7047339143139972),(1117,213837),(1118,5922471102452356),(1119,217933),(1120,27295045803),(1123,34022742221),(1127,59076255),(1128,66447547),(1131,7444104811786046486),(1132,7786378383466204182),(1133,48318100),(1134,4295746193206367394),(1135,208745),(1136,215929),(1137,201589),(1141,997874819449475834380),(1144,14659971525768),(1145,1097289300864635915751974),(1148,1750639125022396953),(1149,27432946341),(1150,185097),(1151,16247378249876),(1152,14647842317),(1153,1921456566119264700936),(1154,8178677569393288),(1155,8917482273604770),(1156,17280321822925),(1157,66447520),(1158,8174891275718697),(1161,32808217236),(1162,12527377609257),(1164,7257889295340096),(1165,199467),(1166,4370915757680149),(1167,59064474),(1168,8918855859147930),(1170,1016519721563463126084),(1171,57780890),(1172,4439367835568378503),(1173,193353),(1175,2106899606564699736713),(1176,2784589441151505),(1177,3718009644050841617),(1178,16383207119558),(1180,3970215149742133894),(1188,10492441101620746),(1189,150076599910057313477031398422),(1199,28491950096),(1212,850138490570293909512),(1213,2996169743513440806),(1217,7659221030466258952),(1223,8989226488927402),(1224,3092013497195602152516),(1231,6129301042529086020),(1242,3573582893296455815),(1243,2254708166550431815842),(1244,1700276840812976820744),(1245,34011454148),(1247,8882501906942100),(1248,6677218756628),(1249,34010927755),(1250,15146924716692),(1251,1946769572873640204342340),(1252,59087513),(1253,17480430468251),(1255,1154455513346898949663),(1256,31720559780),(1262,30254925989),(1282,3718012876016095296),(1284,8883120382239892),(1286,2143143165961454301845),(1292,4902735617156455436),(1312,8883192468707500),(1330,3826100923738925065),(1340,66431641),(1341,20217226874383),(1349,14110350187659),(1353,5158674793209282064),(1363,8312112098073100),(1368,1885175847345810840073),(1369,4367839246761165986),(1373,1903694651076352417807),(1381,8989432770814626),(1382,17412108402321),(1383,66443419),(1396,181047),(1397,6415121025106489),(1405,28507736741),(1430,30248890015),(1448,66418293),(1453,29046966420),(1456,2345768479916733255710),(1457,13699912116360),(1461,8949636802314815),(1466,12531010440324),(1497,32805857940),(1499,66976446),(1502,59093197),(1503,66437833),(1505,13081841052814),(1506,211791),(1515,32941099674),(1516,4582213068229726239),(1518,8809174870084250),(1521,1750392832942435871),(1525,3717377287423814671),(1530,31721605165),(1550,17280321821380),(1554,33618519735),(1559,6836922119429764),(1560,1792762621682012202116),(1561,3970641080187719812),(1562,22967089928777),(1563,10071468409634321),(1564,16998446999688),(1565,16247379040923),(1569,15696548432516),(1604,23666966573),(1605,17551146916918),(1633,2328115997152212191802),(1636,8952248663047711),(1687,16798739153017),(1715,17484860653626),(1721,3772092912580758660),(1724,34280152771),(1726,30256767177),(1727,151333),(1728,8530729728574626),(1729,8670293209736358),(1734,3753896878680609340),(1735,10351222039006729),(1736,66427587),(1738,66684513),(1740,7332188635869832),(1746,4295601049061874729),(1748,3500680253165605508),(1752,34291965118),(1753,8345373403552268),(1755,4582212389222514231),(1757,34291943071),(1759,20218434833929),(1761,20218434833935),(1762,8954177927544872),(1764,12803062398519),(1766,55937177),(1778,66447515),(1780,14316511207469),(1781,4402422449830132796),(1783,31193136783),(1784,66411168),(1785,15691842407049),(1788,32808217284),(1789,8601230923307580),(1792,4402421487757457456),(1794,53821594),(1795,8317005546682424),(1798,59091652),(1805,8882158309558420),(1806,66418336),(1807,16378902418055),(1808,30255718093),(1810,3807524265697766960),(1811,15421656838740),(1814,8315629300906029),(1816,6556817215749663),(1817,6486037373407781),(1819,5922058382938758),(1820,15896651830404),(1823,9859944751049745),(1828,4186426006743361672),(1832,3697732239499279),(1836,23376050819604),(1848,6556962062936210),(1851,3811453721503374023194),(1852,54367433),(1854,7516303142908367898),(1858,66974966),(1860,2346092744527199895056),(1863,66976502),(1868,57750661),(1869,16929735394966),(1871,4401715867710414860),(1873,14664681468548),(1876,19662099984910),(1880,57753739),(1882,82053),(1885,66942637),(1889,4257602202076471341),(1891,16036109831814),(1892,8989294794986146),(1894,25147043494),(1896,4261783715721736),(1898,521981525497694307520242551830),(1906,17412108402822),(1910,14536653850295825),(1921,6203463698489870),(1926,8989434124272802),(1927,14041632233997),(1930,4229353627995654),(1939,14311925762056),(1942,31720030253),(1943,1206236385265581291042458),(1958,115345),(1962,16383070510219),(1975,29712021170),(1976,34290130107),(1979,7048441742037636),(1980,66450645),(1981,9856648229432337),(1982,8671741968485559),(1993,5985183859571448337),(1998,8950596973396520),(2007,48575113),(2008,3338585781964180612),(2042,3753831810346586244),(2093,1172794100178552107537),(2095,115401),(2102,7931148401453188),(2103,2199384611858842474150),(2109,11704364718605),(2111,8175442373722153),(2116,48581280),(2121,3701240690919951),(2122,22859012653),(2123,7504533933577),(2151,66974903),(2152,66437837),(2155,66439877),(2158,2143575159334315774473),(2161,4273499685822697996),(2166,27971654801),(2192,2143575159334322085929),(2195,8811377389573274),(2201,34291964124),(2212,8989432377083042),(2213,10106235355671569),(2222,8597104265027629),(2225,6697697913892909),(2236,16243342474285),(2272,17350255041236),(2276,17551302664846),(2294,6003093669052716058),(2295,34287505584),(2300,66976443),(2301,11757019470249489),(2302,59076249),(2303,16383207117471),(2304,8389778423227015),(2305,34288008375),(2306,28368208396),(2307,54366879),(2308,5984022706571452940),(2309,181077),(2310,13353362459780),(2311,8989020060222626),(2312,8668436978543751),(2313,217929),(2314,14316912845454),(2316,16313948932740),(2317,7226149638837894),(2318,33887213268),(2319,15695473642133),(2320,5921439236297348),(2321,34275423914),(2322,5174290599591316502),(2323,211743),(2324,10103418794548232),(2325,66450676),(2326,3608800588128596489),(2327,9432784883685892),(2328,49888921),(2329,217935),(2330,4367909821669803170),(2331,16040144767620),(2332,26486067365),(2333,14936870577318),(2334,203589),(2335,9436912354597380),(2337,7753915220167812),(2338,8140258944830614),(2339,4277482336005998728),(2340,7444104398663094806),(2341,8601641915870372),(2342,201523),(2343,4602343361617167522),(2344,157479),(2345,66404491),(2347,59095241),(2349,204595),(2350,17414535352517),(2351,6128983214411520585),(2352,8354875116201114),(2353,34016149649),(2354,203559),(2355,17557085608657),(2356,199463),(2357,3915045984511790212),(2358,3753197108367465481),(2359,66952887),(2360,10383794400940048),(2361,15145852572333),(2363,10774259679127079),(2364,32797451427),(2365,26671762928684),(2366,47270111824),(2367,34290130068),(2368,5912387943879447048),(2370,130747),(2372,66972862),(2374,34291162769),(2375,34016178336),(2376,66974879),(2377,66976415),(2378,57767577),(2379,8918308121838754),(2380,8918925657080994),(2381,14818675486108680),(2382,19662099985433),(2383,8177645701639816),(2384,3418735867608593),(2385,129765),(2386,66447508),(2388,17005043355816),(2389,16386427816624),(2390,30255718603),(2392,31197601456),(2393,3754043329700995080),(2394,66441957),(2395,3753479822592743992),(2396,5588619561984085017),(2397,3500820990655270020),(2398,7047339142091398),(2399,128660),(2400,14111153134728),(2401,130743),(2402,8353566621796488),(2403,24603604110),(2404,31736291439),(2405,19662509981198),(2406,66944183),(2407,16798722586681),(2408,59087520),(2410,17411578094746),(2412,2183831177381321289),(2413,8389714006597800),(2414,15421656855129),(2416,813100675710062962705),(2417,1750638641696484369),(2418,23666968621),(2419,2337664474165199592098),(2420,16240626391589),(2423,6274934887179309),(2424,31720821905),(2426,17557083487415),(2428,66443412),(2429,57775764),(2430,34022733997),(2431,496791068624948602080260),(2432,66443451),(2433,8847524773337796),(2434,17554659447472),(2435,3500750621911618697),(2436,6837403560780425),(2437,6836920374337156),(2438,4602061611485199522),(2439,4277481785309874312),(2441,57767584),(2442,57767572),(2443,136778527305788694136033038781410838),(2444,17554659434641),(2445,32805857988),(2446,15147331832453),(2447,8988400770710690),(2448,16798722586636),(2450,17556679805061),(2451,17557481424034),(2452,5992634740136460),(2453,60141781),(2454,78481),(2455,12660651620364),(2456,66976429),(2457,4602378477791957157),(2458,7516303142908893722),(2459,66976492),(2460,6203733590430247),(2461,11565311006345),(2462,7518942933828016714),(2463,7048439730082438),(2464,8174890991516205),(2465,15966583967789),(2466,8174891812573229),(2467,4401716971380695085),(2468,46226083),(2469,4185825808144715817),(2470,5174431337616544794),(2471,34291178679),(2472,31326309001),(2473,10774465837557287),(2474,17273598334602),(2475,53818516),(2478,31058927306),(2479,3338902441312980100),(2480,17557461434384),(2481,30254860821),(2482,14389802781321),(2483,970258182476773200905),(2484,14663737762980),(2486,7258857692533897),(2490,17477333438480),(2491,4581572602437062687),(2493,10386271933336068),(2494,12737576258200),(2496,34291178707),(2498,7331833062660668),(2499,15414813338256),(2500,14183645927050),(2501,1425851497592925201),(2502,26678876468268),(2503,27971654798),(2504,151309),(2505,59091663),(2506,8918513877615778),(2507,66418324),(2508,16315023724741),(2509,1894190812847936004),(2510,34291942562),(2512,11757019469455886),(2513,11971017158466121),(2514,54368941),(2515,1117615574777223197204),(2516,9293627406424585),(2517,66962127),(2518,12116140824200),(2519,4546043541656470073),(2520,2328115997146575047184),(2521,25543126158),(2522,24202295128593),(2523,57775776),(2524,16317309628629),(2525,15829951401615),(2526,66968763),(2527,5911824375046506504),(2528,54365329),(2529,20218437193225),(2530,4582706887329611295),(2531,16386964676753),(2533,188199),(2534,4601920599122347170),(2536,8948391648460840),(2537,8952246253682728),(2538,15146256009364),(2539,16315023723140),(2541,4602273061315110050),(2542,17274131786894),(2543,15902169204872),(2544,15691036052107),(2545,3537025986808805417),(2546,6203455488139791),(2547,16317833628297),(2548,13766481745545),(2549,4042487003575779345),(2550,66175171),(2552,5851883828957705),(2553,16655125669509),(2555,7045132183702080),(2556,6203462870114831),(2557,66928281),(2558,6556816276487711),(2559,24202297252425),(2561,25549696675),(2562,8705411282995336),(2565,64073941),(2567,4256187252598905352),(2570,8599510254410288),(2571,2182033334934986783),(2572,8989226084438184),(2573,4902700979855825932),(2574,3176386034940272681),(2575,8952246253421096),(2576,59089049)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33366,get4 s33366 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33366 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1559b5d157d2d2157948615692dd521c55e8b985867ef455f162858e1579fa951fca5627f547b84aa17951ce12a84e4d173458d6951acb0a2c187314e0c88628a9381518c62a08281f2936453314c81890c9c03a00a825e0c954533cf8e823f043671b69ce20d9803a5ba41c70719ea9512cc6e320a619511cbba3ea8a0950fd43e12784aa87d543f8c48496884432f27e89fe37e81860cb8fa5083c20e93e543b3f897391fce7fa5b887f25bc540f4f795d650354178b48f0e8b2540f1d7874658741171de811520cc2d220c9861501e72a94ca455489dbf290f92254ffc26a30b53fb330807a22453e78539e3607f9f4d4f7d3de57795d657a53df4f797921d697dd4f7c74a575979d4f3d57268c818e5c953cb33b85ae6f989a616b910e91c84ea25153c7713a5ba2cb8b3a5a353b78638f5e86553b37b58f5e7b353af0fa83ee1864e1b3cf8f42386a6194add2b679953ab3f799ed337e7722ad8e650c9c326935831d2adccde3368ab54e9cb1a3ef539b00a813119dc676062465b1968dfd4dec0b278a52b74ada2814dccfe65b753632e68c414d6c5b24d3e5ca062534b33ba61d4d1c5b671681894d0cfea665533b7a4848e8ca52b7129a1b547ad1ea4ad9dbd4cdc7760ca532b0c4813922bc92622b464707a86454c9d79a60588165ac53131639d794c2ddc27758f1675252ff16a81894bbcf727734a8f0fb8a922a38d8e33b8ca54abc53a06251eb25e92ad456cbb29c0507f1088189212cf726ba471b0c19c0510fc08e13b9f610fdd15a40e818108ec41206242239e1847e93840af0889c827259b3616183f6707823a008841e023841641f80ae6b584b211f885e2129cae7119c8e727871a763423b0889c827259b3616183f670783e62ed8b9208e93161af86ca723836a21780ae10491ea10f9ad607f84aa53e83ca0ec97da5aa80665f7443f2ed8bae2a38a9610f51eb7239c8a0889c822c18b0a7118736352c47a1bd9791138c21e910443f030805a04a821e059423b0a29315088c3f6707843e10493260fd9c1e10f85ae72d9c966cd82226b58bb62ec8bae2e484e272f8f8e3dc8d4a4c586be72287c65f0878672792ee5439bee08e9caa26e897e6014d4b0fd9c1e72382226b583e612184b67119cae3478ce24c244e30fd9c1e2ed8b925eb443f0fd9c1e2ed8b925eb82220fd9c1e2a28b022bb9cbe4c592fe11984ba13884ea7119c8e72b8cb23c5843e57d910e25189a67259cb66cd859e062443f72b8d066b580aa0fd9c1e729890235291ea934843e1bd86be72252ff0fd9c1e0259cbe6b58b022bba4721b2842a7299c8e3389cae2508f1612d92fd088d3160fd9c1e4c480ba139822271b9bed4c4d32672383f67078bb62ec8b924c586d672f93126f98b0e33b86be72b9c963e39cb61f18f163dc999606287ca68153130fd9c1e4c586d672f932602383e62ed8bb22eb8a8e2a28a962e485ae0599c963e39cb60168f7203093127119cb66cd9c8e0fd9c1e2eb8b062c28b9272989be26086be1cd9c8a1bd990d4c9c3f6707931f1b293154c4d5f6443892626e43f70fd865e4c4531b024a7ad4c5cbb62e4836d4c2ce5639291b944ecd124c2471344e871142cc90242c53137259b3616481894c2ca922a38cd691a43f77209c9615e83f616c81894c0c0a607c80f54bfc9025fc52fb33682a54bbc1e607f9b9e1789c812bccaee2bc52eb11c8e0128ec1f625d8a39380cd0a6e1a79638052df155a0214b4d2d24b79f9e15c9fd14b7c59e15da2a14b4dfe68ad856e8cb52c71b585694aed24667452b72609dad4abc97e76d529b0c1a485496ca8a893513b44e925a3f492994aacb3292f52a75d48fe65d647134969a0a1c49a054a6cfc667f529766b99b201996fd4a3da4a3f99a3d4a1cc026194faf2c68fae27e528323f956149bc8866ab525b44e8fda3f58fce6ae52474499a8148ed9ee67c8fc667d522f56b8fce56c51e70198fea3f79715477da7269d8fe267151db30089b9465d9ca6718fde673404b00d804a013a485149cd7a149513735e814a149db7e44d852528ecdbe23fa47a4658a39475e02688c859a8f1516374f9fd92b0cac2458a1ea156a1cd458c57e159a29d457ce9e9d14897240889509ecf4609e50b301ba735141c55614142ef2d482ed41dccca48e42cb2f582c90aecb4e0ae50573d0931d36fccc236f4ff308ba6bd2dfc04e2df4163058a71138ddaf20044e172e59e5d30bcb529d349cf2e689cd2f4cbce47543a72f583a52dfc04a90d4b432faa5f92c5c8067184ac70ec835d142c50a0c4850d1cec45a1ce4a4f5fa89df170818926bcc022fe9885232c14a05f48a38848f0e8864877a0e88a221da0f1228c47e11e937121dc49284647071c1887647984ae12a9e6d21dc706798a25e12ca2711c1c70621d847e1209eb921dc7067a3848e8c4470711e848a1219e9d148d7165c28e9e5c4450735e878e14843cf20f8e3607686a90eec4124df43632cd8a8230388c24a542bb288a5c1) (ReplayFast.packedGroup 6 0x47d8e6e0f98412062855e528886a1a98a522fb869e70680123688d9e3c499ca59399ee66c99de555816e2ce8bd603a92f1368c3e61b5a43a921a62a00d8549367e02a163a3c91a9c6a69f6871229f8d9e3688e1a6d0cfb22c685fa282441f216841d6cec44e4425b3735c8e016c2c4b211fa28141dd3b27b59e1641d9ea536ccaa23d78db16bfc6ce3165af33a08fb1607de164ec9ed67b08aa26075adb03a97f50e5c3960f458235b898223f9982d6b5dd8a7598aa26f655a75ee95ae3fa95a55eecfe25ee5ac355695563f795516afcf5e41d5aaf8daa2c21c5a09969eca6e1c444571159a79609d8267b284aa8d8582712c84ae7ab56e33f88fea60951fb36b95b5125c49679284b288a449712684967b24803200849611a9e6509fc27e04a43d76e19afe0f5500b21e96e13d2c5f28a148b323a88b1334c90247e47e30fb8f4a9aa47bf94c90091a9ca7e1c4a7da9e64087334808611c80aa23fa6f61f8435302e815601689960d486a63ce85fa1ef5aab33d949169bc0ba69b5aa77bc95f5525ccee0f9949637d5a8724891f547ec06e32d930247e807d69ec266016489333b85ae6f9417f01e817e22443f701e858e26083f64fe5a6f089813127cc08e02e89f213d813169adf5e04e5a6732b89829b35a6329481dd684d9c667a888666b57af20f8e2a5eb5a0f2a894c9511ce2651155df2faa265537d4c658e80ee57747fb1fe94dd65dda0e67487f665d5a0f201881264e59f70cea69909bc0ea2d3916641c826d670e12a863599f15fa10165adff288185668b058438639842840591f7fc98db881859a8d9548331d94811cecef61ce58c388ca026159a2e9444d11253e80f2550511303a80e65f2426f444826d19cc41219c850d62fc6c254640b702d81895d5cfe25d5586f61b95a562ede92079a09162dcd7a62cc0aa10ecd0a10ea79637f541b0c29419619c026619532396c932261a56173fa9691584d612221961562bce9a87158672589865628d8a242255f303a80ee57c55db03a80ee5764e172ef8e1525ad4be25a4a3b01b8a39012c026012489732d88954fec9824fe4dbf01b8dbd2dfc0362df58ab304a62d385cbae3854ecb2868ec9629ccba84954d3036a1b92e1ca222e14aeb3f894d11c8de069fc81f22ba45433d287221504e032748e01628e46643153370b09335627cee6742589b20f8e19625ca7a48b58933f3975d623cfce5a54b732dc85e23ed588b3f69999620cfe669f50c725490c5565cdfa39b4e375658e5a38d41b720f8e2a06d97ad61fc87a21f96e161ec01229594bd431ca12431586f18e9825616c0e61d782f147cca2a47c49ff27f8011615c9b6614cdea062584f004a61528fce2e28f58473039ced107c86a8d542930a4841e1b64aaf3948e5e29348732948aad0b9cd0221c82e5610c59a7d1583f60f8fce3f69a7560fda7a3f99a8560ae3aa889847689f581744389b528fca3e49a57bb3f995a1045c29204548bf47388bd43de0ba8608aa2865482f20b90f5511d4463ec57af3ef8fba2c8a7b920bc82e2c897855e6c5ba062578332d937952ed78285945b716d94b95e0c86a85157778c1a31e1bea261195c65606243ab0ea8189085c0ea2888215432d0ca5dd8fd64ea9aa95dddaa63f69ab1096c50e09685115dcc46a8894eaf3ab916d3bac96636947333ba873105ae3f605a986d5daca56876575328b80015cecbba2ef87bd4ddcb962ee8f8538cca424dda1ae4b74e1b3868e315cac1fe850556737195655bacfe664756e3282801139aca5e39a53ab5b78fda4ea56df67b8fd267d453b14e85b959ac5125ee850d4ead9f63fa9ab1311cc463f993a9311daae3fa99f1056c15a67048c72fb83b631141bb28888c5056d6de69b81ba5ca966a698815a69a8fe269956df3f59a6506ec1ba698966b3fa9a6506eda6606e869e59a41bb06ea50a3f59a6d06ec7660aa996a3f890b669a908641c8fd669b8f2e3fa9a625df9a127429ef62be81ba4af56d35b496de88a859e7de56df165859a80756d3813a24a164a3b95b3d1f61e750a338790a15b2cc5a1c456b311da26d5a3db8a5a398363f698255a3cfce3f99829580d602a0f56079e997dd580cfea3f5982957fcb9e1f155fb57e95fe15e857e80a55ff9a3a33557ee23687f85867e155d7154a2ed558c0aa341a5fd4faccb23c393794f8d3ea4f68a2a4f8552308a8e71547caf62be8d31546cf3a1f1504301b904151fc87e51f55032e58b9e05950338c89fda15ba2a9193d03219354c31318d1e9dd54bf21e887e27e801152ec18a71694ba52f8556162a1e152fe1fa15ca1c952edc5a974859676154af1578189528d4a252b9fce162a00552bc59e161a315528e3067fc858e8d9549f9aa8f89525ceb232952ab2f592a93accbf63cc8eb23e1547f21e947e004549338b80121c8548f303a669522e2ba522a02a156a2ed522c5861559fc5521cd5a94c52df2eea6ba94c52d34b49cde6d0856e72152d34b49c9a1619b394b4c55a)) (q (ReplayFast.packedGroup 6 0x6859a1a3f79a1d0bfc3160bf8b2545ec3e60fb934544fc0360098135449cd126e5441310490f73688a4d126c49a11a848288a449b86d849a8a0500b0f99aa936dc3d2670439b862a11e728a0690b1c2c60e644130208e2a10487122988a5a448981629344130208e2a1044db35699ac1344c20a07fa019104ca4e02087127a68bee1a7a4ae47d841204e87be39d89f252b9b5e17f8db127cc60252b47bf3448ce235a4413293808252b87122fba4ae47d869e7a68d9a1ef860227c8e7617f8db21049b5d36cc712326885a625a0128e3a38a3f589824494c9b557955a3f19555104c08e04b8036104854927cc60292b91f639184f613c91226d792be17f8e2e107954a5519b1a55047bf1c48d9a2fb8c1a0f9834a1ef8e7629480120588e2210688a51efcbee0d28d9a30683e63448ce21ef88a638b8161248e1b681ea22a4faa2351ecc7b23a486ad1efcc9a52444d338a87110e7c4b61229e9289882fb02391790b2c2d61cd418321f85fa402417b60f839d020ce6639b82ca8cba33235c8a4e0208a622908a5e36d8012338a3320f9846635684f6131920e7a4a2621c480aa05e40832938e6639b82ca8cb818213c86ca8339afe0209e9a29b869e47d813a8c889f61b39e925328aa28cd408333884f21b2808295f8f91020c6ca83389228c88cc202086ce1aca33636ca301060ce663388e6e8cba3060609e9a29b869e47da3220be8d6a04e8cfe3479e9289884864f786ee6c790ae4539fd226093fa57880ea53f42fb39b818229b91f68c88a52004869e7a6a3063998ce28cba33235c83e61198d5a13d84c61ef9e9289880aa7f4898213482fa10e44d36739a7e1d996710becfce3f199b255580ea59341838c181823688e663388e6e8cb87129f684d235a89f2347a2620be9e921218d576088d565f642fb33883e62c382fa9784d5760897e23f797dd134cce20f98d56248910a3eca69e3b98fca8cd86d61348ecd3f2cf123d79a0660b874664b49f33998ce20f98e1a3e58e6e8cc8d6a9548a7e3468d1e6ea9446898a2a227c9e9212198b5060ce66338a32e0f98d5a060a66e1ef8c336ca94b25098fd6529418313d9e92131a26202a84668cc8d721c4817b3e58439001c17a0018181299c3ca2994ab33008c5a97c8f8a2ac98390b2d4ae39b82ca29080122978a623998a4e36d84f630c4db73388da236d8f93a0c871136dcc022eea57e26f80960a888b530ccce230083e61318d5a1ef8c321c48c227648fb22c88b062c6a41e25789be2f1809e4daa41903dc06203d4d9f20da405345caf62be8b6f34ca49d0b2c2ca399490b1b2a57d0b2ca4e0b284f639b808e24c9a6e61f8b0e33894ae0f982fb24c8d6a9548d1a242823229ea65a0d79be20be82a21c48b6e44f87a9242c13a1a7828a29fa5f26ea87110e7d9ce6748fca67142cb39b82ca29e8a760e78a4e3388d6a24286ca97ca57e1ea8711242c2ca39b8a762938ce20e78d6a34791f62838a7a29581e234d890a3459ba21b5886a12a8c5a5f382a21e29bf50e7cd660b281e229384c613c91f60e78d173459ead0e7ce6e28382ca29e8a5661e8a4e47d8ce252b83e636d8d5a1ef826a21a8d361c49d923ec8afa9078ee60a9a6363678f1267b99ca677839e66c4d9f36792ad36dce6e28382ca29e8a5629391f613c8d362424d177fc94a28da9c0e89b80629e1a722060490b078835e97ca57e0f083b21c48fb29a78afa5ad890a4a5886a6ef490b4f187123458db624299fa6e29a7136dd9fe6e29a75242cfe267199ea24299d9345cc4693e8a8247291d25e291e6345886a3f99c0e69f4d1759399ca67798ee0ab88c276a4c33386855f1ef87110b2c55e2938ce252b83e639b8c321b292420b288ea2488a6e36d8d1697c9ac25ee986e3fa95ad345db5e17c8d1536dddf67b39ed26df9ec24fe8d722608cc236d4d1700481fe7e3847e17e8e1a804885a58142cb33886ca34d91f635aa55229f8d1a30689f61b38c5a57992be34595565509546552955a3a782c9345dad63068d6a346a5522169bd643d8f9230d871f1df871e34555e75799df67b39ec260793b2260863a67355e707f9b5a8059f467caa02a3e49a0d490cce20f98a522928d6a9548c8a3469baa6bf871130ccce20f99bb6004816230c88ea2488a6e35592426d785f26e881fe7e39ff211f886a17e8e1a58152436ef886a6b095e6567a5326ba9aee4905bbf7fca3660fda359579d4fa55184aa7034c3333891f635a8a7e3479ba230c95e612a96cf21a94f9579e26e703847e53f4c3347d81fe7e39ff28059f4611f886a30d8c325f297ce44496ce221869e5795bb733883e62948a4a35aa5523228d1a6ea9bb336887116eace1a17e94456e8ddf67b39e667ab9ec211e886a26097cd6e7ddf67b389827b05b9777d82060175b8b21a9c0d6d7db5e77d81ea783455f1578a4d52bc5ba52b455f13c8ce23598d5a1575b7fa079df56d7c1f207f9f154bcc1fe808455f1578da331686a71b5a5f1157c416) (ReplayFast.packedGroup 6 0x52145b38c9977289f449b126a26299ca32905ec17a16c8cb903dc0f6200a26132ec17a4d34b8f4d78fea4d9438f28c97cd05eccba178817a355976e1bf430f4c68b8d05ec66a00a8e5a39585e2474841260a80ba0c3914a41d83123fc8fee95f83d20248fba0e3836e300817a25ea27a8e6847688851d70db833e0f44fef0c48c060f4838e0db4fb7475a08132ec65e0628cba821a07a1599f1532ec66a00a8e5a395932a3fb928a3eda28a8efa2328ec80b232e98a678a8a3628b96e237897fd3edcfb689fa2268b7a3aa02c8d7a32e9e2a3f584393edc9d2488980e3ed90ee5ff8a2e5fb52232748fda3fa8a363179222405a4ca3539b868a0528b4a295063f98fda5438e365444fef5f694fa3fba27e889a2de8ea80b232e9e2a3f4a3b235e84393fbca3228997ce3fb97d14cac66a00a8e5a39591d2104982a56989d24ca87be41d83120f4813a5eba3fe5648fda56155a78a2a3be11da2314cac02a3958e5a60a8412474866a1ef954a43b932a41d554f609a32a8c184b67a44497125a1ee7a484a68ca54ff1b58c59410de92824a3068c8a32a3c69041480c4c624c808e7bb41f307c920145edb5e45e49ab26aa78552cdd923ec54a707aa069494e01e7c5a65e5e041f307ca01a079a0a107cc20207d9f15053c1f205340bf02f9251521cd563c186fd4ced33a120847e7b251e7479847e11e9ead479de92121a30503dc802479a1ed02ac0aa03d53a34e88f89512df8e7fc848677d514b4529f8d484cb9a48453a32e698392e7cb9e61d52f7896a2c21219e814addf8e799820289f528f67499c63f499c949ad5565578fd25544b732dc926a2c6a51132bde827b3857677d4ab37b7a625157dc5e74b86f6743408302092f689b408302084729f8a205020de4a11b9ead00ac02a020855e17185bd020cab200ac55e3688082197866691c89b639380292acc5be020855e199866a17485ca32b8e622978ab235591d269a841132bcc0239789ba2ee8f8a3ee87112c9cdb232b8a362888b266a48fe26764caf49b99a628999ad104ccae104a36211ba22949bd28e3fa8fe269052037b19df607b9e0d47ee3be1c5a0a53f2d26e7b4419f3fa9a59020c0820678fca13447bf1ef914a07b91d7829847681e514b7da84768075077840a11e11da1893f2cc5a3018f8a3cc900a357c5d216f44133578cad067c19e368808219984113e4e56a5214413067808219784111a4c69288a9e4a12da2051a4c69212784a27b246938d884a67ab44133018f8a3cda66e9808c5a567818a276a5f216f91d61a4854a171803619a85ca4529c6e47e8fa210491d21bf441339786fe4ae9b9e104847288b4d5f122847688146ff5809605047cb9a047419f067802b1c48082197818a19a8d5e00a85da17597ae1bf8fb9357c66a19785ce17297ae0b88fba0578b9a95f8b239c383691bfe57e0a28db500ae50a3678082197866691c818a19a8d569f68d5e5eb8db600a8e5e3388b0e0a2a57e3ec8f922bea80900ae4722c8808200a9be633d828a0d783121bf848a8ee8fca8f04b23896a2867e3920289e46ff8b09ff28d992028d6402b91c802a10a828a33da57e1bf8fb21ac987100ac02a025a57e3ec8afa2c88ee60ca86ae1b386fd357c3e61788fba95f80960a282826178db51bfcd5e41d86fe123a3ba8f0a0e66afa34d1bfe2868a3a0c26afa269067c08206786fd09fc0ba022827d474d1d24ad536b82a9f16166a07947ee21e8e38dff166a0111bfc5be17385ca171865e199866a06296d24528d06355847688ba23281e9f6a8878d7202c8fa237f922293284421bb86fe880936a05e816e47e536b0b88fba01187b14d1c16e553514b452a2854bacd9e175944a11851d347484761239e4949bde821c59e0d474e22a7b284728a04d5f8e69ec2123a27932be28286d84a289b439f2368a7d0b8e50a9aa8fb9067c66a39785be0fb85ce17285c6197818a0b8a3c68eba02282aa38e8a181ee05189d202c8fa20678c5d0b8d4be32b839e05e86aa98f8db235782e1452df8e166a1b516fc5be4e84dbf8eb8caf889859a80647bf7e381ee820439f104897e9a8a0267da9df67c59f8e35c839d104e70a25f8976805439f27492e90b8c2e20c58a362889a55020c39e15780822fa8f8a3cc8c5a4028a4d0e7c55e1a787be39d8a6229b8a7a104a32a8cb808229391f68c88dbe452a3361b3a3063c68cae0e7981a60088865fc4caf8cb8cae52b514b3c38f5e452926e69f4caf1198cae17d8602898a0927f480b24da9e2a7a48f1a13ba305452cf0e3d79a4936fd1f670647bf0208e2a15780821048e46448a3267a68bee1a7a4ae3268dbe1ef813a4d19e9218091d136fe32e1198a4e13c84c613d910e8989e928c880aa07d8dbe824914a184a4d25dd8431326cc9a48bd22e3f88fd656d536b05181e66995243260817d483e0924dea261479c4727a4517b62e9fd1157d17a0208e2238a855e9518711157cc3215751d307da0912c9da9a6778fe66a34317))) (q (q (ReplayFast.packedGroup 6 0xfb8ff20609b61105c27e00a800a1888cee1054623173987e0fb85ca98f4417199802a002827e0fb8e5638d8a4a35543939a18caa33995fa1ef920e15f89210d4dfd207ea01909fc02a002827e10586220d48e7229a8d8e16a8cee37d872600a800a09f8416188835239c8a6a36385aa33b8df60e490031448ea31b386ca952439336385aa33b900237d43531c48416002802a3788392119827e1888e7216a818a0fb89c630c8ea2023a6ca13b835241d816e449d28e4ae8fd63f69a7141ddf8e494a0153a8c9c616a917a055899617e8f3a0d296690e4c62209f8416002802a16a8cee10a808e0e486fd188c66a00a8e5a00285ce105889207c89c5105c02a10586210f5c03695e439b0e6a26287ba33282483d68c84d97529a14533fe32215fa2211efdf8e4fa9f15188c6221c4439f34c891e0e746231ef827e41d8e7200a800a1438de636386221c9c23227b4623379818a3638f4e344872627b90da14289ea18883d11c9cde630c8dd6363854a009803683785fa460818a143a6863448f4e1268f520fb8c0627ba4863a9850a2a78f7694c88ea24795fa33f8d323c38cb2365872647b91c63a88e7e97750a743689eb27a816141dc27e1ef8fb712686fd1efc02a09f87be0024a4b00285ce4ca8fb51efc6661738e5a3798d8e1bf91d260a87be29289c509fc27e00a8417378871109fd076002802a09fa7ce16a8cd63638df639494be4298246055899610585aa10a80969cb50a700a800a09f90769f38e5231789c749a89c63f58fea56a50773958029400c42a00980969cb89953c1cf761ec86dd361c20607aa0a1292c22e27bc9da70e815e1524623188918109fc02a335800a27b802a1c48de60628e5630c8a4a00286fe429827e344871511adfd27e3846a7da47173798de23358c0635b821e0f0871605890023798d8e0fb854a3a980360098f326c081351c5d0ee4288d6909fc6fe429802a1c48de60628c320028d123018d6e09f830695fa72e3a9427f0fba6760f48716265827e188c8261884d6f301921670e8f763a94d1370c9cda15f9b59317cc5e35ba3263449ec535bc2020819e91317dfd23449df5292c02a335800a39580f61bf89ef35683ee1c4802a30c8d8e50149c756c8fda56843934ce83928984717301865b475835d0e4d33a0e4461b8099faa1c59f150e4db0a799417b7caa0162a8a029054ccee0f980533709405002c39200a817a33b83e60548f961868466479800a61e8ff22718e72089822a29a8052372820f907811e3ec405308380520628df61568d6e19649c71198f9633b83e613d914a0148d6e372818a083855a196e25a8ba98b27a0420f8099f8e7ea98b677d4053488a261002d1e618681523e5839200a817a014a7da36c89c639c800a33b83e637a8dca9078b6e3ec89ee44288d229f400b0e4802a05e81523e5861a479805236c89c639c8a0e9f681861198c2233b83e629280da02380ba906800a2978c02702929a45a400b0628db237d8d6e3628d86496a43a522800a18d919605ba64267e820e67b400b898a3328ca8d0a1968009292c0520e4802a05e815218691e69f68cee0f98f9636c89c6386851241d8189271c46613d8e5244992224ad405300a817a0e4815218691e63e58cee0f98de23708de66d88f2e3c1a69e6a98ee6786a64a014801252f8a4a394882a1ab8012271818a301a45609686ce1b5916a0b6928a487855a8baa2da8328c5e8af521f8cca322833a302317cc5e01e8276416921d4a2dfd28079ff2997886a50b51e70e4861d186c02a05e81524798cee0e4a7da0f9861e4a2861a372a41e3ec83e695f80960a0a615186c17a0e4815200a91e6187928a3558cee062842a023861a367877e0f09d694a2c3e600a8cee479a7da3868d5636c928a372a41e3ec8bc22e6a57e0da828a0e5528b33b818a10a8632023a2627a49fd24ce8202394a325479cdc2379a6663c141530e4817a18781524798f9300a871230c8dc2378841706b83e600384167728f9254851e700a8712379818a33b842a1bf8096023861a1c1c6ce952461b47992f6512855a898415305e87120e4861e0548c320f9861a1c184f602380ba301a41a92189da50683951c1c392186802a05e87121878152379818a1c18e5214490771de8396644470700a87123708c3233b83e641d8e71054c02a1c48de63708c3233b83e610a86fe0088096023a57e91581521b38e521c1439319a83913ebc9fa3eb88da9274393199817a0e4802a3968e5616b8cee10a809600894be0f99bde98f8712370815330194060db8bbe9ae81510e4c02a05e8e5a22481f216b8cee10a809639694be0f98db21898dc238d8c06501835e95fa72e0db8f860e486ce1b088420f482c2922510766b8a126764f9330181be9858f924414b6f9078b6d488e2a28cc98b67a4514b90794b105ec17a4d65077356940505ec66605e4ff37868f053fbe22a80785668b84cbb887a2d6159a0112e3e0f67d148032008b8e4d548031bfa41e) (ReplayFast.packedGroup 6 0xadc00a03d85f2142800a03d85f20d581be00486060fa802a0ad8e1a33ba48d0adc00a03d85f20d5860e0ad8f9214542b700282b603d435713093590adc44617c94c24d6427f31b849507cdd324a141130d287c103dc0f600285de0fa81f2133987e03092ea1c4800a03d85de0fa81f2133987e03092ea00a889217185d60448356396865e378818a449816e8068cba6308a1a28c8a2e3e8827e43b9a9509fda3e6918fd666b41f300280f604483ea00a8e5a07c835503dc02a00283ea044835603d917a030827e9f687121348c22961915a1188c6e34a8e1a3ec85ee2ee8bc24d681660be808e0169eee0ad8b6a0fe427f00a800a0fa81120d580f63788de609f818a1bf912618c816e7f44357271827e36c40f700284460d584d21c4a50a11a84d6130a7da0fa802a4d68d8e17ba61a31d80f511ac11245e8db10d5c00a11383ea00a8dd6370827e0bfcc32501427f38a987e3fc420f09fa68a240820d09fc2fe7a4411319a8111050c392671411309f987e050800a0fa802a0448ff2961835611a8e1a17b935a10a8022023846296084973208df511acc6e33b84624d680362484357044802a00283ea09f987e3778dca386a41e17b8fb24d6890a09f800a00a8dde61f83ea0448dca9078fb24428d1e39c8e1a17b854e05081e2200954e08c94ba0d5a145044c71209f811211a8e72062814200a84de4d68d123d386fe1598495137cea209f814204484de39c8712154935a0628f4e344802a1bf954e159c23235b455300a8cee10a808e55386fd137c11211ac18a09f987e050802a39482462c3935a3448f4e1c58711044c11200a435719290d648d835612b9aad050c662050439b11a9df5060e336575a235050c39a062827e00281821368e722958a7629a84be51f81e20fa802a9728d8e058814233aa73237d8eb2113a52d050c02a00284be062a5ca36384da9a184d6119841e154807a1378df633995fa3c385b247b902a4538712248814215988967a4857e792456701e856649b888605d45679fb9195137c00a06284be3d38d12972802a37584dd154dfd27c59df6334a025137c3ea30190da3a9844e94c441f33fa0150e6c00a00a8dca3778de609f947e0fa87129079b3a3ec43934418a2a28599a50bfde821549e49083e2220bfa321060c20e062827e002802a06084c2137a5ca39c8d8e29a82320e48df631d8ce61c48446942a4950e4c02a062a5ca36389ed060c02a09f820e062947e11981e2091a5823948a7614591f633b90420e68d8e37d818200a8d8e47d800a11385ee525841e0e4a3a28e6a35a8e28f1a3e89a090e6d0420e685661868f1a21a864e16c43936848392194d9ba3f499b116cccb63538d422408d027b44567159a015083c27e51f800a0fa802a3778dca16c84de39c8232083811116cc02a09f800a37a854e11981e20918e5229d851647d85aa41085b221a861b8da9ff203ea2c116cc466078935a09184c629d91f6410865243790d6405901e48d861a3f283561598cb6240807e9d4a0ad159e3a203ea2d90d5d1fa8b8427f134800a17d827e00a800a349947e3608355142c4be4d640f7339a495002c00a38a80f5126ca1a28c99d911ade821599e490c5c3163618725105c0c624d439f156a0190e6e2e2156a01d054cc029ea40f703d800a38b80123888152134439344988864ea9a110d5ccee0f9940503dc02a0028e4203d86024d64113379871103dc71203d802a0028e3e0448e22054c15200a40f700a800a38f811203d87110d4c33e4e542ff154a2d9044c87a21f89fd03dc02a3788dd60028e3a39080f638f8d8238b8e220bf83ee05894922a48dd60fba532379818a378850e0d4811203f8f4e30183ee3a983562294353449818a271816e0c5c3527c542ff002827f00a8e424d640f700a800a38e8e423ed400b002802a03d85aa33b841609f8d8e0fb81822c9892237d987e00d8026011a41e10a8fb20678b9a3cf8d9e39c8d1695587b229a8a5e1e7846636c917a13b812e41d94125068d9503dc27e002802a03d81562c98dde24840f703d846600a800a09f81821058d8e0fb987e0678e7214382fe29a8a7608c8112078a4320c5854e0e643170628df60c5a6850bfc41600a800a0fb8d8e09f987e067850e39c82fe3778dea9078fb20e791090bfc3ee363987e0678466060818a248815e9a182fe0c5cce60e48f0e57e42ff067850e39c8df629783d61429c09067ccd645240f700a82fe377827e0028b2661f83ee363a41e3ec84160608dea3cf87be2eea392355849a03d846a3949b029a885b29f1897a0c591964778a1e0674b27060a7da292c3ee17ea63d1efc02a0bf8dde002827e060841636383ee61fa41e3ec8bba3cf987e355849a3949b0216c8a022c942ff00a800a09f81821058d8e0fb892205587be355804e4568c2212680f63358e52907824a3ec8f3e4429b0234682fe44f492394289951efc18a00a800a09f81821058d5636c849a18c846a394872782481ee8c94183)) (q (ReplayFast.packedGroup 6 0x496c0124b752530049565492c01250148330048831490c0126184e1b0048e1931ac01231a5233004a52d48ac0129835223004a729487c0128a4427b00482791bcc0121bc52170049599483c0126c052070049fe947ec01277251f3004a61147bc01299351e7004a739364c01236451e30049d910b5c0120b551df0049e19475c01294c51d3004a41d442c012442514f004a485452c0129064dd30048dd1329c012329405b0048059127c0ce144447316584727af846e79c4473127847289d513f1229f59412c4a211d9f8936fcdbe12896b136fe1b6122a205328cdbe32885961679f75021e35e8daa35a8819eae021a26d3edc5961679f653a8e1e61649fc1379c5ca2e34ca389185928114c93412984131ee2b27ee85868b84c3399887ca062487f39685bd170c3ee0f9a6924d345bb0aa9d523a8908621aa5350b3dd7606242872e6a605043c0120fba575015c5928774043004923e0d782869064033925888e9f98429004c0129f68f0200c8013010801100cc0329f6404f0cf83b648f40330048032010ca52452403330c9b760b38032015804e010810e3248fb63798da2170410f0438de619785b9043c01238b94be283887e73c976a00282ce6c880323288c7a062914e10a866652b8daa474828a9528e9a043976e1ef87ee44f87ca4fc8fea4fb410f2719b2a449816e526810e51651d30f49911453c04e33f8e5a45351c72198009453c18a16f8fb65fa514b38b94bd44fd4264cb93c250797c64f5512f65099362219939441c1be08f50e39139d512c7cb1e1cd4d6f534a2424819e4d050cd6e05050df91d933541dd0767c1859e81f507716585927c7504b41285961649f55412df32167a10d410c5567c88aa27ec501f161856e8318aa28aa501715ba2a53f2df3e7d1857a7cc4b8f83da6522e34fb717485ce61f40f703d95113e4cb969db41bf06f984d3bfc5fa52b4eb333092412fdcbf69734eaf98e85c13a8e4527544457a018455279c2da11980e6959445711589e538cc3427384e2301996e5382ca5a692491330599f633347bb2f589110dfc2aa71f87ba0df4deb0a8835d365d07a0aaa295361cf6a7bf4273063827114edada543432b14e8329108c422170453b00e9399108c42214e8ca5360e7fe90592a9045c48e7e541072d791e2045810535bd2325024aeb0fca4f11b7c3f231f83e63278ece1b746e71b9a6fa1b8495b63d8fd263b47335938fd259546a31a88731208ca3225644472088445248ca122ba450b2868921133c50a1334d433508d2d22bd25e22b46971f28695229ca1222945171d6851518cc75e18c42fb13082f9353c6b60d743674388365350db2238c4d2b1239561232c5762324d274f295f5343c4824de4d0307680126174cff97289965fa4a2b28a9541334d9e63f499dd0cbc94e0cb4c8b3f899992f3d71a0199a092dcca2666f46971fd862e1d786952d2e0d28d18aa28d247bf1efa4de0044a4318da82d256cbce05b8e0920de5226268e2a1998efd111c836111461738a86162568a423eb8dda2dc48cf0ab8eda34344473bc8446233912d185ce264e986152c9d93e2c5cf7e639472766d955a1c996512bac8862cc88c24c848a72218bd62294aab55e8fe255f4a1f3f8966d285cfe25cc498725488c228491ae45c898527fc75e03c8909248c18e776904605b9431242cb4e3aba77d229c8c2492426f254939d086c26e41280ea086489730582b23b6a44a3df42732308b4a30582b23b68272046487b3f895c9200c7fa5a68fe25a747fb3f5988d1efc83638647b396196e51e7d43a5cf475306387161d445535b585511d4d046085472768199e206e97151c5caaa3e89dd91a1dc422bd8a3d0b2dd366d482c9198c0c204d464f7879f55192c33a64d46330b6922a1d498ed186e14a7d281fe78b45b35aaa6ee5ea45ab789972a7d045531549b6e63d456755784cf13394e1154cb166e496d9145ceda95c450b20187f9137caea53344cf204952d125e33e7f582027a5446b07e820677744630809f0d0f7d22a4f743576938a2e6a042ff6939a9e28895b10b9d55666c8a2e67242b70ad80e603b965d0add56a03c94cd060e45a57a40f757c97f9014c0527ed81f67c240530798202822402b16aa471002c00a03d85da00280f618380521168d9e1c48c3200283ea0608029014c02a03d800a17c935a33b860601483ea9dd8c8a386871203d800a17c935a014802a33b80ce763a77632283ea1818e1a3a8805200a8de6154420f2f391f1060c68694b405303d800a17c8356002844e03d860618385f20fa802a01484da12f82b61c4a7da3ef8e1a2be8b1a33a8ce63778942062a68a083818249b8f0e66c42b700283ea00a9b623758dc20bf405303d800a18386060ad844e17c83ea00a82e61458cd639494be38680521c442e7119800a0fa802a33b84c60b987129f68e190b9c02a33b800a0fa9b623788de63708c3227191260628ca6525816e39e95f67eaa01e805a02699783de35e82e5) (ReplayFast.packedGroup 6 0x57f44972f889f683691f65fa8ead0f7d00a16d43b72948e2e1a2439b3f8958d020c0825208a668688c99020c08296842ff3f199b1046c3de503811a4f740830ed8081046c63259340877fca35e0809ead020c686520811a298a8420208fe23f18a5a5c699e659581ba66e4083298a842020866604681e2520912229680860e6849668282fe18d87d68c944970788fce677964e66c818e28880ea1c5875200090460f5a6daa0d8586828439b6249711046c11a8689a9a5209aa23f599e1046c11a298a842520a1a2125839a8688fd638244970788a5a1c9411b046a1a25d694825d88fd65c5411b4e4a1a22989482046969e23a81e21fe8725046c18e2308a2223a8c0e07882aa06e8b4e2e180ea49889e60469ac6000982e45983d69b68666243a0a26eea09632d90062178ede3b891161db439b2969a51035c0d601640876149856195910e2774083298977a2d88b56020910e6158a622f9947e020d77a2d58b622f98a62231839a0d280821df945a207973a07c408329888c60e6856a14f83ee5de8af62d88a6604e8afe02080860a6828250e80d617d85c671ca5b5021cb56298a1a21ba937e39d85d239840838688a625de8a662bd8a3e52188c60e6856a14f8b6204e8b5607785f217385fa00880861c9911216086ea2d58b624a1973a1b195fa1e28f6202040875de8afe2be8a62231839a2bd8a3e15a853e29981de4b7802217e85ce17c860286894822d8813a2d589725038e7291b8086326884e219849515aca6252188c60e6977a2d88a6604e8b562bf8af62f9a1a250986de972834a0db986607c943a2ee87c217585e2035439b8688a66521977a2d88af628f9462520813a2d58be6298986633f856a2658e566f4839a444948a7cea6ea2418202807548b32680e6200456b26e918215a5487614865e27754835de8b622d58afa2f98a6238a8fb22ee8bc207c547f4c889b626c937a2ef9d31444d112537546351887261f296f654e999658c997e06e995d518c7d61f4993e65296ee54b993606e962550bc13a8d69eae8db9a0e83554271df93b320787b54bbdc7671e8f727174d872ec8bae50992ee75c4b134ec8f6236148276748a2e66e420702e810d07ecb1207e9f02081a06107ec1fa9f2420b082805e50b8826782494b03b975111ac20a000882611a9e09118ca5238b894a1a2420b118820950ec29a0a0805911ce69636f943a11c848e12da1b1516c69a1df543b11ca696791848a78e4583516858250e9e41160c5821629e49516dea2795857a7b3544b5f28a2e5f3543b1659e913f2d43a3f28586667543b3f2a146164a0f9252ce2e2948bee50e9d322ef894950ec1d60fb94322fb914d50cc2820a6810d44cc8da114cd5a1144c6726592fd1a2ca062808af6956452b48d91321a2868e0058c6614a542f11a946201754277719dc22f1541f2be9b0511ad46211a541b652994601996ed502dbd2172a02d501e1867d3859284153f33f99a2d4fbd25e1c453eb24088fa7ad44931249e9d209c1fa07b9ded118c1f6209420b936820a11853a73088711067ce3a06744a750f93a6129a1e94f5c31208c83d14f2c08a6b9a67d4f0cfb21c453ab3bc873d4e9c4b250f4b138539f4e07aa07128acb1228c8a294e7d1d27b843a317385ca0e8539b3f68fea64c53972218bd1094ca7609448bf2cb948e22f44339288431044cf3a0444827518a4da0799fdd034ccc2034434f0d3882696a537b33b842a61450438c7a012156a2d534accb62408d2919be3de1c4418b19b8189153c54e410403315380314dbc54e5204cff1538cfd3abceae062401300481894d9e4e606246e71b9818909fc54e09f444715384451f7c54e1f742e315382e127bc54e27b47e315387e119cc67206242930a481893a9c54e3a9499715389950eec3ba0624c6b31a81894d7c54e6f95357153936d4d3e662062533b153a6a94cbe74a06249cb27281892d0cb420624b0f1538b0d01ac06a062488f153888d4cae42a0625323153a471460c54e4604dd3374818916bc5ae06245a3168818914dc536062442b1538429372cdca062465f197818937dc54e37d454b1538549377cdde062531b45d90e93afe1ae3af9bf143ac94e2ee90e94bdcf2a244442310881894bad59e62b9bc9407c6c21af901d3aac3d285a4c531fd8eaa31452df207a4214adcbea3e3529b8be89027a2528f7cf858a7d551634589fca1559fa1458c58615ba2992fdcbf6161855677a5043265949d2fdddee15b9e79060c2b60604b4b2fd8b4a161858a80fa05a2a89f2d407d48a4079c0205e855a8328aa28b64b4b2d2859e458501f407904245847a31ca89c21af87a12fddc0205e858e83aa39e2a8a3c9004c0122fd44570048455108c0121084df30048df1041c01204142cb00482c9185c01218548370048835067c0120674a4b0048a492dbc0122db4faf0048fad3fcc0123fc4d170048d154a2c01298f47e300487e10b1c0120b1526b0049899150c012150525f004a7b5)))) (q (q (q (ReplayFast.packedGroup 6 0x4c586d62ec8b923e3810a1af86ca32e8b062c29b8e6d69b466d39b6a6e091a63dc80ae17187366cb86f6643897664b9b723c58e5e6de410b4c5810a3af92766d69b821629b3d042cb062bb93161b286d646c8b0224d894238480ae0258a9604284c20438cca49d917e2a3527749d93127365277161859e73d51b34c580963388d6610a51a715c856e6e048cb01e898223293f945fce3e34c51334388982445ddba3dc9d65438db5a3dc9b8d089cbb62eb8a96040822605980593acc14a3ac4d0f38480ad332db8e6da9b4e6cf9b2e6de9b163328f163434e133849b5a1559b3d384c56e1569cd932eca5e2eb8b9226c4a5b296856e384456332ea1d6164856141ad06a34450df95f8c069cb836e2ed8ea531ecc7a15b855a8ca50335a195c2019968932eccba15b8561405d03215685868b644b712d9015407d01e4d6508f40c85567ec4b7b7ee8b7a807507741084b67f54c976d8928a3258df5158ccba7eb85627db48f723d899605597ad41bdc2e70a8bc541adb3e15e9b25228ca3e2dd85922288f123c6a251412c57a7dc439f8b7839e8c94ea36308ea215b85627e0500f1f4952d12dc5861559fad0e2c4b60e2500b37d8bfa9304693015869240284a21588e11402d00a15b8a5a12d9de5402ce1212d9e3d1dad6ae56f876a5cb4a5b2969ff1401df82165a0253fee23a80d85928e34fef2ca96d212884b677986921679e553f3e36615d9ff1241c9064faa375098c2621ab4fbf33b8fb73b884293ebc28a1ba4fa78429f52164a1893e7cdbe3e7859215b8e12122a1a93e7ca5a412913d0c7c8923af831d3cddd4a1229c753c2e17a859859e7d04ee3025835d3b7d33a2f140d72c28b022a580d53afccee02584293abceae7ee859e8bf4eaf15c856e8134e8b8b2a36215ba001303cfbe3ee8afa4d84b2b2ca991d015cfee015856e3034e138739fa6164a2c1382df7e11b9f9934ae0568f185928954c0f1589f792ddcb768148f128004b773c38ff92b2cb762b24be77b28f0e7b5424f0938f0a1f04b874dba38121fc87e4d64b833638cee37d4af32fa8af22e24b7b1559fe1014c56e0144a3b801a00a7c49ffa77c8a3a7ff4b775b48f1a2cacfb680185928854acb5b4a65e3c698d9298ca627e985728014a6329885723c6a04d298cf1a7ee4a5b7e985627d94a3f967a3623c3a36d015c0567ee49e741d9369277c59281d81e67904987468a72e1b1a5a9231cc82231490f5248e6517dcf8617d8c59231cc8e1d448a71d7908d207c86200248071dd90dd09cca2209c47fb01b8d29094c67a09440430f180410fcc3f23a28ca51f0cc0e26142e338a82e11dbcfae4a246df2ba935518ce73257d8a4d0bccfa26d242df4699306469917e466978a2218bd690481e6431421b33b8ce2398401330480822fb9e9a92b8fd608688060bc82aa1db801255a957a2d382de562863242da53a54d8b7a2e0a6023c08daa4af88a62218f9e26146333f5821a20182f21db80120b79e9a2fba4ae55a808255e958a2308b4e0aa8c124229092919986a3e791b22a08f024af43b76289d510b7de9a4b2808255e8bee92b956a294a72630e92be2bd8e12951925a4928f863878e9a1a292aa06190e246640131db821a0bc82aa2018fd62fba4ae0ed945e0048a529c9863230e9a367548af62be8b2a2a09086384907261697f2951924a1698e1e35698fe1d298a9004cfd62fba4ae0ed945e0209a1a1db821a0bc82aa2018c1268a818e2869dda82d850a2549d520b7906a2b28ade2d08b3e1b790926168f220ce92765fc8fa673e865637e9a363998ebe35680110edc21a0bc88063f580822d380ea0ed87c2696818e28885b91f0c0823f583b651d82f22d3876e08682aa2018bee2948c3a2bd8e1218c9d5242190727bd985a1d29802951990a49285a738791310edc2f203a8b4e1db821a2018fd62fba4ae0208a2e16985ba06183b60aaa5463c088aa6a288861f0906a41ba44e35490b64aa96a265e47c32d39ef6616886221a9812199a3211dbc21a0bc88063f58fce2fba4ae7a6808256b9a4a69f8b4e03a8a2e16985ba18c9a9917dcf3248c42f31a78f96200821a2018fd62fba4ae1a79e9a02094ce597966e28b82f218d850a59e8a52118a72630ea4ba5a28af6221a3428e5a2f68f48572178a3d63908a050bccfd67a6869e5338bee92b965e020966e4c3821a2d080b62cf8bba3cd962e316816a59e8a529ae9221086cfd6013869e57182f23c0821a3f5804e5d142f33f58fce0139759086cfd63f3804e5d6876e3f58bee7a6804e0bc94e618d85f628b888605b92ea403821917dc0825cb42f33f59e9a01394e62cf8c5a3a68bee92b80822a6a4ba1db8b4e3f59e9a013869e03a972e28b88864aa91a646aa42632f890e2b882f2218886a7b085f68c8476f3f58bee92b804e5c7475348c91d63e246df02d8fd665e996e16999591a1cbee30e8aee0208c1a3ce834a46890da0588b7518cc1860ed45f71958139160cc6a197842115acb9a) (ReplayFast.packedGroup 6 0x66143f72ec8bb616887c602b8b062c2931e1cd8bae2e48a8a01a910e26f8f8e0fd83fe759927674e43ff2c18b0a1cd807a26080d2157990d0fdcbb22ed85a21f18a8a01a910e4c780ae2e48f8e23291320fd91160188b922ed85a202b890223f80d23618e5e75b42cb04293162c18b0a4c787362eb8b922a2806a44389be2ed8bb20b283fe12086d61bd8f8e121859e7599aea26098fa64389021b78d85121ca8a01a910e6da90e26438886640410b4c58b062c2931e1cd8bae2e48a8a01a910e26f8bb213986d63e384862c3848216285061678f7204244874c784e612186d62a2806a4438bb62ec85a202b87c6232888a22185260349b46438878e65c45272c18b0a1cd806a74b9d0e71786f65e598e21d7828a58440d3052a47e409903a48d90124a480d21e38f7274a44871b580da09a8b062c287362a2806a4439b6a7599d1676e9c6a74e8f363dc86f634d8222640897e2fc44836d3859e74b43ff743859e6d142cb717859e6cb406b0b28069053c48644d406b01a83fe4c88a8a05395f50ffc06a0278a8a33e83e62c08aee0ff848234984ea139823a2a48b022c1851e02b85ce17480d634c8546329451f4699d7a15d9b59141db8e1679dd5120cb0601a83fe2a295f633e83e62eb8a922c08b92359851224989ba494949234c43ff2a2806a57d84c62c08aee130852d0b2c06a2a295f62ed86ca9ab42271af931505fd8f21d69651053cbae2e49365042db8e6d19b7a3849b2d01ac8ea32e93161b286d6042823a332814e01a822605f9ce6a0a82222609b3d088d9ce601875e0a2967105fc8ea32e93161b286d61af810a08e8cca053806a0898daa41f83e62ed8a922e4822205f84ae12a847a36192ee3478ca60fd82ca4ab91b90fdc84a6c442cb1e6860a51a417f088814e01a810a08e93161b58cba05f91325f3417f08888ea32e93161b286d6042823a332814e01a822636a885e2149d667578cc25e69132438817e05185fa6eb422323a8cba4c586ca1b5810a08e8cca053806a08988ea0b2885e7599b5a26082210b2cdaa67397e212b84aa0b29b6a76c9af624c91e90b2c9762609b726de89326b2422774b9cce74e9d563dc9b4e26099ce088d80618e83f5053c10a4c586be1b586ca2ec8b923d48f8e4bf80ae0539d2e7419b4e1e3814a1f9911e48d851d053d3161af810a08e86ca0538b062c28736138414f2ec931604286d62e48f8e4bf83e62a48dd20258b022bb8d1e120406b4c586be1b28b062c2806a51a873605385ee02b414f2c18b0a4c586ca1af806a1cd86ee332810a08e86d602583e614682220539d2e7559d4a7418e7e1e385261a3913a92d9d4e4338505088dcfe7369cc21e3852a9c6414f4c586be1468b062c286ca01a8736042823a1b5809623a83e62c08aee0539d7a088894224d82261c682f9088c51a2c18b0a1cd946a2ed8bae2a5913a18181660b283fd053c6ee02583e62a2885e0889d2a748814e74684ae1e2414f1468b062c2873651a8bb62eb8a9644e9d261818d7a05982ca0534223217878e14aa4f501ac06a08880ad01accca042907e08e93161af86ca02592fe75e9cf67529d22217806a3529c7501aca922a58069149cb022bb894224d82260309c6e6ff42230f9931602586ca1b586be042823a33282222ec851a5e68b022c18aee14989369339a79149c3e62a48d1e31a414f6b79ba612a814d0ffdd666d69aea7609bae01e814a12a83fe40d9301120c94224d82260a282f9088c22212084e30a28119120cbb22ed851a1f18a8a74b9cce7559d427419c561e384825ed97c23a797bd088c51a5e6913a088851a2ed8b92187828a1388369088ceb20889cda6d69c5e6ba85267604eb36d39cce7159ae27538527052847e14942233ac82226d14eb32ec8bb614687c61e38f162179c4a3ac4f175ea98c671286f612a9ad1088dcc26b79c5274981fe21782213acd78e631875e0a29609332c10a41f823a4c586be1b586ca32e88ea0f98bb62ec8b062c28b9216885ae02b87c63e38cca3ac87362329d7a7529d226e09c761e386f6632978e47a848624c9b0d3accd1e17791b9232c8ca7598eb26d648cb2c18b0a1cd8f1645f8f7249d88ca6d191b26cb52777459c6a46cc78e1bd98d545fddba2329b8d3c5db4e2329d39332d3161b58bb22e4810a16b8f8e2ed86be16887c602b823a1b28cba23a917e3c58cc945fcb022bb89424c5810a2ed85a202583e62eb8a96030805a17681653c5c58a3cd88ca6e39b466d39b7a438878e3c599953cdcb062c2873676e9d3a7459c6a76c8f72384c6f63c5992d162dd667629d2e75c9b5a71789823c5848a600410b4c586be1b586ca2c08aee04286de25088920428aee2c093161b286d61af86de25084e632e858a384859e15d9d667629d2e75c80ae2608f1617198021229c5d384d3161b286d61af810a1b79d7a33291a617180ad1b7cce21b74ccb4c586ca75286be7489c761bd8b062c287361b58b022bb89424c29dc21398f365e7458b)) (q (ReplayFast.packedGroup 6 0x4680420bda57e0ca8e4a138e5524f044370468e5e724832b002811a6e6881e3ab92960ca859e15b92990caca62672955668199fa67b8dae4e542970a586663ed865d0a5c40e324865d097cffa097859e1659f6d097cdfe887403300c840e1978666046825e4c886d6182425f020818619a86661c485be0978e2a1728fb9097cb9a3a18ece0a58b5e10d938a9b4868e1ab825e0ca40330208186197866622384e23a480321a3cf461c444e3103865e19984e222385be4c886be182cc0247f44e302081861c485ca1748aea19786663f08ee63bb854200c440f199811a06184e23398cea33b840e3eb44e31388d8e3908622061865e168c10a37d454f51294f9138c6660468e5a197828a1388c0298a836e51f8e31138c666046869e3968e42395818619a865e4db84e24c88cee6e68b8600ca77a1c444e30159bd23c6881e4658db228c99f9061c65e19981860f983ee46d84e21934403980854d061c1861828402197866616885ca0d28985168c64e3afa72d100c60a38d85a2061840118ec64e172a3567fd85928824403396865e1998c0618e8ebe19385ca460854e10080460578f062bc8bc641b800a164a409193ca5a65a463b301836e2ea83520cf90de5b5a2c5182cc5a06186a62ca865d168c18619786661828de22ff85a2193460b18281861a3804e9498c2619a865e19986de3958e5a3758dc21bb935e04ea67618ea40e152896e17285ce5e18b0a43646ef1bb893e4c8863a17285ce9d98afe94f46ef0008a2a44946df197866a3018b2a53f86591aac142000468f1828186479866a199868e15488421aa977e3aa46ab04e91127ac468f19aa6023908e5a70e83d21a184621a285e2044460b061866a197860a30182f647b868e1aa8c0694a46ab1548842271912605b9ff51a3cc0647b82f6061865e3788d7e15488428d5a3721679ff5193cb2a4c889b518eca5a00245af0098429168ce5a14a8b2a3e28c5a33d842a3ce80264ce4187199811a16881865f7860a19997da19991e69e84187199865e19a85a204694f218a85ae1d5955667b91e630182f66829712205860a67e8bca2cba542334a5463508e2e23199ca492816e28c882225588da06191ce4c68a0916bc666168811a63b91e663d85ae182cb660f1a51d16bcfd263a45a319991e616887461d89932004881d168c5a21d398320048f81168d79e3f597a5162d13e7de400304e911200045779f58a36499438f0e397d915ce12a193455f088955d11cc1ee81742f791885e20bd42e3397866a199a58638a85be17285ce17182e26d88fba1aa89e65eb815e1578a6e303a7d23738aca11c96ba604818e542455f2e68d560daa57e0f4830a0c1847114bcbce680452b14a852e15d859e8b0452f7e985723f3452b8b3a00615ba365149c69e518451f1b5a57d146c4420aa82ae536450741a8d12161859270844e78c688668da44df65795da54e40fb1f38f261fd833a11090b6420911a1e9908a919908641c8fe20aa8be29d5808292b958a55e956a2f78952229986a244950a6d5866603e9cd5121d4ea120cfe2539444353184de08894d649f91e5088cf9608889c50ffcbde4e343632cc8a822f7a4921f0919a4cf422300482221a794c5088cf963268bea304801201380825df929e55594e255195423b58b520aa8f0295192be231924a088826a0ff8a5255283623a6a5490ffcc123b58b5201394e20aa822209a80825518bd62a0977e5508f960fd954a1a18952248952e1598f9a24443f72fa822797da6b9088ca825df954202095464a78bea72c919a46aa49246b8cbe5528a52496a6ba0ba8f8a25388f236a83a5052cec648940d73668e65034c0d24a88fea4b340d34b392a20348fe24b640d34b0927a03486f24b940d33f592a102bc06a2a2910e02b80d22a28bae2e489be05680d62ec8b063938fb24328bb22a28b923e2923a0049ab63f89ab1035d1ea6da9b8225d9b7102bcb062c2931e16b93163af84ba1af873602588920f98bb2088814a02b80d617885ea08942cb48c8711034d3160348e420f980d2224809616b8ebe12e814a03585e22c180d216b8ebe12e8b0a0f98096088814a02b931e1af87362ec82273f082262ed8a962c2924215442272c08b062c28aee1eb9d5d035cbb62eb80d5052c4ba13a8b022c18149088cb0616b86be3af84ba13a8bb62ec8b021f1814b2a38e4234c40d308980d1035c166035410b0208711034c0d27488b922ed9d7a04280ae0db85c671d931e75285a21b585061bd85d21739dd26f08d0a02c844242ba49a9a985ca1e19d9d042dd7a748931e7528a8a01a910e76d8bae2e489be2ed8bb2146878e1f1886244b40d32eb8b922a2806a44389be2ed8bb204285c602b87c614793161b58f8e0b2814a0348d767599d164459129034c4ba1b585c602b931e01e89820349d2e0888f5e76242cb2a2806a44383fd042c10a4c58bae2e48a8a01a910e26f8bb62ec82ca16880ae1f186d63e383f60ffdb6a6d69b46438878e) (ReplayFast.packedGroup 6 0x17282ca19a81f6088c222557976e36c41f707d81ee122de021659de511dd6d22ca8dbe12284a2870859e16243eb0cf83ea17385be197833e0fa85e2173800a15881da17682f60b2866a3958e4239680563a89bd20e38f9e3e8846e96186dd11bc6661df42cb197846e0b2833e0fad7ae96380750b2c65e11d846e3968e4219a80b20b283d200294062e385ca36389ee18fa50a2ac869a01d42cb0fa8476390828a95f84de3ee80760b087761a8873a0b244df19785ca002881e1938776010807620a87850fac65e11d846e390866a31f83ea0fb8052189881e379909a19340b32808b962ef80b23e4446f173800a11b85e21584477197873616f446f2138009105df6a8049f8e806a0263968e5e3e896d211d97e5104c65e104825e3e8900634a44131978e5a8128fa250242e355799d22098a1a29199e5061ce5a0b8865d01dc1860138075103c77e04681e50a5c08e04e812a29b8b62105405f04e871a1aa805e1f287d6137407701080761c440b39c3836d02bc3d232440870f48b8d01dc63a168865e01d85be103864d01dc63a16880ae0208086010803232a866a197866617485ce171846201d8e56339840e22880b2104846e0a5a20e1649ffd11bda9a1f599dd104d5561f595ad0a5c08228692ba00499c902cc5c68d7841202c40772ca8ca209789e601d86fa1669f8e7da846e0a5459b07b859a25f957688c46fb34aa28688b89d211b932501dc8461be859e07b807634a46fb21186fa1658d2a38289d24c946fb7d69f821be97d518ec666197803233b85a202b821a1748761168c0ae19981310c0cd5e3984133a10877d02bc66637b8a6e3978e5a00c8c7631b866a19786663be863a306852a17385c62ca932202b81e6023813204e8b6602f408719786661fb85ca0218302168876314a863b1a78119168c7ee02185a20c0c0321978cee1038639021c666021877d061c0421c440870c080439518033014804200c9afe0614033010865e0f9803239380861d8a77a49a878a1a7800a2b987a750687d25c59a0601999fd1e2c69e00287871f287d62b9998e5bd806666547630c080851d3ce2264b404300c8052021865e0b880420c0c69e1c44043014865e00c82e216f85ca09780860bd85520618c5a1ae8e0500cc0861a7803217283ee386805201096ca1c486d20614043014803217283ee386a5f21c44033014865e19985be4c887de10a8032025852a1b38c5a01087121998e2a398a4fe2be8b1a24ea551010c65e01485be00c852a1ac83e602190aa2d98c3a2e58b9a15a804238a8301010c84201047472eea6ba442471b18f8576403955918fc7ca1f5953a65f8a2666345a31c4a602210431f442830341581434748fb1014c6660c78e5a3908e56021866a19785a20148de253c800a0c0863e6f4830e3fc9d1e6d8a3f200b8afa2c685e26218a0624d81421f293e10c3c9c644986522da87060c38c551c1ca1a28c849a6a38fd66a546532718a3228b8a2a68f8fd6691463f3af87050fec65266b43030028de2390866a197866618886fe27191260fe842a1b386b20099bca0c08c650fec65e05b85c617385ca3968e5619a83fa35b871a28a892a12643fb17183127cc8fa611d9f350c0e5aa1729519014c5a20c780860a28ae67d7a57e0c6800a0148e5a3908e5619a865e1c48db29de86223ec8fba6f48b1a3bb8e8e1788946281874615d9252045c7ca1f593f5014ce563908e5a199831e16880860a28ae67d7800a0c0831a18f866a19783e64c880ae10a843624f802237d83fa3638d8a1c48d5636ca77a325876e17887460178052045a0411d1c57649b87ca28b8a2265945a31a780850c7c0861a78086061840e3968e56197866600285a237d8d8e1938e8a4c887de0c7874e24f89060bd9b9a4a58b861f5876269245a3103818619786663968e42300947e19386221c44087199811a1df81860808e5a390808619a865e19987461e1862236385a11e1c64e3a293221f7893e1d3890644487d65fd9662039956d1d8cb7615b94151d3ddf215b9e7d1d1c00a020912237d8b86363864e4c887de3af893e50b4203021865e199852a17385c62ca93221f781e7079820289ba3627039eae42ca359079e00689da09e8e19ebe8de81e61fe42031679df27e2a00284b9ff9021c66a19786663958e4a397852a0fb85ca1738e1a2ca93221f78a3a080859e0218c99080e37e7af82023264737172800a213825d1c6c84e77ea0321239f911bbc7de77d46df680906255746a717285ce9d9468f05e94c91a0d28225e9ed67858aa2056460b017a3968389a0e8ed44374c88c020db947e3968c1d0e3c66a19997da53e8a2628d838e5f486825f240b317485ce171a36a826a26e02c8e0278a8d728d88e568d9432b02080090a5df8e8099b3680840331d0840e00c85bd010c5528bc4033197866610a809600887de4c883e60a58032103818619a811a01082f65b184366cc8666197866a061840e00c82964c887de10a80960f98022))) (q (q (ReplayFast.packedGroup 6 0x224893e0148ebe19a8af623993369c785e2076821a0f4407700c800233b805219786663af8e4239583e6370a54a49286ce1b08ef61168b1e34c405700c8002199865e3af8435010c666197800200c8e5a395889233b80523af866a010832a00280562d99335015ce9a4c8893e00293ba18280561a0a39a7b08f0e06040574c8868e1bb40431978666000803233b842a00980224c88e5a39580520f987be3af8e4219a843600293ba4678bee0db8c3a2ef8af601089fa01581de370a43a82c8c9a80a81ee8ed403300c80f617285d20a2a57e0568fba01d415b00080320a2a57e1a7a19e6ec403303d85c600081e600c815a05e81872fba62905ec6ca7664033000866a03d81e6199865e06185c6173932200c8ce2103415b03d8002199865e17185ca056872a1b386ca50781e6961866a11881865968bee95f92b605e81f6004a4ae1c991122c441f72fb8c3a92b8e5e02b8be607d415b079a58603d8002199865e19a818617185ca1b086be1ac89c25968bee95f836e4ad83461528c72080817a056801230ea4ae39780ae96781f72c49ac505ec0f60798462197866a82f9461056c0f6197800219a81e60208bee0db83461528c7295f92b619993224ee85ca080855e05e815a4d199f105ec17a6f5816e65d8769079c0f617185ca000866a07981f60f4a1121ca86be0d7425f31c8549079c66a197866607983d21df811a3c241e700080323388c7201d80f617185ce1748666197932219a846e20b811a152a67607941f70b486a503dc66a19780f638a85ea179807607d8296097838236d425f0a581f603d8e2a01d8e4a38b8e4e179866619780024c883e619a8da21ed826626d805e24f808e09783d215c429703d8e2a01d8e4e17985de000821b2fb8c3a27086b250741f71a780f638a807617985de197800200287b61dd87a236882f60bc87a5061d3222c3829503dc666197818619a81f6961800a2fb869e92b813a32b80e7444801202bc0f602b9572039966507dc1f600080323388cf60618666197932219a821a1a7a4ae0a5877e0468a3e0609ead086c18600241f70618bee0024187000865e0868da207d81860bc8b9a0008da219a830e0c083d294887110c0c00219786663ed8ce233d8da207d83010c3c00236881f608943030c0830b65399463f799490c0c7d2681947284a9a5e1e386b285841870008da207d821a08981850bcc7d60b9c7ca0b8d3426634227197828a0bd835e1e187a5061c21a19a8226196866a0008032109865e19986ca0a0818604683d251e422708680020f9866a1978266196829a09783d2796421b1a7a0be000866a19786660138bee0b982e207d8e62086842a35a946202582250b9cf8a1478c590b8ca5219a804e19781f614942cb4ec946107dd3b207d8075061c66619780020a283e6061825f0cf883107dc82a9114187046877e14a41331339d1215940f33ce933902cd1261c189c502bc0f657c80f211040574928df5010cafa2bd9ef9000c0422fb805617280029448afa0618c39000c0421a78042015846219a804e19786660008442157801254494ee1a58c9a54fa6023968685000c042015846217385ca2fb866a013808219786660008012491816e02b8a2e286a4ae68c40af04ca4ae4f3813a57c9df62139df9000c042015846217185ce17285d22fb866a0138082197866602ba4ae000813a4448e5a27980b205b848a10541332798e5a7c640af01080561188bee19a8082199a4ae02b40b366f818e5c040af283813a15380862528a2266f40876688a1a66940570108bee19a804e020865e19985be3958e42396869e92b80566f4813a02180b296180ae0b8854e0b9869234f942658e96fe365993502bc65e199804216f8e5a1a780b2961808619a8bee92b813a6f48e56013808200492460d580ae28b8692599972650980e6768996102cc77e046864d02bd80a28b97f9021c042197869e19a86662fba4ae04e85be3969bd23958056020844202180ae19386921d9950902bc0121a7866a110804e197866604c9426961953e544869653b408715382e634f9541010c66a19782ca0fa80ae2e3804255494e20199555010c65e19a82ca0fa80ae16f8e5a6f48b8e021838e3958056390804209785d61788f9e02c9f5e0c2831a15d894695f8b1a4f040433968e5619a8042378a58653c830d02bc3ea0b2866a19785d217285ce17180ae3958e5a02c82f20f4800a5018fa607d857623a83027c09f366299f310c0c59211c42f319a85d217383ea02b8e5a02c8d8e17283ee0b2865e07d825e375921e37889ee449852e126816e104425f1c48fba088c28a95f41f719a822102bc5c617385ca17483ea0b2866a19780ae27981f60978ca202c83020e382223289f5e2ca800a07b849a15d8e0a324892e3da830626da5f2673425f197866a0fa80ae07d9f5e1718666397818611d86fd07dc5ca197825e0fa85c617482ca19981f63288e5e06184a20bc86fd128c52e32441f7197800a17389e6) (ReplayFast.packedGroup 6 0x18c05639b8e664838a7d005cbee92ba66e1a7804e9d5808200180161c98f563d9806201e9556593971267799b20ae901a2b4407b9d5804e1a78bee92b8016001a66e1c9808201880323d7807a538954a5508a1223080aa421918a23b8dfa367a50a54940ab020891a4aa80aa4af407b9d5804e1a78bee92b8016001a66e1c9808201880323d7807a56e964258ea3f64618d524aa964602acb56029c2a2125407b9d5804e1a78bee92b8016001a66e1c98f5e01e97060c6a5869428d3663981262c9407b001804e99ba7561a78bee92b80161c980820188dae3d78f663d58a1a01e96fe03a8b520c6a58634d96da94092563c7407b020a756013869e2fba4ae01881ba2b4833a0b39935018d9be55199ca5c099a206e963d005c0320058fe238a8e661a78d9e942806231d8d623388cda01bc77e92540639428d9e39980564568bee92ba66e1a780820188fb22be91d23b9a552310807e00084f252b8c224ab85460d582d60d686e1018d1e2442813a1dfa75e3479eae8c1a26e11f8381005ce2a2fba4ae99b869e013a7560208f960018d9e0c680320158e6e018801601e8f5e029886a02a806e2be8c362d58fb24ed91e20ef40ab3588cda1dfa36d01bcbee92b869e020800601fa3ce489a36e22a877e13684f2140a3a6119a28e88d8b12330806e102407f99b807d029e66e8518c368cd8cda01fc0723a19af101ed5ae6a6818e5d640734be84963b3406338a804e367a50a1fc8032018886a3bfa31d018cd9e2fba4ae1a7806201c813a1df9ead01cc032015831a358928a17e85b613c84f67ab406300c80560c68bee92b869e3e581820ad8d624a2860617e85b613c84e68b098b689b401782ba09235c886a826877e1368466140a08262c9e0d001c0068f18e2a100801600280621a78442004804e53b82aa2fb80068f195b248b8766316a6023e2813254f8f328e38c5218a85fe0f740630058402157800638aa3c5005c0328cb801682a81ea8084017001a3c600c89f1001c03256580067b380328cb92f200ca32e01c8402005a3665b380067b380328cb80720008dfa0188e6613189aa8a14063005a36600c886a8cb40170019ece00ca32e01c800201e84f212fa3ba8a187fa9e1a39e42b90ba40a905a40883da80889721b2806202a817683a88ea00588ba443407b86380328cb80720008dfa1009d7a75f94fa0028c360f1885a8e38e6629b8ce21c7400700c94ae00ca32e01c800201ea02201fa28634280a605ca0aa53d81ea05190ae40a800505cc40202e837901fc002808808e00ca32e01c84021309eee48088ea249a3ba8e78cb601f91be439864617ca0a9029c07a80880328cb80a642b902a05ca0aa07a8146001417300c807a029a4d2435a32e8d9807217ea38e2148641029e32e342a36601c90666e1a38e17ea0a901ec0320008b0e96440070008172001807a25ca6ca8e7407300ca32e00083e610094ae0299ece01ca36612b847a8eea2862c382fa1e68d1e17b82c21a8842101cc0020299ece02383ae82aa32e80881ea119840206686ca1aca0ea8d482560f8807207a80d2051a45e40b905e3ff827602882da04a437b10fa18d066c6ce11984021b293222d2837a4af40a70eba0aa8cba02207a94ae119800237e840202984aa12c847e018a3668eea2863388d1e17ba7c21b2819a10a862e1f88022763a5ea157419b83a83ae82aa02205180020f98dfa14c92ae32986b28e38402034a3520f882563fd903e066837604c945243f43af1039ece00ca32e0eb94ad103c4660008402023a4421a78009100e18e0f280090fbd39e15243db036a3ba119842e34187fa0f685128e790be47d91be23a86ce3518cb28f243eb7a680090ebc47e3d242d30b4a3c90e5c0ba087927105ec6d64d68d8e339837237d808214185c230082a61c48e8605e437337886d64d68f4e3de85063dd8ea614f8d8e17090da0dc83960eba78223692210ebd35a11889ee94a83d10e5c6c60d3438f3868cee33883190c7c05639985b6338831d0e0c53a57b40030008a4d0d5cc224608bc61118261089c4a6089431b00ca3dd035c0d652b430f2fa84010c0ce5a44842f74f487d250d42d74608edd0b4e336163a0290b2d73a46042c78ab856e7f7429731e8b7909ec44a09e427f09fa18e85585867d5427f09f859e4a3427f851858e7d1427b70f8511099d04212d907508ac49a67140530f08051089deba7199e45086d6c25a942030ec833e0b195020da41f71cc964907bd2a63fa9755079cafa33791d1076c22a0e5417b3398c2209e8ea5056c2d64ea40f700c890d01dc2d61cf405f19d9105015c3e60fb85b5014d5560eb83c653880665544043405908d00cc666197866a000932200c8e563908e5a33b8892014893e010805601d8df63638d8a056805e9c789fa17680f5056c0320008cee014865e015807637d8d8e4ec80428fe8225017d3b2017919e0b240f700c80560008cee197807637d8d8a09f86663ef842a00893223968e56)) (q (ReplayFast.packedGroup 6 0x6879a4a1a7850a28689e29d0966221b8dfa2b88ade30b97f609aa57e19580861fd833a02b9a4a1a7966230b826a1d99466020a69e3ec99020388afa3bb870a31a867e39986e6358807100fc0ae9d5837600f95dd02bc0aa084808651b996209d82622fb869e020966668881129e2833a6938fe27689a527a681262afa54602b9a3a231924a2f582b60938a5249685a62d099061f28a410adc50a2b48f222d0411309d82ce09840ab021826e084a50a1a796660d282b60219a4e1d98fe26948f3a42782da1188a5238b951a04480aa1a286ba1788ac10b6c082084a50a68882b60b39e9a55c816e02186363f89a52980824e1a1850a396884e7f442cf08482d90adc2fe0ad82120c082ce69443033f880850bfc2120b39a4d0bec04e09b42db01397250adc0860ea826d09dc08630a826d084c086004826e021c21202183f9084d9b202182625008fde47999b5021c0826688276093869e58e804e5bf9e9a55082b666d80863c88f3a64d833a2b48bd62af99a9021c04e5bf869e58e808266882760939e9a550808650082aa254818e0ad99b60b099ba1c591724118bee3e2909e2d08daa05b898e0848992220862a2f5837227d99a90b0e66e3cb91de1fa42b709d824e01396fe7a695420638082021869e58e99a266c89520aa94022f78fc666e82b61fa8ee63bb82c21f68ad245c8f5a7c98c6a00542c31a7963a66c8082668804e5bf8fc666e82aa09d824e2549e9a550818e0218bde0ad87ea3bc98de1d68ed22c18bee30683320ce8bc664d8e1605887c61fb867e10142b709d824e02099a201396fe1a7963a3c88f461928ad109de75666e82760bf99b509de75666e869e58e804e5bf827664d833a3ca907a20490829d599ba02099a21a7963a01396fe0aa8c162fb8a529c999b230e99aa3b58af60cb9cf909dc34a3ce91a238b8a521a290d21b1818509bc2623fa8fda3f9800a09b9a4e692934e1f2995909be50a0988fea3f69a4d098d9ae49b82626919456479426366b8fd668f42573f8971d093d9a60939a2e3f89a29093da2a0939a26669944e3f586f268c424f66993f2669824e51391e5093cfda68c42430ab833508ac4d61df421b3d18f3a1c442030d2826107ad36e339900a8e041ab238845e34c41a329a83d2702419b08a8a322dc40d737280d505dc1ea05d9e9a06696e64dc96d9066c19a05d81ea068806663b8fe61d341a37a698ea07a99263f89921066cdea07a9e9a0689e9a05da65a07a819a06a82026498fea64b420308682022f6875e0aaa1660d7826a3d8889d086d6ea64642033f9961906ad3725b9405f0f2805d05dc1ea05d8c7e32791b60a98ae905dc04e002804e07a8176068d8f263a8fde63b417705d8ac607a81a23fa8fe664b41a30ec81aa996804e07a99261f593ca50e81a24ca41770ec819a05d824208f820219d8aae3968fed080c1760ec823e3b883a208041772b181aa05d41eb07a821a7a698e9086c1ea093a3f2086424f07a821a09383ca931424f0028c32633421b7a6992a3f5992107ac1ea08698c68fc8959086c1ea3fa8fda64ca3f263441eb08681ea3f68959086cc2a301800a899934e74787ca4ef91dd07ad39a63d419b06697a25e493525e78fd647997a5066d7923f8979d065c69e0209671064c2aa7bd4183471881e8c24177068943905cc3729cb414700c90f504ccc5a4b1a5f103edfee163a30102ad1a20d298bd029c5b25ec821901fc04e698401f0498c9a01f8daa0498bee92b869e110804e020a756029801e4af8b3a961a50a38a851a02a80fa55f956e05195ad03ed2be2fba4ae01380823f894e655e956a09b9535038cf3e62740d38e08e863a09d09007c0a69d5807e0498bee1a783022d591229dc85c238f8e1a02a87ee2a68bee92b84420138082034a58694280fa55f956e4b594ea56b952a54e8b4e23083b61d9833a2259da206481964308a86038801d03ec04e12080fa3f89535029e75601f8daa0498bee92b869e110804e020929e551955a555954a53895422f78b5225482aa0518a124af8b569dc8e1a1fba50a54b8cce706a67a420407f04c807e5558bee92b954202095461a784422d4804e53882aa9d5954a049955a0058f6a05192be2d58032029407f04c8bee92b808205c8b5600c831a38a8ab601f922505cc1260208aaa049804e1218132005a756049869e110817256b958e1d9869e11092be2fba4ae049808204c801605c956e56b88669d882aa2ce89fe242892254380e205180320c686328c384f2331a1f105cc7d61f38fe20b3953504ccc9a049cbee1a784420138126899a602157813200494ee54f833a56c93fe97c41271a7844201380823708dd6049855e004958253b92e20aa8172294a72649692be56c909e2f587663a6889e09a83f64884173013801253b82aa2fba4ae55c8b4e020958236a95923c092be56c814728489522308a822f588860934127013a75600fce2a3fc803200f40ab56292b255280125648ff20e6407b35c8439) (ReplayFast.packedGroup 6 0x622998901bcfd643c405f01b805e02e835e02285c20a2943a0698129017c05e0d7806e022811e01d85c203380a60928a760a293ca19880c60308dca3948e3e37780c9030c5c229386d61af907e0308e4613840c34fb8e65029c01e033805e029835e01b808a01d85c20a2813a04a88d603081fa24c80d61c48d5683f86d61af907e4978b6d033c35e3f28ebe09f40a70d786ca3f2806e0d7808a0a086ca4d6820617080a603180c22938d8e01d805e37780ce09281fa00740cf3948e3e032cb6e1c440a701b835e02282821b2935a0819f5e04a813629d8249018cdde018406f08f80a601b80ca3538ab1032c21a01bc0a601b835e03286ca04640cb2b980a601b811e170835e05382821b2829a1b48a4e4d68fca043815617c860203281ae007861a033815e056877d057c5526128ef631a414f35380a5033cfc21cf8551029c0a605387420d7829a033806e17e94ae4de9359053c35e0a6828201b85c237c814e0d787420a68282033806e047805e17085fa52b9912441801e002885e06693e60578a7d086c06e17e821908fc35e0a6828201b85c2340414f1d080ce01b9e227cf85fa1818612644a122845814e856421b0d7935a1af8219057c35e0a8829a614a7ae05786be1b5807601785c208f8e9631aa7be933871108fcafa2c6a589086c56a989415f033806e046c5fa4d640cf029806e01d805e170835e033935a1af811a1ca815e183943a7588b9a97a8711033c35e01b807601785c250c80ce05786be29388763f28dde386968d029c0a617085aa007806e0d781a650e40a716a80a6007415f01b80ce1ca80a600785aa046cae604640a701b803a00885c206f4077276815e093406f08f806d017d23e0178bee1a785c20d7808a45280ba01d869e13f8a7a04e40770928c3e2d88139017d23e0d185c20d7805e50e406f1c8801d017d23e057834a2f0821a4d68a4e0d0869e01385c2008805e007872217c860217e861a01d8c763398cd648680a697a806d01dc5c248f815e0d08022017801e086935a0d28bee1c885fa186860201385f20d1835e3108a4a2be855209886b601d421b086923e1708ee2452869e02e8c4e2d8813a29e8249086c35e3b8923e05786ca170914a1af8342017801e16a8722033869e2fb8c4291d8119057c34a0d1835e33f8ee23af842a09794ad045c9028c8401f007815e0458219057c01e057426f08e877d057c00a09b821a09d8c320574277086a6c209b415f057952e0078fea54c426f00789c5098dd6a115421b0078db107cc28e0d741cb6be803d057c01e271815e4d38db1057cdb200295561f29536045e3f2271410b4488b660c183122e29c35041c5021df40e782f803d028c69e039406b01a803221c406b028806a1188e564d640a3294806a38e868a07281d60f98bee30e8af627e8bbe01ed43a0db406b00ca561000c002378806a042400300c806a0008bc20208b9e2938a5e33e809e22d872e1c4406b00c85c201e932229385c201e93220008cea371806a4d6407b0458dc629381163838dc60008bc22ef8da607c815e39a84664548f96020809e443a78e0d0833e45280a211288de04194620f48006864807a84741070af810507cc1163238c8231c8541045c1163768cfa29341170008bc24749d0901ac15e38a83ed000c00204581f201a800e22641f30008116378808209b8e4209d41170008de202081f200287123d181160bd41f300089a633a82b607c8262390821a19e8de22678dc602082c23cf8f4644286221db91d2095800a1c6a57e0a988d21148d32132a4950b0c0023788109098cde202085c209841f339581f10adc00233a89a608682b64438d660f98de202082620f98d66378808212e935e39082c244287110b0d51e48242b70a8a57d098ce720b08711000c0020ad8a5e443808208689a201a800e2668bc60b383e633e826239384ea12e82da1c48d16a0542db00082b6268806a003899a2738bc50b3cec631642630988e660b08f021c442c33ea8e190adc21a0ad867a52b92120008cfa0f9808234b8e6e1c485fe38642b7484800233e83e6086808234b82b613a8c020db8e621af86d64fb42b752b8e7639b860236c84f6082421b4c8821a2698001086d322086803209b42774e9889a456871109bcf4e2938506226421b00c932209b81f34d685c24848de22ec8ba62e6a4c22ee808208687120b58f3e2df82a248381f109bd2123788082134a555098d1e235691d61c4406b2a2806a443425721f9bd1093cb3e5674213316a2663a68d825b741272ee90ea3e2816e2cf411348885f502be6c624540ab28489522a08b3222198460ff408743e870e1c08ad61e54073574851500fc0860be803e02b933201c91e65c8407300f8256021403f021826e7a680ae9d5824e02080aa021801e063803e4f69956656869e2548a1a58a8fe20aa82c2657403f00780ae9d5824e020808600f80722b68fe2686407302180ae9d5824e063a596422904e9199086440833a1fd8082))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca4963398cda19b40733388cee19b40631c48e2a456a50a0198c220cf81b620f813e94883ce5eb93ae3b98eee2e68bba3d081c2073926a07980620b5838e50e86ea0c740530198712002805200c8072213883e0604073002811601c803201487125088e2a06d813e94883ce49a8ee62ee8f42018c9ca018407303b80d5014c0320458086651810a03e98ea2028712038833a67f800a3da87d267e806603f8102014807200780da355837e04a81f20a294120c986ad036dd6a038823a92580d20d98bfa1ba83ba0c640d303882a24be80d20c6407350881060d799da017825237a826a2548071014c116021994604280fa63a880a67f800a3d887d267e8f7e42191c241c9102043805204a8f1e33c851634d80da123842e19c8d55043c11602199fe00281e20f4828a1c480e265187d2508a57e1608eee74240ff02180fa63a811667f800a3da99461f4810a67e942201987124cb98526768a4e52b801641f823a0078e1a355818e1d585fa82740871c4a5860458152002811a64981ee0ac881e2139aba3b68f7e42191021c2878e19f871203894aa03b91c6019803238aa30a8509cca8a784e617ea08e021801e0f4818e0a282926a49412185814d021d4aa6ae871204183c26a496922758b52225407300f83920e999e9019c71294287120198072961a7f61df4073002807205487ca01981221c4865638a883e04fa5220f393ae3b98f423868836018407301c80661c4a7f6043407300c808650d9a0667f877263c877a04a8072019871203f841a29388f697240ff0219436019926a1c44073048801e03f8712195823a2938dca37798520678e1a04086721fba76a10b8071021c06603f8712002808650899461f4815a961877e09b8656293935a3728dde0678e1a17b8671056e7f61c440870028f6e01987123f7994a04da7f604a8b4650a8c0a048801e03f87421c4800a961877e09b98ee19582ae293a5c63728dde614819e00f8e1a040867298287ee255842e67791ca2548085019c15a0c2815a048874201983d204a810a0aa87120d7826a05799fe45091561fba59a63c415f0d7826a0028f6e3d8889e37a8c4667a40670568066042c10a5c5406705687120028ae60a287a6038a57e7428eee05780665088581057d42a160415b1c4800a04681ee05487ca0ce815a2b9828a038a57e7428eee05794b6160415f01994aa160415b07b800a21381221d083d20d78dea09a93c643096165a5415304682e1042c10a5c4414f3649d4504ec28a0c89d0a2e68bc2318412b594964a3f7964d048c712961871200c85c203f812204a8712002803204580fe06d87a604e8a4e2e3a75a265413b00287a6844413765287d2681412b045800a1c4803217080fe04682e6048c032996826e1df818a2938dca377819e38685ee14341179428711041c032389a6329468a5639b8cd61d14103465810269d8fe269c41033fa988103fc1021c4a58606d8e2a00c85c27d781061df8e7213b80fe4f5887e0d7943a3f28535040df5e1c48e2a1c48122040871200ca58694285c208a81061df831a39c84ee21f8d8e04a8a5e0458c763f2806104ac3d629f8cfe6144103389a58608a81061df84fa13b85c29828e664d683d6363a50a33f80e2377810216041231c4a5860f487121df84fa13b85c2293935a23d8dde49a411b0028fe23f987ce662411739c891e2db410f1c4a5861df410b3f7970d040c8da2db40fb961871103bc7ca1f5998d037cc8e37280f5035d9fe1f49945033cc6616b92fd032cc8e36380f5030cfc665440a70428c49025c2260e2943e1249e51022c03209f4077378800229a8286463405b5af87ce5a9402b50e914d005ca6a00583e62998c0200a815226c89b64518096257937a378867a1b2943a016819e1c4405b127824500ac002300802a2e7836e02780160f9828219d81be091402b0009851005c3e6023801647c937a0f9801647c8b9e08d823201740170058c020da82320db808e0f9828201d8102048805a451896200a91d901dcc020db82a20a080160da82320f99866443922a26d8ebe4bf4017300836e0da821e08b808e0f994ae545828248a9379001c0320fa832a030801e45e807652b86020558a4e00180a63178e660029a863388a6e4ee801617c803e028808a03b80ea03784f235694a203382d290e854a1e080c9033cf5e3c4869e5a540cb1708ca639e83f203e86f610ca4ed030c01e45e807652b81560c3800901dc01e02980ce45e8c5e030935a3d38d8e05589ea15290da030801e45e935a17c8156363854a0298df64d2800a9428075030c01e0328b8203040cf73681fe6d640cb00780ca030c0a63178e520a5800a29b803e47d80c224081fe80540cb0078c5e38f80a645e85c217c815639480f23fc800a29b8bea09680a1031c00e43640a745e8c5e7a49aea6bb9df6029857e15680067929e823638156152832a4298b81030de92045a329029de921639df5022de6689881fe7e3407782f80a101bc06e) (ReplayFast.packedGroup 6 0x22c0c2652400f0038002589801258d800a58b8fe258c408707883d1007ca7a007407f0f2801d01ecbda02a406f2218361017cb320b7405b01696a9015ca7a01f404331680070018b3d00fc8ea22a403b2d6803d00dd26221585b900ac03e29c801d005ca6e00f40070518002017800600e8016363854a00980361a7977e04b40170058006017801e00c806e4d68296023802a015800230e91222d88b6600f916a44388fa010831500ac02a00c935a001808e34392d2170806e3e186d6000914e0d78c3602f8dc200c800617092223489c3d00ac07a00c935a33b8006023842a1308d0e4b485c201b8bc24758002276802a30d80ba02f8d22187407b001805e01b803601e8bc2000836e1a7977e2a7407b00d80324d6800602385c201b8f861b5914d015c39e0b185861559fb5005ce5200c80062c3935a1418cd60178de200080a65df806a0f581620318cfd003c69e0004007001803252b8a4e015806e3e28c5a3cc80f233d8752009842a35680f5001c002378977e375814a9cc803e0218006017801e00c806e4d680160038f8603c815611a8e529a0890201e89de77b400f00c80864d6800e05e90dd021c0a202183e601b808a48c844e00c9001028c0a25df8001028cebe00383e6017803243791e602840870f98dc2375805e007803201b8e5238e8ff2021842a3af820a00880260229232483a54a1b080a217e80ce0d382ca9ae81dd028c0062fd80a2000408b3218eb617d40873708d5a044407b001857a1619de5005c41e005904a7f6405f01e8032170808601789da3b8834247c9105021c0323f2407b0f2800101dc08200040731f2800501bcbea00040670048001018c18e8fd92620ed91922149052085405303a82aa0ae87ba675404b285972d005c586164a1f1000c0160008c06011c0b6980803b468803205c40030008016002c03217091e5000c0160198c06951800250888c6492800a00e88da9e0403b00580620199ace3c090ca00280764498bd60009422485970e6649a0267689520058f024328a8299692f607d400b00580620199ace301a5460009422231924a3218f0243299fa2cd9a023ca8ed62a0801e00e99da002803600980460d1914e0da826a0a283d207d883263a880e23382ae0bb803e483938603d912636a8bd605b8db9002c066000803a67680160189ace301a54650888c6680854a0078f2a005800a3c090ca2a0813236a8de244980b22f5816e095838657d879200c901e458403b0058c0600e80520d18b22012405300580666b38c063c090ca2a080026808c123caa54650888c64928e1e2368d424498bd600e970e0ce805201b81d600a406f00580620199ace301a5460009422231854a3c090ca2a09a023048f2a4928e1e2368d424498bd600e970e0ce8052664829a00c806e57d808e0db865a099901e0d48606201406f018803233f4053007801643b8a0a194894e8f6812500ec0160188066301a5460009422231924a2368e1e0cf81c6152807a0cf8c0695188c649288da387802200e81d204c836e282896a39683724dd400300580620198f02432a54630180720148fd2231924a0008cd2350912601b8016301a546231924a48590a214b81b247e400300580620198c06951807201488c64928fd2000801e485852e92991fa15280323219492900400300580620198c06951807201488c64928c863c090ca00091262e8816e00f920e6d980f5000c0160188c06000407300580620199ace3c090ca9518c0650a88c64928c8601c99de021801e289a4fa47391760229126000cde200093a1022ca262f2895205b898a264888636a803e48380f5021da0a3ca942a0058f02432921601d9712449833a22f407300580620198c06951942a231924a3c090ca35088da449a78201bce1e2cb8bca0078a32255816e4739176049909600f82122218daa2f44067018800a1f2806d018c0162cf8145014d4423f49421005c03201987120058aea03491b5005c0721c48e2a00580520188d8a363876e4d68e52032406338680e238a8ca647488da74294462ee86061db8e522db40531c4801601c8e1a0388e2a19b805232991d23468efe51140533d08eea2599b41005c0621c4a50a00280d600580da1e98089005c0161c48c820388581005c0d619b808601c87120388ca648387aa356803e047822235580621c4a58601480660f4801605d810295f820e09a82a24e09031035c08601c871294280620388e2a0328e520358ca6483819e1ea8d1e0338b9a2f0861e047a57e0a2829a0a083d20e59205035ce520188712942a58601480660028dca37180da2c3810204d87a604e8fde05fa56e67840cb01c80621c48e2a456a50a0198c2200280d603780ca37180da04d87a63ed8ee209e914a07a9a5d036c2f200240d71c48e2a39c807238680620388ca647481aa7428bba2f0811e95f828a50e81da068816637d8535021c71201ca50a96180e2019a4963b380d22fe86da080836d01cc712942a5860388066)) (q (ReplayFast.packedGroup 5 0x3f18f025c5401b01d9702009970a2f588860178aa63a680421484017221805e72c400f01d80022fb80a200888c2009800e00582ba06e826a0078eca672401701d800e00880022fb80a21a7802658f801a595802a594800605a801500ac0021a7800e00696563f1964d006c02600880022fb80a2003869e5938272961960d003c076008802606380022fb80a21a7802a003800a00c802e006a596422a4664318a1e065403301d88c209c87fe0aca71659b402f5888fe2587400f01d80260008bee028802200a8066063869e59da3f64649092965800e200402b0638a2203a8b4e00d40230008bee028869e01a802600b8022001800a010801697c8e9a0ce8ace09a802a019968230b9a9d00ac07609a964266f82a2014402301d802e0008bee028869e01a802600a99e259099be03a8b4e0aa8a2e00c99de008803a4209086354916641c915e06482ea6758f1a02b403b01aa5862c540230088033000806a00a99e26798fc6677402b000806a019802a6a88fe26a7402b00b80022fb80a21a7806a00980323f8967e03a802900cc00200b8bee028869e01a967a0088026000806a42d908641c8242645402f000804e01a97060199742002879d00adda200840270298001003c0460034023942800d007c1860034017980800d004cbee00a8cea26988b2026803e0a7807e95fa62a024802e0098022013801638f80322ab8056372917a05080062d597660048eba31a4013004844e19c401300c869e004921a025845a1df401301a800e30a805a00780121f39835007c01e5f9816a5f4402b00c8a4e005c0021a7807633e809e22c802a005802a33e809e26b807657d88b200e8c3900ac07657d802a018833e023406301d95f60218de900ac07657d8cfa02788b2000802a448401b006800d007d7ce02097d9003c01e01b80022fb808a00380623f8800a02980a201a827265f406f003806e00780623f8800a635408b000804e022806200296f5022c01e3f8800f000800e01396f1003c01e003806e634874a000806a65e80e649880a501be586018401f018994a007800220e96ee029800e01a80e606e993d007d8c66528eda00382ae018800a653808a000804e020806a5bb993a64f81ba01b801e4489941022c0e60004063000808a018994e6528c06003804e01a80a25bb993e06e80a5018c00e0008bee013808201a80125be92ba66080a201880a7007807e34e40a300581c9022c08a000408f2fe924d022c08a0048c89) (ReplayFast.packedGroup 3 0x380021a7804e00195ce571800a21e400700680022fb80a200191220a880762d58bee0078aba995801222b8071001c01a019800e00880022fb80a20138026001801609a801e0db833200a401700b80ea00c80165d140333f887662069749001c07600980ea001800a97c975e5cd974e09a8766206402b0008bee028802600680660038022013802e00a975a5d297622a088ce1ec402f01d804900acfe23c9807a5d1401b0008bee028869e003804e56e8b4e00980ea00888c2288801a3b080020138bee0288022003869e56e8b4e006971200980ea45b8cbe33c96da961971a))) (ReplayFast.packedGroup 0 0x68066)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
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
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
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
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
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
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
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
  have Z1084:=zu 20 1 [22,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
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
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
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
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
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
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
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
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3172:=zu 61 0 [63,53,45] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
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
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  intro h16 h64 h70 h78 h87 h90 h94 h96 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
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
  have good : Claims4 f s33366 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 2 (by decide)),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk1.1.1.1.1.2.1⟩,⟨(R Z905 u26 26),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1579,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z174,(zb 26 2 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z174⟩,⟨Z1035,(zp true [7,19,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1853,(zp true [26,35,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z366,(zb 53 0 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z366⟩,⟨(R u87 Z1190 87),(zp true [11,21,61] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2046,Z2046⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z597,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z597⟩,⟨Z1381,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3054,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z3054,Z3054⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 6 5 (by decide)),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.1⟩,⟨(R Z962 u23 23),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1621 u96 96),(zp true [21,26,61] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2484 u128 128),(zp false [17,57] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z194,(zb 31 4 (by decide)),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z194⟩,⟨(R u87 Z1083 87),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨(R Z2650 u56 56),(zp false [27,51] [40] 1 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z401 u70 70),(zb 57 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),(R Z401 u70 70)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2078 120),(zp true [35,47,61] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2870 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,(zp true [14,38,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 14 1 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z996,(zp true [37,62] [16] 1 0 (by decide)),Z996,Z996⟩,⟨Z1731,(zp true [21,35,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 38 0 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R Z273 u14 14)⟩,⟨Z1108,(zp true [7,37,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1962,(zp true [28,38,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1266,(zp true [11,38,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(zp false [27,39,57] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1466,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 20 0 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1018,(zp true [61,62] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,61,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(zb 44 1 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2762 120),(zp false [51,53] [40] 1 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,47] [32] 0 0 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1342 90),(zp true [14,19,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2205,(zp true [47,61,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u90 Z2990 90),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u78 Z814 78)⟩,⟨(R Z1516 u94 94),(zp true [19,28,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp false [6,53] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3263,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 5 (by decide)),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u90 Z920 90),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1588,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z179,(zb 27 3 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z179⟩,⟨Z1040,(zp true [7,19,62] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1862,(zp true [26,37,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 53 4 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨(R u87 Z1194 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(zp true [35,37,41] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2816 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z608,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [23,27,51] [] 0 0 (by decide)),Z608⟩,⟨Z1387,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1387,Z1387⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3065 64),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 7 5 (by decide)),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.2.2⟩,⟨Z971,(zp true [35,38] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1630,(zp true [21,28,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.1.2.1,(zp false [18,24] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 33 2 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨Z1096,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2654 u56 56),(zp false [27,54] [46] 0 1 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z405 u70 70),(m.conC 8 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),(R Z405 u70 70)⟩,⟨(R Z1227 u56 56),(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2083 120),(zp true [35,61,62] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2878 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [19,26] [16] 1 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.2⟩,⟨Z1421,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3158,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 5 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1000,(zp true [38,61] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1754,(zp true [21,37,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,27] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z315,(zb 38 5 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z315⟩,⟨Z1112,(zp true [7,38,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1967,(zp true [28,47,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.2.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z499 90),(zp true [7,21] [32] 0 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),(zp true [11,47,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [38,47,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z753,(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z753⟩,⟨Z1472,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1472,Z1472⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 4 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1022,(zp true [7,11,61] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z344,(zb 47 2 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z344⟩,⟨(R u87 Z1178 87),(zp true [11,19,21] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨Z2769,(zp false [53,54] [40] 1 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(zp false [20,27,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1349 90),(zp true [14,21,62] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2999,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z828 u96 96),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(zp false [30,33,39] [] 0 0 (by decide)),(R Z828 u96 96)⟩,⟨Z1528,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,23] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 4 (by decide)),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u90 Z927 90),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1611,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z186,(zb 29 1 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z186⟩,⟨(R Z1064 u23 23),(zp true [7,21,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1875,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z385,(zb 54 2 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z385⟩,⟨(R u87 Z1199 87),(zp true [11,26,61] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2056,(zp true [35,37,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z613,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z613⟩,⟨Z1397,(zp true [14,35,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3105,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 9 3 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨Z986,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z986,Z986⟩,⟨(R u64 Z1638 64),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 1 (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1100,(zp true [7,35,37] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk109.1.1.2.1.2,(zp true [28,35,62] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2667 120),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 1 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨(R u87 Z1233 87),(zp true [11,35,61] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2089 120),(zp true [37,41,47] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,18,27] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1431,(zp true [14,61,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 Z3171 64),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 17 3 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1004,(zp true [41,61] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1769,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1769,Z1769⟩,⟨bk113.1.1.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z328,(zb 41 2 (by decide)),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z328⟩,⟨Z1122,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1122,Z1122⟩,⟨Z1980,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1980,Z1980⟩,⟨bk113.2.1.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1284 90),(zp true [14,19,21] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,(zp true [38,61,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R Z2968 u26 26),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z774,(zp true [21,41] [32] 0 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z774⟩,⟨Z1477,(zp true [19,26,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u64 Z3220 64),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z156,(zb 23 4 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z156⟩,⟨Z1026,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1026,Z1026⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z353,(zb 48 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z353⟩,⟨(R u87 Z1182 87),(zp true [11,19,37] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),Z2020,Z2020⟩,⟨(R u120 Z2774 120),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z579,(zp true [7,62] [16] 1 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z579⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,27] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,37] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp true [19,31,61] [] 0 0 (by decide)) u96 96),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.2.2.1.1.1,(zp false [9,51] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 Z3277 64),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 3 (by decide)),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.2.2⟩,⟨(R Z957 u23 23),(R (zp true [31,61] [16] 0 0 (by decide)) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1615 87),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2476,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2476,Z2476⟩⟩,⟨⟨Z190,(zb 29 5 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z190⟩,⟨(R u87 Z1070 87),(zp true [7,28,47] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2626,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z397,(m.conC 9 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z397⟩,⟨Z1213,(zp true [11,28,61] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2064,(zp true [35,38,62] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u87 Z2828 87),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z618,(zp true [14,35] [16] 1 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z618⟩,⟨Z1409,(zp true [14,37,61] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 2 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨Z992,(zp true [35,62] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 37 0 (by decide)),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R Z268 u14 14)⟩,⟨Z1104,(zp true [7,35,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1943,(zp true [28,37,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z474,(zb 62 4 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),Z474⟩,⟨(R u120 Z1240 120),(zp true [11,37,61] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2093,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2093,Z2093⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [3,18,53] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(zp true [21,26] [32] 0 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u90 Z1441 90),(zp true [19,21,35] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3176,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 2 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1008,(zp true [47,62] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1780,(zp true [21,47,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z333,(zb 42 2 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),Z333⟩,⟨(R (R Z1142 u70 70) u94 94),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2756 u56 56),(zp false [33,51] [40] 1 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,38] [16] 1 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1335 90),(zp true [14,19,38] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2201,Z2201⟩,⟨Z2978,(zp false [3,27,30] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u78 Z805 78)⟩,⟨Z1510,(zp true [19,28,38] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z161,(zb 24 2 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z1030,(zp true [7,19,21] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1844,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),Z1844,Z1844⟩,⟨bk113.2.1.1.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z359,(zb 51 2 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),Z359⟩,⟨(R u87 Z1186 87),(zp true [11,19,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),Z2032,Z2032⟩,⟨Z2779,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,21] [16] 1 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨Z1361,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1573,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3318,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 0 3 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.1⟩,⟨Z906,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z906,Z906⟩,⟨Z1582,(zp true [19,37,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z175,(zb 26 4 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z175⟩,⟨Z1036,(zp true [7,19,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1856,(zp true [26,35,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.1.2.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z369,(zb 53 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z369⟩,⟨(R u87 Z1191 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124),Z2047,Z2047⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z602,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z602⟩,⟨Z1382,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1382,Z1382⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3056,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z3056,Z3056⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 7 0 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.2.1⟩,⟨(R u87 Z967 87),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1626,(zp true [21,26,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2485 u128 128),(zp false [18,20] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 11 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1084 87),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1888,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1888,Z1888⟩,⟨(R Z2651 u56 56),(zp false [27,51] [46] 0 1 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z402 u70 70),(zb 57 4 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2080,(zp true [35,47,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u120 Z2872 120),(zp false [3,17,27] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [23,33,53] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 14 2 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z997,(zp true [37,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1742,(zp true [21,37,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z300,(zb 38 1 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z300⟩,⟨Z1109,(zp true [7,38,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1964,(zp true [28,41,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u78 Z496 78)⟩,⟨Z1267,(zp true [11,41,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [37,61,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(zp false [27,51,53] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1467,(zp true [19,21,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 20 1 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1019,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z1019,Z1019⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z341,(m.conC 4 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z341⟩,⟨(R u87 Z1175 87),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1996,Z1996⟩,⟨(R u120 Z2763 120),(zp false [51,53] [46] 0 1 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,47] [32] 0 1 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R u90 Z1343 90),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2206,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z2206,Z2206⟩,⟨(R u90 Z2991 90),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z816 78),(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u78 Z816 78)⟩,⟨(R Z1517 u94 94),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3265 64),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 11 (by decide)),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u90 Z923 90),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1591,(zp true [19,38,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z181,(zb 27 5 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z181⟩,⟨Z1041,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z1041,Z1041⟩,⟨Z1863,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨bk113.2.1.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 53 5 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨(R u87 Z1195 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(zp true [35,37,47] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z609,(zp true [11,61] [32] 0 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z609⟩,⟨Z1388,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z1388,Z1388⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,6] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3067,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 0 (by decide)),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.1⟩,⟨(R u87 Z979 87),(zp true [35,47] [16] 1 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1632 64),(zp true [21,28,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,27] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 4 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1097,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1097,Z1097⟩,⟨bk45.1.2.1.1.1,(zp true [28,35,37] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u120 Z2660 120),(zp false [27,57] [40] 1 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1228 87),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u120 Z2085 120),(zp true [37,38,47] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2879 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.1⟩,⟨Z1422,(zp true [14,47,61] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [5,29] [40] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3160 64),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 0 (by decide)),(zp false [6,23,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1001,(zp true [38,62] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1755,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z318,(zb 39 2 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z318⟩,⟨Z1113,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1969,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,21] [32] 0 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R u90 Z501 90)⟩,⟨(R Z1279 u26 26),(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [38,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [3,23,30] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z758,(zp true [21,38] [16] 1 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z758⟩,⟨Z1473,(zp true [19,26,37] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3211,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,(zb 23 0 (by decide)),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z139⟩,⟨Z1023,(zp true [7,11,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,28,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 47 3 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2015,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2015,Z2015⟩,⟨(R u120 Z2771 120),(zp false [53,57] [40] 1 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,61] [16] 0 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1353 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(zp false [33,39,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1534,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1534,Z1534⟩,⟨bk45.2.1.2.2.1,(zp false [9,27] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 0 (by decide)),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk65.1.1.1.2.1⟩,⟨(R u90 Z929 90),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u87 Z1612 87),(zp true [19,47,61] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z187,(zb 29 2 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z187⟩,⟨(R Z1065 u23 23),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1876,(zp true [26,47,61] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z386,(zb 54 3 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z386⟩,⟨(R u87 Z1200 87),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2058,(zp true [35,38,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 Z2821 120),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z614,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z614⟩,⟨Z1399,(zp true [14,35,62] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u107 Z2241 107),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 4 (by decide)),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.1⟩,⟨Z989,(zp true [35,61] [16] 1 0 (by decide)),Z989,Z989⟩,⟨(R u64 Z1640 64),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(zb 35 2 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z244 u70 70)⟩,⟨Z1101,(zp true [7,35,41] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,37,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2673 120),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z455,(m.conC 7 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z455⟩,⟨(R u120 (R u87 Z1234 87) 120),(zp true [11,35,62] [] 0 0 (by decide)),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2090,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2090,Z2090⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1432,(zp true [19,21,26] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3172 64),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 4 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1005,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1774,(zp true [21,41,61] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R u113 Z2521 113),(zp false [20,33] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z329 87),(zb 41 3 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u87 Z329 87)⟩,⟨Z1125,(zp true [7,47,61] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1981,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1981,Z1981⟩,⟨Z2731,(zp false [30,54] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z512,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [20,23,30] [] 0 0 (by decide)),Z512⟩,⟨(R u90 Z1286 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2176,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨(R Z2970 u26 26),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z775,(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z775⟩,⟨Z1490,(zp true [19,26,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,24] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3237,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z158,(zb 23 5 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z158⟩,⟨Z1027,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z1027,Z1027⟩,⟨Z1833,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z354,(zb 48 2 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z354⟩,⟨(R u87 Z1183 87),(zp true [11,19,41] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z2021,Z2021⟩,⟨(R u120 Z2775 120),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,62] [32] 0 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z586 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,26,61] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,27] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.1,(zp false [3,33,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u64 Z3280 64),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 5 4 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.2.1⟩,⟨(R Z958 u23 23),(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1616 87),(zp true [19,61,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2479,Z2479⟩⟩,⟨⟨Z191,(zb 30 2 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z191⟩,⟨(R u87 Z1071 87),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1884,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨Z2628,(zp false [27,30] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z398,(zb 57 0 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z398⟩,⟨Z1215,(zp true [11,28,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2067,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z2067,Z2067⟩,⟨(R u87 Z2833 87),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk45.1.1.1.2.2.2⟩,⟨Z1410,(zp true [14,37,62] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 11 3 (by decide)),(zp false [6,17,23] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 37 1 (by decide)),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R Z269 u14 14)⟩,⟨Z1105,(zp true [7,37,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1955,(zp true [28,37,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 62 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨(R u120 Z1243 120),(zp true [11,37,62] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2094 120),(zp true [37,47,61] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [3,18,54] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z724,(zp true [21,28] [32] 0 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),Z724⟩,⟨(R u90 Z1442 90),(zp true [19,21,37] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3189,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [6,33,39] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1009,(R (zp true [59,61] [16] 1 0 (by decide)) u124 124),Z1009,Z1009⟩,⟨Z1781,(zp true [21,47,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 42 3 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u87 Z334 87)⟩,⟨(R Z1143 u94 94),(zp true [7,61,62] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1992 u70 70),(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2757 u56 56),(zp false [33,53] [40] 1 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,38] [32] 0 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1336 90),(zp true [14,19,47] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2202,(zp true [41,61,62] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u90 Z2979 90),(zp false [3,27,39] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [21,59] [32] 0 0 (by decide)) u124 124),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u78 Z807 78)⟩,⟨(R Z1513 u94 94),(zp true [19,28,41] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z164,(zb 24 3 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z1031,(zp true [7,19,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1847,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z360,(zb 51 3 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z360⟩,⟨(R u87 Z1187 87),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z2038,Z2038⟩,⟨Z2785,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,21] [32] 0 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨Z1362,(zp true [14,28,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z883,(zp true [28,61] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1575,(zp true [19,35,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3319,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 3 (by decide)),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.2.1⟩,⟨(R Z907 u26 26),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1584,(zp true [19,37,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z177,(zb 27 0 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z177⟩,⟨Z1037,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z1858,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z372,(zb 53 2 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z372⟩,⟨(R u87 Z1192 87),(zp true [11,26,28] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),Z2048,Z2048⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [3,6,23] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z603,(zp true [11,47] [32] 0 1 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),Z603⟩,⟨Z1383,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3057 64),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 7 2 (by decide)),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z968 87),(zp true [35,37] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1627,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R Z2486 u128 128),(zp false [18,23] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 33 0 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨Z1093,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1889,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1889,Z1889⟩,⟨Z2652,(zp false [27,53] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z403 u70 70),(m.conC 2 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R Z403 u70 70)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2081 120),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2873 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,61] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(zp true [14,41,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 14 3 (by decide)),(zp false [6,20,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z998,(zp true [38,47] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1746,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1746,Z1746⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z302,(zb 38 2 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z302⟩,⟨Z1110,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z1965,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,19] [16] 1 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(zp true [21,35] [16] 1 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z750⟩,⟨Z1468,(zp true [19,21,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 Z2312 45),(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 20 2 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1020,(zp true [7,11,41] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨bk43.1.1.2.2.1.1,(zp true [26,28,37] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,27] [40] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z342 87),(zb 47 0 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),(zp true [11,14,61] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1997,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1997,Z1997⟩,⟨(R u120 Z2764 120),(zp false [51,54] [46] 0 1 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(zp false [20,27,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1347 90),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2992 90),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u78 Z818 78)⟩,⟨Z1521,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3267 64),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 3 1 (by decide)),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk1.1.2.1.1.1⟩,⟨(R u90 Z924 90),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1594 u23 23),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z183,(zb 28 1 (by decide)),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z183⟩,⟨Z1042,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1866,(zp true [26,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 54 0 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨(R u87 Z1196 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2053,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z2053,Z2053⟩,⟨(R u120 Z2818 120),(zp false [3,9,39] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z610,(zp true [11,62] [32] 0 1 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),Z610⟩,⟨Z1391,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1391,Z1391⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3070 64),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 9 1 (by decide)),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),(zp true [35,47] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1634 64),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 5 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z1098,(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2661 120),(zp false [27,57] [46] 0 1 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 59 5 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u87 Z1230 87),(zp true [11,35,41] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2086,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z2086,Z2086⟩,⟨(R u120 Z2882 120),(zp false [3,17,54] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u78 Z698 78)⟩,⟨Z1423,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3162 64),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 1 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1002,(zp true [41,47] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1756,(zp true [21,38,61] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 41 0 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R Z321 u23 23)⟩,⟨Z1114,(zp true [7,41,61] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1970,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1281 90),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨Z2946,(zp false [3,23,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z772,(zp true [21,38] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z772⟩,⟨Z1474,(zp true [19,26,38] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk109.2.1.1.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 Z3213 64),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 23 1 (by decide)),(zp false [9,27,39] [] 0 0 (by decide)),Z141⟩,⟨Z1024,(zp true [7,14,26] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z346 87),(m.conC 10 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),(zp true [11,19,28] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z2017,Z2017⟩,⟨(R u120 Z2772 120),(zp false [53,57] [46] 0 1 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,(zp true [7,61] [32] 0 0 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z565⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.1.2.2.1.1,(zp false [3,23] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [28,35] [16] 1 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3274 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 1 (by decide)),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z932,(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),Z932,Z932⟩,⟨(R u87 Z1613 87),(zp true [19,47,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,(zp false [17,27] [40] 1 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z188,(zb 29 3 (by decide)),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z188⟩,⟨Z1067,(zp true [7,26,61] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1877,(zp true [26,47,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z388,(m.conC 3 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z388⟩,⟨Z1201,(zp true [11,28,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2060,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z2060,Z2060⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z615,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z615⟩,⟨Z1407,(zp true [14,37,41] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2242,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2242,Z2242⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 0 (by decide)),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z990,(zp true [35,61] [32] 0 1 (by decide)),Z990,Z990⟩,⟨(R u64 Z1643 64),(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),(zp false [18,33] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z251,(zb 35 3 (by decide)),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z251⟩,⟨Z1102,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2678 u124 124),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,(zb 62 0 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z459⟩,⟨(R u120 (R u87 Z1237 87) 120),(zp true [11,37,41] [] 0 0 (by decide)),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u120 Z2091 120),(zp true [37,41,61] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2889 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [19,62] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1433,(zp true [19,21,28] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3173 64),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 0 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1006,(zp true [47,61] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1778,(zp true [21,41,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2522,(zp false [20,39] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z331,(zb 41 5 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z331⟩,⟨Z1128,(zp true [7,47,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1986,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1986,Z1986⟩,⟨Z2734,(zp false [30,57] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,35] [32] 0 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u90 Z1287 90),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2177,(zp true [41,47,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z2971 u26 26),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z776,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z776⟩,⟨Z1503,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk109.2.1.1.1.2,(zp false [6,27] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3252,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z159,(zb 24 0 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1028,(zp true [7,14,61] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1837,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk113.1.2.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z356,(zb 51 0 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),Z356⟩,⟨(R u87 Z1184 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2026,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z2026,Z2026⟩,⟨(R u120 Z2776 120),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,26,62] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2225 43),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.2.1.1.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R u64 Z3283 64),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 5 (by decide)),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.2.2⟩,⟨(R Z959 u23 23),(R (zp true [31,61] [32] 0 0 (by decide)) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1617,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1617,Z1617⟩,⟨(R Z2482 u128 128),(zp false [17,30] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z192,(m.conC 5 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z192⟩,⟨(R u87 Z1072 87),(zp true [7,28,61] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1885,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨Z2642,(zp false [27,33] [40] 1 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z399,(zb 57 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z399⟩,⟨Z1218,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨(R Z2072 u56 56),(zp true [35,41,62] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2867 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,37] [32] 0 1 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1411,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1411,Z1411⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 11 5 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z994,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zb 37 2 (by decide)),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R Z271 u14 14)⟩,⟨Z1106,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z1956,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7] [16,32] 1 0 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u120 Z1246 120),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2095 120),(zp true [37,47,62] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2893,(zp false [3,20,23] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(zp false [27,33,53] [] 0 0 (by decide)),(R Z746 u16 16)⟩,⟨(R u90 Z1453 90),(zp true [19,21,38] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3201,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 4 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1016,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z1016,Z1016⟩,⟨Z1782,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨bk49.1.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z335,(zb 42 5 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z335⟩,⟨(R (R Z1145 u70 70) u94 94),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1993 u70 70),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2759,(zp false [33,57] [40] 1 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,41] [16] 1 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨(R u90 Z1337 90),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2203,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),Z2203,Z2203⟩,⟨(R u90 Z2982 90),(zp false [3,27,51] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z810,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z810⟩,⟨(R Z1514 u94 94),(zp true [19,28,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [6,39] [40] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z172,(zb 26 0 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z172⟩,⟨Z1032,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z1032,Z1032⟩,⟨Z1849,(zp true [26,35,37] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z363,(zb 51 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z363⟩,⟨(R u87 Z1188 87),(zp true [11,21,37] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u124 124),Z2043,Z2043⟩,⟨Z2787,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨Z593,(zp true [11,28] [32] 0 1 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z593⟩,⟨Z1365,(zp true [14,28,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3047 u124 124),(zp false [3,51,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z899,(zp true [28,61] [32] 0 1 (by decide)),Z899,Z899⟩,⟨Z1576,(zp true [19,35,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3320,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 4 (by decide)),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk1.1.1.2.1.2.1⟩,⟨(R Z908 u26 26),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1585,(zp true [19,38,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z178,(zb 27 1 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z1038,(zp true [7,19,61] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1859,(zp true [26,37,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 53 3 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨(R u87 Z1193 87),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R (zp true [31,61,62] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨(R u120 Z2815 120),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z605,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(zp false [23,27,33] [] 0 0 (by decide)),Z605⟩,⟨Z1385,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3063 64),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 7 3 (by decide)),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z969 87),(zp true [35,38] [16] 1 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1629 64),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 33 1 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.2.2⟩,⟨Z1095,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1890,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨(R Z2653 u56 56),(zp false [27,54] [40] 1 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z404,(zb 59 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z404⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2082,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2082,Z2082⟩,⟨(R u120 Z2876 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk109.1.1.1.1.1⟩,⟨Z1420,(zp true [14,41,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 14 4 (by decide)),(zp false [6,23,27] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z999,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z999,Z999⟩,⟨Z1748,(zp true [21,37,61] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.2.1.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z309,(zb 38 3 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z309⟩,⟨Z1111,(zp true [7,38,61] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1966,(zp true [28,47,61] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z752,(zp true [21,35] [32] 0 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z752⟩,⟨Z1471,(zp true [19,26,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3209 u94 94),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 20 3 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1021,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1021,Z1021⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 47 1 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Z2002,Z2002⟩,⟨Z2768,(zp false [51,57] [40] 1 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),(zp false [20,27,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1348 90),(zp true [14,21,61] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2993 u124 124),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z821,(zp true [26,62] [32] 0 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z821⟩,⟨Z1523,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1523,Z1523⟩,⟨bk45.2.2.1.1.1,(zp false [9,18] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 Z3268 64),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 3 2 (by decide)),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1609 87),(zp true [19,41,61] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z185,(zb 29 0 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z185⟩,⟨(R Z1063 u23 23),(zp true [7,21,61] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1870,(zp true [26,41,61] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(zp false [24,51] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z384,(zb 54 1 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z384⟩,⟨(R u87 Z1197 87),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,(zp true [35,37,61] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2819 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z612,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z612⟩,⟨Z1392,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3076,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z35,(zb 9 2 (by decide)),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z35⟩,⟨(R u87 Z981 87),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1636,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1636,Z1636⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 35 0 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1099,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨bk109.1.1.2.2.1,(zp true [28,35,61] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2666 120),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 0 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u120 Z2087 120),(zp true [37,38,62] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2885 120),(zp false [3,18,23] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(zp true [19,47] [16] 1 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1430,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3169 64),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 2 (by decide)),(zp false [6,27,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1003,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1003,Z1003⟩,⟨Z1768,(zp true [21,38,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 41 1 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R Z323 u23 23)⟩,⟨Z1115,(zp true [7,41,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1975,(zp true [28,61,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [20,23,27] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨(R u90 Z1283 90),(zp true [11,61,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2174,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2174,Z2174⟩,⟨Z2958,(zp false [3,23,51] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z773,(zp true [21,41] [16] 1 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z773⟩,⟨Z1475,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1475,Z1475⟩,⟨bk109.1.2.2.1.2,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3216 64),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z148,(zb 23 2 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z148⟩,⟨Z1025,(zp true [7,14,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 47 5 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z348⟩,⟨(R u87 Z1181 87),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z2018,Z2018⟩,⟨(R u120 Z2773 120),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z567,(zp true [7,61] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z567⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,26,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1541 u26 26),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,30] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 Z3276 64),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 5 2 (by decide)),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.1⟩,⟨Z936,(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),Z936,Z936⟩,⟨Z1614,(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨(R Z2457 u16 16),(zp false [17,27] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z189,(zb 29 4 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z189⟩,⟨(R Z1068 u23 23),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1879,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z396,(zb 54 5 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z396⟩,⟨Z1212,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2062,(zp true [35,38,61] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z617,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z617⟩,⟨Z1408,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 11 1 (by decide)),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨Z991,(zp true [35,62] [16] 1 0 (by decide)),Z991,Z991⟩,⟨(R Z1646 u16 16),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.2.1,(zp false [18,33] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z263,(zb 35 5 (by decide)),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z263⟩,⟨Z1103,(zp true [7,35,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1939,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨Z2681,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z463,(m.conC 6 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z463⟩,⟨Z1239,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1239,Z1239⟩,⟨(R u120 Z2092 120),(zp true [37,41,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [21,26] [16] 1 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1435 u26 26),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2294 u124 124),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3174 64),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 18 1 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨Z1007,(zp true [47,61] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1779,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z332 87),(zb 42 0 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨Z1134,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1134,Z1134⟩,⟨Z1990,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1990,Z1990⟩,⟨Z2754,(zp false [33,39] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,37] [32] 0 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1306,(zp true [14,19,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2178,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z2178,Z2178⟩,⟨(R Z2972 u26 26),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [21,59] [16] 0 0 (by decide)) u124 124),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u78 Z804 78)⟩,⟨Z1504,(zp true [19,28,37] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3255,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,(zb 24 1 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),Z160⟩,⟨Z1029,(zp true [7,14,62] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1841,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,39] [40] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z357,(zb 51 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z357⟩,⟨(R u87 Z1185 87),(zp true [11,19,61] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2029,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z2029,Z2029⟩,⟨Z2778,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z588 u16 16)⟩,⟨Z1360,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1572,(zp true [19,35,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3317,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 6 1 (by decide)),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk65.1.1.1.2.2.2⟩,⟨Z960,(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),Z960,Z960⟩,⟨(R u87 Z1618 87),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2483,(zp false [17,33] [46] 0 1 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z193,(zb 31 0 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z193⟩,⟨(R u87 Z1082 87),(zp true [7,28,62] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨Z2648,(zp false [27,33] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z400 u70 70),(zb 57 2 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),(R Z400 u70 70)⟩,⟨(R Z1222 u23 23),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2077,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z2077,Z2077⟩,⟨(R u120 Z2869 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,38] [32] 0 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,(zp true [14,38,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 14 0 (by decide)),(zp false [6,17,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z995,(zp true [37,61] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,35,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 37 3 (by decide)),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R Z272 u14 14)⟩,⟨Z1107,(zp true [7,37,61] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1959,(zp true [28,38,61] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u78 Z486 78)⟩,⟨Z1254,(zp true [11,38,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2097,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z2097,Z2097⟩,⟨bk49.2.2.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(zp false [27,39,53] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨(R (R Z1464 u96 96) u124 124),(zp true [19,21,47] [] 0 0 (by decide)),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3205 u128 128),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 5 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨Z1017,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1017,Z1017⟩,⟨Z1784,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk49.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 44 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [11,14,37] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2760 u56 56),(zp false [39,53] [40] 1 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1341 90),(zp true [14,19,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2204,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2204,Z2204⟩,⟨Z2989,(zp false [3,27,53] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z812,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z812⟩,⟨(R Z1515 u94 94),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.1.2,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3262 u128 128),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z173,(zb 26 1 (by decide)),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z173⟩,⟨Z1033,(zp true [7,19,37] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1850,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1850,Z1850⟩,⟨Z2575,(zp false [23,57] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z365,(zb 51 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z365⟩,⟨(R u87 Z1189 87),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),Z2044,Z2044⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z596,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [20,51,53] [] 0 0 (by decide)),Z596⟩,⟨Z1371,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3053 64),(zp false [3,53,57] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [28,62] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1578,(zp true [19,37,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.1.2,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3321,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
