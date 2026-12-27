import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s31837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 112162668904506) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 17181696188) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 140750643003460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109960827576452) (lf 107212047613968) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243175) (lf 954857684640038940) (lf 12819243175) (lf 12819243175)) (node (lf 134705007206549) (lf 8781695088973470040072) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846332147) (lf 882808892466692138) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600770206283894702214) (lf 1144021519279570988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 882808890453426188) (lf 6241820701) (lf 6241820701)) (node (lf 141304224522429) (lf 1153051260133146692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080595987) (lf 1008885487811166224) (lf 2080595987) (lf 2080595987)) (node (lf 125908377247941) (lf 950352988990685192) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1153018271562596372) (lf 16443547813) (lf 16443547813)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 113263120072776) (lf 15772000427) (lf 15772000427)) (node (lf 16040714439) (lf 846754804398145544) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574823) (lf 8707628904894762926116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 15944059559947) (lf 548916) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780697633505422) (lf 123151745286172) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777875) (lf 8707529812508821061644) (lf 1777875) (lf 1777875)) (node (lf 16980549845) (lf 8707664940288851722288) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805715087) (lf 1144024269602144328) (lf 10805715087) (lf 10805715087)) (node (lf 7010609527555859234970) (lf 954873077803057192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 738678309348737038) (lf 1827023) (lf 1827023)) (lf 115457101795695841518534718)) (node (node (lf 10551960965571011592206) (lf 16107044892) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 122606553661476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 747687708834709540) (lf 62129453998121) (lf 62129453998121)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101173961) (lf 6493992579054663139336) (lf 15101173961) (lf 15101173961)) (node (lf 17114718415) (lf 140750106165284) (lf 17114718415) (lf 17114718415))) (node (node (lf 95117487743115) (lf 16107724912) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446929) (lf 1144030862041055260) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272265) (lf 6493992581253686394892) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 9003056039848619868208) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 918844280247222324) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 1062952875682791438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224686305)) (node (node (lf 15033704606) (lf 11543085096) (lf 15033704606) (lf 15033704606)) (node (lf 119310502109321) (lf 950356289404665892) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 1062940782262845478) (lf 7315742763) (lf 7315742763)) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 1008893184392282140) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 846773496096096264) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 1153018272770555942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 43432789794827) (lf 107212987236382) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308986035) (lf 86865713987614) (lf 16308986035) (lf 16308986035)) (node (lf 2056415) (lf 846770197829599244) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1062957276816310340) (lf 2072701) (lf 2072701))) (node (node (lf 14228299922) (lf 1080943082922541072) (lf 14228299922) (lf 14228299922)) (node (lf 565315) (lf 1135019264605519936) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 7231862348601457147924) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 88255274414894044026257412) (lf 123156845821996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634004080183119200394) (lf 122608164356138) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930661) (lf 1098975076840013872) (lf 68727060930661) (lf 68727060930661)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 131953878499386) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738445) (lf 140753864646772) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 1071986464424575084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 107212047908880) (lf 5033271307) (lf 5033271307)) (node (lf 16040583345) (lf 4295393308) (lf 16040583345) (lf 16040583345)) (node (lf 9003002018649834406036) (lf 720654015100207116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1098981674580869162) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 1008913531397734458) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104749883086422042) (lf 102258474123304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 1098981672567603212) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 1153055660864077932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550660251) (lf 9372080975723843518480) (lf 12550660251) (lf 12550660251)) (node (lf 7822338331541218279556) (lf 1004392886252634124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1044938477575929876) (lf 7449944167) (lf 7449944167)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 15772115115) (lf 138551887888456) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 1153002877594271752) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182222) (lf 8560081973902582349860) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 15944059559941) (lf 1335360) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176731336846) (lf 918844280247222300) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728711) (lf 765699906978791436) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 882808892869345328) (lf 8523800691) (lf 8523800691))) (node (node (lf 9731940489) (lf 1008922877850550356) (lf 9731940489) (lf 9731940489)) (node (lf 9224218816401005428890) (lf 1135030259721961512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 140748226936846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1153061709118423230)) (node (node (lf 88521357615247) (lf 94568603549726) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532535098123534404) (lf 116010289201200) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282128667113555558440) (lf 103365100175396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 131956428636256) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101173905) (lf 8781388844198808289288) (lf 15101173905) (lf 15101173905)) (node (lf 62129856946225) (lf 1153049058962374692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112709673787525) (lf 17046683715) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124835161333661712) (lf 1135039055815114780) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1007709) (lf 8560027917512914272268) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 9003083061446384140336) (lf 8523833459) (lf 8523833459))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325087) (lf 927843783054721082) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 765699907515662356) (lf 1876163) (lf 1876163)) (lf 3195139)) (node (node (lf 303139) (lf 13690830888) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 1044951123033391140) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 103365502828586) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 4295295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 1153018270757289992) (lf 1990867) (lf 1990867)) (node (lf 16175177961) (lf 140750106181670) (lf 16175177961) (lf 16175177961))) (node (node (lf 87420906365067) (lf 900827138461597726) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 1080950779504132126) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 9002776796880513089548) (lf 1728667) (lf 1728667)) (node (lf 1711436586065690716) (lf 1071984267280367720) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1237015) (lf 711647910256951312) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1080987063388209216) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1153012774004375572) (lf 7315693605) (lf 7315693605)) (lf 3244301)) (node (node (lf 1026915284114751620) (lf 12482723892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 1071972721200316458) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1098976176351641650) (lf 68726792233005) (lf 68726792233005)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 13690830912) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 6272523563778688778248) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 140753864228980) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476770955) (lf 1144021517400522768) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 954865381221548060) (lf 16040419495) (lf 16040419495)) (node (lf 729159) (lf 8707502790911056789516) (lf 729159) (lf 729159)) (node (lf 68727329300565) (lf 8707908131370195288106) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1225005488064806920) (lf 112163272884288) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 105016045559963) (lf 954865381221548072) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353237) (lf 8707908114877520871436) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 15944730714125) (lf 426012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 140751649472524) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1153025968144105492) (lf 15638257863) (lf 15638257863)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 792721504474628104) (lf 16174932173) (lf 16174932173)) (node (lf 16175194343) (lf 846774597486788644) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217707533) (lf 13826023502) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055115281) (lf 1008918473160097820) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917878626533526) (lf 882793497290637324) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2105589) (lf 1098981674983522352) (lf 2105589) (lf 2105589))) (node (node (lf 97317584773257) (lf 1144046259834699888) (lf 97317584773257) (lf 97317584773257)) (node (lf 138551150198956) (lf 7527172396562072010796) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101304993) (lf 8781388847497343172622) (lf 15101304993) (lf 15101304993)) (lf 17249067261)) (node (node (lf 8191075032088930599054) (lf 109961766567966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 116011631378500) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1062939682751217700) (lf 15638257865) (lf 15638257865)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 139654083887216) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174882961) (lf 8560036922513145774088) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171696) (lf 6494019617145101828134) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 918813498284261508) (lf 4295254044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 86865713889310) (lf 16174686353) (lf 16174686353)) (node (lf 1007643) (lf 1153011673955860492) (lf 1007643) (lf 1007643)) (node (lf 16980599019) (lf 8707746006181656166450) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801122323) (lf 711647907975233552) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325151) (lf 8265096210403906191418) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 855771900063236116) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 1351843) (lf 16107044904) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 140752454975524) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 1098971778305130538) (lf 16846282987) (lf 16846282987)) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 116553870016540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135043605) (lf 855787292420718600) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177905) (lf 846773498377797674) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671497359) (lf 1134996726899245086) (lf 10671497359) (lf 10671497359)) (node (lf 1564851) (lf 954849988058808350) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 7231916387398939181068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224768189) (lf 1099008064067895404) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1237139) (lf 774698304234946576) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 8855446073854818779212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153014973027663892) (lf 15906709733) (lf 15906709733)) (lf 3293455)) (node (node (lf 1324114368224616482) (lf 13825065012) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12249124504285601153036) (lf 122608164405296) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824868412175078228012) (lf 127555966599272) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 16107044928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322848423038629232654) (lf 8707493781512778776584) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298226494919463764140) (lf 8781397866791225835556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 109955995140124) (lf 12819161231) (lf 12819161231)) (node (lf 778263) (lf 6493920523659648335884) (lf 778263) (lf 778263)) (node (lf 16980549875) (lf 1153055656434892842) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956877) (lf 139651063988288) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393259) (lf 116553870213160) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 1153051256375050252) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 1279072873654468620) (lf 13690830876) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503794375) (lf 103364025901076) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 9003074038853966594068) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 123159127523406) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181585) (lf 1062937482117349384) (lf 13893181585) (lf 13893181585)) (node (lf 17114718443) (lf 1044938478649671716) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017446539126980612) (lf 15033983072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 1008919572671741980) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288969) (lf 1098966279404814348) (lf 6510288969) (lf 6510288969)) (node (lf 2105577) (lf 8707746005082144538672) (lf 2105577) (lf 2105577))) (node (node (lf 6493974569610265067656) (lf 94567664025616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564735) (lf 102258876825652) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 1153014972625010702) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249067233)) (node (node (lf 8191210140077751713934) (lf 123155906297886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564270277) (lf 134155385176180) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 765703206855852070) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 86865713807388) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080977173958426768) (lf 6494019600652427411464) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 141303419363565) (lf 846773498109362214) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401540) (lf 116559171977244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289668610479358230546) (lf 954849988058611742) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1810635) (lf 8707610877302113878028) (lf 1810635) (lf 1810635)) (node (lf 17114816699) (lf 1153052358436831282) (lf 17114816699) (lf 17114816699))) (node (node (lf 10182981059645083369476) (lf 79169132396560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028272) (lf 9372026955618059157562) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 1098966279941685268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 140751649685542) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 855780696961564720) (lf 15772246187) (lf 15772246187)) (lf 3506497))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879669927) (lf 139646432772124) (lf 11879669927) (lf 11879669927)) (node (lf 102762974726246480931749908) (lf 1098981672299167752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248952497) (lf 9002803834970951778346) (lf 17248952497) (lf 17248952497))) (node (node (lf 13892706443) (lf 138551552344104) (lf 13892706443) (lf 13892706443)) (node (lf 1564823) (lf 8855355976573503766558) (lf 1564823) (lf 1564823)) (node (lf 8389402717) (lf 1153018271025725452) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 1153029269497610302) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 8855211853688846254096) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 9371954912317672259668) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 8560081965106489327636) (lf 16443613413) (lf 16443613413)) (lf 3522833)) (node (node (lf 1368199) (lf 16912449588) (lf 1368199) (lf 1368199)) (node (lf 15906480331) (lf 129756533588076) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 17181409440) (lf 139104127639757) (lf 139104127639757)) (lf 3490125))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 113262180548666) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480325) (lf 140751649882174) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 1062977066146562152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 878288798419763216) (lf 1138699) (lf 1138699)) (node (lf 11879637135) (lf 1008900880973791260) (lf 11879637135) (lf 11879637135)) (node (lf 134704470204565) (lf 1153049057083326472) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1044938479052324906) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 107214866481210) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 9298167906335885885470) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369933) (lf 1044938477039058956) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 1153052359644790852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959676955) (lf 1080943082922835984) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 140751649439752) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 846774596413046804) (lf 15369543845) (lf 15369543845)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 116561655005256) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165199) (lf 720657313366704136) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574799) (lf 1153014974101405732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42332338626571) (lf 1597492) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071961176731369638) (lf 131948912050204) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1827033) (lf 1153002877862707212) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 8781451916583824146480) (lf 16443547861) (lf 16443547861))) (node (node (lf 11879456911) (lf 954875284275494988) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150620029098) (lf 954875276826345512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 792721504877281294) (lf 2089183) (lf 2089183)) (lf 141304358985967)) (node (node (lf 10551960982613777399830) (lf 16912449564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 116009618112550) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 765702107344224292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 131955623329876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16174915785) (lf 846766899026231304) (lf 16174915785) (lf 16174915785)) (node (lf 9372026984762366017742) (lf 8781532974780047196196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 1080987063388209180) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1843417) (lf 6567779557548658819084) (lf 1843417) (lf 1843417)) (node (lf 8523849851) (lf 1153049059767681072) (lf 8523849851) (lf 8523849851))) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 954873077803057204) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 140750105985038) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 123156108132496) (lf 426024) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595131529) (lf 1004399484933111844) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 140748629737510) (lf 7449960523) (lf 7449960523)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1080950779503951900) (lf 130304007577741) (lf 130304007577741)) (node (lf 942163) (lf 8560081958509419560968) (lf 942163) (lf 942163)) (node (lf 17248952559) (lf 882808892198256678) (lf 17248952559) (lf 17248952559))) (node (node (lf 43432789794823) (lf 878296495940796446) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089973376418857106) (lf 900806791724957726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826971) (lf 7231889365801174908940) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347548) (lf 1071964476071067716) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 116558232961156) (lf 1134986279256293392) (lf 116558232961156) (lf 116558232961156)) (node (lf 614467) (lf 1080977167783411776) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 8707601874500905631764) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 125905692565637) (lf 131952938975276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 950367284923760682) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 140749300826160) (lf 68727060930637) (lf 68727060930637)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 138550948364346) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480269) (lf 140753864745076) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 1099008062188847212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885804043) (lf 918841536031588368) (lf 2885804043) (lf 2885804043)) (node (lf 16040468623) (lf 102258876825628) (lf 16040468623) (lf 16040468623)) (node (lf 9002984002601856041108) (lf 6051171644292049518604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 140750106214442) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175837705) (lf 1080971125435793466) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124557991190806554) (lf 112155286732840) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305037) (lf 140750105968652) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 1153055660998295662) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 10603446300) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 950352989259120652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1062952876085444628) (lf 7047274535) (lf 7047274535)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 139651399532616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 738678308946083848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8707655926492527198244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42332338626565) (lf 1597504) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071961176328683662) (lf 1008916274136809500) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728663) (lf 792721504743063564) (lf 1728663) (lf 1728663)) (node (lf 8523800679) (lf 1044938479454978096) (lf 8523800679) (lf 8523800679))) (node (node (lf 97317584773261) (lf 1080980471888609364) (lf 97317584773261) (lf 97317584773261)) (node (lf 9224227823600260169882) (lf 1144046255204073512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 6125057700878335901710) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099197104318)) (node (node (lf 88521357582479) (lf 10603626526) (lf 88521357582479) (lf 88521357582479)) (node (lf 12101532535098123534344) (lf 122607493185586) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282160193960348811304) (lf 855774099891798052) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 138553498501216) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174915729) (lf 1153011673687425032) (lf 16174915729) (lf 16174915729)) (node (lf 62129856913457) (lf 9003074047650059616292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645356941328) (lf 1144046255204073500) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 761883) (lf 8707601870102859120652) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 1044938479589195826) (lf 8523833403) (lf 8523833403))) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1008908577555349562) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 792721505279934484) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 319523) (lf 13825065000) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1044957720103157796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 882798996190953514) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 109955994943516) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728659) (lf 846774595607740424) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 8781695105466144456742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956875) (lf 918841536971112478) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 8855274911780210950174) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1153014972490792972) (lf 2056395) (lf 2056395)) (node (lf 1711436585663037532) (lf 1099005865044639848) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2080563219) (lf 79168327188496) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 1144037459110920256) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 6494019607249497178132) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 125355399856260) (lf 524340) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153092) (lf 1098994318964588586) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630988) (lf 140749435043890) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 10994520700901422022666) (lf 13825065024) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854107422429315212) (lf 6493884492663606050824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 6494001601647080685604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 1335324) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 1008908577555300380) (lf 12819193999) (lf 12819193999)) (node (lf 974937) (lf 720657313635139596) (lf 974937) (lf 974937)) (node (lf 68727329169461) (lf 1153049059365027882) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225005488064790536) (lf 116561319460928) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 103916399648939) (lf 1144016568389681192) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 9003056020057410568204) (lf 16980353229) (lf 16980353229)) (lf 9445872510601273245884)) (node (node (lf 1279038238836817932) (lf 12482723868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 950352989393338382) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 8707745989688981749780) (lf 15638257831) (lf 15638257831)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 138552156323916) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214353) (lf 801728703729385480) (lf 13893214353) (lf 13893214353)) (node (lf 140203907735759) (lf 8707664933691781955620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217805837) (lf 14228676692) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 1080976068271767580) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 1044923083876270092) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 140750106263600) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805715081) (lf 9663905808) (lf 10805715081) (lf 10805715081)) (node (lf 16912982202) (lf 7822338316140471222316) (lf 16912982202) (lf 16912982202)) (node (lf 17248821465) (lf 1153011674090078222) (lf 17248821465) (lf 17248821465)) (lf 141304359002353)) (node (node (lf 8191210140627843104918) (lf 112160789856286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638012103) (lf 127557510103144) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 1071946882005975076) (lf 16175145189) (lf 16175145189)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3359091) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 139654889193596) (lf 103915460059277) (lf 103915460059277)) (node (lf 16175079569) (lf 8707610875103090622472) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662138928) (lf 846770199574429734) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7527046280383705464964) (lf 4496818204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 900806791724859422) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608356753915930) (lf 6272640659568023879692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980598971) (lf 1153049059901898802) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465157) (lf 79167521783824) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325151) (lf 8855446063959214129210) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1044923084413141012) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 1368227) (lf 16912449576) (lf 1368227) (lf 1368227)) (node (lf 5167996939) (lf 950352991003951142) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 140748898172970) (lf 16040943819) (lf 16040943819)) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486540) (lf 123151745089564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 1044938476770623496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 7231916403891613597738) (lf 17248952553) (lf 17248952553))) (node (node (lf 113810124972175) (lf 1135014319085289502) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466535) (lf 1008893184392560670) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 8560081960708442816524) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 140753327587436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671546503) (lf 6862963493724590800912) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 9298167931624653324364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 6567833605142233874452) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 10847144904496058220550) (lf 14227767348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939107644646129676) (lf 1044957720908464176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623227781164) (lf 129754989854828) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 16912449600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339945998) (lf 1152998479547695112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007367613317292) (lf 1153012775078117412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 1597480) (lf 13624500363) (lf 13624500363)) (node (lf 16040583335) (lf 112155286831132) (lf 16040583335) (lf 16040583335)) (node (lf 974919) (lf 846758103201513484) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 846774598292095024) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316511015049) (lf 918844288233209928) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 123151745286184) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 1153055654421626892) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 13825064988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 140751649538068) (lf 13490512007) (lf 13490512007)) (node (lf 1071984270166769830) (lf 1153051256911921172) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 131955220676686) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079631) (lf 1098966279136378888) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 1062952877159186468) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098442) (lf 16107044899) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416572945) (lf 1080977167783411740) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 140748226920460) (lf 15101272277) (lf 15101272277)) (node (lf 2105561) (lf 9002893910262034235440) (lf 2105561) (lf 2105561))) (node (node (lf 1204243) (lf 9664102416) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 1080966172666970164) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 846773496498749454) (lf 843877) (lf 843877)) (lf 141304358904033)) (node (node (lf 123705863954577) (lf 131951999451166) (lf 123705863954577) (lf 123705863954577)) (node (lf 15638012101) (lf 17181696160) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 792724804620124198) (lf 1925227) (lf 1925227)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 900806791724777500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327248) (lf 846770197561163784) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194349) (lf 8560081975002093977638) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 116561319460892) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 1008893184392364062) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056413) (lf 1153012773467504652) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 1153055656971763762) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 900799095143366672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028272) (lf 918844280247222336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 140748226986004) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 29140078370853) (lf 11543248940) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 950356289807319082) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1044931881311469616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881))) (node (node (node (lf 900799099506311300) (lf 1597475) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243179) (lf 837764092583575580) (lf 12819243179) (lf 12819243179)) (node (lf 119311307415701) (lf 140750105935880) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 1153018273038991402) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671480967) (lf 139651063988264) (lf 10671480967) (lf 10671480967)) (node (lf 1368215) (lf 8855364983772758523934) (lf 1368215) (lf 1368215)) (node (lf 6510321693) (lf 8560090967907697573900) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719037) (lf 1153051259730493502) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2080612379) (lf 1080943082922737680) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 9298240000213807661152) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 8707655917696434176020) (lf 15906676933) (lf 15906676933)) (lf 3293461)) (node (node (lf 1892519) (lf 17046683700) (lf 1892519) (lf 1892519)) (node (lf 13758980237) (lf 129757338894444) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639725) (lf 1062953976402378814) (lf 139104127639725) (lf 139104127639725)) (lf 3359055))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931085) (lf 140752455237700) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 1071984265401319528) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 878296495001272336) (lf 1006739467) (lf 1006739467)) (node (lf 16040468647) (lf 1080958476085461020) (lf 16040468647) (lf 16040468647)) (node (lf 9003002018649834406084) (lf 9003074032256896827400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 1062952877561839658) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 900827140340645946) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909018) (lf 9371954882630858309662) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 1062952875548573708) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 1153051262549065832) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671579283) (lf 1143993478645547024) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 116009215295500) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 8707664924895688933396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714383) (lf 6493920521460625080328) (lf 16040714383) (lf 16040714383)) (node (lf 69826438324303) (lf 6567833613938326896676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932939) (lf 12483584058) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071953479747289230) (lf 138546787123228) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777863) (lf 738678309214519308) (lf 1777863) (lf 1777863)) (node (lf 139104664461525) (lf 9002812845468741419056) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 1135019269370642508) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029082) (lf 1144026463994478632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 103364831592462) (lf 1826975) (lf 1826975)) (lf 141304358985919)) (node (node (lf 10551960982613777399822) (lf 17046683676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 116009886548010) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040680) (lf 792723705108496420) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758963857) (lf 7231862342004387381256) (lf 13758963857) (lf 13758963857)) (node (lf 1974385) (lf 1153029267752779812) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 17046683683) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333661736) (lf 1135030259721961500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777865) (lf 846766899294666764) (lf 1777865) (lf 1777865)) (node (lf 8389615731) (lf 9003074054247129382960) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 12819325087) (lf 954875276826345524) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 1153051256509267982) (lf 1925349) (lf 1925349)) (lf 1157564759124345056)) (node (node (lf 123156108132496) (lf 12482723880) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638143177) (lf 116011094540324) (lf 15638143177) (lf 15638143177)) (node (lf 7449960491) (lf 792727003643379754) (lf 7449960491) (lf 7449960491)) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 1144001175226662940) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 8707655911099364409352) (lf 1745107) (lf 1745107)) (node (lf 16175194289) (lf 1044938478783889446) (lf 16175194289) (lf 16175194289))) (node (node (lf 9961376916589078724614) (lf 878304192522305566) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 918821190502875166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 8560054939110678544396) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756268) (lf 140750643232836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 116558232961156) (lf 1143993478645252112) (lf 116558232961156) (lf 116558232961156)) (node (lf 1614019) (lf 1008922871206674496) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1153011674492731412) (lf 7852630117) (lf 7852630117)) (lf 3178765)) (node (node (lf 94569074278532) (lf 138550008840236) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1044951123436044330) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 103366039699506) (lf 68727060930605) (lf 68727060930605)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 139650460008506) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 720652915320127496) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 140753327358060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 1080971122617221136) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 918836583665713180) (lf 12819194023) (lf 12819194023)) (node (lf 9003002017000365523092) (lf 6493893502061884063756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 8707746001783609655338) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224988445433233416) (lf 1144021520219095098) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105016045559987) (lf 116553870114856) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 8707745985290935238668) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345000124)) (node (node (lf 12550627467) (lf 327708) (lf 12550627467) (lf 12550627467)) (node (lf 8412670170696942895236) (lf 116011094343692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1098981673104474132) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 13893214409) (lf 747685508200841224) (lf 13893214409) (lf 13893214409)) (node (lf 16175194347) (lf 9002803831672416895012) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 13423370312) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 1144024264971190300) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 801728703997820940) (lf 1827015) (lf 1827015)) (node (lf 17248985321) (lf 1062952877964492848) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805715085) (lf 1135030262339436640) (lf 10805715085) (lf 10805715085)) (node (lf 139100906021037) (lf 1144052852273938472) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818524) (lf 846766899428884494) (lf 193520556818524) (lf 193520556818524)) (lf 1153061708313116862)) (node (node (lf 105014166282383) (lf 102265185058846) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512069) (lf 14161510560) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 882795697656070180) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 139653010145376) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079625) (lf 6494001586253917896712) (lf 16175079625) (lf 16175079625)) (node (lf 62129722695729) (lf 1153051257985663012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 107212987154460) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 86864908582942) (lf 11879686289) (lf 11879686289)) (node (lf 1007691) (lf 8781388846397831544844) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 1098981675117740082) (lf 17114833147) (lf 17114833147))) (node (node (lf 29139004465171) (lf 138548129792016) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564831) (lf 1080966172667019322) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 801728704534691860) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 352291) (lf 14227767336) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 1062965521542905892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1044928582776586282) (lf 15906726091) (lf 15906726091)) (lf 3506491))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 112155286634524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 8707664918298619166728) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 1153049059096592422) (lf 17248952557) (lf 17248952557))) (node (node (lf 87420906365063) (lf 954870333990141982) (lf 87420906365063) (lf 87420906365063)) (node (lf 1387172460461703188) (lf 900806791725056030) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1663131) (lf 6567833600744187363340) (lf 1663131) (lf 1663131)) (node (lf 141304224768245) (lf 140753059151976) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 2080563207) (lf 79169132494864) (lf 2080563207) (lf 2080563207)) (node (lf 46734412161093) (lf 1135039055815114816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 846770198366470164) (lf 7852564517) (lf 7852564517)) (lf 3326221)) (node (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 140751649718314) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016382146554406048989228) (lf 104466222415934) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383522) (lf 14227767360) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1695823) (lf 846753704886501384) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 846768000416923684) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 16040583339) (lf 1080966172666970140) (lf 16040583339) (lf 16040583339)) (node (lf 729111) (lf 6051198665889813790732) (lf 729111) (lf 729111)) (node (lf 13724904574675183108148) (lf 9003074050948594499626) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724190736521) (lf 131954482479168) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648923) (lf 109955995140136) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471756) (lf 1153049057351761932) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 524316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912860231) (lf 116009215361044) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 1153029266679037972) (lf 16040911047) (lf 16040911047)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 139651667968076) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101190345) (lf 103364831543304) (lf 15101190345) (lf 15101190345)) (node (lf 17114734831) (lf 1153019372147982372) (lf 17114734831) (lf 17114734831))) (node (node (lf 80999653353768227677749252) (lf 15033172003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 1135019264605519900) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288981) (lf 1062937482385784844) (lf 6510288981) (lf 6510288981)) (node (lf 2007273) (lf 1153025970023153712) (lf 2007273) (lf 2007273))) (node (node (lf 11879456905) (lf 86871082516496) (lf 11879456905) (lf 11879456905)) (node (lf 138551150198956) (lf 8265060173910305767468) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272225) (lf 846767998940528654) (lf 15101272225) (lf 15101272225)) (lf 141304359002337)) (node (node (lf 8191210140627843104910) (lf 113260301500446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512009) (lf 129756533358700) (lf 13490512009) (lf 13490512009)) (node (lf 15638241481) (lf 1098968479770247204) (lf 15638241481) (lf 15638241481)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884139) (lf 86864103194652) (lf 130304812884139) (lf 130304812884139)) (node (lf 1080987069697327304) (lf 8781397851398063046664) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1657386792527921200) (lf 8707628905994274553894) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 918828891648401546) (lf 109964249595932) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131953275011216) (lf 918821190502776862) (lf 131953275011216) (lf 131953275011216)) (node (lf 1827037) (lf 6494001588452941152268) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 9003074055346641010738) (lf 17114816755) (lf 17114816755))) (node (node (lf 46731190509573) (lf 774698303697944592) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028272) (lf 9298167921729048674362) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 1062937482922655764) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 1400995) (lf 17046683688) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1004399485067329574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 801737501433020464) (lf 16040943787) (lf 16040943787)) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 131948911853596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 1062952875280138248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314353) (lf 8560081977201117233194) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892722831) (lf 1144021518340046878) (lf 13892722831) (lf 13892722831)) (node (lf 1466519) (lf 1080950779504230430) (lf 1466519) (lf 1466519)) (node (lf 6510321749) (lf 8707655913298387664908) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180221) (lf 140753461805166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302679) (lf 7527046280379342618640) (lf 1302679) (lf 1302679)) (node (lf 97926681115943859833552900) (lf 8855446078252865290324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 846773496901402644) (lf 15638241477) (lf 15638241477)) (lf 3408145)) (node (node (lf 10847144904496058220550) (lf 15033172020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601103884) (lf 140751649767472) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091627) (lf 130854501482606) (lf 139104396091627) (lf 139104396091627)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 17046683712) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879339913230) (lf 720654014831771656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 6494019616045590200356) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 113254932676636) (lf 16040386703) (lf 16040386703)) (node (lf 581655) (lf 7231790286609372577804) (lf 581655) (lf 581655)) (node (lf 139104664576213) (lf 7231925414389403238448) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956873) (lf 954873085252239432) (lf 9731956873) (lf 9731956873)) (node (lf 102816351084699) (lf 131948912050216) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 720657313769357326) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 1279072873654419468) (lf 14227767324) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503843527) (lf 140752454844436) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1153052356423565332) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 138552290541646) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101190289) (lf 140748226887688) (lf 15101190289) (lf 15101190289)) (node (lf 17114718439) (lf 1071960076413943844) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017453136196747268) (lf 16107462768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446953) (lf 1008922871206674460) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368585) (lf 6125057699778824273932) (lf 14564368585) (lf 14564368585)) (node (lf 1908953) (lf 1153029268558086192) (lf 1908953) (lf 1908953))) (node (node (lf 3422724115) (lf 102264245534736) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 123151745286196) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 882808890587643918) (lf 876645) (lf 876645)) (lf 17249050865)) (node (node (lf 10805821584) (lf 138549069316126) (lf 10805821584) (lf 10805821584)) (node (lf 13490495625) (lf 1004393987374891044) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 103365234393126) (lf 7449976939) (lf 7449976939)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 918821190502694940) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069697294480) (lf 8707628889501600137224) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 132507192107185) (lf 8707655927592038826022) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43431850270727) (lf 123158389325852) (lf 43431850270727) (lf 43431850270727)) (node (lf 92487031319405306755432466) (lf 1080950779504033822) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 140750240579646) (lf 16846250171) (lf 16846250171))) (node (node (lf 10000416900) (lf 918813493921284112) (lf 10000416900) (lf 10000416900)) (node (lf 21475369008) (lf 1008918473160097856) (lf 21475369008) (lf 21475369008)) (node (lf 7315726437) (lf 6493992585651732906004) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 950357389318963242) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1062946279820984368) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 109960357789828) (lf 10939924496) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879669903) (lf 900814488306286620) (lf 11879669903) (lf 11879669903)) (node (lf 134704738771093) (lf 1153025967338799112) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 8707664936990316838954) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 918841537910636588) (lf 13892706439) (lf 13892706439)) (node (lf 12819161239) (lf 8265096195010743402526) (lf 12819161239) (lf 12819161239)) (node (lf 6241820749) (lf 8707664920497642422284) (lf 6241820749) (lf 6241820749)) (node (lf 141304224653533) (lf 1153049061109858372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378259) (lf 837748699823554576) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 9372026976508780085344) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 8781442893991406600212) (lf 15906676901) (lf 15906676901)) (lf 3375389)) (node (node (lf 26940786663461) (lf 12482773050) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 17181409363) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 140750240350270) (lf 130307900154029) (lf 130307900154029)) (lf 3408207))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 123157785346106) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 140753461993582) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 140753058922600) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2885787659) (lf 878304191582781456) (lf 2885787659) (lf 2885787659)) (node (lf 12819243151) (lf 102258474123292) (lf 12819243151) (lf 12819243151)) (node (lf 8117540287063797563540) (lf 1153051256106614792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1126034063570387122) (lf 1071960076816597034) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 26939175854093) (lf 918841538850160698) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957843482) (lf 9372026940224896368670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369885) (lf 1071960074803331084) (lf 8389369885) (lf 8389369885)) (node (lf 139104127525053) (lf 1153055660595642472) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579275) (lf 9298167898639304491024) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172896167502018) (lf 950349690724188172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1153019371074240532) (lf 1892455) (lf 1892455)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 131954818023496) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 8707529810309797806088) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 846773497975144484) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42334217674763) (lf 13087752250) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071961176731369614) (lf 139646432968732) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777815) (lf 747685508469276684) (lf 1777815) (lf 1777815)) (node (lf 1135041812513980628) (lf 855787295105073200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 97316510998665) (lf 1144026468625399884) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227824150619963546) (lf 1144030862041055272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1062937482520002574) (lf 1843297) (lf 1843297)) (lf 1153061709118554334)) (node (node (lf 10551960982613777367054) (lf 10603528222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 122606956314666) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 801730904363253796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 139652204838996) (lf 103915728511147) (lf 103915728511147)) (node (lf 16175079629) (lf 8560027915313891016712) (lf 16175079629) (lf 16175079629)) (node (lf 62129856946281) (lf 8781695104366632828964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 17046986878) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914660876304) (lf 1144037459110920220) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 761931) (lf 7231862344203410636812) (lf 761931) (lf 761931)) (node (lf 8389615675) (lf 1153051258790969392) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 116557896908816) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 1135023662652096564) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 738678309751390228) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 15033704592) (lf 524328) (lf 15033704592) (lf 15033704592)) (node (lf 14564270217) (lf 122608164306980) (lf 14564270217) (lf 14564270217)) (node (lf 7181262891) (lf 801734202898137130) (lf 7181262891) (lf 7181262891)) (lf 3522869))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 102258474024988) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728707) (lf 9002803816279254106120) (lf 1728707) (lf 1728707)) (node (lf 141303419347177) (lf 1062952877293404198) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9961593089371192508422) (lf 107212987432990) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412517) (lf 927828389891833886) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 8707628891700623392780) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756252) (lf 1062977068025610344) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14228299908) (lf 711647908646338576) (lf 14228299908) (lf 14228299908)) (node (lf 1630403) (lf 1080980466318344256) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 6494001592850987663380) (lf 7315693637) (lf 7315693637)) (lf 3195149)) (node (node (lf 125355869642914) (lf 139649520484396) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710733) (lf 1062965521945559082) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1062947379332612146) (lf 62129722466349) (lf 62129722466349)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 13422362688) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 6051162634893771505672) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 140753461575790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403029131) (lf 1135014318145765392) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 927843783054671900) (lf 11476983951) (lf 11476983951)) (node (lf 729171) (lf 846754804666581004) (lf 729171) (lf 729171)) (node (lf 64329148440629) (lf 1153029268155433002) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1225005488064806924) (lf 109964249595968) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 105016045559979) (lf 102258876825640) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 1153029266142167052) (lf 14832804045) (lf 14832804045)) (lf 9445872513899808129212)) (node (node (lf 837756402512576650) (lf 11543085084) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 122608164110348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 140750106034196) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 123158993305676) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 765699906710355976) (lf 15101190349) (lf 15101190349)) (node (lf 140203907735783) (lf 1153018272636338212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42333143965709) (lf 13691805772) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416605737) (lf 954875276826345500) (lf 35737416605737) (lf 35737416605737)) (node (lf 1630359) (lf 103364831576076) (lf 1630359) (lf 1630359)) (node (lf 17248985305) (lf 1071960077219250224) (lf 17248985305) (lf 17248985305))) (node (node (lf 11879456909) (lf 1135030264486920288) (lf 11879456909) (lf 11879456909)) (node (lf 12685099180) (lf 7527109346167288709164) (lf 12685099180) (lf 12685099180)) (node (lf 193520556818520) (lf 7231862345302922264590) (lf 193520556818520) (lf 193520556818520)) (lf 1148555359906676926)) (node (node (lf 105014031999119) (lf 10603724830) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595147973) (lf 14966816928) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 1044925284241702948) (lf 16175145191) (lf 16175145191)) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 138554572243056) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101141137) (lf 846767998537875464) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171752) (lf 1153055656032239652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774698310208405636) (lf 107213926793244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686381) (lf 837756396002148382) (lf 16174686381) (lf 16174686381)) (node (lf 614427) (lf 9002749775282748817420) (lf 614427) (lf 614427)) (node (lf 16980599027) (lf 140750106279986) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190509587) (lf 139647641436176) (lf 46731190509587) (lf 46731190509587)) (node (lf 2089151) (lf 1144016568389730362) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 103364831641620) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 417827) (lf 15033172008) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 140751649669156) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 113254932480028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327403610133) (lf 1153019370268934152) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347121) (lf 6567833617236861780010) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956871) (lf 1080971123556745246) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460461588500) (lf 918821190502973470) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2056347) (lf 846773496364531724) (lf 2056347) (lf 2056347)) (node (lf 141304224768237) (lf 1071986466303623276) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671546515) (lf 1080943082922639376) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 1144046255204073536) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 8707628896098669903892) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 1324080283297005574) (lf 13690830900) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124496039062568972) (lf 116011094638640) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623630434348) (lf 107764757299268) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 10994736873683535806474) (lf 15033172032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12322920488879339946054) (lf 7231754255613330292744) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 16040419471) (lf 1144016568389681180) (lf 16040419471) (lf 16040419471)) (node (lf 974931) (lf 6272559594774731063308) (lf 974931) (lf 974931)) (node (lf 112434676543674628493180980) (lf 1153051258388316202) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520417992845) (lf 138551552344128) (lf 88520417992845) (lf 88520417992845)) (node (lf 103916399583387) (lf 112155286831144) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 9003074034455920082956) (lf 794719) (lf 794719)) (lf 69827243663423)) (node (node (lf 1279072873654468628) (lf 13422362652) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893181639) (lf 950352989795991572) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1153049057888632852) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 116562057658446) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174932169) (lf 1044923083607834632) (lf 16174932169) (lf 16174932169)) (node (lf 16175194319) (lf 882808892064038948) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 15033172035) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1144026463994478620) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 1071944681640542220) (lf 5973385289) (lf 5973385289)) (node (lf 2007257) (lf 8560172052492199690288) (lf 2007257) (lf 2007257))) (node (node (lf 11879587985) (lf 9664004112) (lf 11879587985) (lf 11879587985)) (node (lf 16912982188) (lf 8855446056262632734764) (lf 16912982188) (lf 16912982188)) (node (lf 17248821409) (lf 846770197963816974) (lf 17248821409) (lf 17248821409)) (lf 17249067249)) (node (node (lf 8191210140627843072142) (lf 116558836432926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147913) (lf 134154579869812) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 140748495519780) (lf 16175145161) (lf 16175145161)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 837756396002066460) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008919579920498832) (lf 1153012773199069192) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 132507192107241) (lf 6567833615037838524454) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891447050372) (lf 112163272884252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 927828389891735582) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 846767998806310924) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 1153051258925187122) (lf 17114816747) (lf 17114816747))) (node (node (lf 46732801187861) (lf 837748699420655632) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369022) (lf 9371954898024021098554) (lf 21475369022) (lf 21475369022)) (node (lf 1925283) (lf 1071944682177413140) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 1466531) (lf 11543150636) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 1044957720237375526) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 103365905481776) (lf 16846250155) (lf 16846250155)) (lf 3473729))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488437388) (lf 138546786926620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 1071960074534895624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145137) (lf 8707655929791062081578) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671480971) (lf 131954482479144) (lf 10671480971) (lf 10671480971)) (node (lf 1564839) (lf 8855337962174994251806) (lf 1564839) (lf 1564839)) (node (lf 6510321741) (lf 9002803818478277361676) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 140753864458356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237127) (lf 7822194185559232315408) (lf 1237127) (lf 1237127)) (node (lf 117111747322053) (lf 9298167936022699835476) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 7231916391796985692180) (lf 15638241445) (lf 15638241445)) (lf 3457297)) (node (node (lf 1324114368157466630) (lf 16107044916) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13758980293) (lf 140752455090226) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873069) (lf 134153036365940) (lf 132507057873069) (lf 132507057873069)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 6051171642093026263048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574827) (lf 846770199440212004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 426019) (lf 1155085) (lf 1155085)) (node (lf 16040583311) (lf 116553870213148) (lf 16040583311) (lf 16040583311)) (node (lf 974871) (lf 8559955859918876213260) (lf 974871) (lf 974871)) (node (lf 16980549861) (lf 8560090987698906873904) (lf 16980549861) (lf 16980549861))) (node (node (lf 97317584773263) (lf 1135017070347386952) (lf 97317584773263) (lf 97317584773263)) (node (lf 138001260109995) (lf 138546787123240) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1153002877996924942) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 15033171996) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 116009483894820) (lf 13893165191) (lf 13893165191)) (node (lf 62129454227497) (lf 1153055654958497812) (lf 62129454227497) (lf 62129454227497)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 139651802185806) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174932113) (lf 6125057697579801018376) (lf 16174932113) (lf 16174932113)) (node (lf 16040911055) (lf 1098981674178215972) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 16107044931) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695639569) (lf 1080980466318344220) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777877) (lf 6272631652368769122316) (lf 1777877) (lf 1777877)) (node (lf 140753864818904) (lf 8707908134668730171440) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 10134659219) (lf 9664200720) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 139646432968756) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 1044938477173276686) (lf 876647) (lf 876647)) (lf 17249050849)) (node (node (lf 123156108132496) (lf 139648580960286) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 950352990869733412) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 1044926383753330726) (lf 7315742795) (lf 7315742795)) (lf 3162419))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 954849988058529820) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069563076752) (lf 6567833598545164107784) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194345) (lf 9002803832771928522790) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789811215) (lf 138551552344092) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824083) (lf 1134993975837786142) (lf 12550824083) (lf 12550824083)) (node (lf 1827019) (lf 6567806579146423091212) (lf 1827019) (lf 1827019)) (node (lf 9372081034555501134010) (lf 1044942878306795588) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 116558232961156) (lf 1008885487810871312) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 1080976068271767616) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 846766899831537684) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 116559775957036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 116011094589482) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930667) (lf 1071953479075741744) (lf 68727060930667) (lf 68727060930667)) (lf 3178821))) (node (node (node (lf 109960827576454) (lf 13087408144) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468651) (lf 918828887084204060) (lf 16040468651) (lf 16040468651)) (node (lf 121510330671253) (lf 1153029265873731592) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395719213236274) (lf 1153019372550635562) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892837519) (lf 1080971124496269356) (lf 13892837519) (lf 13892837519)) (node (lf 104465551376534) (lf 8855392005370522796062) (lf 104465551376534) (lf 104465551376534)) (node (lf 8389369941) (lf 1153019370537369612) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653501) (lf 9003074065242245660740) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 7527109330774125920272) (lf 3959660571) (lf 3959660571)) (node (lf 117111478853765) (lf 9372081019704308629600) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 9002803822876323872788) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 22542605918217) (lf 109963645616186) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 17181597884) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 1062957274937262148) (lf 139104396091621) (lf 139104396091621)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p31837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c927f8c51b1fe1417e2928175031206e282ec3d709e1416e2768412a0b31a742ac50578f0a208c4354f259e4a068a82ac3d708bd3f1e1a38fc6a037406c0d14fcf9f9e0d62829c14b032d401e26e84d5200d1f2e43287ca88e711841b68472a0a33ff41ad47db8fba1f6a827c8750fff213c3ff504d9e26412e2678198a0930b041ae50479e760d0c192832705c23fda822c5930b71410e2d98559208317d43688708a02b15dc0f34529897214a2244c5110911208607881c68f131f443ec887110461e244109015034540fe2618faf88ca3eba3c8c7dd0f213f861ab86cb03061f444388fe0a07b219443186e8a0770ecc25850398fa21f6443888230f1220840d184cb0a553f467e881a29f9f3f3c4374f178a4a0d2478b5009a0121e2281bc6d70daa156281ac4690daa1a1a7b1c4651ec540ce232850f091140c62328488a05f0ddc242502d88ca1212815c823104140a62e486571f7d409e7ff852aa04b05fc0cb50238582145c29690219042208c3ec835c8103148c1a986350e5901fe03f80090101407e29183530e514076286870ca0371e2443890198fa20d627c6c58f0ae23e3280bc34f1db9405624a852aa0271a6c35186398c7218f42ac5011869e1ca2807c6350e4d3f7e2308fdea01b1b1c373500b8c5618bc2ac50058a364012804c87110313f8628d8fe0a00f05d40d950058a5620644388fe18f1221bc7f050038fa60d5a7f1c5071fc5400678a8fff86ae3ff641088230fb13fee438886e9feb0d142928ff49ff3206478a4ff7845215627fac1751e2d3f8e19f8fe29fe707ec17f4ff18e363fbe43788710fa20d5a7f6c51f1fa53fae43288629013147419d81830345201e433880908ed1fae40388650fd53fa63738fe79e5e3c52404c85b10113cde23084b508ee3cdc78a4fe58a361b0c7e6871b10c621944394fe38a361b0c7e6886310ca1e2c4398fe18346127c38d4fd389863f4a7efc4771fbb202442d8781032d3cbe79788629fb7119435185d10ab13f6626886e69faf1a6434f85588f1f208c3c74fd590ca1dfa7e9c50d0e7e14e27e8c3570f123f3e43887d09f9b1b0c3734fcb8f1221c43be41dd807207727e4c50f06ee121a3cec06f0f3a21743ad45998b3212c27e3c6d90e513f162a98557028e0b8a7e1c04301ad3f0604880ce9f7f15c430a4fbd83aa0244129822a9f77072418182371ee91c4e13587129f73173c048825704553d267a487949f6f026427840d98af21c3206ac0d5001603627d9c1d71f653ed62e28fb09f67050c7ab4fb18116085a7d7c50909113eb61b083e906e93eae37083368e27010c06b8713066d0ffe2788f1107fe035a7d4cf610f251f9e40b87e69f4f3df43c94411880210442784fa584c21c1419b4fa382863e86021815c9f3f0ffc2784f9d8b8217c27cdc08701793e661b0847106e53e5e042810701693e560e4822f04253e4e32286109f2312f42584f8f875e16e27c6c6570b7120ce42c88329f1717243094f89831a062c012476790be1d9a7c3c63b0ab13e163d5874d03e507c60e5858d03e13e0e08382c29f031e7442e88578f6e0b0a3a4c749000d1efe2c4864b0b491d4e42c883c8e271c1c37a8f10871f0d94207838e881b0d842b5847106e907b60e8804903d90ff620683fd09e11a5e42e87be82b71a5c0ad875310ad1c2e38584db0e25215603184b0908b0d941c747e58fca211442a41e583a2011413281e48e8f17040e687468f4f1e9c42e87de9eff0b243b38f4990be1ee23a3c08707d21d1a420c1d11e911d1e2f688390e8e1e9c10b47578eae21027bec85d0f393d1e04383e91e8e08627bdc1d1009a160c0f54f798aca0d8401983e906ea1a4c2f84f77907217b23d0c79d0e8e20bc2d2474d8e9a1e82416c5410eae20b2214c36700c610a42ca83a09eeb170410a4f738c223dc62e585cd09e13dbe1628f6d8f3a21743db4f6b810e08c410947c18f3e1ea642f87a88e9f1d3c3e04f699ec21d927b3c365009a160c1c54f6586ca01342c1838c9ec712fc245477b839607c20acc1590ea71d4c3bd4f6190ba1e9a7afc5cf0c293d7641f876b902e1daa7adc7691eb321643f14f578d060b8a0fbc1cb03ed3d560e881e49ea70744026858303d13d4641e879790b21e5a7a7c569006a07827a6c5d9013608aa7a5c1430d060c4c1714f498b021a0c171800d03d920a63a688290a813d1e2f6861b8f4e217441c46178c2e151430d41f3839a01540f94f4590e21e227a1c57b0e11362671c82eb1b11174e02985d29e83147c23284bb0961311e10281fd188d3cfe28f84c30e8614e21dfc0910492033a1d7c3bf075e12c279ec5d10c853cee36e86db0ab13ce60c380248ba7162c0fa45d18ba617442784f37903616b643288068b5716b429d85aa9e6b202442d87809e6713ec0ca85291e631dfc797c865103520061e883ec87bf0f7c21547598eb2200224cc49f09321c6a796c6d3043a0cb41934f2b8db21caa794c6d30e213c9e36c868505c53c9638d878f104621da791c17f06093c862ec84f086470c5c04c822a86430c8c27783209e3f16242e286269e3b05bc0c281b88bf317e430485589e3702bc0874f198bf6182c2ac4f17831206ca78ac517096a13d42954f1389ee0fb2788c08f012613c2787c1c903b9305e78780310056305a787ccc700523112786c04301a1) (ReplayFast.packedGroup 6 0x3fa639c907e9fb70fe42784fb18c46105a7d6c74b0ed13dd60a590329ed701f401e804109153d3e01e8041090d3d1e0bb805d09613cde1c0902c9e67052c2454c478af21afa4bcc171004921c62f183eb082e1fec3f948658b5e410a42fc69b1fb51216232848490bb159c7a3485b8a02421242cc4f91fd1214e28b90388f13145c3c4484f8a2e3cca423c4f51e6d1d1e11c874690870abc4bc41dd8ade077241dc1cb1f6120de2b38fac9057080c62345d3840e174a413c1cd1ed5208e0e68f748fbb07247a741a58a3a06920f7c1cb03dd14be28b852e85b7073c16d42dd839e0b7216cc1cf05b1085e0e68216842707341094219839a086210ac1cd0429086e0e6821a86e30d841b8437386c20dca1bac36106e907860e481e08833146420c447788c211da23cc46108f114b628b852c8e37146c38d41a18a3a06820d3c51d034d1c7628d871c8e33146c38c47218a361c8220fc519083d107628c841c882f146420b441b8a32106a0efc1c903bd1f1e3ee87c689a7208c269478590461e123a5c8590e951d7e42c875e8e93217c3a447e190be1f823cac85f0f291fde42f883a8feb213c3fb47b5909e1ed23bbc84f0eed1f1642d87c48fdf21943f747f190ca1fd23d9c8650f6519fe438867e8f9f21c43f847c990e21f223aac7cf0ea9205e3e78846902b1f3c41b47e98f9e1fa23b8c8170ee11d8640b87608a8321742a0481390ba210a3b7c85d0edd19fe429867e8a83209c2a0481190561502269c81509a51fc640884d28fdf204c26943d58fde0f523aac7f107a9001e3aa80068e971d2c00350618d96060c83050d18b1607d60e581f48a53145c29441a38a3a068a867c01b05c540be25e850f205d1c7e28d871ea0d71444835440d806e10327dac1cd1f693d5e0eb8f569e57148c79543df8a420f7a793c1d71e4d07ae0e881ea870f0d941c3438d86ca0e32343c4690d0d0c8e0ea8322829311ac0a441e783a2079a0f4c1d103d114e628f8538891b1194246448788ca121a245c46509150f861b483e087130d941c4438b86ca0e2a1d0c367074108ae0ea822a88571484215472f8a461cba393c5230e4d0b8e0eb82e2836f14940db41b18a4a06c20d9c525036506d629281b48e53148c394472d8a461cb282fc34520bd41a636690689f7307547dc4f4d83aa3d3278ec5251e3943360208076a19705d41a681b98a4a06e2864c3990961431e00a8162a18b131439e90c38b6e1afa860c03b00ed42fe099807ea17b0d44803506b88ca1a9483550bb8d4a1a7480550b98a42201e1cb84b08fc71a4c40347538bda1d4c3f150b78a0e4092853c693214d42d643587f990461fe2403c4610a0e201a859c80d10d542c60bd8196a15f15dc2dc50ad8e6e41fa855c6c30a0e1b9a403c6e702ae201a3f5c7eb075103b62f18ef281d303a40768024a1531cec83f50a78a0e4212295c5170a55218e43288630dcd427e22481bca02b07046f14fc783a240524f1c2bd1d65122684d89db13823f1c24489d9214e278c4f35099876a01fa4f1c17f0d960cf44f0873f13c60af47f8849f203626a41a6832f1db9403e0a5903098e31b44367855893bb137427787108913276c7e3873d0912128c26189e1214e1b3480747ed90b61fb2244c73d2132276c7e38489089a429c4f049399fae1afa2fac5ff0be912264ed8fc7214e42a44f389db0e7a0cf44f0909f13b605fc4e08fc708a6111c03f832f127212244ee834d18e124e615d8938a1533f1c4ec50a793b2279c813c33d0d96409c2498ff0a14b42541aa50a3904a40943c3c7dd0f0d4286197870ca13f143484b45f58bea156284ec51f0a1a1d0429c486f90e2146c437871aa04f13ec28b833d204d426e366834f20d142663668523201d423e27d86cb02fe0d04802d0051e4b12542498f24a0f71b34808c52320213f4e2928353036511d623084749f8f41ec4ed908f0e7e14340cf84c3212e147c7e981bd026e42647e389e6a133270419f89e3057a0d0c75a4485890a40bc1be8614a12f147c29c897788a606f24bac4b10b2216e24b8c06918d112264b889750912141484b83548913052c0ab848912ed406e28e901aa12f065c84acfd50fa5424e1c983aaa11f423c4f05091897e1222847d07b13b6422483689e69fbf14047ef508d8b2212c2845c36d0751422627d817b0a3a0cfc3c48356a10f055c0cb508582ae3f7a3a8c007102e1d42395c6d30e55420e19f83568e570d2c395507f8a463f1a3bfc81b10ca1dfc0cc507ba0f641fc4d450819faa1dd2406c82310191de63ee8778a0ff143439f851f09863f4c0dd89db03121b4c1a2905f02ea24e483f82d513820aec28f80f701fe2fd427884b106d2420422083b3076a0f847618c690a8a155c10681e71c5d42064e0807f13ba31a283fc9c112720aec06d844d13ba04443ebc777109e1f5c1ae4c55990231241008c548ff721c43fd4979857a0aec4bc49dd80d2277283ec03b019d41ee83389a88e57148c395507989a213240cb507785d2065a244c465091140be232902e9f9311947e4472b8e6618d4395484d909e213283ac5130c061c22839c5af0d7d41c625886bf0b6e0e82837c5130e1141b6369834720d141ae1be8484a0d3148c398872889131a8424450678692417c4108ff4a0cb144c3874fd18a3a3f42831cfeb0fa541861a08f258a36)) (q (ReplayFast.packedGroup 6 0x169c934c8150f491ea604587a905853ea67d48216a4cf131403e526580660dc47ad80b6a4c708bc930c02b1e1d3d462b4925f1ea217b2902c5892409496e043925aa40b158c902925f80623c3a92ec3bd1ecd496e2e282c70f531ea410b4f6d80aa162c1638f6d03e9496629d853f0bd9495e3f48762a4ab021c10b525381fe417a90cc03b022a4862928c5c90c21448e25f851122454436289910c988f15c4623524f8972483a926c4b90a5d492e31192490e32124c24d852b2272105a924c87510ee1ffc8158417092214aa923ccef1c4e09047565245808215d41e1838a9c0b173c2be82510c29377e7048ddf0c9a3812921c24f008a035a920c251244548fe426881ea47b14442898844a477003c00e80ce989b15ec2bf870a988331041058205041e30fa620cc41041a08046264e13a4763aca620ce13188148ee720823b1a1536fe61b8dbf03fe36ba919c03d00f948c69198e40965f2cbc9188ce1046e3312918c23924612cbe6828e3b046a3a1253dc201040a389a4b9c97314f602bc59752398afa07a264ec035007200c464e523786063a2a91ac0af022548ce68582351d152a362c081e692ff2a3405980ad12fd2a364ab80b1151948c61208e1ea45f01147aa4f438baa3ef2352c5110d4a3d0c816522d82fe216a915c77f0a55367e1738d9ea45338bc668823f1c99489e1818dd2a44b08dc6aa4e13840e384a911c57d03cd48868e88f0e833b142425d85388327064c265819c8bff14442ff86a50e11487e20d84c70a55487627b852aa437011c90cc08d01a1413640d87f11faa13ec8265217884a19ea90ac0490919484e024804d090d48460968cf8a37746ec40d520f89f214aa905d02d241640c2906d031205a050c905c04b02b90c9e26d84dd064d48262288f669f9312f47e44f398086011c24340e9a3f203a40b9d1f9036e06d40b98f38a40f03ac0778024a36b01148da52058b4e480e40a879aa40306240da51ff89ba3cb28fec4a7095e0f328fdcde51a9e0b946d451f9830a05bc0d951f78d26211a8fad16f06e147ce10e8272a3e3144c8f7c60f0e1d47b62d3806f23d71d8441a51e9884a116a8f3c03b01a147961e8841aa3c7055c6ad504ba0960fc28f0c6050e1d477e10e83209f630f441c98fb0a3b7178c8ed51dd815e14140cc51db8d8e1ba28ecc5530c29475e1f084f0a3ab134c43551d38bc60f4487651d18f2e1da28e7c5e90dd147268e491d1239e39c28e8c22f047633828e7c23519dd472671391c91c3d4736117823d1d09472e11b8eaca39308c466250c78012431a8e3c049238b16040f451c38c0a09ba8e0c04b108946fe264852aa0770f1481d51bd896a12dc51251bb8fe20fc28dcc1cd045e07728dbcef71d9e0b9c72051afa35e37da0b3c1670a5546d62be826903d146ce1b68474a363022c10951af9bca0b9c6d451ad843a0c9a8d5c21d065146a61128558a34f130429c4d23874e38023d4c7a90f7132260bf8507033130766448c1d0216348a858c4fb2161469603f8c1aa3471d5c2f651a18c36085a8cfc17f0331467630e867a82cf21bc40c416182ce00340b0518b8a02462c78a519b801601e28ccd12f10c23f328cbc3d10f9e1df28cac045019d0f5641483d4a3270a3c0dc51918f62085a8c7c42508b9463636187e2a317206c7ea90b0a313016c8604f498ff63d228c3c6350e5946160348110a3071a4c80651818b1e40da8bfc1f9004945f681b8726a2f7060c1a086cb200945e602281e8a267037c899841a845308a4193517781be04328bac0df034145ce81b8728a2e3178c53f516f8fd21e6a8b6c57b07151fae0ab87eaa2d705ec0d15169874212c28b3c1571b1d459636387cea2c71df47a287fb226f44dc0d051618afe0e1a8afd0b122bb3cc4295515ba05614aa8acc6030bfe0e2a8abc08d019d455636c872ea1d33f547f590e8a2a713341f8515190d6453e815852ca29b0f443e74389808e0e228a5c0470afe0e328a4c39321a52ece5cf8ba304022eca8a3c1b9228b03dc07d8024a28744843884f778a823dda86ac73121a945061708686a27f1d54003513d87ae10aa89dc583108944e63ff881ea26f127420c51358c46107420d849d2267133c0d05131872e116a897cffb0ff61b0c311871909361072896c5c90c2944ae3ff88750e3d44a6023838aa24f0234069512582ea0d340d951238d4240b2890c4eb0825447e0208078a23b12f4351837d2059446e1a8872ea2331fd43c1511780ae01e288ac01502b9444e1a991118db21ca2887c7ff0f19443663884f0a2171b0c38c51098b3a0f32883c043019d44162668718a207134438d507b844e0c9a39ac73520f544062de855d0b4e17b43fb8830a01f006c0ae45d18d12403a213c5d1084e0f8287fd07318e21c3287ec393083143ee0208388a1f30f6427850f7811a035a4bcc17712f143d637a84f0a1e713ec295817b21e320647a281a090171fd440550ef88ea16b440d852a8fd713f41b687eb08e943b620b864f0eb31d6442850eb8d861c6a874d0790dcd439e2f18650a1cb0d4c83450e3902a1692870c57f07153d261c9841c85973c3c7a482caa1bf133c20c50dd8ac63c3a408c7511021436e2ba838aa1b3141c80650d78122035a86ac6cd0e4d434e1e88416a10b0fac26686e8a087012c1c54fad9f5a02e281cc0f120bd) (ReplayFast.packedGroup 6 0x40b29d2c14b21610686401879103414e8e28385e90f9a415c37453a18a9a184a9cfc66f0c2d42561ac909503314e7684a8356a737293c15e89d2871310141c447cd8a0a02cc0cc4159827a0562269c4d30f994bde2b181e0a5e32afc15e8a7092df0b0497b484390864bc4977896e82b305643e15399815a06629cbc2b706b94e5679c80d0a6a30fac9a886e286ff0dfc7a78f392426013a8a9c5e30a0e02bc0cc87830f0e1fd44369152a72718e49aa511987a244641f6539189fe40329c7c6c725ee1b9a9c6c3331bd94e2e7ff920e87030e0462a5389902e1e6a9c3c63526a91d66329875908394af615b92bca70b1084258538387ce1ba29c0c3331bf142162819084a6ff18dc33d537d9bc630f41048db6a2c7037c1e8916303314dee10e8270a6f310a42585377a12a0d729bac33b069e37b29b9c33f068637f29b8c2bd06b94dbe2f18ac2a6470d1c991536d87a210629b5c24f26154da61a39154a6cf15ec1c353658a06473a9b1c74d0ed14d8615b92e08bb317641f043f3a16a0fca9afd35107e54d7617a84b0a3c31d048f0535b89763ce47d7535992f242e29abc7670eb94d561a7872ea30f0d3c8c3473b8e76461a9a9c5e707e14d461b5868918a94d3e1a7872ca69b08bc720534b87a24b3a5b5c5d300a61e725abc2af06b92d2e5b58b4b067e2d5a5b5c33b06822daa9a4c04526114d1e169866d04e14d16272842aa63f150c98f5343886e04029a0cbd1173a0b945fb533f939a01a44a3513b809a44ea99ec36d14094cee0348c7ea67331341c3430b809207aa0e7c1cd039e0c2a99bc04924714cd60a182e2a667152c2ab86149f5f12ec7d790e124954cc62f382b9016233d21efc64107bd39ae1cd8e6aa3b3151c8ec532f9e9a13c21fac1d103aa09b21f7c3ef098e0fd2993d3270af613c436e8610a1b70eec86d532d83f20bfa995c14306494ca617982a0a64f15ec2e68610a64b15f40f553238c824552990c5cf0c214c7e2a68610a63b037c20c531b80ae01da98cca4706da28aa98bc2690c2d4c562c0825b22f14c4e36386c316b14c467078de30c96381a987c2630c2d128e25184f0a61b151c2a98610a2cb14748b2530b8122034a984c58103d50e7e1cf842aa60f08741535305843a0a8a981c0fd004947ee17891faa6033cbc80645f78bee15625f9c2a917e60a9a97fc5e901620fc2898d131079947062bd91c0a5fb0c8417982a2a5f710ac1cb845ea5f317a43724485897a121297bd06306b14bd629b8deca5e70af41608936a5e3210c15a89c0a5df0af415b89c0a3571b4c8d55153a2a61ba2976d2e71be5454e2649152a5d7178c37252e99bae14dc75952e78a6e3bca972c22b0a8a07a2971c36708ce12c2970c5e70ca14b7e06080c700494b7614282810e5d019607781f900c94b6e68d82e719fd39ce739823f04623a32739ceb9047239ca96cd22303ce160438452d785a2198c15352d59d523ac42388d74a5a711c477b406587360192968c057007601ea967c46109fa1fba966c8d911b600928b2c18322c90f7e07c83de91e323c44798024a4030d2490051b382ea0d340db4f6d89fa46ca7a8c2411ea125fe1028f6c92e725fc4b951db8a06476a04bc4d9012d216634988589a9b173c6a652a5826a4a92931c23124a9472e10492628cff08bc8e5446388c619fa3aac3630ea93f8e0bd8fe28dd715fc37552438122490a962c03f1ea93f4e0ba8fd283bb07240ee4837806620da7a5c1d71e9543be25a84f521dd492e25d92c4a0d712f4835518b82ae462a802c6c3067e40127c8c529103e213432a4e6b88ca3e42213c4f1012f025c213487187a2140c4384e47a14e13443f14e1983121494369851309e1385e1e890fc99031b2c9254c6381ea115262ac4bb0a1240b2628cc5118aa081c1068e1898a3320473581ff1c8d20ae6208c631056385c1048c50a5970d04964c71b1cb7127c0d14e2989ee0f448dd8f1498c731046318e2903fe396a3bfc4f50efe3c52963c4bf090d353612586149a8f35341738d468b97494430885cb0e4d4b1628484868dd7120c1c646e58dca132437552bd8bca1942804c52d20120692318cbf1257a2f821c7c0470af60e3a316c6310c5a15622e9c1cb0ba546260939188a587016c03b52c18252033a95fd2030b494af61178bc6a577003c06b4bfb97f62fc411e8bc6a57315dc8bc52b7824a070a810d0211e294ad62e2821485bb19f416e52b3971e2f1c11d8bf0a52f00c42449296a5631d7c3d552af807e07a2956c06f25571d843cc52a98a9a1852953c76f01cd496e118925aa54b19dc16a52a38a46147c33c874496630fa459852a18cd60b528d6c4e309c246b294fc2a10b2e190a94ec3d10d86492a94dc3c900f54a667b48fb4a52f4a3c0f0517f80b6015c1524bf3843e45fa5ebc7931ec23ed23a3c5670e8d2f5633e813d05b52f2e2e08216978716f42f64bbd97862f2c5de820b17ad2f2e10281fd17952f0e5e18bf304022f5294ac10500a201aa949c3a308a94a467d3927aa51f474405a528d8ed602d2945c05324e14a260458216a50f042416152858f263df43bd52838b8a085a940c64b24ff16242d3527d8206034293dc05524e149e602a81eea4ef01540fa52758f2649ce7be81eea4e316340fa526f8c8a4942936c5fd0ab1434602a90d0832b05ec27d8194a4d7))) (q (q (ReplayFast.packedGroup 6 0xb941748db48e9f1d3c3d686b91bf1349e6f683031b911d3e141813d0ae615c47058db11a4e0bac3a747ad827a3b346d882e50506349c35a8e0b0e9f0bdca3f8dfb0e9e09e414287ad1b9e38242e2808b0606086a766c28305ae19ac76682610d6a1ae408182792926185c0978db728c638446948dd3197615b40428235252d524e2c9866b0b72111476654918d72370aa47c6b91ab5523612c81e6a917021ca44c5c10431521e35c857703ce09646fc548585e637aa950c6b91bc54a4694881dea337374c6db82370fb93b3613092a09c63004c8cd4d8d9b52375c0fe8dbc9b07360c6af8e3f05d238c26c1cecd1b060b9c6c64ecd85d60b9476654838026002c03b54818c922f0a1dfc12700760efaa3fc67d05b551f62b682eb006a077a955c02d255601baa3dc0e70ee21ebaa3cc56303bd51de3d287b128eb07d40028216a8e705d4397947189de06e2a37c185036151b607f81c7236540f62f185070d863ec481e87fca43f1fec7a2817b243d4466282903f18aa052c1b591190325489e6fe92271bd551ae11b8f9c9cc307fc1048e60a8c7356c1728deaa263518c898845ea8d339046c782e51d9d519e63d83a71dc9519600f801101a5518e26284c308bd51861ee842a831f05040c7545f89ea13dc27d8aaea1e305ec878852c95bb2b7c56e85e315a94aae95581dca8bb14142838b72a8b73f54a2cc81b0a59515e7bd81eb0aee0f32804c17b201146ee1e885e3237614b2a2ad32504e63d52a29cf31216d514601f944f8aee07aaa26c46b08ca059287ac70721e9416628885ff20b21c22a25c0510052041403754238ac2174c1b887e10f3d491e923942286ff12f41bf45d78bae08aa437c6c3067e05ec80d8359093e21baa24c7fb1ff6106a9dbc5071faa3fac85b93b72019511e3be8861216e43649dbc14b276d511696386a6a5cb0934189943f05c6006c972544380fa1aec7a35441849a3d52a14c20b24bd358604280b8998f016c03e4c9d993a358464a8037198d358601780331ac1491ea14924704763412a14c241047a33baa11ce3b2846491a8b4c59922d15056167862d0cf5131e27b852c882f212442887fb205614b429784c70922105a9fbc5110d9a1c2298cd319146944160a0815ca09f119423486a68837107420d849b220906869fd88192852068220fc1a7034a127424f84cf09a2107c8278720a2bb50548ae881927ed50fe006800b06260934115855305c550f6014855d07d250ee1d38370a873094491c543789861ce429c5435896e1f8a7f2c4931fc950ce27d852aa8330cfc24c51918d9a1cc4320872681fb03f4a0c45b5a06e4e4a2d8c5b50b6240da792c1830d963c9429747558eaa464224ccffb1e8a12625a7cb4f0c462d329fbc1a7034a12549fb53fb8ff63d149fd5185857646128aec78d22ba1ffc248841c834314b429784c7034150c627c852ca21f505440c910ea85f13e4a024f378d4612fc79b409789da025a7b6c4b71ed94b4608a92d0a0e341cc83848658e7a2192802c4f920091fae25b87ea90bb073442e542d8b621afa980c4f92602483aa15c6a1205d509e34186a6a597060c7fd8f450d964b2a98ec33f0c461c7a887c0df284e14bc26584c709220694887931c834312540d05429899614b20d0c0df0342106a899c0df284e14b419c88190e5e3d143fd861d226512660d281a709a21262a13c52d282a20628dfc63f0855218e43187d290df21bc3e8471f9e8a3fec38e871f09a2396a429c33f0fa21f644298ffb205646fc24c4f918b423e42a12c273264a09b2a11c23f1989508603485a11905507e2bc86a6a83b1b0c374541ba0d22912113c227013950661eb839ea82f12fc81954158ff63d1406f90df834e069424e90dea82701149b554118bd20fc21bcc37908b9503e20983d708b950367118e4d04723342a05c4f91f9950263078710a80f13e49078f2f0dd1501636394038bca1ba282ec52120b94c0e06f91378ff63d1426884cd226d121e1c18486a26b037c89a40f981f24c0a7c3c2a1054e07ec7c3540187f613c29ffc1fb05514ff63f08830a7f7037c899d13327f3127420e43ab80d20eaa9fbc4cb0a55487e1e880df226d45763c68f450ffe206490f414985be05220cac4fb22ba06529fac0db27e70b349e6515f873a12c2895c6232256434a85dc4fb22bd402e36687330bfe42ec81a900aa0f73e2483d8024a7e3188c54e53ef86863fca9f6c00f004205729f5d20d20694fa678880d6a7cf40c424684bd1ecd21162bd8844a7cb08dc6e453e3938e076c4f553bf9fe24efc1ab53e1809205929efc58f05454f7619691de8dd7012c37553db856e0d629ecc2411bb94f5e3ec902b24994f563c48358a7a7205c3d253d1890e438481853cf8726493440c87fb21a54f361a19306a797456c3ec4a9786760cfc54b53c980923d5299ed33d14014f1e61e8db703fe370a9e2c2cd043a0a829e1cffd1e29414e8299030a783075c0e982fe9f3f144423286d30df60c547cf902ca77f1f4c7ea9078a77b0a2c9aa53bba47e194a9dcc78906ad4ede344903ea76b0d0c6f653b384064a2a4f0c2b713c14cb615e8a7282ef05dc99653b19e8a2022032c07302ee01929d7c1d703aa0c829d6c4db0e514eae30382d304ed4ea634493a520650d1e1a3915505fe0a441954f2b86963caa9d3c57b0af2) (ReplayFast.packedGroup 6 0x174c6dc4b4196862d042879214974f05946d187a1845a4b1223dce31019d059611e8237048232a40b28c2f00763714093822d08f6033a33ec05900ed11ee6e2812729050b762c580550f41059611e82371b8a0904654822d02ca0b6433a8dd282cb17740ec81651bfe08dc1208ca9047a37149f282dd025e11ec1f1867c88f70e9c106802b0ad253c41b842dd847a08dc6e28241195208b432282d9825e0b520b2c22d0bba4e7c11e8237048232a416c8165244a11ec16e951487ff2f546e342dda8fa1e4c34b82eb046e09046548047174e1774a89939f045a0cdc19783010da60b746e383151ba61c041ff42dd827a0b7223dd517066d059611685dd273e08f411b824119520b64023802b0ad205940ef879308f654646e8447b8d2e057409d814328fe371a16cc04706ca08340ff82d91b9a36e42ba81d30b260cdc19795191e7648f435c870882cb4e7c0238ba72a2608b4a8c951505ce371c0a18337065e059428886d308f61c247888f9f01ad5466241816085b308340ff82d91b99545e37d8dd29bff37fc6d654f3a9e632baa8acdd1046e382aa89cba5046e2ed26ffcdff046e372a912d2251a91542e2388e00a7cb373411b8e02a73f4f946f94fbf8cd63efa33ec1ed0cfa08b49cf950a80e320d43b08070a73f08dc116939f01aa32baa88c58b0f414e7e06a8cb5273e32eaa85c0d5195107b633e822d03da53dca8882352a1507b60f6822d2a264b1461c8239185d544e0f6867d045a15f49578c35273e30f2a88c67d29ee368c11682392a21543e020916c83db19f411681ed29ee543c11c82352a2336c49cf8db6aa1f07b4a7b867d045a368ca85c2411b9e4e7c6e954f79b9208d46d441ed83da53cc557c22d244507b6a8581ed0cfa5404a7b8aaea73f1bfc9cf46a78aa61a9a557caaf2a1b1604a464aaf8472355489d8dff155e382aa85cdc903da44ec6e580290cfa52342bb857d0b0254046e68dcf1ba235241d383e908e22d14a1182e91b720bcc6e355099efa174aa83d507016202cc4995507928602b44cc550587d2540e2388a2caa0308b49e441ed83da53fe2c094fd845a079a0f6c22d03da53cc25f93371ea6122aa7dce03074e37faa7cc22d066d53de2be948c83db08b419b851127ce07b42c19122a9e737cc11c8dc88cfb53b4a7994f7045a488c33e54f7a9ee32a41178ca4a9ef08ec1188da2a9eb32bc1188dc8a9e753b433e8dc5195608b411a92231b4953c69fe85aaa9df154c30c4aaf88e2251c05680b1155d53b611680d4a9d70e8c03c467d845a53b406a94ea82b711c401b813d0cfa0ba40ad54eda9da08fc11c8dc4a9db373c1188ddca9d732ac65a82331951186e2b4861b28d545a60fc9168a9d306eca6f54e7a5ea3b72a72c76b017121e60dd8ff48f1b4edc3e9471f867e1c7a20dc79110f21e343ff80df0c46106a86fc7fd0f16437aa71c56f06e645be8b781dc900b20147b65215809a4852a70cfd309de446aa6fc0f1236553760c1901aa9b71b2c38e52ff87a24bfa881d1031e2953667fe84c6a7af4f5c1ad54d782f6406c1ac849f0fa21f4c7fd8fd520f21c6a8e7c507239d4d7e289860f267d0ff6288846521221a84891870900960ff48b64805900a1fec8a450b5a16a1ba2266c7830f0e1fd443686e90dca13349af521f815e487c3b99176a9ab00ec03c801301a1534e28280af1001534639c9112a99f05fc8ee54cd8a2213c2802c17b2009532e82b90aaa993125429554c79e8a45aaa62c77d1faa3fec40d871b2987124c2955055a0aa10aaa60c17b067e06643be8f451ff645ac24f90eaa2c705ec0579162a92b4f0ca4a54bf81e24802a5ec5750d7d52ee2a1858f0d4e1afa8a1c5130c1e450aa5cc58106154eb69d69436a8771584a1d54758b1a1714a3a54b79efa3d840f9853f1075129625684a5095e12a484683b70b711e863d081f4982f00b460b54b58c0a1cf499f54b38ae21842a58c35301fe1cbc27584ef085612bc0dc4fb79e9a173c7db822aa95f116c817845ca95b170482580871f5152ae01894a98b82021c05e94a79ed2085aa08c46905c54be697c80b1216a5042421c84313b6529c58e82b912d9529e15882b31305529665581051861528e7ad80bca9430e9c9324e1d847238729d0c543274101761da805d0741527e0e981d50549527619f817b0d863fc48e6c49f1fa1387e84683af097e0e3233fce1f239a19fc7384e1f9c4e38ec1198e1ea76305ec8539087092a4ec43be50878a02421aa4dc2592589046e01e811b2635412e2b4824124bd1fe628380af283a21ac3c287f92095439e31186c321ce2124a4cc7fb1ff6434c24d8718a807141ca014f2f9e5e4872791c6c71e45521e0c49486a92f0cfc6f653cba7960d628adc49322b5525619e8356a9271a24855549186763ffaa42c6352909523e1a18edca1f343e42ac548786923cb2a42c737269d440ea24881890a71f4442987891ff6124c8814f259e4a4b2c40c533f8da60cb438752a181c64a5e3a887aea0330cfc38f9018a51305d4913c1b3104206e28cdc2c50f761d3493d4f859f0a20ea766d33f14451d3e2e0928885b30b643a794908fcb08b430a469588e23e643f286948e9f1ae4a4242d9a91e4a84a43949105b21d3a6dac12f01a90b6635a86b9050209e43d6813d05ae36d491382d89b6b1a5c3c9919a8f5b)) (q (ReplayFast.packedGroup 6 0x17743bc9235055a044447182b511cd044619691f2821b1b8408888eb11ba13dc25a88cd0a5602bc41287790219044639e836522461b844458f151112206441288d727f61de430e810d022202b4156953911f9222e966921f1245222690f8f15103220949fd87790c3a45dc08880b1055a54e4467488791d6178c4794885838e4802233c15f08cd220e293845a910313141e644678a4e54ac262845686bf222c1af888d02ce221c4448467110622144478881200a42b4448488586ca448c4a38f1510363f54440817b0f9a22141a191ff2969119e0b39545110d0d7e293864508b506fe27b929c82bf057c1af887e82bf236c1b484672a86225445984b502be3864a9f88c282bf22c4aa188b30022008c0af889506be149c00f8019020222640df80df1a3a055c45155458a4e55060e38ff49e630e8c22e435f86be236e0b388a686bf236c2938f3106be22c4225852d1032232c460931d11553cc681c889891b740e444c907f0e62149c1af95431186551446d852d1e625502aa2c8c31e2a206c7ea95411129550e1b2801100460574963554186ca42c40a592c7116612d4a9fce4711454b1e28792c6aa7b045c82f553b82961a2480655398c0a19ea806c507216e1e1c436900ca8e71b2c19e86231f9d4756363851907a24752a38ce4d1a3208d474b538b846232ea792ce8b1d6608cc7794efba496471c62a492b86a251ca48ec351203e05d4a3848f19256114448e416782ce22aa476c10b24b523761b280110046007c00c88ed224623c21afc35f11ba141c2808928923f0d9448e9123123d0d7e27c835e8bd713bc384416782ce17ac44c833b030654b40b48fd090f71b1c2838c89216e1ba40178087017218967b48bca82cf059c45c45eb82ce54bc45c436f867a54d20b3c16711320dbc27c8541a92214b21b7c16711320cec4618f252136232a0b3c16706de4394461436f8a4a05d497188b31fce228a0b3c16711960cf4a9584b32715059e0b388c286bf13ec27a92cc82cf22c41b2835f224621ec46588b30d960cf425a84f51e2a059c40c86ab0d523feca9595350e3a13144608625115a1cf41a68ef906da0dbc45785410c0620e42f58efaaa6f143426190969a47348c70355358d96188c38e492986ca24a27ffc33d1ffd24be0e08d5a925324bc8918928a59b0d940088023003e0064966912311bd54ce39b8080aa630d94008802302ba492aa97c4c32a554b8e25f92e2aa5b147c26192e2aa5714940ba92e2aa5312dc853552789ce13842584b5986762d62a92c5112059548e09680d48bef18042fb5521902e1ec22afc55f074e3712a8fc4c30e721afa438c39306da21c2a13c581284d547612292aea4c7170493146298b8a18a28c1c1071a853f9e27c8fe7230530360838c0caa374c2435f5519a05650c26e3cdc706ca448aa8bd20f092643aa6e3c4bf1b8d54563119498aa271a8438654f1a9e22792a79cf471e9e01daa78c489131d1fae1c987eaa9a712dc916543b8d963f3a87fd0ff098d4f9605784c71e62064a9e1c2bb06b93fe638f8ff8a73f14ac24a8808a4d70b5467c4fa79f4e4a2a934c0ff2365107e19f841ea44b178c361941d0c46526443051d5a3aa476a20fc6230836037c20f47f98bc61fe290ac62328921f427e7cfcf0e393e9e7d39260a30311d440594d29f5f0d44396400f801e4fb47d74fcb82f642c47e581a2a1ff3cc48ee4ff78792117a790cf2106553e7e7fb82a694fb29f41b68a7e9f3300b4a1d4e318e5a46043944dff885206e242fc85f0d7d374601e81629b9b436c35f4dc7a2461a842888c4d21fd36d69118a8d0e1532de54692151ea925de4bb819c99674f0c1aa45ab80a20e9c03791eb0b552d0e2e4865d0c290ffe20290da843715d489441f7a8f6086a0b2c1f707fe08e41198165045a2d0c6d48f531bdd2d0e5a181e51ea632c25a1cda5194a36b4097840501a907ce2c585a724d207ca0fbc3ff047208cc0b2822d168607dc65b8fc703ca32ca65bcda5194a36bc653c67705b111ee409862683ef2d0c1ff82390466059411681f707460e9c23d81e51eaa00fc606447b9b4a3294615812f007611ea0fbcb4307fe08e4119816503ee36940f28caa83ef2d0c0fb81e507fe2d0c0fb8567047208b4a7f8f55293632e40248c0d192637143ef87e71efa20d42e98ca7050a32dc32385890b4507de1ff823902ca08b465281f71b6936e609380d483ef05941ff8239194a07dc6d0856707c60a146d98db906e200b48c48c2a9b73162432386978fce1a5a0fbc16503ee30ac617c20717a907de6dc858b02ca0ffc11c8ca50ace08b40938c2f1a4203541f1805506e21f7c7be81f69b7305941ff8239194a08b4013802d185635260939483019d32a640a85a8985f00ec093915697ab162c1d3802d0ace508c2e985e724d52d0e2ee81651b5253cc5a0c045161b08b47aa4b0b8cf20b5234bc8350b450ffe6e48bd51b962d040b28da3045a53fc6e8856707463d540f281e7009200fc65485771a9230bc1f48dcd08e237143ef8f7d0d2e2d0c6e88b0b040e36e417983fe96172c2c8178b0c9b8b00dc7cc4bd582ca368c5d3c22d1ea52d060b28da3045a2d047e38dcc968305946d1822d27922e9c61781651b4608b47a98dcb074e35249178ca907d250f43ef8f7d1eaa2a346e8847116822d0e1748dc705e6) (q (ReplayFast.packedGroup 6 0x24265f686b917ca1d1448489c09217240c5f388f717da1ae45f2890d11f215b45f180390cf21d1448489c11226179c95f890a920723dc5f686b917ca240c33787450c2e24241f1890f17c6244e47b890d11f215b448987e7106a16a41d183a712222e02489cf9906e22e041d18911826a01fa487cbed11ee19bc2018616921b162c2c48bd3050a2fa2485d47d20962e5c47a8b8a921323dc273820125ba2f4a46ac3a711a923e65f58bdf11f20cda47bc8f7120b2fac3588bec91ef2f6c482823b047a2e2c5f388f705d623d45cb48f797be3eac232838f17c623d45cb847111ee2d1a482c90517b5241e02981ee920b2fb435c8be504162702481c465007200c45f1838f1715240609b8ba487130e8c1d3838917c523fe028810900dd23f692c85a491f72f9c32385a491f31bec5f648f78dfe2fb247ac0432899238e38288e291e711942358dd08947128425148f18b1a49ec9e9862691df3ab467782391ce123ae475823b047e08c471048eb91d2332c1178ce691d308cc11e8cbe91cf08ec11f8bcc91cb3d9ca5c902c91c715e48274473896e11ca470c2f92a4d237ea07845e91bb1d5c2f847c18b8a4a2c3e0821691b70e1c8b094bc82cf0ae40b348d78cca47a2429c33f10a523560169422919f13ec878471f80721c7a466c0292529230e283941c8ad71cf46e3415b8ad6056a45cc03929c522ce0988076916315a4a3548af847650a242ec23910b918ee2b7863a915b08cc3a748a380ce305a44ec56b1b89226e01f8cc6912313eca2e4177869e05da04bc4e5012d223e01f93088bb3096c95c409b81361762446c50f1e6d222e00890709113527c5f943478db20d1a443c34325f921762e0885c9107032c9d5487f8a1a4782402c50926b518ee01c83748bb718ec2ed47f5830613e49ea47e38076455a36dc6db22811de601d80912581094e12980d48e3f15bc8fa81dc8e2f15a47874147862a051c7ab46a7847a08fc652469585ca0ba472744878a1e121a31ac5450d4d15566cf8d6483cf079c7aa8545001608aa2a8c56924c115266ef8499893219243258e02893337743238dda88cf13ec80443eda3b621ea1f5c64129610e561f48ee481c702140718fac834f12d43f141918c821cba0b4c50d0da60cb48f04167815a043a0afcf0b1e0611c46ce4019a2921ff43f8850507a214641b68805259e06441f64011803222644558167114e00440af88ca80230fac008816908a623020b4c33f002254b40b488b110fe037c0d38f4507290fae458931d072b1f44841415f9fd20042086c4bf0d62122a008c0111171006600880192a5e059caa0890881c31ce41a993ac803f140c9124019a072236a008c167114e004481c815f115e059c453815f00220064460810d1162007c83693690c3a119c08188ab0bc6105c32783d109ee14b440d87f107d615848dd803310321fec8698395092247940708feb1faa19449e78519257a0af42d488310ece1f8405a837302f64b3c85390790dca1b1434a446789ee245c29688250fb64dc447c410d803e059c2aa85510c8604344858931122a13dc19f852d10a62064a0c80db11ee0d6c15682af279a23fa086c5550aa2190c458801f02ce119c24c84f70a5a2064086931d1195043627b852d10321fec8f280db279e0d941b38903121e131408685e727e6276a24cc5490aaa0d942ee86110c2a448c24c86351206244c9fa91028c6b3fe445944999232105c32882bd11f5119e45886231195043620b8e090c9e04cc884401f8aaa154447788b111d6059c47288e7003e1874321906d110e105c32882bd11c1007e9b488f5037e188c46e91031e2a036c40f884d26c24fcc47140198022057c0b388b108a2007c00c810d11d62394474888d097223d4168921d1032206c3fd8feb1c2e036c1a193cd11c2238c47382af08ce1cf447986c326c9119e1b28eb51d7a1c5c1b6936511b904360b3815f0022007c453810d11550d7e2ce9092821b223422888ad1196493419f881909320b4406d93cd1136227415793d68033114400c888d08ce0d7c48d8921121e13dc086852c86bf4f3c1af446788a2119a00fc4511162187400f846791d64f3c474401f88a2007c48d861d02ce0d7e4458911249a043638f8818803f22c430e93cf08a2007c236810d123e243c8028635124104369e788d4803f18742288645003e04343fd8819243a3c5425c88f0821b18742288645229223c431a8ff91241007e4878913229244e478a4019920e4f3c482401182be059c458801f00320d7c2338101110600443bc87f50c3a04340d088e4821b1874458810d0e6e444419c915d11d623cc8f291392861043630e88b1034223ac47988f50d8604323fac7f511e6249427b916311bd1fd63fa8888911b1cdc7954889911613e4a18881b0fe22222445c907215a249a444d2ff111252144864889a15a044448047f589f21de43fa910f28620ce419f881b0fe2222444582cf054e0874481488ba5fe276a444d10f067e24423fac5550a9223ac472811128ca238c30c85e9016232423bcc0df11d6239447990ad09ee23d4361810d0c3a044447192ff0fea21a49b24111859e4f32086c4f707a24924a4c87191032530a008c88306be149c0b388b106ca0d9c22b84c50b6e0f34033810d01be239437088dd11d6004400f80d1119a02bc78a8e29104a) (ReplayFast.packedGroup 6 0x267a198c9b7067628120ebc9930676262a011c33906061b3436c833309b61cec2368161004622940e081bd09861ce45aa872d212e113c0ab861d087a11244cb89a1133621c44cc402386723c9c00a8145004607040de84c30e72549c396844f084216541d040238e763c9c0a28023001a006c0eb86d90d9a11b419c833309de3c74944892709861ce4a93872d05160a5c21485b10882547c0689427284a472419848a78d4640fa0bbc17705fe07ec26187392a4e1cb4227842107412296277817503722cc4944473b8e76067c19d81c117020ce436c88a5114e2c8c502473b97161cec5c98b8183820ce426d816127da12ec39c8b812a62404c3964b9383821b3436c833316a91cee19c86cd0db20ccc36a84ef02ea06e439d8b31266a2d5239dc3390e752e2e19c84ef02962e2c944833909de05d40dc93c10daa1b5c26187392a56549c3968429053a16542d883b50ab2547c42f828b0b0220ac4e64b8b8672225c0e089b711322c8e81f901316452e0639c9031205a547c1b2857527da38c2431c86320912d5639c8d8e968f0a7473445d18a0e1b0426d8fd51fd6065c2e886e6930f113c0de430386062d1c0e081bd09861ce426d8137212e1b643668333069e261c505833b27363a9a5a3c6d90d9a0ccc1a789871bda0cec5054b339ef61604a224b298092513a4c3c6cd137a0c0e181852706a21cee277928886070d44277817503721b6436683330e76249c59982ff05060a3c5988b55130e2ca415d830296630d440ba8b30966713bc1a881751666489a5a2c27d165d2cce793800d09de0fac008835102ea06e407b892727821b3436c83330daa130c39c95270e5a10a422082970c720a2c0688c47284a515492389e48e7713bc1a8892702ea06e436c86cd06664a2439d894d149e0b0475392f505161cb2598c2ff053a2c8e39c872c90bf12fc27784db0a461c8c2ca885e96431c946fc4a8d8f921f42498c20d1c29249e0ba80f103710c0e74d83031ce12496235941092470cfc72d90ea92430b04437491f8c92230a48dc6cb067a24661ab8ff122b61f62198d4f10dc211b4a6887390662263c0b0916689a71b1c0bf84d3060d245e0d68121038524561de90fa921f19242de83e90bd924060fe8900921b08148684905840a4d8c8684901840a2f2247dc7931ec2084a47cd26307133da405c42d985b22efc47d945105b22efc47d803f07122f6c272846509ae2f944828be311f22e2c4478beb11e62e5c992847117ce104c1f48b23168a0814480490b807e01da482c46505b22efc7b283bd11f524061748bd305e62f7247dc2d9177e2f7c272846509ae23ec2bb86b517d607947e38f7b06162e2c1338be308262e5ca828be691f70b645df8bdf17020e245ed8be5041e23e45c5810b11f608b41338be70aba19344808be3074e50f41f489038fce20fc41a92590b4d240616c8bbf08ca44ec7b28443088a252a47dcbe511f20b645df8bdf170212a42508f5317c60f341d3890111c64cdc5f588fb172d24065f18b8b07122f6c27284d717ce104c11f8b3091f72e0416c8bbf1ea62f8c1d3838917b6083c2328471164123e616c8bbf03ca2f7a44ec645262d1d06232846b27c10e2616c8bbf07120b645df8a8d17d61d0416c93c9177d1d0616c8bbf0e822f942bb948d17bd1d065cb82d9177e3d4c5f18471095212843a0859d079a2e0423289011d991d0616c8bbf258a0b645df838984b22f7a16cc2d90e822e5a16cc90505b20e240998ba485b30b64116803512062f942b182eb03c21e4c7be889d17c623e45e9890317ca162c10088fb24ee2e4a47dc38900824c6a47cc38900824b0a47bc5630402162c2d3489d85b208b401a890317ca158c17581e10f321f9c1c483df11391d06479838887bf0e8c03f43899206242c5ed83df170200ac5f28563041a23dc3cc879b0ec2205447d81030e820e8c1c48b8b119a23e45c98be7121e16942c5890c921f1914323845d084a2fa23a0cbe5170200ac10688f70f3620542b1874117d216242d4474197ca23ec081890b17b60f7c27484ab0e822e940e2828903711d064858bdb17ca2e04015820d11ee1e4c7be874091f72e04015820d11ee1e643b0876b12162f6c1ef82d9045a23ec5f4890f0cca2e041d18389171624541f180b9010a2e4c091918e922b0e8c480845e91f72e04015890b17b6158c10688f70f321d843cd88150f263df42c4891511f223ea48ac06f00a21d045c9490f80de01440298b93121b0a0c5e9490b97020ab4486890b121d24365c0890d121d244e32f91e8921f240c5f2490d841200ac47b87990ec223fc5c9879b102a1e4c7be856325022fa414e85d317a5242e16c81d9071223e413849098ae219a42dc48f988ca0e8c1d38be308064d9a1efc3df17d923de16c822d1e1e15b42b18beb0d6a2f923a0c28b05062fa49458bd287bf14dc5d242d985b20cdc5ef42d987be2fb447b86e10e8253c448482d917150e26232838887bf2fb41ef88f9138224245c588f7025e2c2a484c24117ce1bfc5ef48f9920623e45ef49038d722fb247cc3df17da1bfc5f388f909ca119426b8be5040208345e98b8111e62e5c481803b00822e2c5f18413048211c41f48b329207016c47b88b317490f7e485890317ce2fb447b84a90cf21d141ef8b8b048224221efc047025e101406983df08b5))))) (q (q (q (ReplayFast.packedGroup 6 0x451611b8ec69a3b0cb468e5141a6e2453c3ec5139838637e288ac42b00214446a8c886aa11326742938a05211229148338a15136e4014523907f0e6e290ca1888250fb64dc44e650898a4e419c3708a15136e0d0c844941b148d443e4299082a213101413b5103815a064a86cc10303793c8e9de83331bad00be0bf8f230a0e436485b8c8920ee00ba880cee71c72090468150fb84ee09b49d3932085fb0bf48b450f183f220aa3f9c6230d86140c2f183d129321fcc4309350a1d30d04a9a50d1813613c2472d21311ca4c249f350cf8a16417285ad16f0c75429e202924aa1470114a274ae395c62652715c8911c5638840ab891b1481424e63d8e41041a3bb2838cd0b1de608e474550599fae1c2a816c2011cd13a9ea2f852a9d4b0bac7524cf39c220bac6ad4cd58c06448c02590c522d92f566098cd519e233cc7538bd49a2f345c1748cfc90bb383465d8dd310ba380280bd239238a1c2a807c0530b1647b2194c6d3065116ae01685aaa0130e9c5b54ff99d663a167428e8a9fe318b41514fad81ce1dc43de4fab9b5237241178dd69eef3a2c9a68eb29e6f02447dc85d70e1d3cd65008a0508e627fa797c0911b9d3cae048822a89fb13f42394f278c5a19ea788d33d13fd1a7628886cf0d3a1c32785cacd0036002c288920b1c5212f48b6462d8c6e0044316401d803a4aea781c3d102fe1b2c3e74eb58a324d2a753cc1319aa081c6794e858462342a670cbf117c208c45c748ef91de338474282311a093a167428ce1847e08cc6704e4f82c24fb47274e7988ca533273bc1e51eaa00fc09c4e719cf608f474b4e5b9c4638747174e4f98e24162718d02f136138ae0ab8a0482e745140b943ef86da0fba6e7c03b01ad2f9e0b28dce8d4f2f9c3538db1047632d25f3cda527b232aa475c8eb17cd38a6288848c9c43055c5234ce99cf233a411f8e949933326411882391af5326664c8233194137166e2943f03d1387e2128b329c3b08bc1198e4c9c1308bc11d8cea99bb38247174be797ce330666082411c393306660823719b9385e00d800d019d382673d823519f137966688e2f0462388a6efc03d02b9371e2d78fd69b8b15142a390cf0455367e2c091789b3b0ab4914823d047634626abcacd220a475a616cc2b040230b2693cd551aae191c6a94b2d89de13748f74b2b964a2cac2f18b2c9a3b1b4c665c513281132fe02493350a8e07aa648c0230e51305e28784bf2059248e2b28f76892f0cfc87586a90d56125c361851b0a0e05ec7f1886f124653043c58feb0fde230c2df8565047e0f9c7bb492382f6248a5f9c4f922a2476a43dc3e710f52e6626e84db05ee2e62591c5e316452fb60dd8fec97d71b34398870e97d31b641954be791d638ac73b823519e92f969098f5497c713ec8518f1486470c8c9974bdf9e223f0a304c60908252f760ba834d228d2f6e28390e897a73154821903e979b055c8438bc99e6a3db25e1c64717852efe2b3803306e12e96323910097330bcc1954b97884a11625c9c563041a3c3a5c5c54325512dae1038b6a8f83021c0ff82350f812e0634c868696d700a45b54b5582ca32d46e782351b612cee25f84b0966700448b98642966313eca2d81929647133c26890b507e12c860bf91529613482c0b046d58daa18e43964ae78976482a572cd271bc9229676e92371d9d21c68de90a690bf1df424a94c6859700e416546d7801244522e5cf2f23b516c634484b926010c0ea5c8b3282b350bc1f640ed8606313a011c02313d616c40ac887102fe008c0768a1702ee285425f85070ba251620bbc4b5214d03b626d84c30e721b3436c83330b620564438817f00461b5436b86c109ce148c45588a902ee229407685591e4e05147a0908d10be0bc439641778a0e058450a846102ae54a48438b99141e1df422084350f9e28441e88a1281db130c26d8739286e1b3436c833302b2008c452817712ee06f450c84491422172c076417789b650dc0ba817695c7055c50a4acd8016403a4f1c69302ae211a498c4bf114b075c35186be90e3008c36c89fc8b63008c4ca43319c3e16e20ebc5750ae640b20acc0230d9a286a011c02303ae1b344fc413d89f6408a017c13d005e0564a3f41d78db21b3419983310b62075c392c1c11bf1075e0eb833906621cb436c80230b621904a42861d0d9a0ccc26d9437037a04dc22784490e4a21c419d89e3167521c65748ae715c62b941c985a123a51c96584833b159916c60eb833906621cb436c86cd06661b5436b84ef09ce148c0ba81b927820a5c39284c32a5a12c421185950852156402e85b1053a311ca8f8581051620ac33f826f13811c9619c928886631ce436c802303ae0ce4277928913560cec4f441d78db21b3419990170d9a1b6419987251bda1ce439284ef0661008e27781d700461c9439c8331a5120702011c3310d9a1b64199802303ae05dc17c8edc82ef0d3c45281c102ee06f2198c6cd0db20ccc01182f11db90c0e4988e6483af008c36686d906662c846f6402386061b6427784db00463f4c198814b286e075c2838871135a42dc7ea881b0a5a26e2438c50709b650dc0a586d9067605ec0cb8fd5103614b4503473b861646ba198c02306621b3436c833309b612fc81886b11bf10cc627780231fa60c0c36686d906661b0426d8161066250dc6a7885902ae) (ReplayFast.packedGroup 6 0x6941f6878f9496525450543ed8a36040c28084610d861e3c52484b51e2a206440d87c91faa3fac4618a0902fe0cf48cf83070f9e0fb49e5478f820616fc4f18f151032206c3e48fd51fd627a4361817f067a202238ec5750b7116fe503833d02da27d224bc34d25110f9e7fd886d123e1c720d2c0a514a602940448745034a0cd60e09380834b1d14236834d124e05e40d2844502c20ccc6c78e2b13f5069643889fa82db14043498fe52319022604480a514a605b419f8a4f13a60af4a6b81a382ae27e20b6c92f011221e44de40e39fba3db2044c92f020614042308ea70a361b0c19a8f2302f60cfc43794c1117e22ec24b887310ee3f547f587ef0f1e065c46180890b7e06940d18155029e08fc1f380e302da44fa791c87913750cd6a4e8879134e0cd44d54ea7814a2944052892f10f226fc0bd89fb13aa14548434dfda0c6500a497c0a50e8a37f40ab846d207205844974dfd9d4e40e43a28343038237f419f89fa9d4f40e44d54dfb83120d249134dd98a2636ee18490a09b571a4c5ed4305860a0d62644c60d24d9289625a93ca925736ec6ed8207186122de84989c088130fec20484f0916b09bc851827290f709bc9a48272814b5214052485f93ea281c5128a2f0fbb05fc5e647c3a00227d23a8c17b210e217c42d47238c82004431c45178d2640321f6c23110f50d5e363817f06b21f443e987c91faa3fac183940507d90cd60ab869326e22f6c3e940a589a6029216dc73901c105de3448862814b02941ab834f20d20cd425a82db096a1404295834f20d205dc28b86538a02408a28bc935292224f20bbc4b526d2187432085170ca605ec0d08a3d02ee27c2329cea71379145e49a894d02f605dc49d4335814a0d5c1a79069038e14044a489b9149222d445b8a4b02f60b0428b8a0706764ec4a6e878b22ee37b43c48dd902d605b40aa80a1066a098412c87511bf636ac3cc87dc8a2f05ec9b4861d0c8227d451c908727f61df21abc0a506ae12d40e385010a56206c4128fd50fb63f4c0bc908713ee412449d4357838e252452482c102b30384a70872306a241a40ba81b71fea3c8a070c35319210296052815903760382184c60f20dd0566052835120d240e46448fe906ae12d40ac82db949e391c4fb4159896a1404295881f109a0d44834815901e2111449589d30ca628a20acc4b50a0214ac40d8feb1faa20643e48517020611847238f35029e055486f817f233e4e44363942f0d1605643e7830901121f0c16d50df896a1404295881f109a03c4222892b138a27fc329c61d057a16843294f35896a1404295881b1faa0d440ba8f35032d0d5e1a890692072292c503835702ae27d21abc35720193fa65178a33096a391c4f74c89a0720d4483485011fd2145c25a852b10363f547f590df149e28243638c8902fe4e0c96750df896a1404295881b06a241a486f8157231e27e286fc4b50a0214ac40d85ad1faa409423a91a514153fa681c835120d214042308a4b1492281c0bf91d507d628e279ac1791fa604840dc4515857a4dda213c515084d029684d80a4913f462c4fb40a589a60704052889f137a26e425a8ea79c8e26aa44fc17b113e293c524817713ed227e2368161113e0ccc6a7815726ea27a244fd3691d4e187425a9433103e213440d8fd510321fec0bd81030a02462c858819913f2227c45089ef029e055421989f1257a038c9fc90f29d4f05ec5258a2f13ea1114438480982b20c1a3c5c33b02f64e740cb40a5a1360294753878b1fd226e23c5c0a51d4e1e2c7f48a4a8f1705ec3c590871fd227d23c5c78710da3fa452492eb06af1a4c4fa40a59d4e140423080a5135a26f44dd89b902fe475421e89b4814b02943c3886d06ae292c269c73908df0d3c648435786ae28249d889f686af476c975869313d102960bd8357237605ec3e68501032e066484380a502aa053c0bd850108c211bc8ea89e888df0f440bd851d0a02118450488bf11760cec36384d308de3ad42e082172542437a237c6c722ca2184374435782f614048d3819706ae125425b846f0f1628ec21c8a268f170f8c236918f25d61e2c4358809101a280c21c8f34a34f292c21e8a3c86af05ec28081971c8e27dc723918f0fa627a419d8356a34b41e40c983e9280d3a9e8d3846d07c612d4753881b1faa26f44dd85e3231e46928d3c46d07c612d4753881b1faa05ec8d391bba10e27e28d3c46d07c612d4753881b1faa391c85889f7231f3fac3f885e3231e4baa8d2d079280d463e2389084a2ef05ec19d9094a2e7276c06d8166930f261c8d3516f9a9614dc6c04dff90c25072017c7cb005d14ce1a881750a4611046ff8fd329c206dc27484ef0852407c29984b09bff0d440ba84410a6e14d480f8faf09de37fca935063a0c64e5a8b3ce0d04c632ea4f2c5e713c9458e81584c6a2bb3b348d2515ba5f6116a8a7c42b09b213ac386514781664d4a840d13b1dc9418606d8f488227064c8408112a0af141ca01905727312a3696588190a5e12542499060860b2a34182508989f614b23c4c0ad056a4252233c17f09f60cec3c48359211206640838466a1131df47ea8f4510364e7a828d0511486285427d9141139941468449485142a13ec48d8a468f8753943e143db9032206c3e48fd5005f3fac01742278582414429640c381860f6c0c680eb044d)) (q (ReplayFast.packedGroup 6 0x130c052905f01b61c84226861b88da236c3c4861f00fe1d54057878f02ae1a4c30d478f93da270c1b6933a8eab24ec3aa89408f1328cc4f78a1f0eab1b0ca1a4721946a253c0d289d5015e064c15d87830eee3c6a30fc94d1452274c4fc80af057601a40ab81128c37532c0c9448982ae0f565e48192839b006405283d520ce187c2448f150c361a2442381570399186e78a881b0b5a431430d8fff096a14042368f1108ea055c4f444898c3e1d543c4868913ea055c2368161140e0cf4365817f0e7a140442f885b204a16dc249877d139e3fec24486ab0e421814156919c8f13431442f4755940e27d430d868902fe216c22191bc8d574294812461f941a29340bf84b50b7e187c329d0c502a9187e0bf8a4d096a16fc30dc73d20ea13bc24b45bf8d1206947ef45158c06144c46588c70e7a140483a86cf10ca32cc156844b088619ec4a78a2b08621874294877f147e20640838f4889130cbc2448db503b6357a23bc12d038d0bbe25a86d30e7a140483a935f0d12279c23b880f0f8e0bbc0ed89d487ab0294833836f0f1e16fc25a920f13c607321b7ca5313f6278c52640898b2a3cf2035c2bb13a1006604483d51fda1434261873f0a3e0064052846d02c214545cd836f037a261c5288103089204b421e813702660484651916f1852347c028802911b6365430d833f1b220bf46b4820303de1e8c3b0806a8c372ba457b8af915f60e9c3f5436f8a2a11b40b0873f14a20dbc1a68d91067a28221b7cbed0a2a11b40b0873f06de252a28ac15713ed0dbe286851f0dc21b4c0c4948706de02b4a7843d58032029452883d514123ffc78a8a4887ab419c524889f13750c160bf91dd1469073e0bf86cb067a0c120b3c0ad02ae2cc200cc0190582040c04486e1014a140423681cf0e7e3fb40de816102ce0f5428a815722de363c16a825f04b20984123822d194635946cd8d71015e028430d8bca8a2b0b044f4817f067a50ec84a8623015e27c421789ee87ab14040d28a0d13aa1454812416788da0584286851f02061b843698189290e53c4056836f02ae27ec82f925301b627c40b3862328921dca1b7cca317360d8ea0080d4839f006416083630ca602944dc81cf126e27d21b1c01905820294280836306de12d478a881b1faa4f2c24b8179210e27a419e89fa86df029400c836302060b04a368a4d140e51cc51c4363820655020aac9fb146a2f34515414fa6e22c4a00cc089014a053c0aa8fed0a1a130c39f850108da0d8c0de8987089210f446d816107aa00640ab90251b2a1df498c8ffb25960dbc4da401993f627bc4f889ed0d96188c00c43d5935a27fc50089e902f62f321b1c73f08da2fb44a7893d067a0d340b0893b02ae36420aac14f014a14040aa836307aa246c4d6918b13d10f562808a0d0a8226fa1b1ca071372293419e8fe082ab053c052849702f2055478a881b1faa421c4fd81cd9ffe27a20aac49702f20d345038949149a273c19e86cb01e2537c15e835928761f4430e87c9060e084409b82a6829f0224052846d06c61cfc7f6816107aa06f4224812d026e04cc090814f19f236047598157065a275c05989ee829f11b40b083010dc20adca78832d043a363c6a18d0b18f63a2c0ab8155029e46c40288085039a228494b43d588da0d8c0b086e110f2521ca7882b71276055c16a916e86c70d8c1ea861f2a82252449a918b1275187e28090390c3e055c4d589f5067e289230fc5c31372269c78a8ffd26e1170e19f94d687ab11b42e181c702c20f540ab893a8b870adc236903903820d0c0b083d502ae275c4d5832d292d0f566a7832d25dd0d8e83381cf949a26fc8c589fa83470af44ea408987aa293c1ea80a503464c4c044850108c228240bf8a510a360cf430f87890eaa0aeca1d8359212a4e3c3e887d3015e1a2c3e48ffb0f9e3fac0e790eb06c6170c46186ab12451d561ea89d08c3f0cf40b6897a87ab0f540d18089014a1404230894d0582282c0bf8a530a360cf4365943b212a0d643c4861f0c4602bc05087d10f921f3c3aa830687ab068c4b58dab117e1fe416086c30a361404230817f067a50ec9c7909506b2187c31086230d161a4405087d10f921f3c0e7836307a922fe45f887713d10f9e361877d0f0e0f9a6d5c96b0346022449e833d0a023546979835692d7068c05281a5141a403434989fa926f0cfc0ab94d6923f0af44b541a383460224052891f149e029404481a3123e11b4529816113f2055c1a1892f037a26f419f8d50925f417c92980db13a628f4490d21526e1247e48f8921129627dc43b87d327862742490c9210ff20b04437892f135626cc7238441096e26c2497c6c30a02417c92980db125e1a4c431492f93e244bc3e89048924324ec43b87d326e224da48fca51129e27ec43b88bf8fa6412245dd10329e121de0ab8daa90e309f474541a38112071c052874503464e023f7c9b9124225220d1c1c70e8a1fbc0d14809838e37e20d1c46d02c2068c6ad47ef838e3fd43a287ef08da05846ad8157135640144fa47ef838e1d1423681611ab606960ab89fa81131fbc0d280891012293c505817f0d9610f451e844906de21dc519480990e2202243bceb510e521c619e816d293a53a44d548098a02282421e8a030892489450047ef814a294c04481a5014a2834a7489bf07db4ec44fd41a58112) (ReplayFast.packedGroup 6 0xcac2a9868905be0c0c8558bdd10da3ce43ed8271055a0d72054d25302ea0d149e095310a1211940c484c30a4a11048b482ff05ae0b7c9068bdd0d12121c855814b10ce21b43e287db05da0d7448f897a814302844a38447145a02bc3a1844d139a01fc76682bb183631ec634825f01a902864a38007014228b452287f9148502860038441085e290c4a38a23058228dc311839320be036c4e685a10eb1001e17785d129a2294c283800714a2111c2268a35087628ac0578a3f07a2446434492f913ce02843fe8fd51fd63f648ee40a187a2452487e861d01b60d241679306800f141ca6889fb118e231446485092a6211940c484c30a4a0b0421f8a35088228ac1ae87d10fa602a43fd8fd51fd60f3c0a5814d02a640fc344869b0dca1b9c3aa85e10bbe134436086c50b0e0664867882d014228fc00380dd21f902a6a9888c70a0e10fc51a844108ca142444689fb118a232426187d10fa61fec7ea8feb17b60f3c0c99079032e1ba434485650d1a02a4050817d0bbe40fc5738015027e12c430f8391074228fc20c858701ba20422e8d4d1129d11ce284911d069254c4232818929a2130c292903f15ce483409f832b086a1d4479d908d073216642cd42efa9a2291a0aac36f003205542399051038e290425f85110d42482c1a691f882ab1dd40aa836f0032174425f81c727020d348fc900705dd073e283817f0582073c9c7939d20ed174682881c716a20cf41a6938c82b3131c2e893e510360dac0a58feb2926122a0aac01902b211cc0aa451b8a3637620aad0e502a91746057904d098d05661b7877502b21ddc3c4894f038e174451a850f111a0ccc9c084bf13f61ac4819920d0e751e260ac8a4d0eef0dbc3bb4783a06a1c8a3bbc52502ea0d4497193c1097e0d440e394e1217a47e4809920a82b300640aa801920a200641b789470eee071c0ac4777858254cc5ba477586de55023aac465111a143c79d90f88ba302bc28284bf098e4f9440d814b1faa1fc47f591dd099e1344789836b09161a243738a52879f119426783cf0ba213c23a8cf3d0b2a12c230fd05d22be3cea21fc0af1646454a1b7d4e906de006430f8473087d1c8619e84fb0d965314812443f8c3e40e438a843f0e42282a21fc61f0ea240e438a86c307b60ccc21f89c514121d146fe82bd13b20b347594751a0721c545038721867a0ccc1a6843f0e8a3b721edc6c309f60cf4017c3db298a545c01788728d5713740bc90528ca71a84905461fa07229048138a048b5b11949d38f7286df53a400c85ad0c3e0dba1fed0910d421444232852503121b4c1fe870d0e120cb47b88cd50909187e5238473a122448c025847286df16b400c836f2072291c21fc1750a4a12fc23280f1069a125c78e84dd241610fc7ab82ff08a245a21b7c36f112216b400c8155097e293451a8a5314a2186e296881b0b7f3f543f88feb0b7d16b687295330b5a0d44011872f02ea4f0429292e3097e03c424b90131e3a137490545bfa5d61a242d8c5e30dd2421483c836b1e6516b61b78019145a40e45208a43148a2fcc502436f88920dba28dd0910d4212fc232920b27da04fc638908d0d7d0ff629281890da60ff228ccfc92a7640ba23ac1d303aa0a821b7c01908ea0dba28ac6a10a261cc43668dba88eb43940aa909122460e0c239d105092d0fb627d852b097228aa1b7d03900320dbc0aa84bf0a1e29345068a53092e11140c28a2b07ab16c4905436f803205b407880e10a1e12fc1a98f1d05df1ac490541a59ee2184a0b6d051148105568288b7881c71404071410f8022481a052c519229900660878019014a05540b682ef034a0cfc80083050a02281c4fa89cf02ae1aac3a882bb0d122524862844b10bd0bbe280836f02f60cfca4e8a0b22f6292c26184470e860f520b6ca0d137e05fc19d816d060a293425a85bf0a2a194a0b6c9bf07da294a0aac019021e02940aa873d060a07040b69373034b0c140e0873d08da05848f189aa82db0c144df8a4d02f612d40d289fb05de16fc32941558032043c052815506de05ec19f816d0986111c3a1949d07ab28cc4fc8751179a1a248618a2882db0064087836f067e1f0c0b6900114950dbe4de89ab13c646344dc84b7089a26c20aac9bf02f60dbc223844d02a90c1639e9536839b08dc68c4169848232ba089c4e90371043e2928019014a140423081cd0986111c2298743060a1134286843b021e05d400b868902d211cc057861b0a36044c0ab819307aa1df44ff8f03144111ce49e89410fba24ea0b4ca01143e534c4f741138a36140423089e913e205fc3659197233d043e21d84c30a1a1134370874308a6111c292850102d253c4a83817520be005c06d8689022611d415a810f0eea3f542d688bb08e6055c4f64113aa0e27bc50f89431392055c15a80690225186e280846d14564c6451f81a5096e460223ac5011282251449d84b706da055c400880b08e9005e00890730d7e16cc334870909ce31c400b888a860b00640e6874308a6111c26180a50a02187c182861b0b6e1afc19986890eaa253451989d3141602bc390475588da05848558d8f10d6055c3c289e913de533c49d461b88a61d0c22384c30c351c860bf833d05764252182c453088e283451a894f060a1e0c3bb89d505761c842268a2a8e4301a491a461f803207343a18453088e))) (q (q (ReplayFast.packedGroup 6 0x2cc09e817d02ee03ec0c884bf09f626fc0ac89b3134e0aec1ae87d30fb23fac81590ab0a521a24718417d82ee064449a817d129906460e18737215a4e020bbc9b9290a0b6a09ec007016600640d581c302ee1d1416b938109f604f40c88a53149e0cfc1134191a6e6262209ed00502fa04f4528417da00a253a0bbc2d720a205dc4a684fb2046293a0bbc17702fa119c27d80232266282401184fb044e0ce40c88a0282fb4da427d8023226604f43208a3a82ef008c4a59355097e05f4320801110fa250c809817685af24d427d9023137506ae00380b3038606ac3a2938105ae0bb49b98b7e85db527452642d796022c0c3f78b048357008c00c80b3148206ac494892d26aa190480994ae8357006400380b313720b5c52081c303562924283843f20fe1ac40bb8a2e85af02cc4a442af89f650c440c881b26063f547f593a90dcd054e3448f748167001c00c800f0166054a0e7c4bf0d4616cc35f41a38c5a3e7a059d485038202cc16d84fb221e0b6c27d817b277213ec2a08a0d1196231c19c82d103461a6c351862d0d6237e419b86b5260a0b5ca0a41a385a2275425f8451055e2eec0d181cf26fa3dec24542af89f627542a08a0d02f60fb440d88251faa1f6c858819906ba052c04f82af0916279c7bd821d268d0b6e526949d149502cea4281c1137226fc4de84fb07b602cc3449151215502ce25f86c309f6269c48c82d1067222644d6889705b6052c818848b2066135426d84dd06d63dec4d980b31352087419582df05de068c176937c85df1b6c1be8b991fe10bb616881a3268e086c87892de85b70b444d689a708a226c416d81cf1ab50b6e36184fb12320ce425c920f1032206c41287fb1faa3fac3ed81970326230c1ae84cf047e26a410e92d701b603d487e89b485af07ec2fb41cf977612fc35f85b30b6e0c2c9be81a388ca3d1c7b540b38bd202cc9d191cf099e0fca0bec4fb0c35054e00381c102a61d149c081cf02fa068c9b98a52834740146fc833714a20b340d18de282fb37e419b89bb059a05f44d341cf8382073c3a2938126e629320e7c745038237e419b8b01059a2b6c0bec2bd1bc5054e00381c1001e05f40e782d702a60ccc9ba8a0a82a7001c007817d039e0b5c27d81530a8228220a9c007001e05f40e782d703824e04358800f000e05f40e782d70666070425f8153069e05dc6f6833b14010b5e16b8a4f09f645044e942d785ae230445e936920264da436d861d117a230427d84bf02ee190431c8a3114764f3c2968a2710360df47ea93a509150b5e16b86b120fd0b5e25f815302ee0b5a0a9c4fb02a50b5e27d91411391073e0be89bd05ae26ec16d8689135a2fcc98081cf13650b6e4d68bf3136605de01193550c82004425f850f27d605da16bc9bb20fe1ac49b486410022187436d8177136626d44d385e3082e0af432841cf888a12e44d8417d838226e40be81ab86664dd4503417d9496292483f86b10db64da428384bf0c8200440bb8a2f139e0af41ae85bf0fa505de011888d282e4fb49c941558d361a8c0a641538a5a206c7ea87f11fd616c20a6c72326d103ee07d814d136e0ccc27d81c102c228144f993811a9e45ec39b8e20829b03ec85689b7148e401452240fb96ee2bf4a4e8b79215a1cdc19a400f8032414400c8a40800f00641b78155000e003c06ec06b22461a8439f95310a1a14940ba8f41126202a41d68bd281531a84446851a80d71cfc1fe400f801e439439f852502ea0d345238a0502fe0cf44a384c3180612c484c8c7d1d9a1104516939d23b9003e4a3873f0a1a1b8429281890da6521ca7880ad001e111c22680d522b9003e4a394f1015a0ad416a8cf917ea0d8a003c01906de0554003800f05b60d341998a5301f6282a031c46529e5003e0aa800f0a12119400c836f000e130c29280a901ba0b6c00384c300c6053419e93b70fa60d64160806a829b1b0c1a681750a0e1424232852514121fe450088630d122b9c906902f1e3a0bfc07f916880c72834528806313a903ee19e94e68153055428484650986149405480dd888e1d0c226843b02ea0d34498916917a60bfc34d8fb305c600349e840a982aa0b6c283836f129e24f44a5833d1aa102869db900280c71e349b8400f8032291400c836f02aa003c4a38447145a02bc3a180072a660d3419989471a163b7406a82cf1d660aec593833d1621003e00c836f02aa001c00c836f128e055416d8a470032290c4f98a05067a073a003c0a1000e018c28484650312130c29283490152111c3a1844d0876003c0ba905f12623d0407d88e517a610a41d0814d02a6153406e94f1066e035430c8b4482a71a8c34d862d0a1210ec3a1844d1e7e111c1a484650312130c29282cf043a0a8c15380610356053406e40a9925e293a031c0a10a12119400381890986149405484470e86113421d8175068a417c4988f4117a6018c2148689029a42ac43687db06ba0ab406ec0dd0cf5053621d844d0b5e0e847a040dd9ee218648b493048153001c050905f02ea3d0403180db068a4f0405486c32a62142423281890986149492980f7029a447422090c90b5a03720a6c14d144e274415d87d72309053628383a127de05dc90640a982ea0d149e0905f2a62142423281890986149492980f7015216b422c911d2192037679d904709e20cdc04d83e108e6) (ReplayFast.packedGroup 6 0x11be965944688cf1a4ca6590868837106c3119175226a127c3ff88752215053e39f86a1029d10c65a78b4887ff1a840b041598e8625da052c15903461b84a78873f0986147c00389eb143a26bc5f6893f290e27f40ba80dd02fe1b2c50a816115c6421c230850117361df425889c7213230a40348a0f086a110450980a5142105660ac81a3800e285a0acc159000e26bc199800713fa286c4f58a1d034628545718516834753a4003893f069a05d40d191b323f2036c07f83ff1425068e28386c702fe001ca2381a3088e1d0c21d8a1117fa029450941a388ca001c4e384c30a3e28645908a11111a146450785a112ea073a0acc007135e130c003887920be494c0ba952b143627ac50e80db14261b0c0ac8a15231a21dc24884930ffa21cc38c936d0c4628442238a1882b3001c509893f11523d041c8843110c242ac344815903462842218c00714261fec9b68a11088e44bc50c44198d2642aa20bc643084a0a821ffc507000e14245738f3f0d12466450c43fda8a231ea1f9c5e314210fb60fe8e4087cf05bc0c2922687c331840828d3a87b70fa477943cf8f56085a1d4c3d7027a443219dc33b0fe90e062c6862686ff15745e1437d8a2618221b7c23729590da6660823f11d10d9e09188d686cb00ac5c9436387d22efa1abc1150fc50d4e1a68926868b097491143358ac622ba198c04707fd025e26f8096864b18bc315863300221562182c4751f0d0bbe9d7907a80e300d403842ed91ea1c4a16dc58917490b5e60e94a502123032157c509097609dc137822781224e520d1c0af2231062e31693ff034505662848ae7031605c40ac41cf8a6e3bb20d5cf531df506661a9802082b3142425d84650a3e0e04906815882ef0d3476e413d8a42457a07dcf39242609c2050c36706d24452010c6d50e510066a2d87cc801f1a8484885110e7a1b4c66a8708800f0064003800f01420082054cc7110fd02863a18977060a02844db949d148902862618743212e136c9c38977148d0086003800f027a008405080a90d121a8407d8fe3149d03ee2698a50815300840e7903f029603ec52840a1800e003c09e80a101521a840108177067e05ec28489d3057a170c80c83592036052c31187d5092a12749258a3d0fda0dac0cc842f086a43820ccc37f145216841d4417789a61a84529414fa07e315402584c3044d02a6007813d207e052c00381cf0142008405480fb867e03ea054d03f0a122b9c09f8c55009644149f684c3241a54c4232851f029e0564529903f18aa012ca9885090986147c39f80a91b99056636d834327de05620a7c50912621cfc52940a1800e003c09e814f09a600843448fe302ee028419d8a0c81433f8c0508a0c82ef134c01086891fc61a6c28386e102f6142418182af02ee1f4c7ea8feb03321b94217809f0bba17944ea89e7147e4dec0d582cd129d0abe0bb87d31fd64bac51a4177a6e227520a7c13d001e001c010903f02960abc010817b0a0e40fc0a581971faa1f4c0bb8c550096073c37095310a12130c28f8ae7241a4fb4882813f029e3dec36d93ef0eaa16b41ae82ad057a4bbc5928b2b26f6027c26642af8a0e1e2a0e7c50908ca130c28f87392a3e261c4988c9105f225d2010c9bb0042073c35089bc839f130c81f8c550096073c113c19d0d7e06f422490da839f1cfc4de41599e763c842ac402180421424498819d037a1124237898717a61a2421e89bf215621b43ed835d057a2b4c56b903d15a90086284815900421ac457341598e720abc35886c30dc254c428484c30a3e40fc62a8ae7241a012c882813f1ef605640e78333044e06f48d789aa844f040c11389ac839f141c36d93ef0eaa0d743e98feb0dd2178c4d94159a07e052c62a85070dc21424232851f055a0af497781cf159e08741a18159264e09c456a8add013e13340c942af8e7226fa113c507067a0d5a0e7c33d07ce42da0d5c0df0a0e4dc443191370fa105de19f83e710dd056628484650986147c446902f0c3e45a43a89304827b003c0038019027a1cfc7f6850d037a261c224843d145a26dc5218735148e0cfc5118a3707263ec48958803093e1e448b5413d8032001c00789b709a62914a4e8a4681670a54139400f816604f439e800f097e144435090912246410483983650096073c86291591c9d04f60598007003204f40ac817683230ebc198415989f60564848814b038206440d590b11faa206c528833f29923f2a0d5d09109f605640a590b11faa1f4c40d93710a5612547e5833f13a906464dd909127da448c1b2804b159a25e488286a10a2212fc9068159029626ac0c889bf0e4226b20c8d0912246012c35086d306860cac1929441065a0bfc195827925de05f66ea8de105ce36920bbc13d14924244891804b220a1a8428884bf241a26e40ac814b02fa05dc5a580fb149905f6848814b149a27842e14177865a46aa0acd09127da4244891804b06ca1a8428884bf08ca148c83690d50d9a1cc49fb85150d4a44b42fd916d1e164d646ab413d827a290484d84fb0382291c521833f22f6214c9ed8a0513be0cb49da413d948213ec57f852d104a1f6c9b88ad881f705ec8e693be8167001c00c80b3027a05dc07d819102fa05640d584fb14a60cfc42983590576274a0d5c19102f643fc80284bf146a0abc2188a3e82b3001c4de80070032)) (q (ReplayFast.packedGroup 6 0x17a60c382631a160974720824b1d1601fc63d85e912a604146a18b970c3f0a0c77a87c11cd117a663d8e41212607fc2b890451cd113061008eec830f02042e18187074617a463d861f04b639042608e8b1de608b41808bff1802208c3d587970aa2424c0ff83b31cd218ae17d84b08c3f3a2c779822d0602342c13a808729121eac7ac83630c373dec77245e98746020418085e90c1300ec2fbd48301a117a67458ef3045a342c13a808729121eac7ac83630bc3497477241878b863a2c779822d01020c0441187ab0f5e1e5c3b581868b870874040455392ba29b40348aa88a3b0a5c6a142fd810a041405a4187845a01fc63d81871c8215a42a8802b212607fc0f081ad9cd21ad417991b6830f08b412d8f671a163b94043802907d202f20bbcf671dc903de2e98c7a81673bd473485bd11e10206059818705fa170c6fc85e11d66113404081ad1dba461c07b896512ae0cf44ac40f79bf21784759844d010206b476e918701ee14c429a807f18f6042c685921b01a24e5477280451d9a390428e820914d20cf453340819a86154c4ab8959010205dc4b245538212041c2a945e19bf20b3c06a8d0b12e617846a181ad051609f414188a51dea3a2c734844d00fe31ec3e08e411ea6210465f8ee51df63bdc6c784711d991786226807f18f6041449945df80d2263217eca93030e02cc550808105f917463348586868300ec98d418781660d040c385c3837637e20c3c34d1dba134c0c38a9515460cf456541878b863acc269834d1dba37e40c382c10ba1061e269834d02ea2ffc60089590a6a14c40c381a901fe11642ef90c91e7a3bd20c3cd4303720424083818718f6479c68545c38b862a54551834d1dba0cf4565891d05163eba2e1cdf90b8606b407f828b1dba3bd47d785df134a0cf43118a8e8bbf4fc455345c3869a247476e85c3132917464b2833d12ad170e4d285bf867a264a2d8c22d05a9161ea338eec87b73b941ed8d0a8aa731ec2a0d4d51a150d0656183411bf22a8409b932d1d650d0654980b308b62a841f582fd958e05de19e8176816702cc39284530a2d072e49f8a0f030301a44e3416b840a07f41018eed07fa3902059cbff180202cc392850d130e150439a84c31fda053c0de843d026e0484099812d26723acc6a18c7b1a163b940288033010a0d842a983411dba0bf473481cb040607bc3cf8749030205ac7e8455394ba296c1b68a5e8a83053c544816115c6363a28ecab706da2ab228dc2851cd114067e284f086832a5c5458341154d13465418ab112be03540588d0a8347185c0d18ef2887f185c26f8ef2816737e405984d3038102ce26885171bf210fc0598a9714ca0cf452b40b393423b740598ef30c2e0b34759931f089e1402059c5dd09be0b3475986491dea04b4059443f94b22a6c5528aa3151610fc5534517837a37e228ac5032839141e28a850716b22dba28acaf5160e0cf45754507867e0d045a645018a023bd42e4843d0c85140632589091dd9137e26f8a85156617a456444df89aa53c42f38ab489ab17948b844d189a2177426a8ac515622a4c530843f158d13565be8b7116a62c045bd8503259637fa268c4cd1de5068e0d18b7b13ca2dca266cac526de2ac224fcf6925051276326855d2a21068e0d18b370bc62cd223cc23f1a9511ce6498cb108e232e2237c1651aa9119e3658eb510e643a221fd1db2596218220dc12b1bf1106670c81bc87f70574882932a87cb05946f941a59bae32bc11d8da882d337cc0b48da8833b08b40d584bb0a1206742248453025a04dc07141a38bca17a45b841598406386a071c22d07c903762a394ee814b068c23980a501ba038c0bd819f045a001c19b81a502b2185c0c983fb000e27ac0b08ae31b150fee116819f02f60cdc0ac8617000e064c0d593e31c750566003815913d6286c2338a14834b112422380071436286420d893e81bb11cc06e80a48327064c2f285e716c1064e5b685e916bd03761168007135e27ac06e8a1502c22b8c0c98fed14360cdc8c68d8f096e1d0c5078a190882179430b8d8a8327001c4f5822d0376064c49f8787015a21b420c8a1b0e7e2e6c6518d8f01aa0fec70c832e81bb001c28480dd1436069479f8a19087e24fc224843d14221fcc509443f8d86500c43487b50bca001c05682b927c6090a0d2c1bb000e24fc056822d14360cdc28386c3034a284406a843f1a161d0c50c41a5800e286c28484650a3e08b4223888d1432179482b8179034a4b9a230ce3d1a0e08d474343e5a48e47249d38f5e8327001c0dd8193015a24fa0cbc00713b502960d180a5032e038e7f6873f0a1a05ec0cf800713d6053c4c381bd142a2b8c507844901c628420cbc1970149066e63d810b1a15065e00389eb000e276c239817b0a3a067c0038a1b0a0e1b0c0cb846f142a2b8c230918d0d2612dc8558a0f10c221ac22087cf0f0a2034508819b07ca11e2237c0070a1206744bb8987037a10f4224849d1431065e239800714361d0c50c8197142a46343498493096e42ac50788611ff6442c31184351425065e0038a1b032e11bc4fe449d941e284481e8a12832f001c50d87431432106c49f86c30a0e22ac0bd84491422178c3f986e9142621ac3c281970686087416680f5029640fc453869b0609106e283817b000e106c21f8a13085e2842239c0071439) (q (ReplayFast.packedGroup 6 0x39a417d903a8c3f040c082845b1a86109430f46339c8231ec01983e906c6090438f87e903fe1db473482fd0c5f0a0c6a145e1823a01ea0d6ce410ade00cc0ee833503c207f40d68eec8ba33bcc2b38eb3047e00cc009852708ae154c6a18f970eda1d5c48786371de9154e01f91168a8304cc6fc44d18b1e42ba266cd0b00523acc0858e411c2608242b79221017d10fe014810b0026149c11f856707d202fc3b487650eda3d643b787571f32243c7768ef50cbe115420a84251a86014404280e6886f083c085925b1d1600a41d385612502403c41a8e690ec2512c111c28f1a85084e1458d4283ef04d422f41178c8a31ec00985270cee19947768ef5022e105422b810305a6048c6a1808503463b947b384cc834715741f494a0822f16f4776858918f6045c7728f671c82424c120855108f61e4a08bc5890aba0e9c34b943c81bf021c042862e814f149c22f40a38af644a2040c1171bf1004e26884370026029c0408eb30146114456140a394e60af455040818102004c0988df88103029c00984510146342c63d8029086e2ac4009810301022b0c2a980de814f342c21b8013014e04d4759821304462a0a06fca830bce3fe47098e051de5029e21b8aab1a16029c06f8a8303463acc709823f1ece174477941a3886e2aac53986771dda424c7b39466814f31ec21b8aab1a162ac4009808106022b0c22a8415087e2a0c0d180a70bce3bcc2a086150b7607dc2e78ff883ef040c0918d4300a235340fb8e8a8a8331342b88586887f31ec01481030aa510de0098453086d037e06f8d0a886f150421b80a31d6602045ff8c01087e1b8428686d30e1a53c438785790c2a3dc42e7818d1b9e3a122a0c4370026150468585c3824a37e22a0c4370427028c0098103042510de21b84d11a1514c630a85cf1eed13460098459825a37e221bc0a30102027c06f843f0dc21434369870d0e1e53c42bc8f5f1ff1037e63d80290026040c2a980808147004c03cc1371bf1004e040801312be01e422c8d0b014648646a194d5086e2ae406f888514c1028e22c8d0b01463acc009895f18f604246a1808d01a20114720820914e511660518eb30026257c2688081013e042c083863918f501e6009895f01463acc56182c11541004e0518eb308b2004c06a8d0b00f22554111cff91c2608fc01f94391de501e600980d51a1611640518eb3020e37e46a185350a62015c111844d01aa01e488f803f1e9e3b947098a7d1501088e21f86e129e20ae40588ab28027004c22684590bc21502109c2130101004e009895d045a11640518eb301020c044b0868d0446170c74585e11a1648641348d431c8246c43d58797077a0f2477286c51dd9178622c80130102028c1094223814602042a08213843a027c2a9826d00661782009c0a31d6608b422c8081060218cc1de83c91dca3bb43528d0b00760344009808304463a2c10987ab0f2e1b041348e410d8b082c0ee46c1921609ba352c45901463acc040809f020e18e66a18057043a242c136463388b215040518eb308b2020404f81071a86015c10e826d007e01ea22cc0a31d6631ec22c80d51a16042c4aa8ff91c2608fc7798e05089a256c7b385d088b331ec3198d0b08b2113463d86331a1611641d1822d01463acc04083010c7225744b0821d1d161a341348e41041200ac3528d4324363b940ee92ab0f2600147b08f948d4b23fc95891b08d1b3bcc2f189630a1a4cfa31cc459074608b40518eb301022ffc60081091bf2350c21a8531011a486c0688ee5043a002402180450202363c720826f0312521c1048f710c2222e42bc92d288b308b40518eb301020c0422c86450c72350c0848051215208744b28e8b2362022c3d78f610ee21edc07282c9067e523a31cc0a31d66023406880451c8208244c64459845a02041808459082a18e44ae895b043a3a2c3468d43011a486c0688ee500860db440289468d1b01448d8808b28f518e60518eb3045a020418081091a86023490d8b9701a23b9477a80451c8208240ee87931ec2087495a8e8a8c6731ec0518eb30102042c0148553845a0c0410e8e8b010e084c7b480b4872b027c779827707d205da051c0a3072a134422685528c5f21c46a1455380fe0e5426880a3089a028c2a986711de5154e63d839501aa342c05186770aa60fa47728f53099b390412088b6872b0b3c051421987d2061e1de8ee48157097484940a381020c045ff81871562257c268845b045a117c1d18a73072a0ef41e483c71dca3bb42b084cd0496098c12e8e8b1a16390405180ab040239a41428ef50b8a08643d587971eb24bdc1b9846d21720bd40b09468899b2b0c5398ab11de613341f486470e16342c77a9349050a40b4720439594e631ec1ca826304ba342c720810503fe350c2f4c2831cd10e565398ab101023bcc266870b267e14441ca85e91a16096c35a90928bd33bcc04f83e9210209d21cac2450492424c68583bb0729061e0408187087e0354370850d0da61c3468594f10e1e15e46a68e8b046a0d1472041878c5e31ec2f4818704c6342c12e8e4104963a2c043822d01020c041de83c904263b9477687ab0ade1e5c92f82011cd20a0417983208c5f17a40c382631a160974720803104963a2c043822d01020c0410987ab0f5e1e5c3b5836505fa3bb46a183bb05063b9473481ff03b9) (ReplayFast.packedGroup 6 0xd92046c083002631ec29383d30a623bb2041c08d0106342c77980130a4e029c09a878d1dda15740bb8e4124ba3b941f4807f07460d8c38c87e7045a08e441a92af1d16160413c870b1cd22ad42c584d50b4505de0098527011a029c3c68eed0106342c779824112220e8c10c83bd0e323b92053c08d00f2029a08bc3e91dca0eec7b340a782ee020c6858c7b1de6029c6a1810512ba0fa430d40a798f602340538eed022e081c2f44117811a004c29383671dea029c7768ef30aba045c1d181770106342c3be88310fc20d8c7728583009a11642a0c22d03d1116608b83a31de6029c776855d011a004c29383671dea1df441788130b12191c2de845908b61054313445993820b3c0464117811a020c6858ef30026149c08b845e814f02340418d0b1de6004c33b80a707763b941f4899882ef020c685808d1de6004c0bb811708af01e40534177811a020c6858ef307461ca43198ee4811b02340bb854118f50e0632f84d082ef023408180831a163bcc759823f070205dc1d186391dca0eec776820f087f07cc3aa8d4282ef020c6858ef3087e05da1c0cd0b00523bcc759823f1c82082482582238f321dac17e8d4303e704846fc408d811a31ec75980831a163bcc009852703e609dc92e8ee50d4a174422f41f3811a31ec0418d0b1de63acc11f80130a4e255453f810707d208646a18ee508be115c9229216811b020c6858ef31d6608fc014810b12ba25541f4839504e63b941d183bb1dda19342ae820f201e258473482910cf5020e041812f01063bcc009860901aa096c72082491d1608b42938c7b0d7a15443c98f610eee0354116825b1c8215443c98f611efa092474583671dea51d42f440838106170c04640d18aca17b2046c08300763acc77980130a4e0354068809104de0e040f940839d663bcc63d82232486011474584590026149c0688083011a350c0848051115a1ebc3b880e5033e44e2111c45918f63bcc7598e41047a08242a8879b102a1e643b0802b0026149c06a826f0122034402382231dea1c7c776864d28ce23dc47f868c8e3f197c489845f1a860e8c47f422398f608f410485510f2a1ee43c98f7d0c92088a000c5630b1623dc41788311efa1e540fa80011e1d034e7208eb30076177404f852702521f14776820b0f924c2c0698e8b1eee020c3e38ef50cb644b422f8617189a0e8c38f47c98a4e04a43e28eed0416177404f822d04ae3a2c3e38ef50cb647a422f8d4307460ef4045871f9dca46e445c871f0f2613d478a8f611036085c3f885c707e11f1e3e28eed0ac6082c3e383a3077a4a0477288310f2a46e23e3c7c51dda192c10584572a1e10547728f1f271246e23e2c6691fed1f0e32d912c8f6b00b42b088ff23d64a023c8ce410ac631ec0288eb3041200ac772946711fe4aac3ad87631eee3df440a890d25021e3e73482911de91e267208eb30ae219a41988615225a3b942e78ef50ade3a2c7bb8bd723951e1e2b1820900561e643cd8761102a23fc9408d430dce3bd2298ce410ac631ec75982090056117c32d8ef501463b94a339281105e20c441a8f7d0f2a1d840ee88ff1eee1e246a143d39c823acc2b8866907a608b429843d386623b942b785270cd2117c1d182090056177404f926111721c7c3c9879909ea3c547be8f610ec2206c47f87f11a860fc437383d31dea4a0c9d987871d151e3633b83c903ed0e0601d8bff180204a49b58e8b07023bb41028e6900b611ee33e807b076a0f1c25843818b8204a41e4878b08be115c968805b0c8a197c20a8d431cd23bd44569521070107ce29380b39d6600ec779812924ba3b942b3936b1d163c9405983a3079211ec7768d430c9a07cc734855380b6242a059c1291de6117c22b84150aa6350c9bf86450f16197c02d80b28f1700ec094929a88f73bcc776855d1d661934022808d0232034c1278e8b0b821e2c734829d1dea19ec940858908b620bc20a847a8f17162c2d3881528ed1e269d98787851e39a2111d3b31cd2088c08482c68f0b07fc13c8e688d7b390463d8bff1802424c0ff86771cd2116c22f86bd05f6201a3bec64724fd1dde3a78d428eeb0a1477a475580520bf49ab88fe8ea339046858c7b005215ec1d1873b0c3e0eec2b18eec8e77390463d822d046a2d0c7458ef50b9e09f46a68fbf1a86191477690930ac61624a2591eb0b4d1ca663d80290746390412087291d66042c10485510f321dac39ac761016a001403747299c82090463d80290746004c29383bb1dda424c1b287990ed60bf46a183671dea191c90246a5874608642b38363047e18e43f386c1020e20fc0438d430d4a3a2a390c57d04ba4aba38cc3630fce20fc2b380130a4e1b041bf80851dea0d9c6a1451d9dea14747454713866a082c3cc879b0ed620547cb92811a863bd408e86e78cb647a236ac6d5040217a236ac5c51f520772362c367050a350c7348201296e1e4c0ee46c18066528c1b846a587920a5c776837f1de91a5e10788330ebe4a0403788ff1dea014c346cb471a8519961b8853d24aa49047454639806608fc1f483631eb602fa31bcd0b1d66042c0198e411c2608240ee92ab0f320014946461f81be004c293861f1dda0d943c987991ec21dac17e8d4306ce09f477a92831d15187e33880df0026149c5ff8c010ae23534745861f016a1da43cb926103fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8142c584571d160a5c6a18531820e25fa0f8cef30026020c14a8463099a342c26a8eb3047e3bb41f1837f107220fc7be876b0a6239a410281f08a6300fc00983e300b6116403d8d430206021405d44d581063acc3528186899b3bcc77684cd09a914762c0862c89ab04a42ae8eb30c9a0f8c2a98e69040a162c22b8e8b049e2702266c22d0ef23c92231c29528a2020a22cc0570bc10e061e4838088af17048d19476852b3bcc7598e4100260f8c14a8d0b08ae39a422c8eed0c9a082c7a885bd0b823bd41488e8a88af00c4759823d0ad2004c1f181fd0e2e1e4c3cc879b1ec21dac3ab926308ad116604183c91c8200c4759823d0ad2004c1f1805b05ee0bcc76e8ecf246651a40f087930f321e6c7b0876b0eae3eec22bcf972902147214acef31d66390411e85690106004c1f184051dca00e40fb8eed0c9a082c38b879b0eae205447e41f79c8200e47798eb3047a15a40538e6903fa1c5c3c9879b1efa3d843ab94811dea07dc7458bcb000a49d20fbc29724f2350a053c05b0f15020e7598c7b0106029c14a81f6887f00a4042944b26ae02da21bc22d1f8d0a56116857d03a2004c1f1840308163b946858e85005a042c2e784371dea196c14b8d4300a2021405b87690eca3d643b78f991dda163c0738415052a2cca21bc0130816342c2018ee5086e3f1c77641f7814e020c63d81f71d650dce14d8b3283ef004c1f1840308163b94685802d021602fc3b487650e9a3d647b08f991dda0dcc734805304064ecc77a81f71d16495429f81f486e7102c68584031dca0f8c2c9890907461992053c08318f63acc77980a71a1608fc014801307c6042c05f876d0eae1d943b4874d1ec2498c74583e3047e036477a81f7852e350c02882911cd207be10181ee81b352042b385651dca3bdc0269308814f3bcc0418eb3014e08b47928c7b00260f8c2028ee501b23bd41488e6911aa4ae477640d99dca159c63d801307c64ae4776820f01a7519c7cc93fd0ef9029e779808318f63acc00983e3080a3b942b380a725723bb4326820f28ce240c7cc40a7802610147728567010631ec75983e3049e3a2c2e080a71dda19343a98f98814f428c041cc7b00260f8c041840b099a02362018ee48107004c1f18eb31de639042b4823d18f600ac10487170f361d5ca408ef50f263d847be808d1a86014445680831d1502367208eb3047a31ec104802b0e2e1e4c7be829d120e39a2041c29103de39a2009c083011a029c3908e410106023405380d31a160ab400985270ce204d40fb845b076a0dcc30b80d912c225744aa82351d1609f46a6857920d6251c78a881f109a4b8430e914e81b3029c04186711c820dcc30b808d0026149c0fb83bd1dca034c68580d9046a02c47458d4d0af241ac77b8a2d1bf211c46c7803d218e22ca06cc373011a004c29380a7010619c40fb83bd1dca0ed43c68eed026a116c0698d0b01be0ab42ee8a8514fe036430e865122c6214206cc6171dea10fc215946109b213ac06c8614887f09f436a8e8a86e702340098527014e020c33881f7077a3b941b0878d1dda158c09a845b082a0e8c0698d0b0062072406f822d04963a2c3628ef50b12171436a8d431f6a1eac3d887971eb220a440b92f706e618a43478f150d921aa4423881905ca118a069c2631b71029e046808301a615f401f81e901a6029c0468083007e0944a1240a7814e034a1e9c7690f2e06b2069ce411d66023404180130a4e034c6858e1300620f4c1d183c91dda158c38943d39c82004c046808301a6342c0188e131d66149ca878ee5035a1e643b58f971a860474404408d810602341e9825d1ea601e404680830ce20f4c12e80130a4e3f1c89843d398f63904015808d010605dc68583d307461d44772856f0c3e08d439d8e8b0af215c413e8eed2126350ca25875d0ec61e5440a9479236e16a4179858b1cd10f4e04680830ce2115c0094177825e098c06a408d98f63acc0bb8d0b021600a4046808307a60e8c22c8eed041e13542288e051ff210fa26acc7b1d6602340bb8d0b0052042c1e984591dda083c4a944598746342c041857d03a21774009859d0cd20eec7028ee51d163fe404380b50ed21d947ac8f6124aa4a0c2dd853d1dea0dcc2c78f15103e2134327896108722ccc1a7864287a731ec75981771a16042c0148083011a15f47b38ee507a63bb4a3385610d2e1da422c87c31dea10de325843688b308b412880b5010e3a2a1e9cd0b010619a47028e8b1ff2021c05a87651ec24a0c7c68ef482ef0234053d1b50105023663d808d02ee029a111c6b51ded05de1d181031d663904104802b010605dc6858e130c6e3b941dd8eed0ac60cd434b87990ed21cd20bbceb31c82082401581191a8623fc3ad875d0ec63df43ca881502ee3bb42b18365121a4a043c78f7682ef3acc720820906621e24772822d03b9029e0468c7b1d66390401580830026149c0538d0b1c2605dc7768223066905de0098527010602340538e131a1631ec7598e41041200ac334822324be07742b68ee51dee4d9c4e0826d0b9e1a84a5940a7820631ec05181191a86029c3c88eec814f01440518ee51d66390410486690f1211541168257082a0774745879301164a9a046cc7b1d663904104808d1a16042c4a9408d98f6020c00980d5045a02341d18e411d66149c1e98eed0f0e) (ReplayFast.packedGroup 6 0x4020c3cf6f276505460848c34827708f477340d380b600ec094847a811b0234621820f1c710236105820918e5020e1d1838a80f70e9c3da4039825a37ca009c08d0026100c00983e300f6020c046803904ba1c8463d8fc71dda0a140d68e688073020c03d808d0cba004c1f18bff1802390406980df18f60a1473482011dda15c42528f8d07460f2c1e18ee50962054401c856f06e23a2c3f4876d0276342c11a82fc827700ec093867c81bf39040ff851a81a73904046808300260f8c0698c7b02a23a2c2058d0b006208d417e87690f2e3c3c0ee85631dca3bb41e18f8c81a73904046801307c6100c2058ee51a1615bc0a88e8b046a0bf48e89260816f17b47ae80de811b020c03d808d18f6004c77980d31dda04ec68583e3026a0a2c13f8d431d16021411c8bcb0f5e1dac06f8033030e01fa046c0d31dda0234734801300f6020c779813b1a1600a41f181c91a86021408280b70ed21d342e941c980f60a2c041413b82763904022825b1ea906b646a8ee482770a147348201050a39a42c5827f1d1608dc2e08f850425034e779808300f6004c0468e6901a6342c0d6813b00f6020c13f8e8b0472021c00983e30052088a0d6c01300f6020c0468e6901a6342c77983e31c8209040a894ab1d15054603d827f010504ee1c08c7a81bf021c11c80bc81a7163c3308ef307c61764720827f1d16170411b80df03fe31ec1458d4300aa022c41d87ab01a600e40a840df8bb2390413f8e8b046e163c330828b1a8652dc3c9855103ba31ec069cee507861c72046c083050a01ea041c07b00260f8c06980830e4231ec09d8eed01be39a446a808c81bf04ec776807b01a6020c3908c7b04ba004c1f191b51ea6342c772946701be158493281050c5d04ee03d80d3010609747e3408381a601ec0098e41035a020c6a1827d03c1020e72082951dda020c73482010ac607240698ef500f6004c1f1805524f61e7c3f0840b1a16037c01883bf2522100c77283610c7604ec3a440839c8206b40698013010607821dfceed00260f8c63d9093020a10fc2019466852b06b472080d300260784009807b01a6390414a81ad077e39a477a83e304fa350c1e98d0b01be00c422b80b70ed21d3493d81ff07f9115e08283fda54a31ea1e9c0130816034a1dfc27903c33a2c11a840b1a1506b672083bf1dda078474580d307a631ec77a85c5052a01ec00983e3035a00ec6a443d380260f8c1b287990ed61f9c17e8f991dca103c68543bf9c820a540698ef500f6004c1f1866b03c23a2c2e289c1077e39a40ff8c7b07a606b668580df03590f4e09382d4877f034c2b8807b0cd63bd400983e3050641146a183a31f6a1eac3d78f590ed60bf4685840f1dca00e42b7837083c301ec0698e4100260f8c13e8d4307a609e47348055077e342c06f8031017a1da404681519eb21e5c0e483610ade18ec3a581e1027711b409d81511ba2363a1e9ce41052a01ec63d878513810a560698ef500f6004c1f1822d04c6092c6858e8b01be17140d6d4a705f9034e03d8ef3035a08b406982951d1608dc9628e40852b08b49628ef31c8209041df8d0a81a706b41168ef51de60a540698e8b03d308e49178d0a81a731ec779807b00260f8c13c8e691f8e3bb42ae820701a61014685802907a6350c082808503d10a5663d81ad1dea3bcc00983e31c8215a41208d0b052a39a40ff83fd1dda101406943fd835a01ec77982411a1608b465343d384fa01ea14acef3035a390411b80831d15034e63d80d31dc906b677a8ef300f6004c1f181ad1dda0dfc41c883d1ec23d6414a83d318f60ff47458fb52506350c0438d0b04b60d5a1fed51d048a16042c18ef71dca10349e48d8e87a70a5477a801307c60dfc41f876b107a3d6441c8f7d1f323b941e985d31cd10f4e03d801307c609e47a98e8b04b6342c043802901790a5677a801307c60dfc41c8f611efa01ec72082951d163ed46a182831cd20804a3a42fd80623e6a14ac01307c60dfc41e87971c820d9463d88391efa01ec0418e690402412c93d8d0b1a8609241ab41ad9de606b41fe807b0bb2342c00983e300520a541228fc6852b52a474542238c4a02f20d6c07b1de606b463d813503e30f2403f41ad9c8215a477a807b005607c468581ad1cd20a0c0418d431d164a6417e41f18ad23bd403d8013052a3a2c0f8802b0ad20f8c1418d431f6a1eac3d887971eb21d5c0f088b1080a3b9431d869304450a562b4808303e339a40d6c1ff1f4d020e13c807b83e2020c0d6803f0afa150403d41e9a4f64d8c05b407b83e206b42be80830026102c68584031dca00cc75983e3052a3bd432d85c907023bb42b081e91d16021c05e86c10ed21d941d1874d1ec2085c29f807b1cd208143bd407b807e074402d859700f60a6c2198b3283d3020c0d681f10afa00fc0f4429583e206b42be8083007e004c2058d0b08063b9401983e3052a3a2c0f4c25103d10a56043849f017906b60f880130816342c2018ee51d66384c1e981ad1dea07c4009840b1c26342c2018ee500663acc1f18f97017a350c0438294835b07c4009840b1c26390468584031dca00cc75983e3035a1e4c3cc8f7d0ed63e5c05e8d43000a021c745828f1cd207f49384295852e3a2a0f8cef308c63bb42ae8eb30c9a0a54041801307c61334685823f09aa07c477a889b1cd2)) (q (ReplayFast.packedGroup 6 0x172422282cd1f7d022e2838000805731ec0008eb30056040c08581091a160b6c6a1402b9d6631ec00980070056022c734829d1dea0344776820f0c962c72068c02b011639a414e8ef50026001c5ff80010ae20a3c2c982990b724d3c26282fb05e6221c85c88a50861022e63d8eb3040600ac009800703e625b2015ceb318f6004c00380011a860144015808b1dda083c58e864b1dea1724148859701a215f48da83731a163a14321841509b5022e00085710056164c2dc84c517fe30041d9862a805731ec6a180511d66004c00380011cd2080c58e808b1dda2434325858b0f463bd40fa8761045a129420591b5225a39042bd802b28ce01ba045cc7b1d6639a41018d430002022c24f8f8c85b737e420581c3058703fc22d408b9d66350c77a80010ae231ec08480510026001c734927b0b1a1e8c0fa87610ee208b41fe808b0b9e185420588cd1a15022e0008e8b05b6022c20584cc81a3390475981090026001c7458f770f520b0c29e80d08a0f04140bb8d0a89b702147d68f82899b039c20a845482ef102c0bb41f59f0207d2252c22d18f6342c709944b1ea6519a24fc3a30212080c009800700020eec1fe8ee50eb61d743b0802d1efa1f843de9277058614ec116837107c640a21fec3a3077623fc0168ee485b7004c0038e8b1d0a0b6a0f0cf1903c10ebe69b82351a590e061c08c1486e7165c0e9864106e50e5663886871e310e0662d823518850dfe01f81ea86c712fc34d86be859705bca37428d978a2fbc11d8b8c843300fc24f41e9993634042388d0883c348ec2fc80d4822f38e468182351d050366a7b8cae809b00f40f04001800201340f48291022e093c685822d0026001c77982791d663bd432480d9163a0a3c146821d1a86041c16487bb0f723d643fb82cb1dda083c1bf8c7b07c608641ca42cb9dba30045ff85930aee16e439683a30a0e0d8c0ba83af1dc9045e00980071de609e47598ef50c92036458e89db094a08fc7768d0b041e490c2668c7a81b33bcc13c8eb31dea192400980070cf60a3c2528d4313b6093c685810705921ee43fb80d907c6045a0f4c1e9009a0b2c0004331879242fa165ce411de63acc11e82910026001c4ed82771de63acc11e85690026001c77a864907022c7433d828f0662029c6a18ee518f6042416543819d6608241058c7b014e3bb20f4c04d04f20002036c2411a15013677980011d16013432284db03d23acc32686491dda3bd41c084d1053a31ec1d183bb1a86014477288ad021200b43d5875f00d907a626d804d1d163bcc00087750c8a17043238eed0b260a0c2ec90af1a86342c1d183bb011608e477282170f4e0d8a068c7bb0f2e472a026c04d0026001c79289db04e63acc7458ef31012040c16487b71ec222b408c8d42809b136c7798e8b0b82004c00380010506350c0f483fd1a1608e43a389db0e9e3b9416687b1009a260c3ab9309015e034477b43fd84b60ff20f4ce8b0026001c77982cf03d2276a26dc013000e3a2c7798e41046e276c1378ef3046e004c00389db059a2022046c08d1c4e31841068eaa81ef03dc61a44d5838237ca24fd2672a35127635b870a85fb17bc29e85f2835b06b417e44599a8208cc69b42dba96e215a162c091049e46520a8c1511bad07de36691f0830f0e8c22f416b826e37ca07bccaf020a3492059c961000e260a000c49f1de639a475980f71dda1934102816b000200fc0c389c10166342c13985311a860a5c22c8ef50746086416d40b39d663bb4102816b016600020c3c49f1cd203dc776816b1d6608147798001047e02cc68540019d660814779864d0026001c720823d138209dc00082c507461eec968874d121a350a0b5ceb318f60814029849d1de503de24f8e6901ee3acc779801302d6061c63d81f709aa19241c08ef489ab001c58e41f7830e31ec7798eb3094a05ac4e08277079204a419894d51dca0f8c0fb418781ee004c759816b1de6129400384d5030e3bd426883a307763b9426d8d0b0216072492b836289b7001c252816b030e3bd426883bb1dca00b42b383a300a627041278e8b0b82136c6a184250232116c1f1837124e61f7a26dc1090f5113567798eb3094a004c0b589c1000e390413785510f261e547be87b927663bd414b92871a85061e324818681ef3acc779864509aa3bb433d858b0aba081416e85a51a8620bc7be8f6101ee136c14b80b31d16498c68544d59d663bcc009800702d6147463d865f09a914760b584a50c8a061c32f8ef48a373d1c03e40b3899a02ca26dceb3040a3bcc00980071c8208f44e0826f052e350c7b7890c89ab3bcc75984a51382191400980071dea0f248cd8d4308b24b4401f8276894b08b411f823d1a164ae472040cf845a033a0e4c0530391127e6fc8137101111ee1438d4288c71b5c03b44578e1e10fe26d91208837001c4d043fd88360b521f0cb1d000e29d21e9cb69000e2b0a1e5c1c703690f0e262807e8717162c2b185a52406497a076c38b01d90efe6a08c8f048234b21c5c38b0402081c621438b9c7231cc0ff8e6486c3119459d41a3810a04140d142fd87c233ba14ac1d10a39088e2a794ba842707141f2415182a2349205fc045009a104a05dc0bb000602fa080c09500bf040402f885483c3431c03b41c9805201ba0d6c1ad182a041c61041ad8212042c647405f80be) (ReplayFast.packedGroup 6 0x36041058d96841310c41048c2b041e36ba0acc36106a239840ac436186a2312c0fe8c5686a331a47308e2e8613100c8844303807a0fea104c4310416082461b41a79576298c0d0896082ef178ca18881b1faa3fac85886e50d12052c0bb848a82a713ec8a8940a81bf4c040a980de830b1ae441541838a5216849dd417f85064f1a017c02f00460c0c2938183038e14940ba8351223643940db80db0c3a10940c2402f8a4e060c0e38ff502ea0d8418180070a4a22a4455893f143a27f40bf81a721fe285450884bf005e286c39e83090ad500be00383030a4e060c0d38a15127e05fc87f8a110a1e071c01785190672283c8fc83d486c3001c50e8a190306001c844881b1faa22ac45483030a4e071c27d8ff513fa069c81286cb142a052c03583f3097e121c20a430986120cba0d3c15717c5060e81c8182830b001c5098a1b2862206440d87fb10ee107450a839106c1060e0c2800713fa0fac2928175030a001c18190e514361b1c0d38a1506c212fc0bf8023203e1cdc50c911b06a213ec5098183142250c428c881b08523f540dc86b10d550c0e00389ea8307060c24785ca830b05d42938dfb000e27ac0c289fd0606001c27d806b204a3f5440d85291e2a283c50a86a121890c0e0038a1d13fa1b2c4f5852714360ccc0d38a15097e00bc19c849707ce137490586891eae1a6c806830302961ac4a34402f8d9613ec0174185800e149c81c849713fa13740c28515000e27ac27d806b204a3f5440d852b1e2a12cc3298a148a2b40e4a6f85270e8a0ccc0998000832315d40c843f394360fcc88886e8871708041c541cf802e073a283c01725d9067600b819c80f7083c03d44ff8aba1df21a0c1150681028e20780a288eb1b3c5c0418b88ea062a050c0a1111102a600b80a88997081c80744c9802e4ba216ec20505b908a636e8228883712d44ce42db867e0b6a129c33f04a50e4e66e8e091bc90dce67582411c450cde579800714c10c6626e905a85b70d64129c7d110a63d147fd84cb09924b220e6c41b1431037ea29920e804312fc35f40118042037c00841838a0647520c0c1651c19053e67c84ff1d8d005e269801681bf19049a740d59c020fa4706408b931a01a44cb40178a2a26944ca80d5002e10f45f6844f0986022c28690970302053c46d81811332022c4d0898b132e266c4ce833f06da060c77c8343132503564d289950302035406f89a30632268206fc453002d0356a748017934a005c4ca406b8296424457140179266005c16d8fed0726022c03581bd1342264c160833d28e6266c21a834d132e263403f806918f901ae370818101160cb406a94f101620ad493540179266265416d83931fda06f4129806b065e177c00b406b8876143437081810116147c196806b03120354a78899d2a0e0db45c88d0f01be44ec0e64253889a265a00bc6050876113428684c30302022c28f8175002e01fc34f86990d4245845c18c7f0a0e45a41b6825304be23641a68ff085b7269419b839313460dcc4ca898b05b626821b9c99513420dcc199433792660cdc4ca40798a0601e219bc337089a022c4cb82cf131a01fc15d89708a0f31fc60d83e9190d073605882b519ba33446758671039913fe1f48ebc896f080462b4393830226621afcd5b2a1638420c0c449030100861a7802085ab07ec9ef41818116142c2618539037a14cc04584c3085e0e4c16a8a13088e286450e862313d61104507893f115226542858539037a004428f817509fe0cbc4fe8309142a06041af4309911a1a841b0851d06110d7e0bf84b7245a421c34487810d7e1fb41af44ff89fe417c830877285ab10bc2238441000e266c4d289331342188c160850713264d7c4cb893300fe0b544b8898c8a3b31c42c886be8a2b149c0524507867a50ea1c9c08b0a16130c29c81bd085e11042938333014a111c4ca899b134a24cc4cb89a10c460e4c160905f01b61d642d0898c89ff001c9af917320bd00ae27f802a860f1b2c183441fa53e0a9a03cc69300f23f3216dc0071346269449982db083e2664217899a89fb2bc40038a5e89b725f40038956899b25a4003895088cf2bb40038a5a8307060c23344a583da32d224fc7ad1bd20bac6d344319862376c1068da487e70fcc50d408b811626542938739014910561a6817283eb01a461b4173a3f205ca045c1f50892022a1fec6231335022e045873903e7001c4d2408b811607cc0fa8007085e262c499841f1335022e0f9808b03ea1b84199905f01b6001c217898d1242266a0fac73901161b84003874303ea0ccc20d8879134a0c66003899901a221b43ed800726e2420c52a41f58e72022c370833303e60c640fa8007134a0dce003801f24a6266a18cc00703ea262c16dc007134a24cc068833f12dd07d6003899883e71d0c20d417786d61fc47f5908481bf0c6486840d18bc61452055c34b17d1022e003873f134501e685984fc8057140c516401382ca30e2000c0791dea00ac00982831cd2000413e8e8b18f605dc0918d0b05aa1f0412e8e4080f300ac145801398f600ac6a1808b0026001c00080d100f20b54055896c81a331ec0158001002605dc68580291a86022c00380d11dea01e416a896d045a092c12e86bd1d160f8c7da8f691ac101e603c802a81a300ac63d8013000e000406882d512da097406f40d19f1a))) (q (q (ReplayFast.packedGroup 6 0x13cc29688190ff610744e5468799e636da20fc2e106650b0e1758d868333005c3f385e1033203c416143058c163fcc1ca41998fce182c2e886ff033217842fd86f50e0a0954130834d083e0a8418282f30d0d1ffe00b8adb04a62c6a3fbc0170381094e1ac87f72136094a3fec0071265094e129830106651fe617b82a48a7f3c547fe8b5684a71fd41298359000e1fe4196853f1e2a20943ed8b57131914fe3fc800706b214fc8368ac08ff3001c4ce8359000e1fcc78a882513461f6c29d89a5215a07349b8898c86b3001c00b899e84a71fd400b8253000e267a129c00704a6269483687f9000e268a129c7f9000e0cfc129835913460cb400782b703991fe600387f7215a07344c693712a321f623fbc0070a7e26923fac00713251cae395832e8fe71fac4f547ef8fd62a223f3c7e706651fae00389908fcf06243f1c017092d1f7e543800716711f7616f80248f7b15f43de47d7857a29e22b3c5671f391f4e0178a1687fb0ff44d247cf8caa48fc29747cd99d23b1411c8cf68c1339bc304823919d91f260178b64899715841d384ca8f8f33fc65182e91a350f5639f83d4845b08b458547c5845a3caa316c22d0c591f0e1168dc48f7b08b47c540dd845a03722d1c22d0b4514561168cb6832f14540cb47b5845a2f921f9c22d07e51ec68ef819686130c240cb47ad845a449a3d4c22d27411e9e116907c872b0e540cb4799845a3cba3c9c22d255d07de0fb81968f2308b4883478f845a1f0a26fc22d09bd06ae11681aa822304440cb40a98152065a3c6d3c5032d1e2e9bd8196855f0abc0cb40fb81f6065a346c68d032d1e268b381968f0f22d40cb478590f6065a3c0d1f1032d1df611693e88ef708b487b4779845a405a00ec22d00391dde1168f368eeb08b473b4773845a2e2a3b1c22d17bd1d7e1168d9e8eb308b48ca4357845a0d5a3aac22d1c2d0c8e11683228ea708b47db4751845a210a0f3c22d03cd1d3e11687788e9708b4a914749845a36d23a3c22d1f7d1cee8a181968e734d7c0cb4735845a45e22ebc22d0bad1cb644181968e5308b48e24721a7ba065a38fc22d24711c7611693368e3308b48ec4717845a4cca389c22d2615028605081968dd308b496c46e5845a4ae236ed1ad032d1b5611691568d9308b48e346c7845a3f0a362c22d1e991a7679681968c6718cc0cb45fd8bfa065a2fdc5fb032d099e133819684d309a40cb425d84ba065a130c261032d096612c819684d709ac0cb426584ca065a196c32d032d093e127819684b7096c0cb425f84be065a131c263032d095e12b8196819b03340cb425584aa065a128c251032d09361268196848b09140cb424b8496065a124c249032d08861108196844b08940cb4247848e065a10fc21f032d0316062819685a70b4c0cb42cf859e065a303c607032d185e11686168c3308b430c40d7845a035a115c22d045509de13b819684e309c40cb460d8c1a065a305c60b032d1806300819683c7078c0cb426d84da065a309c22d0c250cbe116832e818303040cb40c7818e065a307cccb032d1216307819687ab142425d801721221a84891869d0be61c2c02586d1080645b41ea848481c7038c87d81968d7b2afc0038b668197032c0cb46aba90e065a117c2d917de08bc5e246a9aa121f7a352cc0108211a5e60d8d0f19b6235468a462d9ea6488c917862c83d34b540f4823f1b163b842388ef083bf4ab40ef456d9be636a411e8dd687cf15b41f345158ada14521eac56d07a903e62b680f88b6b15b42da41738ada05ca1cac56d072907862b681e08d2b15b449c468f8ada45f20ccc56d0331062e2b6818a815315b405443a98ada0ea2346c56d19111a162b690588cff15b46e3466b8ada2f722fac56d0be90bbe2b682ee8ccb15b480543058ada0c12330c56d12f1197e2b68f8881d315b4074465d8ada31c2329c56d10c918ee2b68fd68c7315b481b46378ada3cea319c56d1e3115662b68558804b15b40124373a8e2503411b83728c5f05ec915462d887e4b6209dce3902763aaa314c15d02c2012ca924627802e1bfc3a2421d843a065a312caef000e29722dcc3a30b71187e00b80070c3e2c6a311c08711f5187e003905123162b4230dcd1b1a1e11c465146159d3235c42388e8e886310c46f14501924a1402304cea119fa08c473e4605851e04e22fccbc111ce2e1a2f9c017203917be728823f19a517b67398ce28bd3397475c88d51d7d17462e888a88bc318140cb45df9ba636dc11a8cba8bb3470c0cb45d1800e224a2e5cdb71bd60b9c70845c3965a065a2dec67104e9155634a855487eb07540e883f52392065a137c26f0cfe065a2d2cd1d032d168e9118f55008a09ca2c8cfb3266a1a1438842cd859a065a2c6c3e9145915b64558007112909ce4778273032d15a67128e2d05d235722aec25721ad09d613a8b2f032d154e36687312a25154635091ae8a7f094c841453da8c636da0c2c18502b1065e0cb898e8a771b0c42c4533838e06da295c3b1078212c228ec3d30bce14665ae8007156114560ea91a889f7320c0ff8e6c89670b34197448f95a2001c52a44878c5a166a218d38b1ba510a623c8c92882b08e473d43f3a48e3f0433f406d9de601b472043eb8972265a087c0f5021d0f9e27384e1211a31c20d3c1a715850f56a168f1886c300bc05243519aca) (ReplayFast.packedGroup 6 0x17d2203c5f50cba1c3a13bd24704ed0f1e0528aa68117040c0e5800701150f165e28bf9047a2fba1b2cc7518c208f46214351805e29a21a3c5d30f4a20543d187610b16014c2b083a711aa169c998806e8657319475c8e5d1d7e17a40589008862335dc6b38c2f1af10c1667582331a310be611985ef0bda33946178c1084d7005c13542f583120cba135c1c104d50b264c0802f12b10b1e00b81c6853f001c7c141318262049413841978c6e065c195426b8fe6099c5718d531aaa352c32681cc81f700442e88161159a1b5c7a58143090203ec0124267800e0986129898a84ab3a8c3238e9e84470e8c03e42159c860e9c62440bd817a259a0c7c569031e35cc1738d7e831f0b94752418d8fe61c1437f818c82db4a3c787414785ea051c17881b282231a1c3f940ef893e351c6ac40eb94aa094c53440bd84a625b204bc033081a11c43f4876d02da02f203ad05116c900460088097007a03ac03a8403090a181c1f1825504ce098400b833302c20574882846d027e050c0558dfb0c4e1fdc7038de31b6e380410590b4812f00440b0809700ea100c242825504c2174460b869b0d1a07ec15183430665025e07580750bfa1834242860704ce09842e881110c4e025c415829b0b2e0bcc599868d01de0d8c35b82f8812f004403a840302c2305c23e821505f6004400b80750c0e121430681110806058460b847d042a05d43fb862701d60f8c1358697012e18fc2ca888108ba040c7038e011b86402461e409780ea181c242860d0bfa044431380eb04aa09842e880170d1a190c04b836308660a84a368343031d085603a8607090a18342fe81110c4e03ac20183e304ce1afc47182150c86165411184b108da2f4485a8c04842b14849c241118ba2148c391863d0c7211a40278333062a41fc358878281df11a429084210c5503ae03a840300221ad460b816080c32fdc5e882e71815017683f83328023174403a860d0c0e0044313848504aa0984358805d05e607ec81a868c80bb0d3c2e882a30e46107c3c1404f880e3f6a008c0750bfa1834242860704aa099c13085d100ba0184027854f0021025e14f8e1e80230bcc00882f1082d013e03a840708061214306826104d6099c12a86070bfa01740308111091a174434682f10b2e0a8431f858f0b2e174400b8223098a117407880eb01de047402787dd012d0446341944480c30fe420384030fe606349a088e3288a1a0427887f3031a153c9a085d10d6e04445998425084218ac150405d80ea0fe420384030c1a121412a826704d609843f98215031a4d0447194450a9e1a0427886b702220a8c15380610ba218ac211805d009e197c199411186220cca03ac0750cb6044410ac25504c2066617982f10545044616382c9022201d42f08199066619b4334865b0c8a0954133826b04c21fcc00b83010386040c2288214858f044403a866d04ce0b0e29e87f2842b0854013916d193908561618305068e0b1c3dd87b70f2e3d8410a82e51e1e158c6cb4215842a388a1a3c35105ca39241078c4a860b33fc73f8c6f1db23b4c107925a8593044403a866d0332099c3f980170a7a04cc0e24111822201d4336819904c2005c80a42c39d8638bc67c8e7b18d2188c1b2411180ea196c2f08333022201d432d825504c2005c0cc82c303860b248bf803d159a4d0c88b42c98cb619b4334864504aa099c1358261041230f47078dd311da32ea161c0750c02114482181030586178419983010cd219140cc825504ce09ac13080170592070410482c70f761edc3cb8f6103ba372c4138cb0859301d432d85e10666047408842c380ea19b40cc8267002e0b0c16481330cda099c6db42c9838636da161c6690cb61804322825504ce09ac13080170592114482182c28593070c6158db31b46329410488ec8587178419983010cda19a432d864504aa099c135810308a2388c10a8f610f6e0b2412984671c8a39241d38c4a842b209c10a85c51999043e08181c4812f20ac0c7407580ea1ae404b810f03320ccc83f86b505850be63f9816103190b563fc82a6831f1fcc3ff818f04a62c7c58c8fe7161d063e56f8ad91fce2b3a03ac075012e06641308017066607040e693690c4e4c4203ac097021e005c2e49251296615ec03a829d053e063c373811d23fa0bfa161c267002e189c0e085cb0fe501d604b92510af24c7c087825504ce09ac13087f3083a0ccc1a182a105f601d431385ca831b1554161407583f2174400b852326460d1c83f845508b6063435d813900ba01d4315846b00490b0e71a82c31db5025e087819904d609842e880170e0a182c37f839505aa18fc2c7845508b6025c17c81c102710be61e386be812f099c0cc8705065a174414f8121060a12ac04b42d5821e1c142e8860b072a07ec12a8261002e0b54152859b0732063a16ac267021e1c1437f85d10c1609541358261072a005c2c982d5054a0be40c7891707920f145dd90c905b22f646038b91179e1f045c1418f98c6117a087c41d021e066412a826704c20ccc49282f105e60a841518097812e1bfc38287f3002e36dc5dd8e1105d61b9c87a8d5b01d6063a20ec1990fed043e0cc801703820cb4186819904aa099c13582610ba2005c17982df05420a8c06d861d0b924944a59857b0af21094373811d08aa043c104804f098a0f343ff8b090722)) (q (ReplayFast.packedGroup 6 0x380a03acb410f42040c3118ddd196a042c61c4013865e2d043d086ff0d7201d418982f3002501d61978b410f4254045d386ff0df61fcc2cd86770d0640246e082fb1e2e01d417c8037041e0a3c3ba80bc80eb1bfc6e082792a021bfc3f986fb174e1a0c38085150dc2005c237815b000e055c03a446faa021bfc237415b9c16056c6f346839dfe364c1748ed08cef321461382e918d9004e0b28b550026380c65a8dc1174e53ec5b5466f8dfe1cf435d86b10d72005c123827904f609f413f832f20be0c4c0e082ff0cde05c4314466f8fe6073469385ef04c201aa191c3130d8a0c8a1b7c20106dd19963e989948bab04ac0c0455f9eba02ea238c471128d0f4e2ba8f8e82df05bc5844305a66a0c4c7d1841c8463029455041a7802e29cc04e900114e1058e024944f0042058a0d0cd9d034e0c1468594ff0341069e11f82311de63a5c3f994ff1e122c34024943f0ba906863f98b0d2a0250fc3e340b387a602cc0d3800716c6068457a4347993235aa188c34705d20c4461243479d3a395c62f8c2f1d3d0be67628d7b05d23a8201bcba729fe1fcc2af82f9193208cc68b8d0d006e1e8460c82f319b2080c1a384371a210be6a7f855f174e1fcc6738ce9192e0ba466f87a1086e0bcc17c455f8fe608c411f855e8bdb13c42b482eb173517162f685c483930e9c0e4455f9d2a157ca808d6e8abf2e9c74682e91cfa1e8462e84371d220bcc2af86a91ca912067ac8836832f003c79340fb87fe018e35a86b10d6e005c19994f900220874a5c80fb059a097c0b081c709022eec6db8e0d1976381c6e9806306de083461e40fb866653e4a5c80110f160ccca7c86b7008617441a18161159a03ec882869b0d4619849f781968c7f198417f463d9636001c5394623801e16c22fac781090a10fa2f7c00700d627aa2c8ce89046a3422002c0052555137e6218c6b05ce31e21cfc2b905b10d46794859085a307440ea826e859f102c30b42138326001c26f40f981f20e7c012418b801e062a0f3c0e30dee09da007c2cf02ce2abc109827d001e0b441a885ef03ce417c0de8c35089a022a0f3c21302ce079c16743518426003c1688351038a19e46fc435182ea0d42109c2130c4617d4167462798f6022e04582d88c47188c3a182d1038d084e0b381d1001e0b44167804529da1d543ac8447011e19ac1094623801e0f94167460b808a1eb2155c2f105e60aaa299c70f05eb1b4c2eb4167801e19e40b382d1227219e40b3800f05a205d41a6853305ea06a46fc42f582ce125a0e5c6ed0dbd059e0b3800f05a20b3c17a866f03961d0c17a45ff89de1d4a17ac67105e917de68a8cd10402336a2fac00f20e117be226807e8b7b003c33c806c8b53111ca764539841a08046294167888e059a1a8c27b04fa14ca19bc2071b410bd6007806d059d072e0e3816882cf0b44a7682ce81d70c4c197400f802e003c16782f505a2071c892409d86a22c6a007c00f03960b4419b8539013a1fcc00b82cf0cf2070c6db81db16362c640b380ea894b392470d82071895003e16794f9001e0cba191c5010645072e0e582cf05a216f4a7c81e5155e16a40b284a48b7b0b442de45ed8f8e08e478485d59dae0ba46cd45c59cfe35c41748e9883970b3ca7e8547066e0b4413d827925ca072a2cdcd171941027604e8984839753fca8087a1174e10dc3f9801705fe07148fe81cb187630cc1748c228a730b3c395859a866f19e416782d109ae0cdc29c87f303b636dc2dec01703850cde167859b0b522e9ca7f95011c520cdc26b82d10a7e251c51694d9278516a628986790c59166ea7c82ce866f005c12983370a730b3c26dc2f50fc5135e003898c899b02744c2800712c907262c585a9074e20c441a87e10ec23e6405881c8834731846778ead1d5634ec0d18ea889433aa46308eab11aa39621e6c5d50b9209ba16cc7fd127d027604e82af802e071c7fa84cd04a624fa04ec4db013a005c3fe89590592423c4b4409d802e1c54052895e812f19a415740739ef60f343d081d10b360f3401f84a1049a01cc16c8011111e005c3a0809680e713a4272846b00e6047404e8024812f071c04b44a1879a223c25083cd28a22eb409981c70a6e1afa1e6c5c50e8216f42cd84d7002e004412682d9012e128425486b50799135e2de84a109520f3426b85b70d7214e400045c5894212a421b83cc8b7b16f425084a90b8a0f322f4d2f1153d171635c8bfe8b7b128425483cd086e004435a801709ce135c0e081c70242417c35c87090665169e16c8097970a2ed45d883e9012d166e02284a90942515c094859b008a17da2cdc59b1682166c27284d7155e104a2cdc74109ca135c2cd8413090a1194234941f0b4e094416c844107c6025e2328b8517622edc5ca8087012d169e2208445038d166e1328441088a071c5d64597942a001c4ce45959ada08d46af4569979e2f4427845559b061fca2a9cf4700ed0ebe1d78c8e899716f4136446788ce3dda24fc40b29d9123604887a688fb19dc334827688cf3c948da8ff888bf03c416541f78e6207da219c4b921151096a2a826c884700b426544218f86093220fc5110aa51076475827084db472413643258d9a1ccc2e886650bfe1a0c19243a98a420ea2157c017055d0e56305839483170d0c0c5441788a61ff2206c4c3002e17cc38590730d9e) (q (ReplayFast.packedGroup 6 0x1fcc108853d1b6e05e435a82f31c0e08046e1426180261fcc25f86b702c21a1a12ac6230659094e703864d1bc508de009911306c108c600982c28423004c3f9801703861a1a104c013002e070c42e41c59e02193477e41b79d8e33e475e8e7b0066021ca4583e9071104460098110834f13742f5418b826e188a0bec6471d5d056e2a2873482af19cc22e414d9d5a3b9c3258eee821b53d46eb40ef9be6375c11f8cae81d33ee418f8410818713bc27184e909ba0c743a940b38db2175a055c03f0e3d0196871947680930874199403782b62e82009c17d006e1ae408680650fee03a40098049041205e2024d501009202aa009c0e900ca04340be8013007a02cc0619501015709340ae9105028602aa061d4f9043a1e2c8828fa3015502ce00994f9002101960098333021a42b4086834b01de004c8aa80650f7a0042032c10d02fa00dc2e886b900ca05541354065806e005c0ab81c1043a0434009834b22aa190430e818b01de3dec0f2852302fa174435c8f630b4e1aec36d814d03c60194061845d0166154ca2b839b0cbe02ac179892b057e0aba061c5230ba2111406194430cc24de409c40658c820d2c36c852308b61154032865f084e4ca4055418b806e05e2077c03702f200dc0c587f7021a05f435c87f304121ac41a7834101de0bcc15082a906263d0a0c5c15702fa0044009878b0665043600994f9002e05f401b86b9031607140868f7b02f2082403f804100ee19f40fc8bbd0a562e8c4808ba8821b00dc086418b806e062c7bd810d834e052c08682670fe5062e0098333043a00dc0bc8017038200443a2817d0d721fcc1388209018e1ac408a86db06861e340c58b9905e6331c077911d02c1069e0098333043a005c0098745006e05f40d380db036e07264c58253132906de0528007135e42ec24a88ce834f198c16a417982f2123a0bec157059a05f20c7cdbf18a2191c29c8db082fb003c00b80130e8a1ac40ab82590d720ccc00885d1002e4c8c9b486db0e4616141bc845a82f3094c4e341658ac207220abc01329f103a60098332806f05d400b80131bf60cca009c0370026028600b866480270d640038013055a0d7405087d908360fac815942b098e2662050c2ad06ba1f64815852e8027004c01bc15704c20592009c34d02fa004c0748175034e464c0d481b7052202840fd822102f21cf40e682f30e7a055c00980e9049a1bfc37d85d10d721fcc00b84750ab21aec2c283850c520dac0c782bd006e17a48778aa082f3004c19680e902ae1cc40ba81a7232605e41088a6914f2299c19e83070f96400a0dbc28f1e39069e0db873102ae05d4009832d0e021bec35d82ff14d229e4533920d067a069a0dbc17d002603a412686b9002e20ac09981c682fb05d407486ff0d7206dc14b85490841055e0be800700260cb439880a502ae28720bec73106c103a639880e9002e08c40748013065a005c50e8665132a055e4fe908f135d03a6003873101d22694009832d0e62005c26681c7000e16fc009832d000e264c37f86b90d961cf40e682c109323f3a074c1570e62004c19686ff0d72031c39e81cd025a12640f98253000e17440be8339067a03a452b417d800e3fbca6d899282af05941ac873102ca1bfc009827100260cb439e817d02c207340038157046e2b043eb902082af001c0ab9021057a299a11bd4950b2d05960b2899482fb3dec891416580260cb44fe80170cca26bc50b908f0e6228720abc00721222a4203ac55f05f900de3f98ae3000e1cf40e682bd1319004e03a81570dfe00dc009841d065e005c0e0953d038d00dea8086b90df61bfc0ab807516822e9c1a380370f9a1e84179816517aa159411c8e731ca239d462c8207039105961958cf480eb004c03a832f0e021bec00b87f702ca37ea03ac0750fe61bec37f8157046e05f43d08ba71c521ae400b873d039a095417c82b7056618f404e8b1914d2462c24742558fe60c5412a8ec11d76319c3238ec9185e0a4472f42558fe60c5c174831104a90c5e3f98d790c8e35f4188c29106210c5611f864d19f6327c1748d1282fb2d0403ac1570dfe1bc438086fb0fe60cbc189818f00ea08f411f817d062e004c00b87e3025a070a0b2c4a702dd055e0098623023e0cbc82f87f700270cbc1b486ff0646004ca8086a680271bec37886ff00260da419181650626055c38087f3062a063c11f817c862b0c54191836900261bec3f98ba71c5210a4133c26715c50d1e3f980370f9a18241748346862b52fc18a43238cde0c8a1b4c32f0e021bc4009815706d2059437d87f3062e2d045cf8ba101de10243b144218e7a073218ac0130df61fcc18a842102ca02443c8875901dd108618a815700261bc4380836982ca08dc1898fbd17421b1428043158c460c52191c16500250c5637d87010de21bfc0098157062a540437f86a6862b0c54353823f0fe6059411b84791bc20ba46ea431582fa05943f98237197232b41748c92846f0c4c210417d8fe6333c5c485f906d2325417483231985056e5dc82e71755055e009823d046e1fcc0ec86ff0df6055c5f3866f02f9055e197831317cd03ae13c8604817b0c54197407580ea02f476a82e51b3102f617582e71b0901d67258d6305d238ca009c0130dfe1bec3f98e0b1b620bac1738d551bce03ac7d18b5480271bfc35c80750026) (ReplayFast.packedGroup 6 0xb1c5dd804c80b3016402480b9002201d406a80af00261fcc00b81c31ba6381c7068db70a7a0bcc1b78dc280b302bc02c803d08c5016602c8017015e071c0a380750461016606a80af00b103560f880af8172004400980af00ea01240988e0c817301d404f8049002600dc1c940b7802209c2057c0750092027c2ee841d00260dcc1664075813e004ca4d803f28a2065c00881eb1ef6156c03a80af017204cc05b40b9807e4c24a2880598786016205bcde31c1a381c70085c10c9a00cc1f480b6815f00fc7bd809f2936065c0089451002602e40a78e0d015e094c06a40af80ea004ca4d809f007e065c0088f7b03d6156c05c814f1c1a170405780870dc246842f8414f81720b1a06ac01100920ccc1808237041102be0038013002e02bc16481c301a902e603a803f03d6156c7bd9309013e526c0cb801128a2004c081819d0172053c0d181c48173001c043801100261fcc00b81a7038a00cc05c87690eda3d643ab837106ea11b40d58f050b42027430f41ab80261fcc2e0864d1ef23c1a0d3c0870022027c02480131d8e3af40db85c100660c0405c83330eda1b8446e419d8026526c7bd81331bc63804081800700ea00fc04f949b032e00440098033033a068e1f481331c1906760438f7f017101d601f8f7b2612027ca4d81970022514402480130fe63a4c74b8e7b033a3a64747864d0066068c03a8007034e047469c8f7f1ac1069e0248013002e0b240e18dd283470124009803f293639ec0818107263634e203ac0bb00ea1da43498480833b0124009809f293600fc0cb80111d2e0f8c1f4925d1d1d065e38f816e831301240098e5b1c3a45120b7c04900260684763841519f105b6009901080930124070c01301c20082024c18900920cb41268011002605b40b0851101f61c24367933502dd05b60b6819185e2054a0b6c189002e07040b64049831201220b6c24d046100c6018816c8317004c3f98c0b0ad20bac5ce4189865e0c3c0a9416f80261fcc00b81c10b95054e0098c910041028600987f319fe33441728ca280b3004c35f404d807a01dc03f804d00b239aa010c5d10026018c29280a1097e054c19783330022424435085110e1205bc36780210ca606420a9c063002e054c4108ff500c5054e82f8062814302840b081530b2e018c1b08017133e004c00b8d5b038e018c1b087f323ee13d44238689031214fc00889a3034e125a0c4ca79123640e453340a18142018a0a9c7f315c6018c1b08017133e26744d2853b1346263429f9495065a264a031c0130fe6005c0e0806302c2099c6ad40638392054c0098063165252e40104063802e07040c494f900220ccc03180170382004c3f985cb05c200dc1824189897e004c3f986a10a22448c9068f7b0b95054e8488007002e070450b8a1d1436062434481528313004c3f986871ef63d8a052c52709a602920bcc54f0a8e197430741658a96155c30882d0820310140238712803f040429384d301ba026c05287ef02ca10f422481cd002e084c71d81db14da29bc53b801f14f1059606e809b020205e400b8ba7089210dc13c87a10426399c63a8d051dc23b9c103816482f3149c26980dd01360734052801704ee06ac22482130fde3ab415b83c7154a2a7c54d8079089e2a62080c1010c46037404d8017039a084c1cf8eac8203005c0c5852709a605e4052842f0a16026c2618ba70826139427681cd086e1e841cf8537002e147c11691250202068a0bcc4c3031205e421b86be8317188c13b4189802e188ca7f827681bb037439f8fed01361744261801703121c2c2f986bf0b9e311c1f387e502ea427a0c4c5d1013603740c4873f1fda005c0cb824700161de40c58276832f1a7c2e8809b01ba06247f6850d002e147c2e786f30fca11241fc85b129fa0a3420c875283131cfc048818904021a7c2e7840b0fc9062639f84c3002e1c2c2f9840b188e1dcc32e40dd81ba062c7f640dd8e7e005c233409b802e03740ce809b09961d0c3a4409b833a174400b874301ba103434f850d0d32101c2d784c30876114c84e84470a3e026c0cb86710de6095414684f10ea606240de419d81ba130c84e84470e950376007844704c2037412a8743002e09ac13682a1283e0674a7642a18e86130c33486be84d7111c13087430986173c623861884c3095422980170b5209da12ac743098610dca7f86be848f1cfc10042118af206ca100c0170a1a14ca0d9c5cf0c2505e600b806c823f068475940b587fe0cca01bc037023e06cc7fa80b529f21b4ca7c80130fe605e40ed8db703ca3deca80950d068a32ec1af8e01224641bc2c68e0c816b0c04081801300220cb4169825f048e09640e68db71c1a374c65d8031010e522c3d7876b017202d42f181d7800e286a0d9c32f059a00da08fc037002e047c0d941918026058423284bf22461a8435f804b032106ce0e0905f096500de12a832f00220ccc1638013040205d401b82f1028e069c0d9403784aa004c1638333065e004412c82c30ba2004c3f98161159a119425f91230d42144402586bf241a00dc38481d70cc2423432e420184aa0cbc12c8333058e004c3f9820102c212fc35085110421095616380130fe60c0412a8ff529f2004412f824704b209847068dd319760804a4581610f5611b47ac88371c02120c23f8211a41a172a100c2c70026))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0e685d1023205cc03f8061022a017c33084b10112349c15585ef1b061fba03fc011090a09d421680cb023201fc04541198022121413a81190e7e032c0e341318d620466008848504ea032c05c8011090a030c2e18275019a032c220811902ea06e488b86268233004428b40c380221214061811904ea1c2c2208081214e452c1f1801104de0a24370811f024e04c401c88b110723d847da847a82631b847228e4d0ace20e47b08fb5050e34ca093c0111de9047e0088e8a8233004424280c304ea032c1a680112271030e00880c30102121413a80cb069a004424285130e7e2fac0e181190fd61f7c5708b3f151a2cf208cc01123f503a60088bac818716943588738810300442428275010203340ae4081802205042428143027e09bc13a80cb010206f41a690cb05060bfa040cfed002207dc040408b811630d2040c011002a121413a80cb04de003c0e68081038643040748289050204540c780c30c79045600886b50d721c2a074c0110282050c1948ae50fbe15440b040c3801e073415682890502063c24789c705b62752040c1c705960a1c8fc406d8022384c06194ed0232004470980c31eee024406b804700fa53b2021c01101863ddc2e785710c32195c0218e131f72075404894ed0d8e19fc00885550636020415440438022384c7bb8fb90b9e075403685710b261564170804280db00447bb828f0522384c061879900da028c2288100818700443038e131eee30040358043018603a2021c0110fe62abc8db804328d10446008867303363aca070c01101c103ee00883ed1d6503960088a7b1d5607f471c40e18982390206ac01119ae08e472940c9880a011c3d64039802200e46f98507038d01ee1d186ea807300440b5803880ab1b9412740398192015401c83e080ab004402a807b029903260088ead1de6038463a820f0d723b9a02ac01100aa399c06a8291025a09ca05ec3a309a10156008805500f71ae47794055802237cc0088ee700aa04cc63a405580223ab403d8d41121a1e8c3b88761040a01540818df3025a341413b80852896402407283a31dc2067c7b38449017901ee00880fa8073004401c8ee101c231d40648ef31dce19e43318ead1dde01ec6a080fb824237ca01cc0110072004422584511de63d9c33c827681c300440998df281ab00446f940c9802219cc77940bd8022135205cc011101102de00881c1034902d60088e128087004436480430d62384a057c01103860692021c0110d9215e402180b7015e1bcc38180b90ee61f9405a85cf0c621df205cc0af0de61bdc0088fa108d6050435240af80221b2405780b8816f02dc00886c901731ac47bb40b7808602bc301855c816b0044234822f03aa173c2ac40af8af2173c10886190122112c3c840a18022144473c84a30f6a18c203ec0110cda196c334812900db3b947598d431dda3bd403d8c7a80d700445ff40638022116469d406180221aec24e405d802237c202cc01107c901360088faa809300447924037802205a201ac0111bf1005e0088016805300440364021802215b200bc16704ed000600880008027047c008c0e10026018c0e4800700ba008400b81c100c6004400987f3065a01ac6ad80b527ee0582010c029004201240098035002e00a426d81c100420124009871d0bbd00d6a80837280530cbc026802129f20cbc3698049002600a41b9816f2a1a012400985c50fe500a600987070dd20632010c1e5005200840248013006900a60148013002e00dc176852503822eea01bc021025a53e48da8705022100a6a7c832f0da6004c3f98513005200dc8da84010e0a01640c680bd031610442f68c0880b300a401b94f90e0a46d401080c9065e1b4c00987f311ea3e8c8828061082100de010802929f20cbc3698049002641bc3af80358baa00d2014c029006e0162014d4f90a26004c3164021858e01f40108049002632ec6e98c3d00520c041578105021634a46f180a10bbe36dc0088e0d29161eac3cb817f20950286009807d1976008461e8029055e042c6f1825900fa01240098623086100a6199807d002632ec0108c3d065e00a46948105099a008c0b640298dc200840098c3d00fa32ec05082591bc6042c26680230e4e00840098c3d04b2378c08580111c1a00a40248dd3002e02bc1f183e91c0244ec8f4832527ed02be04388f88143004c0088e0d004230f40248dd300fa32ec02c8db70142383c05783e3116220f43cb904b053a4f1a057c01706cd02863e082831b8501f60248013002e071c03e80a104ca46d40c040a180261fcc0c8853c80fb005c0e3802100261fcc56681611f461e44786846d04be09941f1937d1b6e172c85a84831c0101361868152806b01240098e5b031239c2010c7f3006a0134010801303ca01f4092853c80fb00d40268127022a01241789328809b064401a82c70026079401082c2806b008402680130fe600d444781910f8d00d602680210026328c02487f319a20bac68d8059006a3e941b94035809a0084050801319461fcc66882eb1a3600d40098cd10d6a0bcc68a8cdb0bee162c94290dc80b301240098058804303ec479803d002600840578fa10dae058409f84bf0d7e12c41db807c815f013407d80130fe601d496d8cd128a2086400a816280eb050c6ef4059872602da010c5230041013600980af00b2) (ReplayFast.packedGroup 6 0xc03c8743001e002423b866d04ed002602f8003001e1fcc132808100122b34786845f1f41017e0018743001e1fcc0e0805f00d6020613281a304ee06f4333865900ba0a242b1820b066a480c3df407980061d0c00787f30c0e0e7c13b81c700be01ae7d186b10641017e132800984b21ac417581f08007000c223844b0171000e001800900be0f92032c06b0461017e0018009001e1fcc02f8065000e16dc10d809f0fe62c5458b80790986026c0408489163102062848c550cd2114c113836680f31414003863d013a12e4317848e80bf000c2d785b70012003ca4287f30ba226540408a6b14da29e403c863d09ee4934036881b00be3fac53b8fcd04ea1a2417583231f4608c203cd48514f229b42db8a6b0b5e16cc3f985d1013602a420b8a77020601e404b8a7081030024001800f0fe6019607d81630d6a0bcc191405f801e17841cd822106b1000e004800f00da017c004800f0c8a03640b382750416019408f80030cb6049a02fc00900bd01ae17581528007158c3df882f10623d843ca928300064372032c56304ae05a419a838b0f36058c40a82910f7e049a02fc16704ea158c00780d90c8a098433d8291052e058c16e814e8013109c007800900be19ec322811104e601140f58f7b0ab609cc035808101b200e408f816705fa1704032816301a60a740ad814f041e04242d540658b1608140324111849e0a4414b80d902ce05a40b18531029d017e02f8009001e51447bd90a31652044417e82310d6a05e40a9844b08e1017e0048427001e174425f805f0b6616bc1b48f7b16520884245869b0ab1017e25f8009001e19ec1b182950d7d002621385e1069a0a9c26186690d7e507c2a78601209e003c21d8251089a147c992800900160e8425882fb0cb6114c15282a3035e017a1a6c2a70986109c3038509089a2392153c42704a2003c05c8407069a03c432d82a6884f2abc0078b410025109606c810b02d110867ab8332883f0a4413043e9847e0364339820904ee11447b382f107d21084003841f155110861f4823f01b219cc104827708a23d9c1788b5b083f0e9c0cb813301dd0fa613b83e324120fa220eca9b005e146220cc6b106650846a7f80b504da09dc37b8210882b070c086417d841205f467a43e987d208fc17841478522051a036c06d01b205360a682748823104401c4413a36a0162208c1670c8e049a1edcd191a8a0414643417982a60bf411883db2a050046008817887b700441ed440d8022115a204c011099505f6008817c821b004408640ef802203ba0b2c01102c9101e00887248803004423042d180220b421fdc01109bd0fd60088594878b00441e2435180220d420f3c01103cd0fce008859087db00442fa43eb802233821e6c0110799045e0088116834b00440d243e5802211f21dfc011077d0e06008838086cb00441b243e1802241921e3c0110eed0f0e008858683d300440f443b780221cea1d7c0110c1d0e7e008872c873700442ec413b802204ea1c9c0110b450e26008841e870b00441fa437980220fca1bac0110f610c0e008830286e700446c6430980220c22114c01104510a36008828c811b004404641ad802206b20a8c01102a103de00880f686e300441fd436f802227721b5c0111ff10da6008878686cf00443c24361802244021afc01121250d66008868481c70044071434f802210921a5c011114909ce0088272868f00442b5434580222b921a0c01129ed0bbe00882ee867300446c14333802251a213bc01104ed0cbe00893ae865b0044443432b80224aca194c01117f50c9e00886dc864b00441934323802246da136c01104d90c8600891ae863f00446c4431d8022335a18dc0111c290c5e0088bc6862b00445c7431380222e32188c0111a050c3e0088e64861b004471c430780221c32182c0111a010bfe0088d3c85fb004477242f980223a02178c0111d510bb60088dee85cb004476f42d38022398a165c0110e210b26008870a858f004438742c380223b8a160c0111d5d0abe0088c768553004477442a18022341a144c0111be909d60088e4084e3004471e426f80223312135c0111c6d099e008827484cb00446d44261802209ba12fc011193509660088d4e84ab0044765425380222f82126c0111ae9091e0088bee846f00445f842318022363a117c011175d08b60088e9a84330044639420980223aaa100c0111dd507f60088eb083ef004471f41f1802237da0f2c0111cb107260088e26838b004460a41bd802232ba0dbc0111a6906ae0088dbc834f004462741a38022375a0cec0111869066e0088cee832f00446304191802234fa0c6c011191d062e0088320831300446e4418180223a0a0bfc0111d1105be0088c5a82db0044692416b802234ea0b4c0111a15059e0088eec82c70044734415b802231ea0a9c0111ded053e0088d42829b08f401c4147802200e42f381190c9a12820a1c5e5007104c60ad87c482330044681823f1d550456008907081db004475991831a1503660088eb2818b00441d740c3802203b2030c01101860184062826d026e0362062c0110186102c097826e8187004403080c30816188c13740c380220184311826c81170044136840b04dd02060088c0080ff00449184061802207dc00880c30102121413a80cd018a032c13785130262183c4ee84e709c2)) (q (ReplayFast.packedGroup 6 0x4145b5805c8193007416c8027019102c607d80ad004e007401c80b1086e0354064862281ab040418282d305ca03540818b6a8203188c08181370202017480481aa82030c44617831c81ab0b64082827d05fd032609b838a8163007406480d50162007401c80c90c46035422481371fda084a06ac675022903260138039020203ec06a80ad185e0322080c30504720be207dc01d04f2188c557813700b103260c08239062102b600e8623003a04dc0ce4027803a009c3114093812202b2013c01d025e2e9c013801d00e304dc01b404f8542090413840278192009c027806380964242027c063014215ec07d87e5004e11940648119009e024c5d380711ee245b425e81a70dee40c40a0862881f7032404980270af60e0c2a080608193018c201861681471d1400040a18c460072049c57b003a018c2018d4c804f15ec0138403070d009e031804f0af6007420183bb108a470489d80270126188c00e813704c9024e30b801d1a9a0e0408b878f0746158c106809304be02840818123034e031437b805107e60bac0ef40a1803a353408b8381041a1f942e686170f1e0284141831d0ba61e7c03f87950dee51f41f940a185b2456c07b853700fd024e20081170b120e0430b83a307ea08d4049817f0dee01fa049c20d0ac651f4654879a80e30c541298235062d018e007801c809f00742078671003a185c3b987190e2e04bc0f0401d809e018c0648047081e15ec1c7801d01ae1574047809300e2185c3b9865d014101c602780630192028c207845100e10326064804f01f6051c06480fb00c6013c0968fed059d03ee064806301f60a8a064c063093e013a038c66d029d018e031804f00e2011401086d480c7018c064804f00e21b9407280b900420b640a881010882071a080c02129da013a064c021009e1014a764063809e01c4372802105b208cc06484050202018c084816e80e3008416c804f04c2040403882b90466053433981cc80e3098402781c505220b040108101039202441b280390f220a3c126816b00a206bc072813b011a01c427f41af804207141b28329078a0b64054806905f640ec05c41a98cca26ba040c65d04210086010844b009e020403680b3a4860122010c0210352113c22480b2828f0c6c0004021809e04b40108147089206a60408000828f035c04886e504c100860278045004102ce05c8039009e073405992431ece0e5c07240b38072013c09d864d06360362056c0b305ea1d12040c31b009f013c056803903ca06a40d780b90026051c22583e90ce6020418242118a260b2a0d7c04f08a2051e0e681a9015a09dc1398039086e051c15341a9835e02b6056839304d9046628686fd000102b60d48119009e084420184450172039405681cc842306a4702811903db023405441a9809e19b4228823d017201b47b380fa834f113c00041198ae2173c02786690fca042e22480b18d720002056c2b30151013e16c80ad084a0b640588119047a0fe405681ed035a042c0d383eb021a084437781a9009d084616c80ad03da02c408c83f9047a042c0d681a704da15f408683850f7a1d143d48639122e1cba0d3c5cf012a0a5c0d3822a821714dc264810b0379069e16c93690e8a38640e181cd0572068a08cc2d9016206b41398095034e03bc29b811904220b143a2829305b206b41398297012a02cc39742c58a260bd4165411984e60b640d68119034f0b6421280ac81630b1416c81ad016209cc056842502330a3c0d38039015a19cc054820702310b160e682d90572068c26481c681630b640d680b104da0a3c0e2c185015102c616c80ad03da0714058861683db091c0858312838b0b642be80ad035a07141f580b10fca0b1437e8f7105fa066c0f684c9035306a420a42fd85b2042c0de81a90a6e1052162c1c506d502c605880ac838b0b640568e05016319b421240ad832e07140f282b5057202b4058803915362a8c11ec4030cd219b41d04233847a0f0a0b7c03906ca08cca09816e847b040ca76849f088600e405c823d04660b1417e4413888602e21e1c1030ea1053e16c80d902b601b4084860b029d0e8622183c301710e7e06180a887371b341654397846619340c042a7854e0b0432682a88717067402e83a705d903960cb80e504110b161c582c502dd0e2e1628181074e0be211fc30508460c420f2c197047e07120d3c1a703ca042c18e4369838e03ba1b3c32b09e10d8ea5c834d84ee15e414f43378cda1d1216bc72f0e8904e609c82d681d703ac14782d785ae0b62026c41300990c6e096831a866b46d435c808c86370c6c094819c863704bc0d180a9041e1ae402e42fd86ca04ec1d3826a85bb081c0f240e5874e0bc2035c0e500d60c3a161c2650416017207dc66901f50a9e324864704110a9615782c3074e0aa2151c45101710a7e13b932104d90a561cb80b884b3034c0e641dd820e07742b7879500621ee414f42319332001c5084227905602a210dcdbf041a0cda0f8d3c7015106be5d382768087199c021407388ca01cc7b2417989b213ac1634127888202e2088c111023f04dc90841119bc604bc65d40fb8cda0f0a05cc0b9141d034e39e80028173001c4cb40a989ae271a04ec53702b5026e10e8266812f1d0c0014081874e0c4203cc197043208140d3403b807600fc13b406b81ca0794105831a8013) (q (ReplayFast.packedGroup 6 0x4561de80b882270ddc05c411186f602e2085c4450171042621c80b8820b0ed405c4101875a02e207dc3b3017103b61e480b881d70ee405c40dd873202e205bc4c5017101be03789ae815f1fd44fe40a39426001c4cd409f83e6287203ec07d075102661ce91be80bf129427d820d096d00f604c8527013e00741a180070f4200f402f8343065e12fc23281c1080e08bc3a28f470db2197c18182ef02e2052201ec4bf1e9e010401e84dd0a1e3d8c11486a30c3200e401d800f0325027e1a1832f0132149c10e8375064a0b7c25f920b02aa027c9098f4f0012028a04fc4bf06860874192837505be482c0e0832708ca027c17781f91e8e1ac498481f0813f08741a1837505be12fc192920b0d460cbc0aa81c105c20c9c232863703f6027c25780350d5a121c3a2409f86860cbc31b81fb219202a40f586b10a364f1a04cc3430da6448c848804b06e1025625493448127027407b40738172113c16c406d889a02e201bc0130a2612141cd40218026197431982ca803324540108013006e006406086a10a2211942e8804105920b2c270944307820ec431588e126ba18fa00cc019004200dc00982cd04ed00de86686d7212100861de950e8033004c00c825104d20974020834e80333d9c0208583247a44ec03986a1097a074416593e709c219740ae813f2191004e01b802100da004c00c873f06d1006600e803700da00ec010837900261cfc39e801900da025416580930042071c02c4095803a00dc036803b0e51004e01b806d00320b1c3698013078e0122009c06d006e004a036c02105b200dc036809f015e173c115809501da02bc04f85cf04560264362803700da007400c86ef01560a341b340af80da00dc557826c813f0074055806d006e027c33680b4813f01b401b826d0032008406e80b708b602bc1a480ff013d02be0368037004202ba05bc6d3003201b401b826d0b9e03743f28579016e0c1a06ec06d006e0a3401083f91c320374057406d803a0084246801d00da02ac03040b78a6e0692036d4ed0043008403680fb020203ac01b826d0656006414680b50dde1d4c83380b6820300dc07d873f016903ee55780eb806e0404010c021006e03bc5578037034902ce0758226813f149444283cb0bfe12ac089407f8b4202a203ec1d103aa0182036c1250039006600c8037803a04d43114019803200dc286801d00da04cc04f80ee80db027c1b440378032027c286851309b21bf400e80ab016a01fc338813500d90066289801929da0086094801c803301f4311807d00421434288851309e6003c0e68019153e2a6c5508f150bce206c3f883f107de0f4405c84391539006603e82ad01f601f400781cd0a1a1444289851d0bce28b403e800f039a0ab4288851309e612d408881050dfa1be40a5801908e644ec01b407d80fa144c288850d0042034c0e680b3007104160178f15032a213c40d8625099e1fc48a340b38a3a179c20e8625153628b40bd877e80fb144c37e836b016a034c70240218a26008416c94ed056a066c010862280db116c13e827f25f50086059812f016601b40e682b7020a144c03e82610f32008203ec51324860422036c513001e042c036807d24861c0c024410b8a261bf4084879900390426096805880fb003c288851300da0b2489d80450ef6003c03e40b381a602ca07dc109023e1bf409b8cf4816703ec0594109996a041637e811081f7073407d82b709ba32ac0918175036102ce05981bc81f713741a980b38a1a070200cc50d0a2202cc00c80fb000e1f2207dc5110a2602cc516850d157a2a7c20d80fb0d7a05a400786fd020304cc01040fb89e614b440f884d0bce0adc9b080fb0f9d00662888513016628b428684f300322af454f852d103e213406981cd0bce0adc9b0865501f7044430e859d0dfa04dc0be40198a2213f42898a2d0a1a13cc003817b00322d92059c0b3026e144428980fb0dfa09dc89d81e881f702d489d861a8167144c38186f9023e0ab40a680b3034103560eb89a2819310d405c40c58e8a00d2058c22100e102b66648c8b121a32f2032c06504e902866918c3c80e30f34136826100e20b5490c83570bf901c603883cd05aa0664196826d04c202a40c2833505320d2c19187de80e31ad40f6406f800e262a029c881017100b61538038803f068c0ce820f00b9007600e8623003e04bc00e402786024cd200fc0a9003e009c2e78053005a007431182790186042c3a34027804e02b4037802d018a041416c801d026e0d02037c01d0246188a013c01d004e013e0818622804f007405082d8803f00b4056801d003e01c413382d9020a09f41df401f804e00b405688a3003a007c1d186230206048c1df805104de099c01c827904fe0c7402781ff0f3a4a2a00fc053003e0004037802d04ce009c00e80b105b2055c46f827b04fe09f482a84dd01ee12bc0dc81c28163028400e401f805a007c13340a1826e06f2037c02d06c202b4013803900de0e9c133801d04f20352029c02d003a014c2de406f860a090413540538ce20072016c0a1003a0ab40ec80b10bba032412187b3109602b407d831d00a6009c182802d0206048c0c68437062208fc1d3820700de1d6c7be927b0ca1032605680fb019210dc013801d0c46040c09182ff032240240db40c9815a03ec00e810505b210dc09b80c90356) (ReplayFast.packedGroup 6 0x14342bd8083023e0034023804b097609b481f81e70fe602041994063812602242bd81250106018c08f40898126065404481d6832b06940208093015201a439f815a8247024c7bd844702460654007805a81273dec04981cd088e06540f0805b0c0219a4041804700821024113828f0359078604981b880b709dc130804700b5076609481cf844e0a442a440e38106011c14f40938c8a3dec049819b039e020c08f80470a1212ec0d280e2839f3dec2bd8575034a09dc130802d0252071e1488226813b04b409b82770af60a7a049c09301521684034809d038e056c35c8218838f02a42d0924500b9027604e9245039d024e7bd8403080a0c2413380a900d209f40d880928357191c1444185834e00020bfc1670c9a03620b8c04d015105be1438272809b06bc0264169857e01a40cb40318cf20732003c0070061053e00381848297001c1fe4149800e17a20a2c0070d8105060038f968177001c05d413d800e2a72098c007133d03ee0038aa081bb001c56040d3800e2a6a05fc007153d029600389948143001c553407d800e234a030c00711a100de2bb83e48043004c0d540118026008401b8011049e3dec3588170802300441ff8036802300dc008800708321fba01bc021006e053c0988f7b02d100de00380110fde00dc0e38161067100de054812505920084008801303be034c0e68037019605a401ecf7b035100de00380a90fde01a415f8037048a06c41fd40378d720822010c513024a0184010802f017e00dc00981eb289e3dec1be80cb04b602a40ef8209057e096201bc413017204940108037028200bc3688513024a018405f81cd002607aca278f7b0a860df4321816e80431ac40308513024a0b240bc803c8023004403e814b1eae05140a486d1004204942e880a106b20374a9340a1804202da040c21d1ead00f605f93088043008400880a5024a004c2e8808109ce1b4c36886cd007a3d5c0a280a102fe032c06981b7027a18ea050c0810da600447ab800d011315fc35081188103052403ec6b10021008600880a5024a004c35986af0d421a7c0a58f57002a003408c817f0196040c0d780a08023049416486bb0ba200440a782e3028a144c092814109c224941b78037014a004c010810b0172104c0e684b101f6040406e808902d202040d7858504b61522010c513024a0d4481885d10022053c1718145001a00540a084e1124a0dbc16480a500260764010807d02320f9c2cc8169019606dc33c81eb0206089a0ecc00d002a049416486b9002607642c180a902d2032c08180690432077e2d0825883b3001c3f78125002605642c28309001e01fc0e640a5824a02940ebc73f059105be12d802c82b30c7c10040a58ba205bc09380a50afe0464006873f02963d5a052c125014a1cfc9a4817e814b147c289801300c202941ec86d1044a1402052c1270336004c03081250ba21cfc31d814b02fe3d5c0668249015200540fd810302b1001e05280068357092412d80608353069413b41a3843a09820bdc21d015d05de13e826681bf01a40ce402f89b213ac1654007805e001c50b81a91e2a05ec40d8fd5210e27aa017c007142e06a43328a15005e02bc8478a1d080e1cdc0038a15142e06a40d180d5097e073406f81771421068e0038a170352285401780af211e0e2450e4113829a02ba06fc02f015e037c25c8113182e54ec963412b8382029a083c04f025503be201808281af163c2dc40a7809a02a202ad369015d013602a819d009a06ac10181a280ab0154026837280b7024493e4055a8a200fa026c03f008a5144026828f05e6075a026c045007e04e402a804c808b0114026c2f303b1011601f8593051e011409c81d101d9011601f80a726fa1ae401fc1a30586007e0f081df003e46d42be803f009a0a3c3c98138807f09440ec401f83be078400f854905360a440c5401f808a077c0f0801f049e076200fc01f007e07340ef8273037a016c0d1828f02da041c11181a6808b068c15882b3009a03bc0e68091008a068406b41df83be068a0f0c1a305e6077e0d5820500b907761a180ae83b30bdc0c541d78532062e1a2818b015d074613b83e50ae216e20e5c22f01d218aa0ddc28b04e5064e0c981ba812f025c0e641c78226448a0e2d4850399070e0cd90da837703c48d941b9801e0732081c10329d5061e0818186836f040c79840cf8206033a03bc10300ed06ce081845a8363040c1ef41af8206071a085c10b05b1042608482d8834f0a8c16c40cb81960b620d2c2cd05b1068622582d88337112416c4199887a0b62090c12105b104b609682d8826f04dc16c412b82560b62097c12f05b1065622982d8823b047416c413382660b6209ac13505b104a609482d881eb03d416c40f181e20b620c9c1bb05b103ce07982d88183030416c40c7818e0b620c6c23b03b90226256808880cf019c10d4185847252a2086c01307290136026810c81030494040417f8a26103201ec681039500be017803c826304c41274011802600420bec013036505c600983ec82df0d1c1ea416980260eda0aec0130e41055e009869c82ab004c31941518026184a0a7c0130b49053600986aa8297004c39c4149824a0f820a3c0130c2d050600983ae8277004c2fd412580261212091c0130bc1047e1d1838682330e8c1c640b9885a02e208bc3bb0171)))) (q (q (ReplayFast.packedGroup 6 0x12e32281488003191400040498c8a16b2023c645296500fe0ae80ae8077191498f40378c8a4c32018c645261d00b682f80ae8047055c057401f8da602ba00bc2e1015d00463228744801f0094007804d004a111c09381690399003e01281b1004a049c026400980360094008860d002e007c2098037015201a4007827704e6078c147800900f1007e00b801b002218340e6801f00461834012803104fa09dc2bb802c8063099c2bb81e3015201a42d080090431007e00b801b0022183400f8023852e06ea00fc01b0006007c093803f002e0044306843f0e5e0a4c0b7401f8036073400b80110c1a02a400f85770b02059c2d080b70d7d007e0bb8276802f006c00180110c1a009400f827704ce00c400b81cd0046049c29b80a900d209fc01d8573082100ee2c2833102b5008e0118030802f006c008860d003e005a018c01b0022183400f8277001e00c435c80348063006c008860d039a007c13b826704fe00c200fc01f004a00ec22381ae807700440548577039a008c09385370091008e00d80030022183418c80252196043a00fc0110036000c30680a90aee007c12283e305da06f401c81890066053a008c011008e00ec025800f009e0a1c1458057006a008c16b40578096003c023803b0189013e025800f00760094023804f036e02a40e68047004a015c07680f680af011c00d800307c605b417681bd00ba02142cf8144809f02a40e680b907ae02642d085b900b9012e02380a6809316840b34047807606bc012403f80221d1201dc025088e0734054812700d200fc217851f008e14dc29a90d9170650840ba803a808f134c0548069008e035c0e6814b055d011e0e68043815216840fa403f824e06c4012403ba11a16e200dc03b0036010c012801d01561fcc05a866d039a0ae40e481db015100ee00d804304ee1e8400e401b80361d3c00e401b8816010c024801d004a010c205803b05a200fc067808f003614dc33592b68087013c01240298052041c01a403f804a033c048840b00b100960128135003a0692012c0a9004a010c01f4025821606840e6807f004a012c001812d026e048409980430342042c1f181cd01ca0864188819105ca0e9405d808500a21da43b2874d1ec21dbc0238273030217747da80e7042e171c876404780a20734128802d052207bc18740258096000c09b8121026604b402181a1039a042c113808b0522011c072808d06220644186802505c9012e099801c808f039432582a48087004402180cb034a042c06a80470b1e07440d0801101aa011c05e810a808f010c06580030342066c023843f26aa1b843a2804a808f1b840d0819b008e0cdc025c001026600d2023c6b9269d010e21b8047008609dc094801c808f04d400e404581c2058a021c571008605440be8070804b02140c6400980ae040a001c0a9004a000c08b81151ef600240618015850a107a004c003001201b40e680150a6e009408b81151ef6063c00480150a6e03a400480030a3e0404075862a804b00240018117022a03ac7bd80a9004a1cfc02f873f0276074c0fd8694804b000c004806d00e6049c08b811501d63dec012826301860a0c1af853701ed0106069813d21ce028201ecfed029a4362018c05d035600e2012c57b0a3e0a7c023838f24fa023c28485ac802b02a40018117022a3dec1af400b821e36dc3c48dd31c1e370c3e08c3c801302a40018117022a3dec005800d035e0022005c0090006074c005800f05060a141408015035e04040da817309da044421581b2802b000c07581010012043c0e5400b9ef6000c08a8117011900260058003022a045c0048f7b015200366df80671859002e0d280a900123dec02240099ef604b409b82770006069c085809d00121bdc1c28117022a089c0fd82f30219002600181150309000e7bd8009001604b409b830904ee00343368002801b04b409b82770102012c006400b8012018c0d7400980163dec0048015008e1024018401581020984133812f080a49f2004c21d0011003613b857b01c6424408f4009804a00240e6800d010211ac00a80631ef600f413c827d04fe06940c381b70152040c1fb913d0a4202640c784af07a500f600680811ef60c2413b807b21b60762004cf7b001100967bd8025008e010401e83e5001e02ca01ec0250063010401881a501be02a2018c041008e018c7bd83090272061c07a9292804b07540058f7b01020094018830900b609dc86d812903f2089a018c03d1ef61fcc032809300fe00c2032c42100c9002e7bd800b0102020c04440938fe6024c2ba90db0d5a505c08c40938d620562041c083001602040318f7b012a061a041c00b010500f601e8f7b009602040498095880a087c1334093807a012c04080631ef6020c0c38089818206a2041c0811ef6020c060801681070204007807a807b012c0408063011200f4041807a807b012c040803d1ef606940d140898096020401e8f7b080a026a01ec04b0102018c7bd803d00f6020c20283f704ce075413c827d04fe003c05481cd036e168429080f901fa026404a813f02060f4c6df4083801e061a03dcf7b0612016a01ec04b00f63dec01e84050106151c99a83210fe500f6025803d010315ec07740639ef6024c09181cd00c60c2400c808100b609dc13080c7038604b40e7408181263dec03183090246) (ReplayFast.packedGroup 6 0x142ee80d50032003c05480710042212c4288feb2056001c269808b0141001e0148018800b1fcc06a80110d26001403b8009009a000400e800d000e01340d281c8800f0134349800d05d60b9c0058007002a0932005c0150459001e03a82f3073d001600e800101aa01340088009000a1fcc349800c800b005400080d500220024005804d04ae015c2ad857b0fe6013412b85dd0d2600340028035109221443fd902b004a0c44104830d055201b414b80070321009601280bf18aa03ec927920f02121244869813c801b003c05f8c55097e122c016800c80630b9c12a400b84da002c007802b801204a40f6400b84da1fcc00580d500221a4c00080bf097e0074245802b025200b603a81af064100ae00481ec803b0134001400b81aa0044349804d0002002c05f800318a9002e06a80110986147c349804d0bba000400780c70016142481f91050091002e269802b01ba507443687db00960d72004c04d008e002401880810161002602385c90b9e155c2b8803b009a177406a80650d721a3c00e82ad04ba06940078009052a03b40649461050603fc005401d8076011c2e785c90aae15c435c868f015216ec008804d01aa000402b8b291ef63d8c06c806d0096018403e80a10d221a2c0af86150c3601a44148087079d004605480010022009403681fd00320052008c00100221ae40a9401181aa140c2ee803300e201b400884d301421b0c3718861011e066409e4011806601b4038801d0002004410082ad009e01c401b803b000a09b42be85b4802303ec06a801101423c1c044802d021204f2019c001006600f600780a4806700540fe4029801e131c07d401d810200c4000815303fa07dc35c80330401005602681a4800300a400086b50d62005498a835f0151005601480010d6a1ac400a8635007a026c00e804501a90056014801500021ad40204045834a0a2c00c806707b5010600e81a50006492c00640298d62005444786b50fe602a419982f3008900563588001297200a400a86a302c100a60268028802b1ac435a94b9008201ec05480150089010635886b50082017c04d40418002174435a86b10d12153434781a5055a03540548019001e019c28180a100121b0c1ee86e310d22134010802d01920a54006811b08550006020804d0af2017c00091b501610006020804d0d62000c01b941f00b2223c02d924b0001010635a86b1013a00e2006c063001900f62bc805e8033003c0124007810a001a002c005003200ce10580a8803300f40028077248204cc6d9803d0266173c00c92411b5a0a4401e8133000a013412b9241008236840198ca48083490401e8133023a348201ec00500ee0134920824b0082000c01e82148083001403b804d04ae4904125859d0006010402882911882014c60f8c45181e30fc019c033120a0502029c59d1146014c6458d2b201234ba029c8ff0eb61d747be8767028202b2028c0771c8631246988ccd0066083c47f935702810106026924104960484113829d1b6500160269241049607240268257000a092c0208c13026632aa020c04d0496001412b800319e20e9c10692ab00a232340908caa800b01042b19241009a092c2ce8003011a065c07282f1000a001a020c56324820134125859d00820214003802d016e08dc123806b020a18aa020c04d049604740b5403d8b3a071a00cc0190af6017a007c041001e014c02a809f01060354054802d0192028c048803c8107014c04b804100aa027c021800f010603240514097805a02a2029c053012e00f402040978086003c06a80670042212c7f580550116027a02ac4d30081014e029804109a6027a029c0a9067a1b2c38a8041001e0d6c7e787d10faa3fec3f6871b0926126c1d580c9012d01060d78040805f00bc35681788083010402e8131001e014c320806f00aa435419d80d480a704c4007809f05b601ba020d26900b9006e009801b01a9003602e8003052a014a004c00d0012010204ec17f00190196032800c80c70024031800c80bb0034004805c8033002400c405b801a002402d4059801a002402c4057801a002402b409b88220032027c00d0012013a04bc14b00190136004804d0019012e025800c812b060c00640939f220032048d4730019023ea8a800c80570024015408b81a20032000c001001901260068009009102260df800c808f0024023800c8107439c006403b801a002401d4037801200dc0064081801a002444e4031801200c4006407f9902003203dc00d001249ba03ccfb1001901de325800c80e30afc006406d857a0032034c6210019019e2f1800c80bf00247c9800c8087002411840358c9e0032016c5a10019009600480d28023004400640218caa003200dc009001a01340a1400d812e0032007c2bb0151003600681b902e100360dc80a7001a071404b825903820354332813109f2246c04f400d812e0704078802c801300940218127035e00d402180b70012006c0128127035e02a4007825b0492008406692a30d7200348c4807717663d1a006c0a9001a0a1414182810556062a021c0a9001e06e401280690362010c21781af0339010e0d880a900d2056c02f85370d7206c4021403d807a02ba032c6450b71018e322818680bf19140db405d8c8a06ca02dc64506c50166322834c80af191414f404f8c8a0592026c645028d)) (q (ReplayFast.packedGroup 3 0x27c546801501b6001a005c03d03320074269809f0146002c00988030fb602a40068018803b00f4039401986aa029200bc43300850056a0c80a4802701e4021401186da010a007c4f70085003603680a480170cfc052400580ba0012004c04309ee0f4403f400783ba004c00f8023007e05ec26e84ed002e02640aa82cb0bb618ea002c1a50255000606a80010072019c021400181aa00040268011001200142be825d000e0c2c7bd8f630152012c00582f306fe065c16e82088017012c3f9824d05d208b2003c6930fe50016003800b0056002c026826d02f600140048011006e1fcc18f802700620c32005c015000f) (q (ReplayFast.packedGroup 2 0x4c4002806f007a493440c87fb001a027c00980a301e6000c8918597034a001c054400da1360002005c00500de00f40c94007803600040018011249a20743f6800f001a077c04a8093002e3adc30e85dd072200bc21540058036001c005819f0009001e00091910002002c098800f007a042429488190ba2) (ReplayFast.packedGroup 1 0x2002c098800500de00f400181090146044c00490e5013d000e00d80010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31837 : (runProg 6 (evenMask 217) (s31837,get4 s31837 0) p31837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h30 h64 h78 h87 h91 h92 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R (R Z5004 u12 12) u76 76),Z993,Z993⟩,⟨Z1979,(R (R Z6600 u30 30) u64 64),Z1979,Z1979⟩,⟨Z2773,(R (R Z7382 u16 16) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3980 u78 78),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u87 Z1179 87),(R Z5096 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2200,Z6875,Z2200,Z2200⟩,⟨(R u113 Z2924 113),(R Z7598 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z348,Z4368,Z348,Z348⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u45 Z2336 45),(R Z7002 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3200,(R Z7829 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u45 Z631 45),(R Z4863 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1774,Z5978,Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z7237 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1072 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z2028 104),(R Z6739 u30 30),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2792,Z7419,Z2792,Z2792⟩⟩,⟨⟨Z249,(R (R (R Z4071 u12 12) u76 76) u90 90),Z249,Z249⟩,⟨(R u87 Z1195 87),(R (R Z5152 u78 78) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2226 107),Z6913,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2984 124),Z7639,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u104 Z388 104),Z4620,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1513,(R Z5384 u84 84),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3237⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4917 u12 12) u76 76) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,(R Z6236 u16 16),Z1833,Z1833⟩,⟨Z2647,(R Z7293 u16 16),Z2647,Z2647⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5042 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 Z2086 104),Z6781,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u87 Z2833 87),(R (R Z7460 u30 30) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z276,(R (R Z4108 u12 12) u76 76),Z276,Z276⟩,⟨Z1221,(R Z5182 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2273 107),Z6934,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,Z7680,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4742 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1588,(R Z5617 u90 90),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R Z7141 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3304⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z4937 u12 12) u76 76) u84 84),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1878,Z6302,Z1878,Z1878⟩,⟨(R u49 Z2688 49),(R Z7316 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R Z5068 u78 78),Z1136,Z1136⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6820 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z7511 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z315,(R Z4192 u84 84),Z315,Z315⟩,⟨(R u91 Z1293 91),(R (R Z5237 u90 90) u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 Z2320 109),(R Z6962 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7778 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4764 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5766 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z7195,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z908,(R (R Z4961 u12 12) u76 76),Z908,Z908⟩,⟨Z1939,(R Z6416 u30 30),Z1939,Z1939⟩,⟨Z2745,(R Z7341 u16 16),Z2745,Z2745⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R (R Z5008 u12 12) u76 76),Z1001,Z1001⟩,⟨(R u104 Z1984 104),(R Z6710 u64 64),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2777,(R Z7392 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z201 1),(R Z4012 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1183 87),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2204,(R Z6885 u16 16),Z2204,Z2204⟩,⟨Z2946,(R Z7603 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4536,Z359,Z359⟩,⟨(R Z1491 u30 30),(R (R Z5341 u84 84) u90 90),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2356 109),(R Z7007 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,(R Z7851 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u109 Z660 109),Z4903,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1779,Z6044,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z7260 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1083 87),(R (R Z5027 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2041,(R Z6763 u64 64),Z2041,Z2041⟩,⟨(R Z2813 u23 23),Z7429,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z258,(R (R (R Z4082 u12 12) u76 76) u96 96),Z258,Z258⟩,⟨(R u87 Z1199 87),(R Z5157 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2232 107),(R Z6919 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),(R Z7653 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u104 Z392 104),Z4676,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1517,(R Z5410 u84 84),Z1517,Z1517⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7067 u16 16) u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3260 u123 123)⟩,⟨⟨Z752,(R (R Z4922 u12 12) u76 76),Z752,Z752⟩,⟨(R Z1858 u40 40),(R Z6246 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2652 u60 60),(R (R Z7298 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5047 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u104 Z2090 104),Z6790,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2844,(R Z7482 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z286,(R (R Z4119 u12 12) u76 76),Z286,Z286⟩,⟨(R Z1225 u23 23),(R Z5188 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2300 45),Z6941,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),Z7685,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z455,(R (R Z4746 u12 12) u76 76),Z455,Z455⟩,⟨(R u87 Z1612 87),(R Z5710 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R Z7175 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4944 u12 12) u76 76) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1882 104),Z6330,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2708 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z1140,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u104 Z2878 104),(R (R Z7538 u30 30) u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z328,Z4220,Z328,Z328⟩,⟨Z1317,(R Z5243 u90 90),Z1317,Z1317⟩,⟨(R u109 Z2324 109),Z6969,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7788 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z512,(R Z4774 u96 96),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5779 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7214 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4980 u12 12) u76 76) u90 90),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,⟨Z2754,(R Z7351 u16 16),Z2754,Z2754⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R (R Z5013 u12 12) u76 76) u96 96),Z1042,Z1042⟩,⟨Z1989,Z6718,Z1989,Z1989⟩,⟨Z2781,(R (R Z7397 u16 16) u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),(R Z5142 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2212 43),Z6897,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2963,Z7623,Z2963,Z2963⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4560 u96 96),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1495,(R Z5367 u84 84),Z1495,Z1495⟩,⟨(R u109 Z2361 109),Z7027,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨Z676,(R (R (R (R Z4908 u12 12) u76 76) u78 78) u90 90),Z676,Z676⟩,⟨Z1784,(R Z6098 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z7271 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R (R Z5032 u12 12) u76 76),Z1098,Z1098⟩,⟨(R u104 Z2078 104),(R Z6767 u16 16),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u87 Z2820 87),(R Z7435 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z263,(R (R Z4096 u12 12) u76 76),Z263,Z263⟩,⟨Z1213,(R Z5167 u78 78),Z1213,Z1213⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6925 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7658 u30 30),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z396,Z4720,Z396,Z396⟩,⟨(R (R Z1567 u90 90) u96 96),Z5473,(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u104 Z2476 104),Z7079,(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R u124 Z3291 124)⟩,⟨⟨Z772,(R (R Z4928 u12 12) u76 76),Z772,Z772⟩,⟨Z1867,(R Z6266 u16 16),Z1867,Z1867⟩,⟨(R u124 Z2662 124),(R Z7303 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z5053 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u104 Z2094 104),Z6801,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7489,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4149 u78 78) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1237 87),(R (R Z5198 u84 84) u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2311 45),(R Z6945 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3139 109),Z7714,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z469,(R Z4751 u78 78),Z469,Z469⟩,⟨(R u91 Z1617 91),Z5738,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2513 113),(R Z7180 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),(R Z6348 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7330 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1144,(R (R Z5082 u78 78) u84 84),Z1144,Z1144⟩,⟨Z2175,(R Z6848 u30 30),Z2175,Z2175⟩,⟨(R u104 Z2882 104),(R Z7569 u30 30),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u87 Z334 87),Z4246,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u92 (R u91 Z1387 91) 92),(R Z5271 u96 96),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u109 Z2328 109),Z6975,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3188,(R Z7792 u30 30),Z3188,Z3188⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4800 u90 90),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1754,Z5828,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7226 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3388⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R (R Z4984 u12 12) u76 76) u90 90),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1967 u40 40),(R Z6460 u30 30),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2759,(R (R Z7365 u16 16) u30 30),Z2759,Z2759⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,(R (R (R Z5017 u12 12) u76 76) u96 96),Z1067,Z1067⟩,⟨(R Z2018 u40 40),Z6727,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2785,Z7408,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4056 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1191 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2221 43),Z6905,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2973 124),(R Z7632 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4588 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1501,(R (R Z5376 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7033 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R Z6199 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z7288,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5037 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u104 Z2082 104),(R Z6775 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u87 Z2828 87),(R Z7456 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z270,(R (R Z4104 u12 12) u76 76),Z270,Z270⟩,⟨Z1217,(R Z5173 u78 78),Z1217,Z1217⟩,⟨(R u43 Z2247 43),(R Z6930 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7669,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z400,(R (R Z4736 u12 12) u76 76),Z400,Z400⟩,⟨Z1572,(R (R Z5598 u90 90) u96 96),Z1572,Z1572⟩,⟨Z2484,(R Z7106 u64 64),Z2484,Z2484⟩,(R u124 Z3296 124)⟩,⟨⟨Z776,(R (R Z4932 u12 12) u76 76),Z776,Z776⟩,⟨(R u104 Z1874 104),(R Z6288 u16 16),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R Z2677 u84 84),(R Z7307 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R Z5063 u78 78) u96 96),Z1132,Z1132⟩,⟨(R u104 Z2098 104),Z6806,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2868,(R Z7503 u30 30),Z2868,Z2868⟩⟩,⟨⟨(R Z299 u78 78),(R Z4166 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1275 u27 27),(R Z5202 u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2315 109),Z6955,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3147 109),(R Z7731 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4758 u78 78) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5749,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7186 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩,⟨⟨Z883,(R (R Z4955 u12 12) u76 76),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z6398 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z7335 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1175 87),(R (R Z5087 u78 78) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2180,(R Z6854 u30 30),Z2180,Z2180⟩,⟨(R u104 Z2886 104),Z7576,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4308 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 (R u91 Z1392 91) 92),Z5288,(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R u45 Z2332 45),(R Z6981 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3196,(R Z7802 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4809,Z618,Z618⟩,⟨Z1769,Z5856,Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z7233,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z4989 u12 12) u76 76) u90 90),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u104 Z1972 104),(R Z6586 u30 30),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2768,(R (R (R Z7369 u16 16) u30 30) u64 64),Z2768,Z2768⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,(R (R Z5005 u12 12) u76 76),Z995,Z995⟩,⟨(R u104 Z1981 104),(R Z6626 u64 64),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2774,(R Z7388 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3984,Z194,Z194⟩,⟨(R u87 Z1180 87),(R Z5097 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2201,(R Z6877 u64 64),Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R Z7600 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R Z4516 u96 96),Z353,Z353⟩,⟨Z1477,Z5305,Z1477,Z1477⟩,⟨(R u45 Z2337 45),(R Z7004 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3201,(R Z7831 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R u45 Z634 45),(R Z4864 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z6026 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z7239 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5023 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u104 Z2029 104),(R Z6748 u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2795,(R Z7422 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z251,(R (R (R Z4072 u12 12) u76 76) u90 90),Z251,Z251⟩,⟨(R u87 Z1196 87),(R (R Z5153 u78 78) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2227 107),(R Z6916 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2986 124),Z7640,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u104 Z389 104),Z4628,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1514,(R Z5391 u84 84),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7056 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3239⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z6238 u16 16),Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R Z7294 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1121 u30 30),(R (R Z5043 u12 12) u76 76),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u104 Z2087 104),(R Z6784 u30 30),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2834,Z7471,Z2834,Z2834⟩⟩,⟨⟨Z277,(R (R Z4116 u12 12) u76 76),Z277,Z277⟩,⟨(R Z1222 u23 23),(R Z5183 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6935,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u45 Z3108 45),(R Z7681 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4743 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5619 u90 90),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2506 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R (R Z4939 u12 12) u76 76) u84 84) u90 90),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,⟨(R u49 Z2693 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5069 u78 78),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6824,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u104 Z2874 104),(R Z7532 u30 30),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z318,Z4196,Z318,Z318⟩,⟨(R Z1305 u90 90),(R Z5238 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2321 109),Z6964,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3179 u64 64),(R Z7779 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4766 u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5770 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),Z7198,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨Z928,(R (R Z4962 u12 12) u76 76),Z928,Z928⟩,⟨Z1943,Z6422,Z1943,Z1943⟩,⟨Z2748,(R (R Z7342 u16 16) u64 64),Z2748,Z2748⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R (R Z5010 u12 12) u76 76),Z1002,Z1002⟩,⟨(R u104 Z1985 104),(R Z6712 u64 64),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2778,(R Z7393 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1184 87),(R (R Z5138 u78 78) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2205,Z6886,Z2205,Z2205⟩,⟨Z2952,(R (R Z7604 u30 30) u64 64),Z2952,Z2952⟩⟩,⟨⟨Z365,Z4540,Z365,Z365⟩,⟨Z1492,(R (R Z5344 u84 84) u90 90),Z1492,Z1492⟩,⟨(R u109 Z2357 109),(R (R Z7008 u30 30) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,(R Z7852 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1780,Z6050,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R Z7261 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z5028 u12 12) u76 76),Z1093,Z1093⟩,⟨Z2048,(R Z6764 u16 16),Z2048,Z2048⟩,⟨Z2815,Z7430,Z2815,Z2815⟩⟩,⟨⟨Z260,(R (R (R Z4084 u12 12) u76 76) u96 96),Z260,Z260⟩,⟨(R u87 Z1200 87),(R Z5160 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2234 107),(R Z6920 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3016 43),(R Z7655 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z393,Z4680,Z393,Z393⟩,⟨Z1518,(R Z5414 u84 84),Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u64 64),Z7068,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3261⟩,⟨⟨Z755,(R (R (R Z4924 u12 12) u76 76) u90 90),Z755,Z755⟩,⟨(R Z1862 u40 40),(R Z6252 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2653 u60 60),(R Z7299 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R (R Z5049 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u104 Z2091 104),(R Z6792 u64 64),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2847,Z7484,Z2847,Z2847⟩⟩,⟨⟨Z289,(R (R Z4120 u12 12) u76 76),Z289,Z289⟩,⟨Z1227,(R Z5189 u78 78),Z1227,Z1227⟩,⟨(R u45 Z2301 45),Z6942,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),(R Z7700 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z459,(R (R Z4747 u12 12) u76 76),Z459,Z459⟩,⟨(R u87 Z1613 87),(R Z5712 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z7176 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,Z6332,Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z7325 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1141,(R (R Z5079 u78 78) u84 84),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6830 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,Z7558,Z2879,Z2879⟩⟩,⟨⟨(R u87 Z329 87),Z4224,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z6970 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7789 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4786 u84 84) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1731,(R Z5782 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z7215,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R (R (R Z4981 u12 12) u76 76) u90 90) u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R Z1964 u40 40),Z6442,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2755,(R (R Z7352 u16 16) u64 64),Z2755,Z2755⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),(R (R (R Z5014 u12 12) u76 76) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1994,Z6719,Z1994,Z1994⟩,⟨Z2782,Z7399,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1188 87),(R Z5143 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2213 43),(R Z6901 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2965,(R Z7626 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4568 u96 96),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1497,(R Z5372 u84 84),Z1497,Z1497⟩,⟨(R u109 Z2363 109),Z7029,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3210⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4910 u12 12) u76 76) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z6118,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z7274,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,(R (R Z5034 u12 12) u76 76),Z1099,Z1099⟩,⟨(R u104 Z2079 104),(R Z6768 u16 16),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2821,Z7440,Z2821,Z2821⟩⟩,⟨⟨Z267,(R (R Z4100 u12 12) u76 76),Z267,Z267⟩,⟨Z1214,(R Z5168 u78 78),Z1214,Z1214⟩,⟨Z2242,(R Z6927 u16 16),Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R (R Z7659 u30 30) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),Z5482,(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u104 Z2478 104),(R Z7081 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3292⟩,⟨⟨Z773,(R (R Z4929 u12 12) u76 76),Z773,Z773⟩,⟨(R u104 Z1869 104),(R Z6274 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u124 Z2665 124),(R Z7304 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3833,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5056 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u104 Z2095 104),Z6802,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7492 u30 30),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4151 u78 78) u96 96),Z296,Z296⟩,⟨Z1243,(R Z5199 u84 84),Z1243,Z1243⟩,⟨(R u45 Z2312 45),Z6946,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3141 109),(R Z7726 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z476,(R (R Z4752 u78 78) u84 84),Z476,Z476⟩,⟨(R u87 Z1618 87),Z5743,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z7183 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1899 45),Z6350,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3615⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,⟨Z1145,(R (R Z5083 u78 78) u84 84),Z1145,Z1145⟩,⟨Z2176,(R Z6851 u30 30),Z2176,Z2176⟩,⟨(R u104 Z2883 104),Z7571,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z335,Z4248,Z335,Z335⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5272 u96 96),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨Z2329,Z6977,Z2329,Z2329⟩,⟨Z3189,(R (R Z7793 u30 30) u64 64),Z3189,Z3189⟩⟩,⟨⟨(R u107 Z556 107),Z4802,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z7227,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3392⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4985 u12 12) u76 76) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1968,Z6476,Z1968,Z1968⟩,⟨Z2760,(R (R Z7366 u16 16) u30 30),Z2760,Z2760⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5019 u12 12) u76 76) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2020 u40 40),(R Z6730 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2786,(R Z7410 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2222 43),(R Z6908 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),(R Z7634 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z385,Z4592,Z385,Z385⟩,⟨Z1503,(R (R Z5377 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7036 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1819 107),(R Z6230 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2626 u123 123),(R Z7289 u64 64),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z5038 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u104 Z2083 104),(R Z6777 u16 16),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u87 Z2829 87),(R Z7457 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z271,(R (R Z4105 u12 12) u76 76),Z271,Z271⟩,⟨Z1218,(R Z5174 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2269 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7671,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z406,(R (R (R Z4738 u12 12) u76 76) u90 90),Z406,Z406⟩,⟨Z1575,(R Z5604 u90 90),Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z7109 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩,⟨⟨Z812,(R (R Z4933 u12 12) u76 76),Z812,Z812⟩,⟨(R u104 Z1875 104),(R (R Z6292 u16 16) u64 64),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2681,(R Z7308 u16 16),Z2681,Z2681⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R Z5064 u78 78),Z1133,Z1133⟩,⟨(R u104 Z2099 104),(R Z6809 u30 30),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u104 Z2869 104),Z7507,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨(R Z1278 u27 27),(R Z5203 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2316 109),(R Z6958 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),(R Z7732 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z484,(R Z4759 u78 78),Z484,Z484⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5753 u96 96),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R (R Z7187 u16 16) u64 64),Z2522,Z2522⟩,Z3351⟩,⟨⟨Z894,(R (R (R Z4956 u12 12) u76 76) u96 96),Z894,Z894⟩,⟨(R u109 Z1925 109),Z6402,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z7338 u16 16),Z2731,Z2731⟩,Z3619⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3898 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1176 87),(R Z5091 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2196,(R (R Z6855 u30 30) u64 64),Z2196,Z2196⟩,⟨Z2888,(R Z7577 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u87 Z343 87),(R Z4312 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 (R u91 Z1394 91) 92),Z5294,(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u45 Z2333 45),Z6987,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3197,(R Z7814 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u45 Z622 45),(R Z4834 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,Z5864,Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z7234,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3418⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z4990 u12 12) u76 76) u90 90),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u104 Z1973 104),(R Z6588 u30 30),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2769,(R Z7373 u16 16),Z2769,Z2769⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,(R (R Z5006 u12 12) u76 76),Z996,Z996⟩,⟨(R u104 Z1982 104),(R Z6652 u64 64),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2775,(R Z7389 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1181 87),(R Z5098 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2202,Z6879,Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z7601 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z354,Z4520,Z354,Z354⟩,⟨(R Z1489 u30 30),Z5306,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2338 45),(R Z7005 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3202,(R Z7845 u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u109 Z657 109),(R Z4867 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1777,(R Z6038 u16 16),Z1777,Z1777⟩,⟨Z2574,Z7244,Z2574,Z2574⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5024 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u104 Z2032 104),Z6752,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2801,Z7423,Z2801,Z2801⟩⟩,⟨⟨Z256,(R (R Z4078 u12 12) u76 76),Z256,Z256⟩,⟨(R u87 Z1197 87),(R (R Z5155 u78 78) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2228 107),(R Z6917 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2989,Z7641,Z2989,Z2989⟩⟩,⟨⟨Z390,Z4644,Z390,Z390⟩,⟨Z1515,(R Z5396 u84 84),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3241⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4920 u12 12) u76 76) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,(R Z6242 u16 16),Z1841,Z1841⟩,⟨(R Z2650 u60 60),(R Z7295 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,(R (R Z5045 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u104 Z2088 104),Z6786,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2840,(R Z7473 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z283,(R (R Z4117 u12 12) u76 76),Z283,Z283⟩,⟨(R Z1223 u23 23),(R Z5185 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6937 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3111 45),Z7683,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4744 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1610 91),(R Z5626 u90 90),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2507 113),(R Z7169 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R (R Z4941 u12 12) u76 76) u84 84),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R u104 Z1880 104),(R Z6314 u30 30),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2694 49),(R Z7320 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3566⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1138,(R Z5072 u78 78),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6825,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u104 Z2876 104),(R Z7534 u30 30),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z321 u23 23),Z4212,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1315,(R Z5239 u90 90),Z1315,Z1315⟩,⟨(R u109 Z2322 109),Z6966,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7781 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4767 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7201 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3372⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z4964 u12 12) u76 76),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1950,Z6430,Z1950,Z1950⟩,⟨Z2749,(R (R Z7344 u16 16) u30 30),Z2749,Z2749⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5011 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1986,(R Z6715 u16 16),Z1986,Z1986⟩,⟨Z2779,(R (R Z7394 u16 16) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R Z5140 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2206,Z6889,Z2206,Z2206⟩,⟨Z2953,Z7614,Z2953,Z2953⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4552,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1493,(R (R Z5346 u84 84) u90 90),Z1493,Z1493⟩,⟨(R u109 Z2358 109),Z7018,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3207⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4905 u12 12) u76 76) u78 78) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1781,(R Z6066 u30 30),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z7263 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z5030 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 Z2076 104),(R Z6765 u16 16),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u87 Z2817 87),Z7432,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z261,(R (R Z4088 u12 12) u76 76),Z261,Z261⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u107 Z2235 107),(R Z6921 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3089 124),(R Z7656 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u104 Z394 104),Z4702,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1554,(R Z5417 u84 84),Z1554,Z1554⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7073 u30 30),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R Z3262 u123 123)⟩,⟨⟨Z758,(R (R Z4926 u12 12) u76 76),Z758,Z758⟩,⟨(R u104 Z1864 104),(R (R Z6258 u16 16) u30 30),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R Z2654 u60 60),(R Z7300 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5050 u12 12) u76 76),Z1126,Z1126⟩,⟨(R u104 Z2092 104),Z6794,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2853,(R Z7485 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z292,(R Z4124 u78 78),Z292,Z292⟩,⟨(R u87 Z1230 87),(R (R Z5195 u84 84) u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 Z2309 45),Z6943,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),(R Z7703 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z465,(R (R Z4749 u12 12) u76 76),Z465,Z465⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5713 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2511 113),(R Z7177 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,Z6334,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7327 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3595⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1142,(R (R Z5080 u78 78) u84 84),Z1142,Z1142⟩,⟨Z2155,Z6835,Z2155,Z2155⟩,⟨(R u104 Z2880 104),(R Z7560 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z331,Z4232,Z331,Z331⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5268 u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2326 109),Z6971,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3185,(R (R Z7790 u30 30) u64 64),Z3185,Z3185⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4789 u84 84) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1742,(R Z5784 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2531 49),(R Z7218 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4982 u12 12) u76 76) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1965 u40 40),(R Z6446 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2757,(R (R Z7362 u16 16) u30 30),Z2757,Z2757⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5015 u12 12) u76 76) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1996,(R Z6722 u30 30),Z1996,Z1996⟩,⟨Z2783,(R Z7402 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1189 87),(R Z5144 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2214 43),Z6902,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u60 60),Z7628,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z380,(R Z4576 u96 96),Z380,Z380⟩,⟨Z1498,(R (R Z5373 u84 84) u96 96),Z1498,Z1498⟩,⟨(R Z2381 u78 78),(R Z7030 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z4911 u12 12) u76 76) u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6170 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),(R Z7277 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5035 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u104 Z2080 104),(R (R Z6770 u16 16) u30 30),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u87 Z2822 87),(R Z7443 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z268,(R (R Z4101 u12 12) u76 76),Z268,Z268⟩,⟨Z1215,(R Z5170 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2243 43),(R Z6928 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7666 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4734 u12 12) u76 76),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5483,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u104 Z2479 104),(R Z7086 u30 30),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3293⟩,⟨⟨Z774,(R (R Z4930 u12 12) u76 76),Z774,Z774⟩,⟨(R u104 Z1870 104),(R Z6278 u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u124 Z2668 124),(R Z7305 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,(R (R Z5057 u78 78) u84 84),Z1130,Z1130⟩,⟨(R u104 Z2096 104),Z6803,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7497,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4156 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5200 u84 84),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 Z2313 109),Z6947,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),Z7728,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z477,(R Z4753 u78 78),Z477,Z477⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5745,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2516 113),(R Z7184 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,Z6356,Z1913,Z1913⟩,⟨(R u113 Z2720 113),(R Z7332 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3616⟩⟩,⟨⟨⟨Z180,Z3884,Z180,Z180⟩,⟨Z1146,(R (R Z5084 u78 78) u84 84),Z1146,Z1146⟩,⟨Z2177,(R Z6852 u30 30),Z2177,Z2177⟩,⟨Z2884,Z7573,Z2884,Z2884⟩⟩,⟨⟨(R u87 Z336 87),Z4252,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R Z5273 u96 96),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u45 Z2330 45),Z6978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3193,(R (R Z7795 u30 30) u64 64),Z3193,Z3193⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4805,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1756,Z5853,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7229 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3393⟩,⟨⟨(R Z960 u27 27),(R (R (R Z4986 u12 12) u76 76) u90 90),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1969 u40 40),(R Z6490 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2762,(R (R Z7367 u16 16) u30 30),Z2762,Z2762⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z5020 u12 12) u76 76) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2021 u40 40),(R Z6732 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2787,Z7411,Z2787,Z2787⟩⟩,⟨⟨Z244,(R (R Z4064 u12 12) u76 76),Z244,Z244⟩,⟨(R u87 Z1193 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2223 43),Z6910,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2978,Z7636,Z2978,Z2978⟩⟩,⟨⟨(R u104 Z386 104),Z4600,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1509,(R (R Z5378 u84 84) u96 96),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7037 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R Z6232 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z7291 u64 64),Z2628,Z2628⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5040 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u104 Z2084 104),(R (R Z6778 u16 16) u64 64),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u87 Z2831 87),(R Z7458 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z272,(R (R Z4106 u12 12) u76 76),Z272,Z272⟩,⟨Z1219,(R Z5178 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2270 107),Z6932,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7672 u64 64),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1576,(R (R Z5612 u90 90) u96 96),Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z7138 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3301 124)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z4935 u12 12) u76 76),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u104 Z1876 104),Z6296,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2682 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R Z5065 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2100 104),Z6814,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2870,Z7508,Z2870,Z2870⟩⟩,⟨⟨Z307,(R Z4172 u78 78),Z307,Z307⟩,⟨Z1279,(R Z5204 u84 84),Z1279,Z1279⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),(R (R Z7775 u30 30) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4760 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5763 u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),Z7190,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨Z906,(R (R Z4957 u12 12) u76 76),Z906,Z906⟩,⟨(R u109 Z1930 109),Z6406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7339 u16 16),Z2734,Z2734⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3974 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u87 Z1177 87),(R Z5093 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2197,(R Z6862 u64 64),Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z7584,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4340,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1403 91),Z5298,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2334 45),Z6988,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3198,(R Z7826 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u45 Z625 45),(R Z4849 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,Z5865,Z1771,Z1771⟩,⟨(R u113 Z2555 113),Z7235,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3451⟩,⟨⟨Z990,(R (R (R Z5002 u12 12) u76 76) u96 96),Z990,Z990⟩,⟨Z1975,(R (R Z6597 u30 30) u64 64),Z1975,Z1975⟩,⟨Z2770,(R (R Z7376 u16 16) u64 64),Z2770,Z2770⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5007 u12 12) u76 76),Z999,Z999⟩,⟨(R u104 Z1983 104),(R Z6706 u64 64),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2776,(R (R Z7391 u16 16) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z200 1),Z4008,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1182 87),(R (R Z5116 u78 78) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2203,(R Z6880 u64 64),Z2203,Z2203⟩,⟨(R Z2942 u123 123),(R Z7602 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z356,Z4524,Z356,Z356⟩,⟨(R Z1490 u30 30),Z5309,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2339 45),(R Z7006 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3204,(R Z7848 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u109 Z659 109),Z4896,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1778,Z6042,Z1778,Z1778⟩,⟨Z2575,(R Z7247 u64 64),Z2575,Z2575⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u87 Z1082 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2038,Z6760,Z2038,Z2038⟩,⟨(R Z2810 u23 23),(R Z7425 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z257,(R (R Z4080 u12 12) u76 76),Z257,Z257⟩,⟨(R u87 Z1198 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2230 107),(R Z6918 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2997 u90 90),(R Z7652 u30 30),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z391,Z4648,Z391,Z391⟩,⟨Z1516,(R Z5407 u84 84),Z1516,Z1516⟩,⟨Z2435,(R Z7064 u16 16),Z2435,Z2435⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4921 u12 12) u76 76) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R Z6244 u16 16),Z1853,Z1853⟩,⟨Z2651,(R Z7296 u16 16),Z2651,Z2651⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R (R Z5046 u12 12) u76 76),Z1123,Z1123⟩,⟨(R u104 Z2089 104),Z6788,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2841,Z7480,Z2841,Z2841⟩⟩,⟨⟨Z285,(R (R Z4118 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1224 u23 23),(R Z5186 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2299 45),Z6939,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3115 45),(R Z7684 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4745 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1611 91),(R Z5641 u90 90),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2508 113),(R Z7173 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R (R Z4942 u12 12) u76 76) u84 84) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u104 Z1881 104),(R Z6316 u30 30),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2700 49),(R Z7321 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3570⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1139,(R (R Z5077 u78 78) u84 84),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6827,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2877,(R Z7535 u30 30),Z2877,Z2877⟩⟩,⟨⟨(R Z323 u23 23),(R Z4216 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1316,(R Z5240 u90 90),Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z6967,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7787 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4768 u84 84),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5775 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z7203,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3373⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z4965 u12 12) u76 76),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1953,Z6434,Z1953,Z1953⟩,⟨Z2750,(R Z7349 u16 16),Z2750,Z2750⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R (R (R Z5012 u12 12) u76 76) u96 96),Z1008,Z1008⟩,⟨Z1988,Z6716,Z1988,Z1988⟩,⟨Z2780,(R (R Z7396 u16 16) u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R Z5141 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2210 43),(R Z6892 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2956,(R Z7617 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4556 u96 96),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1494,(R (R Z5363 u84 84) u96 96),Z1494,Z1494⟩,⟨(R u109 Z2360 109),(R Z7021 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3208⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1782,(R Z6068 u30 30),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1096,(R (R Z5031 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u104 Z2077 104),(R Z6766 u16 16),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2818,(R Z7433 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z262,(R (R Z4092 u12 12) u76 76),Z262,Z262⟩,⟨Z1212,(R Z5166 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2239 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3090 124),(R Z7657 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u104 Z395 104),Z4704,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z5456,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7075,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R Z3263 u123 123)⟩,⟨⟨Z767,(R (R (R Z4927 u12 12) u76 76) u96 96),Z767,Z767⟩,⟨Z1866,(R (R Z6260 u16 16) u30 30),Z1866,Z1866⟩,⟨(R u124 Z2659 124),(R Z7302 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3524⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z1127,(R (R Z5052 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u104 Z2093 104),(R Z6797 u30 30),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7488 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4132 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1231 87),(R Z5197 u84 84),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2310 45),Z6944,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3137 109),(R (R Z7704 u30 30) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z466,(R (R Z4750 u12 12) u76 76),Z466,Z466⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5716 u96 96),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2512 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R Z6346 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z1143,(R (R Z5081 u78 78) u84 84),Z1143,Z1143⟩,⟨Z2171,(R Z6838 u64 64),Z2171,Z2171⟩,⟨Z2881,Z7567,Z2881,Z2881⟩⟩,⟨⟨(R u87 Z332 87),Z4240,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5269 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2327 109),(R Z6973 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3186,(R Z7791 u30 30),Z3186,Z3186⟩⟩,⟨⟨(R u107 Z551 107),(R Z4795 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1745,(R Z5785 u96 96),Z1745,Z1745⟩,⟨(R u49 Z2532 49),Z7223,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3382⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4983 u12 12) u76 76) u90 90),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1966 u40 40),(R Z6458 u30 30),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2758,(R (R Z7363 u16 16) u30 30),Z2758,Z2758⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z5016 u12 12) u76 76) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2017 u40 40),Z6724,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2784,Z7406,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4054 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1190 87),(R Z5147 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2217 43),Z6904,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2971,(R Z7629 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z381,(R Z4584 u96 96),Z381,Z381⟩,⟨Z1500,(R (R Z5374 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7032,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3226⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4912 u12 12) u76 76) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),Z6182,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7286 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R (R Z5036 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u104 Z2081 104),(R Z6774 u16 16),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u87 Z2823 87),(R Z7454 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z269,(R (R Z4103 u12 12) u76 76),Z269,Z269⟩,⟨Z1216,(R Z5171 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2244 43),(R Z6929 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7668,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u104 Z399 104),(R (R (R Z4735 u12 12) u76 76) u84 84),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z5499,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u104 Z2481 104),(R Z7098 u30 30),(R u104 Z2481 104),(R u104 Z2481 104)⟩,(R u124 Z3295 124)⟩,⟨⟨Z775,(R (R Z4931 u12 12) u76 76),Z775,Z775⟩,⟨Z1873,(R Z6286 u16 16),Z1873,Z1873⟩,⟨(R u124 Z2671 124),(R (R Z7306 u16 16) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R Z5062 u78 78),Z1131,Z1131⟩,⟨(R u104 Z2097 104),(R Z6805 u64 64),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2867,Z7501,Z2867,Z2867⟩⟩,⟨⟨(R Z298 u78 78),(R Z4160 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,(R Z5201 u84 84),Z1254,Z1254⟩,⟨(R u109 Z2314 109),(R Z6950 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),(R Z7729 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z478,(R Z4757 u78 78),Z478,Z478⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5746,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7185 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4953 u12 12) u76 76) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6384,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1147,(R (R Z5086 u78 78) u84 84),Z1147,Z1147⟩,⟨Z2178,(R Z6853 u30 30),Z2178,Z2178⟩,⟨(R u104 Z2885 104),Z7574,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4300 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 (R u91 Z1391 91) 92),Z5281,(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u45 Z2331 45),Z6980,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R (R Z7796 u30 30) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4807,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1768,Z5855,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z7231,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R (R Z4987 u12 12) u76 76) u90 90),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u104 Z1970 104),(R Z6532 u64 64),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2764,(R (R Z7368 u16 16) u30 30),Z2764,Z2764⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1071 87),(R (R Z5021 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,Z6733,Z2022,Z2022⟩,⟨Z2789,(R Z7414 u30 30),Z2789,Z2789⟩⟩,⟨⟨Z247,(R (R (R Z4069 u12 12) u76 76) u90 90),Z247,Z247⟩,⟨(R u87 Z1194 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2224 43),Z6912,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2983 124),Z7638,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨Z1510,(R (R Z5380 u84 84) u96 96),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7052 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z724,(R (R (R Z4916 u12 12) u76 76) u78 78),Z724,Z724⟩,⟨(R u107 Z1828 107),(R Z6234 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2641,(R Z7292 u64 64),Z2641,Z2641⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z5041 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u104 Z2085 104),Z6779,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u87 Z2832 87),(R Z7459 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z273,(R (R Z4107 u12 12) u76 76),Z273,Z273⟩,⟨Z1220,(R Z5179 u78 78),Z1220,Z1220⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6933,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7678,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4741 u12 12) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,(R (R Z5616 u90 90) u96 96),Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R Z7140 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4936 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1877,Z6298,Z1877,Z1877⟩,⟨(R u49 Z2687 49),(R Z7315 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R Z5067 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2101 104),Z6818,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u104 Z2872 104),Z7510,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z309,(R Z4184 u78 78),Z309,Z309⟩,⟨(R u91 Z1292 91),(R Z5206 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 Z2319 109),Z6960,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3153,(R Z7777 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4763 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1678,(R Z5764 u96 96),Z1678,Z1678⟩,⟨(R u49 Z2524 49),(R Z7193 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨Z907,(R (R Z4960 u12 12) u76 76),Z907,Z907⟩,⟨(R u109 Z1931 109),(R Z6414 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2736,(R Z7340 u16 16),Z2736,Z2736⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3976 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u87 Z1178 87),(R Z5094 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2199,(R Z6868 u64 64),Z2199,Z2199⟩,⟨Z2916,(R Z7587 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u87 Z346 87),Z4356,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5299,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2335 45),(R Z6991 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3199,Z7828,Z3199,Z3199⟩⟩,⟨⟨(R u45 Z628 45),Z4851,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1772,Z5868,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z7236,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩,⟨⟨Z992,(R (R Z5003 u12 12) u76 76),Z992,Z992⟩,⟨Z1976,(R (R Z6598 u30 30) u64 64),Z1976,Z1976⟩,⟨Z2771,(R Z7379 u16 16),Z2771,Z2771⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31837 ok31837)
